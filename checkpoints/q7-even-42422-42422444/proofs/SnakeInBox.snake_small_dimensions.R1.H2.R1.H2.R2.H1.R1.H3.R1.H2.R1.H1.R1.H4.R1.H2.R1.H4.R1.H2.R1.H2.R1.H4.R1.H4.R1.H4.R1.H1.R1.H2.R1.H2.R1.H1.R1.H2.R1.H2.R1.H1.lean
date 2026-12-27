import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s38416 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457325) (lf 90117) (lf 90117)) (node (lf 10805829787) (lf 10469572636) (lf 10805829787) (lf 10805829787)) (node (lf 105015911276699) (lf 981896877006602316) (lf 105015911276699) (lf 105015911276699)) (node (lf 1843297) (lf 8781541976481743814682) (lf 1843297) (lf 1843297))) (node (node (lf 684626317392527492) (lf 3506533) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8412526040113757855906) (lf 116559775957036) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 56630151028807) (lf 666609718516678668) (lf 56630151028807) (lf 56630151028807)) (node (lf 16108011748) (lf 8191246185913173721150) (lf 16108011748) (lf 16108011748))) (node (node (lf 11879456909) (lf 11275427880) (lf 11879456909) (lf 11879456909)) (node (lf 8633913991695816810634) (lf 112162400469046) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5436465223) (lf 7674701293364533772296) (lf 5436465223) (lf 5436465223)) (lf 9372022478413690945710)) (node (node (lf 2214797335) (lf 85772107743256) (lf 2214797335) (lf 2214797335)) (node (lf 1466419) (lf 128657088397396) (lf 1466419) (lf 1466419)) (node (lf 52232641470535) (lf 7010438369321756573716) (lf 52232641470535) (lf 52232641470535)) (lf 140204243271902))) (node (node (node (lf 1335431) (lf 3506491) (lf 1335431) (lf 1335431)) (node (lf 123705863954589) (lf 1144000075715772444) (lf 123705863954589) (lf 123705863954589)) (node (lf 11732696719070564040734) (lf 1053958868151484500) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15504023779) (lf 8191291205416773091360) (lf 15504023779) (lf 15504023779))) (node (node (lf 112709673787525) (lf 3375473) (lf 112709673787525) (lf 112709673787525)) (node (lf 127005338443943) (lf 94566053756972) (lf 127005338443943) (lf 127005338443943)) (node (lf 40136939708425) (lf 5460866824533992112136) (lf 40136939708425) (lf 40136939708425)) (lf 131407411962027)) (node (node (lf 14161191059) (lf 1144016569262653498) (lf 14161191059) (lf 14161191059)) (node (lf 95119232770189) (lf 1026920778652483638) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972615) (lf 7231790286609372577804) (lf 14966972615) (lf 14966972615)) (lf 974899)) (node (node (lf 720660063086346376) (lf 7527091320773662916632) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3557072917) (lf 128657893703776) (lf 3557072917) (lf 3557072917)) (node (lf 6510256153) (lf 8781505944386189901844) (lf 6510256153) (lf 6510256153)) (lf 3260681))) (node (node (node (lf 2483200005) (lf 3162443) (lf 2483200005) (lf 2483200005)) (node (lf 11476967587) (lf 116559507521576) (lf 11476967587) (lf 11476967587)) (node (lf 4765294659) (lf 123153356161110) (lf 4765294659) (lf 4765294659)) (node (lf 13134604257418382180388) (lf 6494019617145101828134) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 385055) (lf 3416479) (lf 385055) (lf 385055)) (node (lf 26940786663433) (lf 123157382692916) (lf 26940786663433) (lf 26940786663433)) (node (lf 129206509478091) (lf 6124994647185017716744) (lf 129206509478091) (lf 129206509478091)) (lf 7315693613)) (node (node (lf 117108525703317) (lf 17046790270) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468967) (lf 8634058113476532584506) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353743) (lf 6125012663782550487052) (lf 132506252353743) (lf 132506252353743)) (lf 958565)) (node (node (lf 6862900449933387776138) (lf 1008889885857742872) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 100617327796375) (lf 981901273039798344) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245066955) (lf 6494019608349008805910) (lf 122610245066955) (lf 122610245066955)) (lf 3293463))) (node (node (node (lf 1122439) (lf 3359067) (lf 1122439) (lf 1122439)) (node (lf 88255274414891845003001860) (lf 954855488033030184) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55531042054213) (lf 1035951067651424352) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911015) (lf 7674728333653995716650) (lf 16040911015) (lf 16040911015))) (node (node (lf 1695903) (lf 819738704393715736) (lf 1695903) (lf 1695903)) (node (lf 792726454291169416) (lf 8412670159695316156468) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 42336231399437) (lf 7010510420318724866056) (lf 42336231399437) (lf 42336231399437)) (lf 140203907735783)) (node (node (lf 84023517546404981246148614) (lf 139646433148939) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11216124826914795126824) (lf 15301640264) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14295916691) (lf 7305649320498383061004) (lf 14295916691) (lf 14295916691)) (lf 16577781943)) (node (node (lf 10537361549) (lf 981868289704280088) (lf 10537361549) (lf 10537361549)) (node (lf 8120623129) (lf 1144034160575987784) (lf 8120623129) (lf 8120623129)) (node (lf 105785658228184424664121374) (lf 8781541974282720559126) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3195173)))) (node (node (node (node (lf 155659) (lf 3260721) (lf 155659) (lf 155659)) (node (lf 10671579287) (lf 126454307012636) (lf 10671579287) (lf 10671579287)) (node (lf 1532077) (lf 8855464088253328293964) (lf 1532077) (lf 1532077)) (node (lf 6510223393) (lf 7231916398394055458848) (lf 6510223393) (lf 6510223393))) (node (node (lf 106507) (lf 3424615) (lf 106507) (lf 106507)) (node (lf 8412526040113757855876) (lf 11543707692) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98531217785703672605851654) (lf 738667312957390860) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16108011688) (lf 8781541999571487998020) (lf 16108011688) (lf 16108011688))) (node (node (lf 14026940553) (lf 94567328710700) (lf 14026940553) (lf 14026940553)) (node (lf 26941055131685) (lf 123157516910646) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 7674728314962298044424) (lf 6375989323) (lf 6375989323)) (lf 1657386792662171696)) (node (node (lf 204823) (lf 756688306053644312) (lf 204823) (lf 204823)) (node (lf 12282405043) (lf 14630469718) (lf 12282405043) (lf 12282405043)) (node (lf 6510272597) (lf 7231817312605183361044) (lf 6510272597) (lf 6510272597)) (lf 1148553160883421374))) (node (node (node (lf 1597579) (lf 3277119) (lf 1597579) (lf 1597579)) (node (lf 123705863938193) (lf 8633850937998068514856) (lf 123705863938193) (lf 123705863938193)) (node (lf 140200551866551) (lf 981901275053113428) (lf 140200551866551) (lf 140200551866551)) (node (lf 15772475619) (lf 7305658340891777351716) (lf 15772475619) (lf 15772475619))) (node (node (lf 112711552835717) (lf 3506545) (lf 112711552835717) (lf 112711552835717)) (node (lf 127005875298467) (lf 1026915281094344748) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436416069) (lf 6272523563778688778248) (lf 5436416069) (lf 5436416069)) (lf 130857656139946)) (node (node (lf 12013756563) (lf 14228217940) (lf 12013756563) (lf 12013756563)) (node (lf 11879686285) (lf 1080963974181027894) (lf 11879686285) (lf 11879686285)) (node (lf 53331750412361) (lf 8191020978444014092300) (lf 53331750412361) (lf 53331750412361)) (lf 811091)) (node (node (lf 87971199090824) (lf 837753101628162072) (lf 87971199090824) (lf 87971199090824)) (node (lf 99517816152213) (lf 15301804132) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120967241) (lf 7674539171474529533974) (lf 8120967241) (lf 8120967241)) (lf 3195149))) (node (node (node (lf 13221568645) (lf 3440973) (lf 13221568645) (lf 13221568645)) (node (lf 12013854883) (lf 125355600674856) (lf 12013854883) (lf 12013854883)) (node (lf 13624713411) (lf 128650914381910) (lf 13624713411) (lf 13624713411)) (node (lf 125909249589412) (lf 8781442903887011250214) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1187979) (lf 3539325) (lf 1187979) (lf 1187979)) (node (lf 2751766537) (lf 131953475846196) (lf 2751766537) (lf 2751766537)) (node (lf 120410416439491) (lf 5903651732698609958920) (lf 120410416439491) (lf 120410416439491)) (lf 69826572574827)) (node (node (lf 117108525670533) (lf 119856096297032) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819243183) (lf 9371972912422530613306) (lf 12819243183) (lf 12819243183)) (node (lf 132506252353681) (lf 7305604284502109274124) (lf 132506252353681) (lf 132506252353681)) (lf 8523817079)) (node (node (lf 8043618172539877081226) (lf 918817894920978456) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 135801968320663) (lf 1080980466318344264) (lf 135801968320663) (lf 135801968320663)) (node (lf 122060489244826) (lf 8781442895090918227990) (lf 122060489244826) (lf 122060489244826)) (lf 3277083))) (node (node (node (lf 1122313) (lf 3490139) (lf 1122313) (lf 1122313)) (node (lf 99517413499043) (lf 981877085797302312) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907840311491) (lf 1035953266674679908) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143526599) (lf 7231979457584931782704) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1140957193) (lf 83572212432920) (lf 1140957193) (lf 1140957193)) (node (lf 90068884478223274941366282) (lf 981883682867068980) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12249124496039062568972) (lf 7674593206973476683784) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 140203773485287)) (node (node (lf 100615582834835) (lf 1035951068926492768) (lf 100615582834835) (lf 100615582834835)) (node (lf 132503030849709) (lf 983112) (lf 132503030849709) (lf 132503030849709)) (node (lf 1744981) (lf 7453250294686092181516) (lf 1744981) (lf 1744981)) (lf 1007707)) (node (node (lf 720662262378037388) (lf 1080947481506611224) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8120508441) (lf 1053968763756265544) (lf 8120508441) (lf 8120508441)) (node (lf 140202833862875) (lf 6051252716781923729434) (lf 140202833862875) (lf 140202833862875)) (lf 3211559)))) (node (node (node (node (lf 548883) (lf 3506485) (lf 548883) (lf 548883)) (node (lf 14966579351) (lf 85769960620060) (lf 14966579351) (lf 14966579351)) (node (lf 1417373) (lf 9371981929517390020684) (lf 1417373) (lf 1417373)) (node (lf 15101313184) (lf 7674701306558673305632) (lf 15101313184) (lf 15101313184))) (node (node (lf 1155211) (lf 3441003) (lf 1155211) (lf 1155211)) (node (lf 88859811084653856798556166) (lf 8412634126500250615852) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127007486173379) (lf 891797396467007514) (lf 127007486173379) (lf 127007486173379)) (node (lf 61030076801099) (lf 8191291226307494019142) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 7674638256168252833928) (lf 12214951990) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 26941055082509) (lf 131953610063926) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 5534689831825006821388) (lf 7449862223) (lf 7449862223)) (lf 132507191877809)) (node (node (lf 2214797321) (lf 774702703623634968) (lf 2214797321) (lf 2214797321)) (node (lf 12550856883) (lf 15704342614) (lf 12550856883) (lf 12550856883)) (node (lf 6510272585) (lf 7010483405318030360596) (lf 6510272585) (lf 6510272585)) (lf 3227907))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1008894837821505680) (lf 819747495990444072) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 140200551833759) (lf 1026937271326900308) (lf 140200551833759) (lf 140200551833759)) (node (lf 15772442787) (lf 7674611236765148987428) (lf 15772442787) (lf 15772442787))) (node (node (lf 7527046286980976582794) (lf 3506547) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8486322021408760414342) (lf 1080958476622889004) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663051) (lf 7453115184498247565320) (lf 1663051) (lf 1663051)) (lf 7584194667)) (node (node (lf 46731190542357) (lf 1138774) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719403) (lf 12482953274) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192781) (lf 6272568601973985820684) (lf 62128917192781) (lf 62128917192781)) (lf 2023651)) (node (node (lf 85232590957989897410068490) (lf 10201251864) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4228309031) (lf 139653681234026) (lf 4228309031) (lf 4228309031)) (node (lf 12691900407449786056728) (lf 7674566193072293806102) (lf 12691900407449786056728) (lf 12691900407449786056728)) (lf 3260687))) (node (node (node (lf 11074183301) (lf 3211601) (lf 11074183301) (lf 11074183301)) (node (lf 8338730055520019054755) (lf 11275272232) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 1008926171352268890) (lf 14161600707) (lf 14161600707)) (node (lf 65427854647335) (lf 7674728331454972461094) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1695889) (lf 3441023) (lf 1695889) (lf 1695889)) (node (lf 11342766245) (lf 954862082686779444) (lf 11342766245) (lf 11342766245)) (node (lf 8043708269824413548682) (lf 7010483398720960593928) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 110620845065368920025317422)) (node (node (lf 7822122132367603810436) (lf 1035940073810214988) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452267) (lf 9371999934020294885434) (lf 16040452267) (lf 16040452267)) (node (lf 1080987069898670224) (lf 6493974566855176880140) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 8523800679)) (node (node (lf 15944730714125) (lf 8855392002071987912728) (lf 15944730714125) (lf 15944730714125)) (node (lf 1107986125593821334) (lf 123151745466440) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1826911) (lf 7674701301061115166742) (lf 1826911) (lf 1826911)) (lf 3473693))) (node (node (node (lf 79790579942186610048679940) (lf 3318163) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 125905692598437) (lf 8633886968994110799916) (lf 125905692598437) (lf 125905692598437)) (node (lf 125907840311429) (lf 1080989262948466788) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805726941351) (lf 7674728336952530599984) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 2214731785) (lf 1008889888743620632) (lf 2214731785) (lf 2214731785)) (node (lf 102815948431523) (lf 8634112153373526245428) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724033677) (lf 7010555456314998652936) (lf 114912724033677) (lf 114912724033677)) (lf 140203773485231)) (node (node (lf 711652314142883974) (lf 1053968765970890854) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 132503030833297) (lf 128656551526476) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295908548) (lf 7231979437793722482700) (lf 14295908548) (lf 14295908548)) (lf 69826438225983)) (node (node (lf 4228128799) (lf 756690505076899868) (lf 4228128799) (lf 4228128799)) (node (lf 34638576050203) (lf 1144042956669141064) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202699612367) (lf 7305631313796454940698) (lf 140202699612367) (lf 140202699612367)) (lf 3326247)))) (node (node (node (node (lf 1204357) (lf 3309881) (lf 1204357) (lf 1204357)) (node (lf 10625473221738958618640) (lf 981870488727535644) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 69823216705591) (lf 1144026463994839116) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859683) (lf 8191237162221244547104) (lf 1859683) (lf 1859683))) (node (node (lf 1155085) (lf 3244399) (lf 1155085) (lf 1155085)) (node (lf 96218610196643) (lf 954857684774584364) (lf 96218610196643) (lf 96218610196643)) (node (lf 126457663250566) (lf 999903578733396030) (lf 126457663250566) (lf 126457663250566)) (node (lf 109412288176133265261609002) (lf 8781650092559614853200) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 82814444134824463330082835) (lf 981886982677020730) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 97318390292645) (lf 954863182332723254) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040730831) (lf 6124985642184786214924) (lf 16040730831) (lf 16040730831)) (lf 958563)) (node (node (lf 84122774184073) (lf 774702706844860440) (lf 84122774184073) (lf 84122774184073)) (node (lf 12550824083) (lf 128657491050586) (lf 12550824083) (lf 12550824083)) (node (lf 5839069209) (lf 7010555462912068419604) (lf 5839069209) (lf 5839069209)) (lf 3482023))) (node (node (node (lf 4630585349) (lf 3227975) (lf 4630585349) (lf 4630585349)) (node (lf 2617548835) (lf 8633913988392851816488) (lf 2617548835) (lf 2617548835)) (node (lf 1144019321196232862) (lf 1144030862041350228) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 55531981545509) (lf 7231979450987862016036) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 647185) (lf 3187075) (lf 647185) (lf 647185)) (node (lf 26940786663461) (lf 112162266251316) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291233317385855918090) (lf 5903624711100845686792) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 7584194661)) (node (node (lf 117108525670547) (lf 15301959780) (lf 117108525670547) (lf 117108525670547)) (node (lf 3154468903) (lf 918836586618650682) (lf 3154468903) (lf 3154468903)) (node (lf 101553901350691461298487312) (lf 7453160222693544607756) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 1859763)) (node (node (lf 120409073885339) (lf 131951596797976) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638307581975) (lf 1035940071326974024) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696389844703002698) (lf 6493992586751244533782) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3162391))) (node (node (node (lf 73735) (lf 3424597) (lf 73735) (lf 73735)) (node (lf 55528894308389) (lf 1053934678895558696) (lf 55528894308389) (lf 55528894308389)) (node (lf 8338874188302428700867) (lf 1053962167626055770) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007367) (lf 7231979454286396899370) (lf 15504007367) (lf 15504007367))) (node (node (lf 1302663) (lf 9060286475) (lf 1302663) (lf 1302663)) (node (lf 97318121808009) (lf 7822338320538517733428) (lf 97318121808009) (lf 97318121808009)) (node (lf 8634058124478159274122) (lf 6493992579054663139336) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 132507192090855)) (node (node (lf 47832447000599) (lf 116557561659476) (lf 47832447000599) (lf 47832447000599)) (node (lf 8781505959783715651750) (lf 14227767368) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107603027) (lf 7674566187574735667212) (lf 6107603027) (lf 6107603027)) (lf 7986798647)) (node (node (lf 1279039888305586188) (lf 1053925882802651160) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 3691421721) (lf 8053768264) (lf 3691421721) (lf 3691421721)) (node (lf 69825498701911) (lf 7674728322658879438870) (lf 69825498701911) (lf 69825498701911)) (lf 3211553))) (node (node (node (lf 79791760605869320014209030) (lf 3375461) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 125906229502117) (lf 8412535047308448284716) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026932878448541828) (lf 1144040757646000230) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175128805) (lf 7305793463174249873470) (lf 16175128805) (lf 16175128805))) (node (node (lf 5436088337) (lf 10470121500) (lf 5436088337) (lf 5436088337)) (node (lf 129205167055019) (lf 1144013269855305780) (lf 129205167055019) (lf 129205167055019)) (node (lf 112713499443340) (lf 7674638242969750470664) (lf 112713499443340) (lf 112713499443340)) (lf 9372026984762366017710)) (node (node (lf 1253401) (lf 128652189565034) (lf 1253401) (lf 1253401)) (node (lf 8855234388183685070992) (lf 119860995244116) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14295793812) (lf 7674737324360576057356) (lf 14295793812) (lf 14295793812)) (lf 14093884496544365527102)) (node (node (lf 6375596059) (lf 810733702887145500) (lf 6375596059) (lf 6375596059)) (node (lf 11585104749883086422042) (lf 8412670172889455689804) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1144037465621479582) (lf 8191210137324945391642) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3260715))))) (node (node (node (node (node (lf 155653) (lf 3178801) (lf 155653) (lf 155653)) (node (lf 10805829783) (lf 112160655638556) (lf 10805829783) (lf 10805829783)) (node (lf 105015911211163) (lf 1008918474770874444) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510338129) (lf 6125057710773940551712) (lf 6510338129) (lf 6510338129))) (node (node (lf 756683911430455428) (lf 3539301) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8412490009117514285188) (lf 125355869110316) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 56630687899719) (lf 666609718919331852) (lf 56630687899719) (lf 56630687899719)) (node (lf 131956832239784) (lf 8781541996272953114686) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 14026940557) (lf 92368305455144) (lf 14026940557) (lf 14026940557)) (node (lf 8633913990596238000266) (lf 116560447045686) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6376005711) (lf 8781505937789120135176) (lf 6376005711) (lf 6376005711)) (lf 1974385)) (node (node (lf 2214797335) (lf 702645112806801432) (lf 2214797335) (lf 2214797335)) (node (lf 3691421747) (lf 131955623329876) (lf 3691421747) (lf 3691421747)) (node (lf 65427317907527) (lf 6051225691885624573972) (lf 65427317907527) (lf 65427317907527)) (lf 140204243271870))) (node (node (node (lf 1597575) (lf 3522875) (lf 1597575) (lf 1597575)) (node (lf 123705863954585) (lf 94569274638376) (lf 123705863954585) (lf 123705863954585)) (node (lf 96114251522628260181950494) (lf 1080980466318360660) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15772459235) (lf 8781587015776552484896) (lf 15772459235) (lf 15772459235))) (node (node (lf 112710479126669) (lf 3408241) (lf 112710479126669) (lf 112710479126669)) (node (lf 127005875314855) (lf 1008900882584829996) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436416071) (lf 5682227753418909384712) (lf 5436416071) (lf 5436416071)) (lf 131407411765419)) (node (node (lf 10403111059) (lf 1105992) (lf 10403111059) (lf 10403111059)) (node (lf 11611234445) (lf 1035927977907241014) (lf 11611234445) (lf 11611234445)) (node (lf 16040714439) (lf 7305577262904345001996) (lf 16040714439) (lf 16040714439)) (lf 1007715)) (node (node (lf 87971199107220) (lf 819738700836945944) (lf 87971199107220) (lf 87971199107220)) (node (lf 11363716796102272647188) (lf 15033368672) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 8120868937) (lf 8781541973183208931348) (lf 8120868937) (lf 8120868937)) (lf 3293449))) (node (node (node (lf 9463472261) (lf 3195211) (lf 9463472261) (lf 9463472261)) (node (lf 12013838499) (lf 11274993704) (lf 12013838499) (lf 12013838499)) (node (lf 5033730115) (lf 125352379449430) (lf 5033730115) (lf 5033730115)) (node (lf 15369789637) (lf 7010555472807673069606) (lf 15369789637) (lf 15369789637))) (node (node (lf 647199) (lf 3441021) (lf 647199) (lf 647199)) (node (lf 2751782921) (lf 125356405981236) (lf 2751782921) (lf 2751782921)) (node (lf 120410282221763) (lf 6493929528659879837704) (lf 120410282221763) (lf 120410282221763)) (lf 7315497005)) (node (node (lf 99516071190661) (lf 112155286896647) (lf 99516071190661) (lf 99516071190661)) (node (lf 7449600047) (lf 981886981401952314) (lf 7449600047) (lf 7449600047)) (node (lf 132506252353741) (lf 6272586616372495335436) (lf 132506252353741) (lf 132506252353741)) (lf 958549)) (node (node (lf 8043492070650799079562) (lf 1026904284635660312) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015642742935) (lf 1008922871206674504) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066907) (lf 8781415873493153955862) (lf 122610245066907) (lf 122610245066907)) (lf 3326231))) (node (node (node (lf 1237127) (lf 3391835) (lf 1237127) (lf 1237127)) (node (lf 95119098552483) (lf 981877083784003624) (lf 95119098552483) (lf 95119098552483)) (node (lf 55531042086981) (lf 1053965466160939104) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577781959) (lf 7674737340853250474026) (lf 16577781959) (lf 16577781959))) (node (node (lf 1695919) (lf 837753102903230488) (lf 1695919) (lf 1695919)) (node (lf 1400875) (lf 954862085102796852) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 7231871349203642138632) (lf 44535388872717) (lf 44535388872717)) (lf 132507192058031)) (node (node (lf 84023517546408279848181766) (lf 1035947770391609434) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 91882494582086001678942224) (lf 15435874376) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14698569923) (lf 7674584201973245181964) (lf 14698569923) (lf 14698569923)) (lf 139654554501302)) (node (node (lf 88521223348365) (lf 1008889887468552216) (lf 88521223348365) (lf 88521223348365)) (node (lf 3557105689) (lf 123153356161096) (lf 3557105689) (lf 3557105689)) (node (lf 105785658228184424395685918) (lf 7674755344256643710998) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3227941)))) (node (node (node (node (lf 286731) (lf 3309873) (lf 286731) (lf 286731)) (node (lf 12819095707) (lf 128653330300956) (lf 12819095707) (lf 12819095707)) (node (lf 1532061) (lf 1026932873280389196) (lf 1532061) (lf 1532061)) (node (lf 1585320401457250336) (lf 7305703374689027883040) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 221195) (lf 3457383) (lf 221195) (lf 221195)) (node (lf 1368103) (lf 954857684640268332) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 792710508083281932) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16107995304) (lf 8781587035567761784900) (lf 16107995304) (lf 16107995304))) (node (node (lf 11879587985) (lf 94567328825388) (lf 11879587985) (lf 11879587985)) (node (lf 26941055131661) (lf 125356540198966) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 7674737322161552801800) (lf 7449731147) (lf 7449731147)) (lf 1657386792527724592)) (node (node (lf 1677893641) (lf 756688308335345688) (lf 1677893641) (lf 1677893641)) (node (lf 12550840499) (lf 15033172054) (lf 12550840499) (lf 12550840499)) (node (lf 5839167561) (lf 7305604288900155785236) (lf 5839167561) (lf 5839167561)) (lf 3162371))) (node (node (node (lf 1335443) (lf 3309887) (lf 1335443) (lf 1335443)) (node (lf 123705863905425) (lf 774711502937882664) (lf 123705863905425) (lf 123705863905425)) (node (lf 140200551866543) (lf 8412724220483030745172) (lf 140200551866543) (lf 140200551866543)) (node (lf 15504007363) (lf 7010528450110397169700) (lf 15504007363) (lf 15504007363))) (node (node (lf 6346382602072256233604) (lf 3359091) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 127005875364007) (lf 1035922480349102124) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120437257) (lf 6493884492663606050824) (lf 44535120437257) (lf 44535120437257)) (lf 130857655943338)) (node (node (lf 14161240211) (lf 704519) (lf 14161240211) (lf 14161240211)) (node (lf 11611185293) (lf 1144014369366933558) (lf 11611185293) (lf 11611185293)) (node (lf 62128917192783) (lf 8781316788803793485836) (lf 62128917192783) (lf 62128917192783)) (lf 811059)) (node (node (lf 1269787) (lf 10201137176) (lf 1269787) (lf 1269787)) (node (lf 12148056213) (lf 15436021862) (lf 12148056213) (lf 12148056213)) (node (lf 6510157849) (lf 7010483406417541988374) (lf 6510157849) (lf 6510157849)) (lf 3162383))) (node (node (node (lf 10000375941) (lf 3457357) (lf 10000375941) (lf 10000375941)) (node (lf 15235080355) (lf 126455112319016) (lf 15235080355) (lf 15235080355)) (node (lf 14161584323) (lf 1144042956669141078) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 7231979452087373643814) (lf 1892455) (lf 1892455))) (node (node (lf 1187975) (lf 3359103) (lf 1187975) (lf 1187975)) (node (lf 3288670217) (lf 12080578612) (lf 3288670217) (lf 3288670217)) (node (lf 129206509461699) (lf 6051252706886319079432) (lf 129206509461699) (lf 129206509461699)) (lf 69826572574823)) (node (node (lf 117110136348821) (lf 128652189450312) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040468655) (lf 1035930176930496570) (lf 16040468655) (lf 16040468655)) (node (lf 1080987069898670284) (lf 7453178237092054122508) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 8121147495)) (node (node (lf 1286173) (lf 954846689658306584) (lf 1286173) (lf 1286173)) (node (lf 855784546461073558) (lf 116556286296136) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122060489179290) (lf 7231979443291280621590) (lf 122060489179290) (lf 122060489179290)) (lf 3293467))) (node (node (node (lf 40133852209157) (lf 3539291) (lf 40133852209157) (lf 40133852209157)) (node (lf 125905692565667) (lf 1035920281325846568) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377182403) (lf 8855491123045232099428) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143526567) (lf 7305766433879904206896) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 2214731789) (lf 918817896196046872) (lf 2214731789) (lf 2214731789)) (node (lf 90068884532267569981440010) (lf 1008905280631341108) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12249124497688531337228) (lf 8781397851398063046664) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 131407411994831)) (node (node (lf 100615985504407) (lf 123154631426144) (lf 100615985504407) (lf 100615985504407)) (node (lf 132503030849705) (lf 17046683720) (lf 132503030849705) (lf 132503030849705)) (node (lf 5704818709) (lf 7010555458514021908492) (lf 5704818709) (lf 5704818709)) (lf 1007675)) (node (node (lf 1302559) (lf 1143997876692516888) (lf 1302559) (lf 1302559)) (node (lf 1405189058061467672) (lf 126451891093576) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 123710025195679) (lf 6125039693076896153626) (lf 123710025195679) (lf 123710025195679)) (lf 3227943)))) (node (node (node (node (lf 548899) (lf 3522869) (lf 548899) (lf 548899)) (node (lf 14966841503) (lf 918820093944234012) (lf 14966841503) (lf 14966841503)) (node (lf 102266662387868) (lf 8855491109851092566092) (lf 102266662387868) (lf 102266662387868)) (node (lf 123709957996704) (lf 8781505950983259668512) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1269899) (lf 3457387) (lf 1269899) (lf 1269899)) (node (lf 88859811120682653817520134) (lf 8633995055385167888428) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 113263053914246) (lf 936845487368699952) (lf 113263053914246) (lf 113263053914246)) (node (lf 61030076604459) (lf 8781587036667273412678) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1204243) (lf 100064886964278) (lf 1204243) (lf 1204243)) (node (lf 11068532859376786292772) (lf 12214796342) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14027448523) (lf 5682263784414951669772) (lf 14027448523) (lf 14027448523)) (lf 16174948529)) (node (node (lf 270361) (lf 7822194189957278826520) (lf 270361) (lf 270361)) (node (lf 12282388643) (lf 16107044950) (lf 12282388643) (lf 12282388643)) (node (lf 8120967255) (lf 7231844334202947633172) (lf 8120967255) (lf 8120967255)) (lf 3252619))) (node (node (node (lf 1089541) (lf 3227973) (lf 1089541) (lf 1089541)) (node (lf 1008894837821472912) (lf 8633895973994342301736) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 860289795624386718) (lf 1035944470581657684) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 8634112179769926238370) (lf 7010555471708161441828) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 7527046286980775231620) (lf 3539315) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8486322024707362447494) (lf 1144008871808794668) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 58829979623499) (lf 7674476113383164837896) (lf 58829979623499) (lf 58829979623499)) (lf 7315742821)) (node (node (lf 46732801187861) (lf 14630871130) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719399) (lf 119859250413626) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192777) (lf 6493929530858903093260) (lf 62128917192777) (lf 62128917192777)) (lf 2023635)) (node (node (lf 120407194837147) (lf 125354526933016) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228309015) (lf 16107110512) (lf 4228309015) (lf 4228309015)) (node (lf 1794139) (lf 8191075027137100775446) (lf 1794139) (lf 1794139)) (lf 3293455))) (node (node (node (lf 13221666949) (lf 3244369) (lf 13221666949) (lf 13221666949)) (node (lf 1351717) (lf 139649252048936) (lf 1351717) (lf 1351717)) (node (lf 15235342531) (lf 1026940569861783642) (lf 15235342531) (lf 15235342531)) (node (lf 13208400242012121219142) (lf 7674737338654227218470) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1302667) (lf 3473791) (lf 1302667) (lf 1302667)) (node (lf 97318121824393) (lf 1008905279020531764) (lf 97318121824393) (lf 97318121824393)) (node (lf 8634004080183119200394) (lf 8191075019440519381000) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 110621361578709332567638062)) (node (node (lf 7822230220957683957892) (lf 112159515148364) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226791) (lf 1080966173204283450) (lf 12819226791) (lf 12819226791)) (node (lf 1080987069898653840) (lf 7010483400919983849484) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 8523800663)) (node (node (lf 18143888187405) (lf 954846691940007960) (lf 18143888187405) (lf 18143888187405)) (node (lf 1107989974220062870) (lf 125351037157448) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332690034775) (lf 8191210135125922136086) (lf 53332690034775) (lf 53332690034775)) (lf 3490077))) (node (node (node (lf 79791760533807327459983364) (lf 3342687) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 99517145063557) (lf 100067101294636) (lf 99517145063557) (lf 99517145063557)) (node (lf 125908377182341) (lf 1144039658134372452) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143297191) (lf 7674737344151785357360) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288473609) (lf 1053925885017407512) (lf 3288473609) (lf 3288473609)) (node (lf 129204227498147) (lf 1035926878395613236) (lf 129204227498147) (lf 129204227498147)) (node (lf 114362968260804) (lf 7231916385199915925512) (lf 114362968260804) (lf 114362968260804)) (lf 140203773452495)) (node (node (lf 819738705199775878) (lf 1080990363735162982) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 132503030800529) (lf 131955086458956) (lf 132503030800529) (lf 132503030800529)) (node (lf 14295908500) (lf 8191210129628363997196) (lf 14295908500) (lf 14295908500)) (lf 14093884496544902529118)) (node (node (lf 6375612447) (lf 756690507358601244) (lf 6375612447) (lf 6375612447)) (node (lf 32439015923739) (lf 131949449314376) (lf 32439015923739) (lf 32439015923739)) (node (lf 140202699612319) (lf 7674566195271317061658) (lf 140202699612319) (lf 140202699612319)) (lf 3162411)))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 1335429) (lf 1335429)) (node (lf 87046200935750735069642768) (lf 1026906485001322524) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 11732412989545260630046) (lf 981901273039814740) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6913040483) (lf 8781532972581023940640) (lf 6913040483) (lf 6913040483))) (node (node (lf 42334217805837) (lf 3285391) (lf 42334217805837) (lf 42334217805837)) (node (lf 100616656707747) (lf 8412670155297269645356) (lf 100616656707747) (lf 100616656707747)) (node (lf 1035941177349128326) (lf 1071961172771455038) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 109412288176133265261412394)) (node (node (lf 10134659219) (lf 1008908580441292858) (lf 10134659219) (lf 10134659219)) (node (lf 11879686315) (lf 8486457137089800208438) (lf 11879686315) (lf 11879686315)) (node (lf 13893198023) (lf 6272559594774731063308) (lf 13893198023) (lf 13893198023)) (lf 958547)) (node (node (lf 88520954929289) (lf 9371720692151699734552) (lf 88520954929289) (lf 88520954929289)) (node (lf 6863008549520194945170) (lf 14630715482) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8120885273) (lf 7305703368091958116372) (lf 8120885273) (lf 8120885273)) (lf 3178761))) (node (node (node (lf 1409392645) (lf 3260743) (lf 1409392645) (lf 1409392645)) (node (lf 2885984291) (lf 837761897721184296) (lf 2885984291) (lf 2885984291)) (node (lf 1144019320927797406) (lf 119854821228630) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 13134604257418382426180) (lf 8781505953182282924068) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 253963) (lf 3219847) (lf 253963) (lf 253963)) (node (lf 2751782949) (lf 116560312827956) (lf 2751782949) (lf 2751782949)) (node (lf 99740291233317385788735498) (lf 7010429355525432049672) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7584194637)) (node (node (lf 117110136283283) (lf 15704612970) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243499) (lf 9371864826031473524794) (lf 4228243499) (lf 4228243499)) (node (lf 101553901350691461298454544) (lf 7674521151578461880332) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1728691)) (node (node (lf 120407194820755) (lf 10201530392) (lf 120407194820755) (lf 120407194820755)) (node (lf 65425170161703) (lf 1080976068271767624) (lf 65425170161703) (lf 65425170161703)) (node (lf 12765696389844703002650) (lf 7010501420816051503126) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3211543))) (node (node (node (lf 188423) (lf 3490133) (lf 188423) (lf 188423)) (node (lf 55528894341157) (lf 92367030386728) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 1080983765390327898) (lf 1613893) (lf 1613893)) (node (lf 15504007335) (lf 7674701312056231444522) (lf 15504007335) (lf 15504007335))) (node (node (lf 1433735) (lf 702645114081869848) (lf 1433735) (lf 1433735)) (node (lf 11879653541) (lf 8412634130898297126964) (lf 11879653541) (lf 11879653541)) (node (lf 1679437) (lf 7305649318299359805448) (lf 1679437) (lf 1679437)) (lf 140203907735787)) (node (node (lf 47830836371475) (lf 123151745466379) (lf 47830836371475) (lf 47830836371475)) (node (lf 1450033) (lf 704584) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 8191075021639542636556) (lf 6107619411) (lf 6107619411)) (lf 7986667575)) (node (node (lf 88521223397525) (lf 1080947480969527320) (lf 88521223397525) (lf 88521223397525)) (node (lf 8120623157) (lf 139646433149000) (lf 8120623157) (lf 8120623157)) (node (lf 53332690001951) (lf 8191237156723686408214) (lf 53332690001951) (lf 53332690001951)) (lf 3244321))) (node (node (node (lf 92919001325701) (lf 3391845) (lf 92919001325701) (lf 92919001325701)) (node (lf 125905692565637) (lf 9371783753541599313964) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026937276495052932) (lf 1080992561483350122) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15504023721) (lf 7674728344649111994430) (lf 15504023721) (lf 15504023721))) (node (node (lf 5436219409) (lf 85771235688476) (lf 5436219409) (lf 5436219409)) (node (lf 129205167022243) (lf 8633913996089433210934) (lf 129205167022243) (lf 129205167022243)) (node (lf 114362968211596) (lf 8781442887394336833544) (lf 114362968211596) (lf 114362968211596)) (lf 8855513644349823500462)) (node (node (lf 18143619768341) (lf 131950724448368) (lf 18143619768341) (lf 18143619768341)) (node (lf 1080961229026328720) (lf 123159530176596) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6376054855) (lf 8781541968785162420236) (lf 6376054855) (lf 6376054855)) (lf 140204310388959)) (node (node (lf 4228112407) (lf 100066027552796) (lf 4228112407) (lf 4228112407)) (node (lf 12819325099) (lf 8486457149184428113996) (lf 12819325099) (lf 12819325099)) (node (lf 9371954918371161129118) (lf 8781505947684724785178) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3309867))))) (node (node (node (node (node (lf 286725) (lf 3211569) (lf 286725) (lf 286725)) (node (lf 12819112095) (lf 10469687324) (lf 12819112095) (lf 12819112095)) (node (lf 855786745484361882) (lf 8486529206778466173004) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510338081) (lf 6493992592248802672672) (lf 6510338081) (lf 6510338081))) (node (node (lf 756688309476966532) (lf 3359079) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8412526037914533249156) (lf 128654404042796) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630687948871) (lf 720652914045222924) (lf 56630687948871) (lf 56630687948871)) (node (lf 131956832239784) (lf 8781587032269226901566) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 10805715081) (lf 92368305848360) (lf 10805715081) (lf 10805715081)) (node (lf 8633913991695749628042) (lf 12214517814) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449747535) (lf 7305793433487435923464) (lf 7449747535) (lf 7449747535)) (lf 62129856716849)) (node (node (lf 1677910025) (lf 6862945483724127797272) (lf 1677910025) (lf 1677910025)) (node (lf 3959857203) (lf 14228062292) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 6125012668180596998164) (lf 52232641372183) (lf 52232641372183)) (lf 140204243140798))) (node (node (node (lf 1204363) (lf 3162431) (lf 1204363) (lf 1204363)) (node (lf 88521223381137) (lf 774711499716657192) (lf 88521223381137) (lf 88521223381137)) (node (lf 105015911309487) (lf 116556286312532) (lf 105015911309487) (lf 105015911309487)) (node (lf 15369789635) (lf 6494001601647080685604) (lf 15369789635) (lf 15369789635))) (node (node (lf 112711552868493) (lf 3457393) (lf 112711552868493) (lf 112711552868493)) (node (lf 100617059360931) (lf 8634103141776224976940) (lf 100617059360931) (lf 100617059360931)) (node (lf 44535120453641) (lf 5903588682303826657288) (lf 44535120453641) (lf 44535120453641)) (lf 129207851638955)) (node (node (lf 12013723795) (lf 1138760) (lf 12013723795) (lf 12013723795)) (node (lf 11879686309) (lf 9371981917422762115126) (lf 11879686309) (lf 11879686309)) (node (lf 16040845519) (lf 7453151215494289850380) (lf 16040845519) (lf 16040845519)) (lf 1007699)) (node (node (lf 84122707067016) (lf 102264782405656) (lf 84122707067016) (lf 84122707067016)) (node (lf 12148170917) (lf 128658162139236) (lf 12148170917) (lf 12148170917)) (node (lf 5704851481) (lf 7674755343157132083220) (lf 5704851481) (lf 5704851481)) (lf 3326217))) (node (node (node (lf 10000343173) (lf 3244363) (lf 10000343173) (lf 10000343173)) (node (lf 15235063971) (lf 119858042454056) (lf 15235063971) (lf 15235063971)) (node (lf 5033746499) (lf 126451891093590) (lf 5033746499) (lf 5033746499)) (node (lf 15369789605) (lf 7305703377987562766374) (lf 15369789605) (lf 15369789605))) (node (node (lf 647215) (lf 3473789) (lf 647215) (lf 647215)) (node (lf 3288670245) (lf 126455917625396) (lf 3288670245) (lf 3288670245)) (node (lf 129206375243971) (lf 7010438362724686807048) (lf 129206375243971) (lf 129206375243971)) (lf 1957999)) (node (node (lf 117108257235077) (lf 112159514787912) (lf 117108257235077) (lf 117108257235077)) (node (lf 11879702699) (lf 9371927876426256826426) (lf 11879702699) (lf 11879702699)) (node (lf 123709085556881) (lf 7010456379322219577356) (lf 123709085556881) (lf 123709085556881)) (lf 958517)) (node (node (lf 8043618172539944263818) (lf 83570937364504) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 135802505322663) (lf 1035944469373550664) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245001371) (lf 7231916392896497319958) (lf 122610245001371) (lf 122610245001371)) (lf 3195163))) (node (node (node (lf 1368199) (lf 3440987) (lf 1368199) (lf 1368199)) (node (lf 99517145063587) (lf 1053934678895673384) (lf 99517145063587) (lf 99517145063587)) (node (lf 97926681079912863791333380) (lf 1080987063925211232) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 8781541985277836836906) (lf 16577781927) (lf 16577781927))) (node (node (lf 7600842271574581133446) (lf 10201653272) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 58827831877675) (lf 1008905279020646452) (lf 58827831877675) (lf 58827831877675)) (node (lf 12249124497688531386436) (lf 7305658325498614562824) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 140203907735759)) (node (node (lf 84023517546408279781031942) (lf 119856096542810) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11216124826914795094032) (lf 15704342600) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14698569875) (lf 7305658327697637818380) (lf 14698569875) (lf 14698569875)) (lf 1040507)) (node (node (lf 10805813389) (lf 1026904285978066968) (lf 10805813389) (lf 10805813389)) (node (lf 8120606761) (lf 1053967664244621384) (lf 8120606761) (lf 8120606761)) (node (lf 105785658223678075989245982) (lf 8191291199919214952470) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3309861)))) (node (node (node (node (lf 548875) (lf 3391797) (lf 548875) (lf 548875)) (node (lf 14966579355) (lf 10469965852) (lf 14966579355) (lf 14966579355)) (node (lf 1482925) (lf 8855473095452583051340) (lf 1482925) (lf 1482925)) (node (lf 123710025113761) (lf 7231979448788838760480) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 352267) (lf 3359083) (lf 352267) (lf 352267)) (node (lf 56628540153895) (lf 94563771940908) (lf 56628540153895) (lf 56628540153895)) (node (lf 98531217821735768226848774) (lf 855760903269236748) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1925227) (lf 7674755370644922777670) (lf 1925227) (lf 1925227))) (node (node (lf 14027071633) (lf 94567329103916) (lf 14027071633) (lf 14027071633)) (node (lf 24741897609229) (lf 126456051843126) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 8191246156226359771144) (lf 6375989319) (lf 6375989319)) (lf 16175194321)) (node (node (lf 204821) (lf 6715389545532692463640) (lf 204821) (lf 204821)) (node (lf 12148170915) (lf 15301640278) (lf 12148170915) (lf 12148170915)) (node (lf 8120885333) (lf 6051252713483388846100) (lf 8120885333) (lf 8120885333)) (lf 3187075))) (node (node (node (lf 1597587) (lf 3350935) (lf 1597587) (lf 1597587)) (node (lf 725166411895472272) (lf 98967321215016) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 140200551866527) (lf 1008922872817385556) (lf 140200551866527) (lf 140200551866527)) (node (lf 15504007331) (lf 7231889378995314442276) (lf 15504007331) (lf 15504007331))) (node (node (lf 7526974222789667537028) (lf 3424627) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 6715398561535624495238) (lf 8855491092258906521644) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4899512329) (lf 7231754255613330292744) (lf 4899512329) (lf 4899512329)) (lf 129207784521898)) (node (node (lf 7748434236364146507923) (lf 1106006) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 792728653582860428) (lf 12482838586) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750395977) (lf 5903633720499123699724) (lf 53331750395977) (lf 53331750395977)) (lf 679987)) (node (node (lf 50031738724379) (lf 112160387203096) (lf 50031738724379) (lf 50031738724379)) (node (lf 99517749035156) (lf 131957099724906) (lf 99517749035156) (lf 99517749035156)) (node (lf 8120967193) (lf 7231844335302459260950) (lf 8120967193) (lf 8120967193)) (lf 3211535))) (node (node (node (lf 11074117765) (lf 3490125) (lf 11074117765) (lf 11074117765)) (node (lf 12013887651) (lf 128654135607336) (lf 12013887651) (lf 12013887651)) (node (lf 15235326147) (lf 131949449314390) (lf 15235326147) (lf 15235326147)) (node (lf 56631493189671) (lf 7453340380972290916390) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1302673) (lf 3383707) (lf 1302673) (lf 1302673)) (node (lf 97318121824421) (lf 139650057355316) (lf 97318121824421) (lf 97318121824421)) (node (lf 129207314800843) (lf 6125039683181291503624) (lf 129207314800843) (lf 129207314800843)) (lf 69826438324327)) (node (node (lf 117110136283269) (lf 131948912115719) (lf 117110136283269) (lf 117110136283269)) (node (lf 11745452199) (lf 8855491099955487916090) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229322190992) (lf 6051252709085342334988) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 8121147479)) (node (node (lf 18143888236565) (lf 8265096191712208519192) (lf 18143888236565) (lf 18143888236565)) (node (lf 1107989974220161190) (lf 1144030862041055304) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 120410617757850) (lf 7305766419586253045782) (lf 120410617757850) (lf 120410617757850)) (lf 3326235))) (node (node (node (lf 40134926016521) (lf 3162463) (lf 40134926016521) (lf 40134926016521)) (node (lf 125906229436579) (lf 1053934679835361320) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377247941) (lf 1053967665184194660) (lf 125908377247941) (lf 125908377247941)) (node (lf 127008828350631) (lf 8781505959779352690736) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 3288473613) (lf 83572212547608) (lf 3288473613) (lf 3288473613)) (node (lf 96218878664867) (lf 8634103146174271488052) (lf 96218878664867) (lf 96218878664867)) (node (lf 114912724082885) (lf 6494019600652427411464) (lf 114912724082885) (lf 114912724082885)) (lf 131407411994799)) (node (node (lf 100615985488019) (lf 1080989264223535204) (lf 100615985488019) (lf 100615985488019)) (node (lf 97318390276241) (lf 13690912844) (lf 97318390276241) (lf 97318390276241)) (node (lf 12544308434414017740820) (lf 7305703363693911605260) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 208915397509228)) (node (node (lf 2214846491) (lf 6862945485923151052828) (lf 2214846491) (lf 2214846491)) (node (lf 1531963) (lf 1144040757645852744) (lf 1531963) (lf 1531963)) (node (lf 140202833862863) (lf 7010483408616565243930) (lf 140202833862863) (lf 140202833862863)) (lf 3260711)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227961) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 954848890963263516) (lf 1318945) (lf 1318945)) (node (lf 1564735) (lf 1053954471044661324) (lf 1564735) (lf 1564735)) (node (lf 123709957996704) (lf 7305793446681575456800) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1400971) (lf 3539307) (lf 1400971) (lf 1400971)) (node (lf 88859811120685952419553286) (lf 8855355984270085161004) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1035941177349128326) (lf 936845487771353136) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 58830516477995) (lf 8781650087062056714310) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1543675923) (lf 12483387450) (lf 1543675923) (lf 1543675923)) (node (lf 11068532857727317475340) (lf 139650191573046) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14027448519) (lf 5903624713299868942348) (lf 14027448519) (lf 14027448519)) (lf 132507124760752)) (node (node (lf 204809) (lf 774702704563159064) (lf 204809) (lf 204809)) (node (lf 12282388627) (lf 983126) (lf 12282388627) (lf 12282388627)) (node (lf 6510272537) (lf 7305631310497920057364) (lf 6510272537) (lf 6510272537)) (lf 3318163))) (node (node (node (lf 1409359877) (lf 3162439) (lf 1409359877) (lf 1409359877)) (node (lf 1008894837687255184) (lf 102265856147496) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1144019321196298414) (lf 1053958869091172436) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1876069) (lf 7305703376888051138596) (lf 1876069) (lf 1876069))) (node (node (lf 253969) (lf 3252619) (lf 253969) (lf 253969)) (node (lf 8486322024707295297670) (lf 100067638165556) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99739700883462732043010058) (lf 5534689829625983565832) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7315742797)) (node (node (lf 99516071190675) (lf 15033171975) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228259887) (lf 12483231802) (lf 4228259887) (lf 4228259887)) (node (lf 101553310987325458780586000) (lf 7231799293808627335180) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2023603)) (node (node (lf 102814874558611) (lf 126454038577176) (lf 102814874558611) (lf 102814874558611)) (node (lf 3691307031) (lf 17046683768) (lf 3691307031) (lf 3691307031)) (node (lf 52232909840411) (lf 6125057705276382412822) (lf 52232909840411) (lf 52232909840411)) (lf 3326223))) (node (node (node (lf 13221798021) (lf 3293521) (lf 13221798021) (lf 13221798021)) (node (lf 29140078370853) (lf 918826688061177896) (lf 29140078370853) (lf 29140078370853)) (node (lf 14161633475) (lf 1035947769116541018) (lf 14161633475) (lf 14161633475)) (node (lf 13208400242012121219110) (lf 7010555475006696325162) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1433739) (lf 3506559) (lf 1433739) (lf 1433739)) (node (lf 11879653543) (lf 1053941275965325364) (lf 11879653543) (lf 11879653543)) (node (lf 8634058124478226456714) (lf 6125057697579801018376) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 110621361578709332299202606)) (node (node (lf 1237015) (lf 116557561380948) (lf 1237015) (lf 1237015)) (node (lf 16040452263) (lf 1144016568390189114) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 7231844329804901122060) (lf 1728595) (lf 1728595)) (lf 8523800631)) (node (node (lf 1279039888305635348) (lf 1008889885857857560) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 9076653868811560468630) (lf 128649974693960) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701915) (lf 7305793441184017317910) (lf 69825498701915) (lf 69825498701915)) (lf 3522845))) (node (node (node (lf 79791760605864921497911300) (lf 3408225) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 125906229469349) (lf 7527091331768779194412) (lf 125906229469349) (lf 125906229469349)) (node (lf 1026937276964839618) (lf 1053968764695822438) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 135805189808295) (lf 8191246178216592326704) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5435957257) (lf 83572212826136) (lf 5435957257) (lf 5435957257)) (node (lf 129205167038635) (lf 1053941276905127988) (lf 129205167038635) (lf 129205167038635)) (node (lf 936861435992506508) (lf 7305703361494888349704) (lf 936861435992506508) (lf 936861435992506508)) (lf 140203773452463)) (node (node (lf 819742003801809030) (lf 126453166309478) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 797232803100295312) (lf 13691191372) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 117112082825364) (lf 8781505939988143390732) (lf 117112082825364) (lf 117112082825364)) (lf 14093884496544902529086)) (node (node (lf 2080595991) (lf 94568469331996) (lf 2080595991) (lf 2080595991)) (node (lf 11585104751532957909034) (lf 139646433427528) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1144037465621479630) (lf 7453250302382673575962) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3195179)))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 1597573) (lf 1597573)) (node (lf 10625756950164884619280) (lf 1053928082765594652) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 11732696719070832541742) (lf 1008922871206690900) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 7181475939) (lf 7674737335355692335136) (lf 7181475939) (lf 7181475939))) (node (node (lf 81000833945388945089052676) (lf 3309935) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 127004935774371) (lf 954857687056285740) (lf 127004935774371) (lf 127004935774371)) (node (lf 44535120453701) (lf 1071965570817966150) (lf 44535120453701) (lf 44535120453701)) (lf 109412288167125515646877738)) (node (node (lf 10403094675) (lf 1053944576715079738) (lf 10403094675) (lf 10403094675)) (node (lf 97318390292621) (lf 1035927976699150390) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 6493920523659648335884) (lf 14966972619) (lf 14966972619)) (lf 974947)) (node (node (lf 88520954912905) (lf 98966247473176) (lf 88520954912905) (lf 88520954912905)) (node (lf 1482805) (lf 139652607492186) (lf 1482805) (lf 1482805)) (node (lf 6510256201) (lf 7231979442191768993812) (lf 6510256201) (lf 6510256201)) (lf 3211529))) (node (node (node (lf 2483134469) (lf 3293511) (lf 2483134469) (lf 2483134469)) (node (lf 2886000675) (lf 11274879016) (lf 2886000675) (lf 2886000675)) (node (lf 9371806279240076607646) (lf 1144034160575987798) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 13134604257418382426148) (lf 7305793448880598712356) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 385035) (lf 3375485) (lf 385035) (lf 385035)) (node (lf 22542605918217) (lf 12080300084) (lf 22542605918217) (lf 22542605918217)) (node (lf 113813212455107) (lf 5903633718300100444168) (lf 113813212455107) (lf 113813212455107)) (lf 7584194605)) (node (node (lf 86321931657349) (lf 1106040) (lf 86321931657349) (lf 86321931657349)) (node (lf 7449468971) (lf 8412670162993851039802) (lf 7449468971) (lf 7449468971)) (node (lf 123709085573325) (lf 8781325796003048243212) (lf 123709085573325) (lf 123709085573325)) (lf 135255098540210)) (node (node (lf 120409073901723) (lf 139648178307096) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015642841255) (lf 112158239719496) (lf 105015642841255) (lf 105015642841255)) (node (lf 12765696388194831515674) (lf 6494001593950499291158) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3227927))) (node (node (node (lf 319495) (lf 3424599) (lf 319495) (lf 319495)) (node (lf 88253503491431971867082756) (lf 918826688732299304) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 46734412161093) (lf 1144034160576233562) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577847527) (lf 8781505956480817807402) (lf 16577847527) (lf 16577847527))) (node (node (lf 1695879) (lf 756688302966505483) (lf 1695879) (lf 1695879)) (node (lf 11342749833) (lf 8633995059783214399540) (lf 11342749833) (lf 11342749833)) (node (lf 44535388921925) (lf 6272640657369000624136) (lf 44535388921925) (lf 44535388921925)) (lf 132507192090831)) (node (node (lf 84022336846697872777953286) (lf 123154631229526) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62125695672361) (lf 14630469704) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698586323) (lf 8781370831999322030092) (lf 14698586323) (lf 14698586323)) (lf 17114783975)) (node (node (lf 10805813403) (lf 83570937479192) (lf 10805813403) (lf 10805813403)) (node (lf 3691323417) (lf 1035947767908483144) (lf 3691323417) (lf 3691323417)) (node (lf 69825364451415) (lf 8781532967083465801750) (lf 69825364451415) (lf 69825364451415)) (lf 3277089))) (node (node (node (lf 92919001391241) (lf 3424613) (lf 92919001391241) (lf 92919001391241)) (node (lf 125906229436549) (lf 11543314476) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026937276964839556) (lf 1144042956669255786) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16175128745) (lf 8781532989073698357310) (lf 16175128745) (lf 16175128745))) (node (node (lf 9731940489) (lf 85771236081692) (lf 9731940489) (lf 9731940489)) (node (lf 6862972516324592599178) (lf 837769594302578742) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695823) (lf 7231979435594699227144) (lf 1695823) (lf 1695823)) (lf 9372026984762365821102)) (node (node (lf 1677910037) (lf 139647305891960) (lf 1677910037) (lf 1677910037)) (node (lf 1080961229026295952) (lf 125358553464916) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 6376054807) (lf 8191291194421656813580) (lf 6376054807) (lf 6376054807)) (lf 140204310388927)) (node (node (lf 6375596055) (lf 102265050841116) (lf 6375596055) (lf 6375596055)) (node (lf 12819325083) (lf 954875279242330188) (lf 12819325083) (lf 12819325083)) (node (lf 1144037465621381278) (lf 7674737332057157451802) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3326251))))) (node (node (node (node (node (lf 548869) (lf 3244337) (lf 548869) (lf 548869)) (node (lf 14966595743) (lf 125354795368476) (lf 14966595743) (lf 14966595743)) (node (lf 1532085) (lf 8634103159368411021388) (lf 1532085) (lf 1532085)) (node (lf 53332689952801) (lf 6494001599448057430048) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 756688309946753158) (lf 3408231) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 8412526040113556504708) (lf 131952938975276) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98530627489893313900199942) (lf 720652914447876108) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15436906664) (lf 7674737355146901635140) (lf 15436906664) (lf 15436906664))) (node (node (lf 11879456905) (lf 11543863340) (lf 11879456905) (lf 11879456905)) (node (lf 1417261) (lf 119858981978166) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 7453367386077380771848) (lf 5302214727) (lf 5302214727)) (lf 1657386792662171728)) (node (node (lf 1677910025) (lf 92369177608216) (lf 1677910025) (lf 1677910025)) (node (lf 3959873587) (lf 139652204838996) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038389123694614) (lf 7010456383720266088468) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 140203706269886))) (node (node (node (lf 1335435) (lf 3244351) (lf 1335435) (lf 1335435)) (node (lf 123705863938201) (lf 774711500656181288) (lf 123705863938201) (lf 123705863938201)) (node (lf 105015911309471) (lf 1144030862041071700) (lf 105015911309471) (lf 105015911309471)) (node (lf 15369789603) (lf 7010510435711887654948) (lf 15369789603) (lf 15369789603))) (node (node (lf 112710479093893) (lf 3482023) (lf 112710479093893) (lf 112710479093893)) (node (lf 127005338427555) (lf 8855464070661142249516) (lf 127005338427555) (lf 127005338427555)) (node (lf 4899528713) (lf 6051162634893771505672) (lf 4899528713) (lf 4899528713)) (lf 130857656139978)) (node (node (lf 14161207443) (lf 13691347020) (lf 14161207443) (lf 14161207443)) (node (lf 97318390243469) (lf 1053942376416755766) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 7674512144379207122956) (lf 1712209) (lf 1712209)) (lf 1007667)) (node (node (lf 87971199107208) (lf 837753099346460696) (lf 87971199107208) (lf 87971199107208)) (node (lf 12148170901) (lf 131956697071716) (lf 12148170901) (lf 12148170901)) (node (lf 8120868889) (lf 6272586621870053474326) (lf 8120868889) (lf 8120868889)) (lf 3178765))) (node (node (node (lf 11074084997) (lf 3342667) (lf 11074084997) (lf 11074084997)) (node (lf 11476983971) (lf 123156577386536) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 1144040757645852758) (lf 13356277955) (lf 13356277955)) (node (lf 15369543845) (lf 7453277330577507614758) (lf 15369543845) (lf 15369543845))) (node (node (lf 81605370723245044590002182) (lf 3506557) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26940786647049) (lf 128654940913716) (lf 26940786647049) (lf 26940786647049)) (node (lf 129207314784459) (lf 8191029983444245594120) (lf 129207314784459) (lf 129207314784459)) (lf 62129856929895)) (node (node (lf 117110136316053) (lf 9328836680) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702695) (lf 1026922977675739194) (lf 11879702695) (lf 11879702695)) (node (lf 132505178579089) (lf 7231817308207136849932) (lf 132505178579089) (lf 132505178579089)) (lf 2023543)) (node (node (lf 8043618171440365453450) (lf 7822338305145354944536) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 135802505322647) (lf 1053958868151468104) (lf 135802505322647) (lf 135802505322647)) (node (lf 122060489244874) (lf 7305703369191469744150) (lf 122060489244874) (lf 122060489244874)) (lf 3244315))) (node (node (node (lf 1630343) (lf 3473755) (lf 1630343) (lf 1630343)) (node (lf 125905424130211) (lf 92367030501416) (lf 125905424130211) (lf 125905424130211)) (node (lf 117111747289283) (lf 1144037459111116896) (lf 117111747289283) (lf 117111747289283)) (node (lf 15503777959) (lf 7674755355251759988778) (lf 15503777959) (lf 15503777959))) (node (node (lf 1187857) (lf 10201686040) (lf 1187857) (lf 1187857)) (node (lf 90067113590792198824411146) (lf 98964100268084) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12249124497688531386380) (lf 7453232278088559411208) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 140203907735727)) (node (node (lf 87421443301523) (lf 1144034160575987719) (lf 87421443301523) (lf 87421443301523)) (node (lf 97318524526761) (lf 16107044936) (lf 97318524526761) (lf 97318524526761)) (node (lf 981901281160872082) (lf 7305676342096147333132) (lf 981901281160872082) (lf 981901281160872082)) (lf 1007723)) (node (node (lf 10537312397) (lf 1053925883742339096) (lf 10537312397) (lf 10537312397)) (node (lf 8120606745) (lf 125352379449416) (lf 8120606745) (lf 8120606745)) (node (lf 123710025195727) (lf 8781587010278994346006) (lf 123710025195727) (lf 123710025195727)) (lf 3162407)))) (node (node (node (node (lf 286739) (lf 3424565) (lf 286739) (lf 286739)) (node (lf 12819095703) (lf 139648446742556) (lf 12819095703) (lf 12819095703)) (node (lf 1482909) (lf 1035940072535146572) (lf 1482909) (lf 1482909)) (node (lf 15101313232) (lf 7305766425083811184672) (lf 15101313232) (lf 15101313232))) (node (node (lf 614411) (lf 3391851) (lf 614411) (lf 614411)) (node (lf 88858040197222780681601030) (lf 94566053642284) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821735768159698950) (lf 936825696562053132) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 59930564976683) (lf 8781560015069509140550) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 14027202705) (lf 12080734260) (lf 14027202705) (lf 14027202705)) (node (lf 59926403964965) (lf 128655075131446) (lf 59926403964965) (lf 59926403964965)) (node (lf 7449731143) (lf 7674755336560062316552) (lf 7449731143) (lf 7449731143)) (lf 16175194289)) (node (node (lf 2214797321) (lf 6862963498122637312024) (lf 2214797321) (lf 2214797321)) (node (lf 12148170899) (lf 15435874390) (lf 12148170899) (lf 12148170899)) (node (lf 5839167513) (lf 6125039689778361270292) (lf 5839167513) (lf 5839167513)) (lf 3195139))) (node (node (node (lf 1597603) (lf 3547567) (lf 1597603) (lf 1597603)) (node (lf 1008894837821505688) (lf 100066832859176) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 140200551833775) (lf 8855464092651374805076) (lf 140200551833775) (lf 140200551833775)) (node (lf 15772442819) (lf 7305676355290286866468) (lf 15772442819) (lf 15772442819))) (node (node (lf 7527046280383705464964) (lf 3473779) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8486285992611741450374) (lf 1053936878858616876) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416009) (lf 7305541231908302716936) (lf 5436416009) (lf 5436416009)) (lf 1071985919098699946)) (node (node (lf 1220629) (lf 704523) (lf 1220629) (lf 1220629)) (node (lf 1433647) (lf 116560715481146) (lf 1433647) (lf 1433647)) (node (lf 62127843418185) (lf 6051207673089068548108) (lf 62127843418185) (lf 62127843418185)) (lf 111830139851395718072385586)) (node (node (lf 50031738740763) (lf 116558433779736) (lf 50031738740763) (lf 50031738740763)) (node (lf 1499191) (lf 15704457322) (lf 1499191) (lf 1499191)) (node (lf 8120770585) (lf 7305631311597431685142) (lf 8120770585) (lf 8120770585)) (lf 3244303))) (node (node (node (lf 13221601413) (lf 3178833) (lf 13221601413) (lf 13221601413)) (node (lf 15235113123) (lf 131952670539816) (lf 15235113123) (lf 15235113123)) (node (lf 13624729795) (lf 139646433427542) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 7305793449980110340134) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433745) (lf 3408255) (lf 1433745) (lf 1433745)) (node (lf 92919941079177) (lf 918833285130944564) (lf 92919941079177) (lf 92919941079177)) (node (lf 129207314768067) (lf 6493974564656153624584) (lf 129207314768067) (lf 129207314768067)) (lf 69826438324303)) (node (node (lf 6641530511650192507012) (lf 9329115208) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226795) (lf 1053944575440011322) (lf 12819226795) (lf 12819226795)) (node (lf 1080978823360118928) (lf 6125039685380314759180) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 8121147447)) (node (node (lf 18143888236557) (lf 8412670144302153367576) (lf 18143888236557) (lf 18143888236557)) (node (lf 1107989974220161174) (lf 119852807929928) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 999919527894007962) (lf 7453340372176197894166) (lf 999919527894007962) (lf 999919527894007962)) (lf 3440925))) (node (node (node (lf 40134926082057) (lf 3277151) (lf 40134926082057) (lf 40134926082057)) (node (lf 95119098552453) (lf 1144006672785539112) (lf 95119098552453) (lf 95119098552453)) (node (lf 117111747289221) (lf 9371999957110039068772) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805726941383) (lf 7305793455477668479024) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 5435957261) (lf 981868290979348504) (lf 5435957261) (lf 5435957261)) (node (lf 129204361732267) (lf 1026919679140855860) (lf 129204361732267) (lf 129204361732267)) (node (lf 112713566560397) (lf 7674611221371986198536) (lf 112713566560397) (lf 112713566560397)) (lf 140203773485263)) (node (node (lf 6715326495144419672198) (lf 125353654681700) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132503030833321) (lf 125358016593996) (lf 132503030833321) (lf 132503030833321)) (node (lf 117112149942421) (lf 7674638245168773726220) (lf 117112149942421) (lf 117112149942421)) (lf 2089087)) (node (node (lf 2214846487) (lf 92369446043676) (lf 2214846487) (lf 2214846487)) (node (lf 34638576115755) (lf 128650914381896) (lf 34638576115755) (lf 34638576115755)) (node (lf 140202833862815) (lf 7231844337501482516506) (lf 140202833862815) (lf 140202833862815)) (lf 3309863)))) (node (node (node (node (lf 1138821) (lf 3277113) (lf 1138821) (lf 1138821)) (node (lf 53328528777241) (lf 85769960734748) (lf 53328528777241) (lf 53328528777241)) (node (lf 34638576148511) (lf 1080976068808933452) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101198496) (lf 7674728328156437577760) (lf 15101198496) (lf 15101198496))) (node (node (lf 1663115) (lf 3162479) (lf 1663115) (lf 1663115)) (node (lf 88859811120685952352403462) (lf 918828890037256236) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 126457193447558) (lf 936853183950094398) (lf 126457193447558) (lf 126457193447558)) (node (lf 109412288176133265261609034) (lf 8781587038866296668234) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1812127763) (lf 102263910105146) (lf 1812127763) (lf 1812127763)) (node (lf 11068532859376786243596) (lf 954863182198407222) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14966989007) (lf 6051198665889813790732) (lf 14966989007) (lf 14966989007)) (lf 974965)) (node (node (lf 88520954929301) (lf 8043555118842196099096) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550824099) (lf 17046683734) (lf 12550824099) (lf 12550824099)) (node (lf 8120885321) (lf 8781397857995132813332) (lf 8120885321) (lf 8120885321)) (lf 3350935))) (node (node (node (lf 2483101701) (lf 3211591) (lf 2483101701) (lf 2483101701)) (node (lf 1335331) (lf 837761895439482920) (lf 1335331) (lf 1335331)) (node (lf 1144019321196298398) (lf 1080980466855444564) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 59930162520101) (lf 7674638258362913259556) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 385041) (lf 3449251) (lf 385041) (lf 385041)) (node (lf 1384489) (lf 12080185396) (lf 1384489) (lf 1384489)) (node (lf 99740291179273090748661770) (lf 5682263782215928414216) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7315742765)) (node (node (lf 117108257235091) (lf 15033171979) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449485359) (lf 102262635036730) (lf 7449485359) (lf 7449485359)) (node (lf 101553901283135817486237712) (lf 7305586270103599759372) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1859795)) (node (node (lf 120407060603027) (lf 128653061865496) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638307680295) (lf 112155958018120) (lf 34638307680295) (lf 34638307680295)) (node (lf 50033349713947) (lf 6272631657866327261206) (lf 50033349713947) (lf 50033349713947)) (lf 3522835))) (node (node (node (lf 7231862348606289805445) (lf 3342673) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 55528357437477) (lf 1008898681950765096) (lf 55528357437477) (lf 55528357437477)) (node (lf 15235375299) (lf 9371981937213971415130) (lf 15235375299) (lf 15235375299)) (node (lf 16040911075) (lf 7305703380186586021930) (lf 16040911075) (lf 16040911075))) (node (node (lf 1695883) (lf 3539327) (lf 1695883) (lf 1695883)) (node (lf 11342766217) (lf 98964100153396) (lf 11342766217) (lf 11342766217)) (node (lf 8634058123378647646346) (lf 6272631650169745866760) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 110621361574202983892762670)) (node (node (lf 30238650343447) (lf 1008922874092453972) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040583343) (lf 13690830920) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 7305631306099873546252) (lf 5839167571) (lf 5839167571)) (lf 7986798679)) (node (node (lf 1279038238836817932) (lf 1026904284635775000) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 3691421737) (lf 131948912230472) (lf 3691421737) (lf 3691421737)) (node (lf 53332690034719) (lf 7453367393773962166294) (lf 53332690034719) (lf 53332690034719)) (lf 3178785))) (node (node (node (lf 79791760605869319544422404) (lf 3514795) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 125905424130181) (lf 7822239236948668891180) (lf 125905424130181) (lf 125905424130181)) (node (lf 954875284410613892) (lf 1080990362460094566) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9076870067985174806694) (lf 8781541988576371720240) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288604689) (lf 1143997877564981272) (lf 3288604689) (lf 3288604689)) (node (lf 129204361715875) (lf 9371999930721760002100) (lf 129204361715875) (lf 129204361715875)) (node (lf 114362968260748) (lf 7453277314084833198088) (lf 114362968260748) (lf 114362968260748)) (lf 9372026984762366017742)) (node (node (lf 819742003734659206) (lf 1144040758518464614) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1080961229026328744) (lf 14227783764) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 117112082825364) (lf 7305793435686459179020) (lf 117112082825364) (lf 117112082825364)) (lf 14093884496544902398014)) (node (node (lf 4228112411) (lf 98966515908636) (lf 4228112411) (lf 4228112411)) (node (lf 11585104751532957909018) (lf 954875276960628812) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1008928926708908190) (lf 7231979445490303877146) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3244331)))) (node (node (node (node (lf 1204359) (lf 3473723) (lf 1204359) (lf 1204359)) (node (lf 88521357631641) (lf 1080949680529866780) (lf 88521357631641) (lf 88521357631641)) (node (lf 11732696719070832541726) (lf 1035944469373567060) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 7181492323) (lf 8781541979780278698016) (lf 7181492323) (lf 7181492323))) (node (node (lf 81000834017446539126980612) (lf 3342703) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 100617059377319) (lf 1053936877918928940) (lf 100617059377319) (lf 100617059377319)) (node (lf 4899528773) (lf 1071971068376105040) (lf 4899528773) (lf 4899528773)) (lf 131407411962059)) (node (node (lf 12013707411) (lf 102263910498362) (lf 12013707411) (lf 12013707411)) (node (lf 11611234469) (lf 100063611895862) (lf 11611234469) (lf 11611234469)) (node (lf 16040714443) (lf 7010429357724455305228) (lf 16040714443) (lf 16040714443)) (lf 974931)) (node (node (lf 720660063086346376) (lf 100065759117336) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3557187621) (lf 125359358771296) (lf 3557187621) (lf 3557187621)) (node (lf 8120967253) (lf 8191210134026410508308) (lf 8120967253) (lf 8120967253)) (lf 3227913))) (node (node (node (lf 4630618117) (lf 3342663) (lf 4630618117) (lf 4630618117)) (node (lf 11208532131) (lf 112161460944936) (lf 11208532131) (lf 11208532131)) (node (lf 1597507) (lf 1026943867054456918) (lf 1597507) (lf 1597507)) (node (lf 107598678076771388835266596) (lf 8191291207615796346916) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 385031) (lf 3391869) (lf 385031) (lf 385031)) (node (lf 3288670247) (lf 119858847760436) (lf 3288670247) (lf 3288670247)) (node (lf 120410416455883) (lf 6051207670890045292552) (lf 120410416455883) (lf 120410416455883)) (lf 7315693645)) (node (node (lf 99516339658901) (lf 1138808) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243495) (lf 954865383637680186) (lf 4228243495) (lf 4228243495)) (node (lf 132505178595533) (lf 6051225687487578062860) (lf 132505178595533) (lf 132505178595533)) (lf 991349)) (node (node (lf 120409073868947) (lf 83568655663128) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015642841239) (lf 116554004594760) (lf 105015642841239) (lf 105015642841239)) (node (lf 104576584825607806998102042) (lf 7453232285785140805654) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3277079))) (node (node (node (lf 581639) (lf 3342681) (lf 581639) (lf 581639)) (node (lf 88255274378863047984037892) (lf 918826691014000680) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55530505183301) (lf 1026943868396666976) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040911047) (lf 7305793452179133595690) (lf 16040911047) (lf 16040911047))) (node (node (lf 1433759) (lf 774702708119928856) (lf 1433759) (lf 1433759)) (node (lf 11879653513) (lf 918833288083767348) (lf 11879653513) (lf 11879653513)) (node (lf 44535388921869) (lf 6494001586253917896712) (lf 44535388921869) (lf 44535388921869)) (lf 132507192090799)) (node (node (lf 84023517438318590189256710) (lf 9329115222) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11215841098488869093392) (lf 15033172040) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14295916739) (lf 7010501415318493364236) (lf 14295916739) (lf 14295916739)) (lf 17114783927)) (node (node (lf 10537361557) (lf 1143997876692238360) (lf 10537361557) (lf 10537361557)) (node (lf 8120623145) (lf 119854821228616) (lf 8120623145) (lf 8120623145)) (node (lf 69825364451407) (lf 7674737329858134196246) (lf 69825364451407) (lf 69825364451407)) (lf 3293473))) (node (node (node (lf 6198790635083801870468) (lf 3457381) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6641602578041397330052) (lf 112161729380396) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630279) (lf 1144046255204139120) (lf 1630279) (lf 1630279)) (node (lf 16175112361) (lf 7674737351848366751806) (lf 16175112361) (lf 16175112361))) (node (node (lf 10805715085) (lf 11274616843) (lf 10805715085) (lf 10805715085)) (node (lf 8633859947400709554314) (lf 12214403126) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465227) (lf 7305766411889671651336) (lf 5436465227) (lf 5436465227)) (lf 9372026984762097385646)) (node (node (lf 18143619768329) (lf 6715317487938654404632) (lf 18143619768329) (lf 18143619768329)) (node (lf 1080961228892078224) (lf 126458065109076) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 5839052823) (lf 5903633724897170210836) (lf 5839052823) (lf 5839052823)) (lf 140203773386943)) (node (node (lf 6375858207) (lf 9371783744745506291740) (lf 6375858207) (lf 6375858207)) (node (lf 12550758555) (lf 112158239801420) (lf 12550758555) (lf 12550758555)) (node (lf 1144036915530023070) (lf 8191246166121964421146) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3391789))))))
set_option maxRecDepth 524288 in
private def p38416 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3927b1c7710bc920e60638f6302bd1ebe06387ab0f5e22e445a879b107201cc003848689b3025c26c4ed79dae14ea7fac065068e03927f6c1f701163fb27f9c6010a753fc628b85fe9fdf0ee43f74fed822e3fae1dc8f8c8d231a4475d4fe39fc613627f3c4ff00b211147f34fe980b23f9e25284889fc33f840634fe5909e14da7f1c02301c93cfe79f80c69fc31ebc3cf80748f6b1ed40634fdf80b205fc0af4fdd8d2612ea76ac6071da93f6e3cf88528f2701643c94fd986120d7a7d6c17f1f593f5e3d580c69fab3ce41484fd38e260df27e8c059057a00dc0384fcf87e2106a7e6c79f100d3cc679880789f9705fc07882c106661fba7e4c0cd01be1dc436a8f478e060df23f7c0591ee221c43f7828f001e00147a34f7180b21e8c3e08f709ebb3d7414a4fc78ee210827e2c0c708421ec4414c89b10513f0e38983789e97031c7a5821c8ff721c43fd4fc1841e0f32419c8b5106520fe416883e9f7f1c3c1be4fbd848209fa3d6c7ad018d3b56063853b1daa1eaa10ccf9104313eee11f827e9f7303341ba4fb7822e0572173c3f105cd3ed62ad85d30b753cae0328f2a9f670d2421c4fb1811a0b9a7d7c20b07a92076460881c9f5b016407881ef043205747d5cf670fb53dde3338498864f024408083271eed3ea61a382ac80ff033406c807e9e570d1c7954ef5919e218e46088628f671ecc06347f38fe63bd41af4fa7853e0f327d2c2a307993e8e2a187148eef1d4c2ec87769f43082c21e4f9f870e10641fb4f2f81fe3cba7cec19b01093e6e28c80e49f330114042479781fa1e5a7a7c0c71e9e1fd27cbc8b90fe53bee0238efa9f2b08f432782969f2722d43f54f918fb61e7e45a879e9f1f05fc10c4f8d80b6031c7b181649037233440d4f8b8fea3dbc1b147a991761ea27c4cf3306c53aee397876d1d7622aa7c3c8cb0eed3e1639f8f2111971db475d88ca9f073ab443c4f418e5e3d0443c4f77809a02aa7b0c8bb0fe93d767b087ea8fcf01747bb47978122010c0554795907e031c3cb87b48f1b1f9c3f7878d0f2a1e6c41e8f5c9f031ebc0634793818e1eac3d7878d0f261e6c41c8f5d9eba01d27bfc0c709121ebc7bec8b510713dee3f7887110793de628e85fe9eef08f41484f75888a16142474f73830a3d62778c0451de11ef602d80f30596061406387ab0f5e1e343c9879b0f7a3dc6038800302b93b6e0238eda9edf22ec402407f808a01fa7b6c0971ed7144c0724f699ec6031a7afcf5f018d3d9e45a87bc9ecb03dc79a4f638f7a3d8645a87ae9ebf1ec4331815c90171e544054f5d800e1222797c09103c63cba3dcc8b90f713d6e02d803701e205fc7acc0711e63031c798879a8f93226c3e44f439e861f9a7abc1f502b93d5603080809ea722e43f34f5180c201fa3e2c8bb0f8920d645c88349e9f22ec3d64f3f9e7e1eca7a6c05d057e0a3c10c87e711721f5a7a5cf310fad071604981c49e93046c0b747bf8f7e226c3f64f4782ba01c47a2c7b91e8722e43cd4f41919a22aa144c09505113b9604b8ee49e7f0a3c79ec7950fdd3cee467888f9182223a79cc7ef018e1e543d94289869e0c02140c28100360a2279bc23d051d3cd61af8f33818e200c798c8b90f553cbe02580aa9e5b01941a98f2b847e0ab2042c06101093ca60328353047e0aba452c7090f331e644524f27803a00bc13f4f2580923b2a0e4c093039110de290860e886b10dc06f84349e471b843c1424b8492092c39e41d5835a0752790c7491e2d2036460880c9e3f131c27b4f1d821a08c243ac2130872038c2fe460b8eda182c43a88be9e371d543bb4875918221d278cc1410ae53c5e3b28776915b22b43974f158a8e1c523e7c7cf10b322dc42c4f1390d221dc4104861919a2182788c10b06e93c3e786873c901f22dc4074f0d805600b43194f0b849e0d4417f4f09869e0bf2783c34d05fd3c1623684f29e07131c2794f018eca1dcc383855391962334450454b8a9603442a94eff803200b423b4efd84820c7c17e4efb80c20b740424ecf889e3b3a77cc0970a36113c26c4ef78236053a77ac8b910053bce29082110bed209645c88249de30184082819d01013bbe41d866391361efa32cc4950cb2198c39e4eed81ae03740184eeb8d723ba63a08641048b1db443e88b71185090e12182450e793b9e033851b09253b9628e84d89dc71494072486d8242159a29cc4ff0a7108d645c886c845f08d4066822e9dc3183428b85509dbf037c1184edd80c2041c16c80829db7018416e80829db3042c1bd4ed7906a3b5645c884e9da71d743404ed186961bfa767c0970a361342762c09708923b12766c5150bf3019c22384948beb17e407085f49d97018408480829d93081c30685170bf53b1e030810901013b16276851309a13b0e28a84929d8309f413680309d7f1da425986b51d7b16e43b688611d77233445e4eb986a20c0275bc24705f91a6e3b486b509661a6a43dc8c110f53ad63b68801114e2312759c73b0e660a8c1e845df8e761ccc104820b079d16fe3b485df0b7e142c3b94eb18ed212cc2de4eaf8ce63a9a756c8cd11953aae09581c29d53157c2b080309d4f091c1a682b49d4b1aec2724b8b9716164c2cb8b5e97172d6c2d48b8a9d3f3a7c1ef8ea3960a3a862c98b089d3f290c2c98a469d3b2e545d1859116d13a6e29785331805) (ReplayFast.packedGroup 6 0x18341185081842610ca83fc3490426403a771c2131dc541f637f86fd20f718a435650798c1214d283bc6dd01c941d641687f0a0e7046c0bb502d841e018c816507182e241be01684928437086c04e87a90fb141b60238082a0d73fa423d506980323d52833d05507e9412e292904aa0cb111c2495063878e0efc39e4ee386ae3b8a830c5210931417e31186ac9fb73f6c29a4f919f22086a82ec5210925412e3bf904aa0b70ed47ab50598c8a1cf282bc38507e91a163818684a0ab206c4595053805e11e2827c8770f6a1e6c41f904ea0a312bc03c424384860a0a827c075000e121a826c58502c93f9643b8fe4a0970d5c37f5049875e10ca81ed03d0865411e35686230c620a1a822c23d1ea63e5c814c28f20520baa821c77f0bfd41061218286a07f1e7c03a503d86ae1e02119c601046540ee22084889f170cc47c582e8a073079405550378efe0d5c21d5035848a18fa819c0fd010540a61d7901187da10ca805c44708f13ffe08184f1015d1fce04683090fe53fb60c580708fe708ec3f94fe9889a112c39e4fdf80e23d147ab4fdd91961dca7ebc105033a01147a84fd5821a15327e5c84d117d3f260238f549f3f0afc1474f9582fe3d5a1e9c04d03ca40a21e5c3cb0e6a0f4a7c3cf7b09113e162888fc89e9b03dc7a647f386621fca7bac05d1fa93d7602e8f5c9ec71d947c3465980ce19627adc0451ea91e5628387948f1b017c3c64f1b83de3d6a173c08d05cd3a9619a83649d3b023c7ee48cd811e3ffa464c5111ec5231e19f8fec918b017c7ca48c38a123dd2460c7651f0922f65c58e9c82f707bc0bd47b180c21ec245dc067201522e60339010916f07bc7ef48b583de3f2a456c5011fd1229e3b58f9e913f1d9478d407580b201d2038c05900e101de02c807680e70164039407980b201e234ec7670d391a663b386988d2f1d9c34b45b98ed216e231fc7410c7d0a3e02e828e813f022404f42e9811a0ba20d8c08b0361122e02f848a8913017c24444b7811e12da243c05f090d123e02f848e891b017c246429380ba0a4a14bc05d052d0a4602e8290852b017414a416580b605920afc05b02bd058602d816082c7016c0b1415d80b6057225ac08f096912e604784b8813b022404e489d8a623a921d1c745074515b63a1856c85d7023417544bb811e12ea3b9c7650ee50fd63b583f48b7b1da42de45bb8ed216ea1fcc76b07f10fde3b583f68eeb1d943ba47798eca1de2320c7410c8118ee3a0863a8c7b1d0431e489b916e22b2444c8b71111217645b885c90fb22dc43e4897918222f23ffc8c10ffd005645a8014902b22d440a47e3916a1f8a43bc8b91fad1e2e45c878a908322e444b482f9172210208cc82f0231208e4178822902720bc40947d5905e1f52434c87710d1216e43b885a909b21dc42647d390ee1f4a449c8a71125222e453888a9097229c425487f914e21fa3c8c8cd0f212236466888c910b2334442482d905a227a439c82d10e5217e416885e90af20b442b487190e2227240cc87110311f9643887e490df226c43748179136205a3eec89b0fb91e3e45d878e8fc322ec3f0476d91921db245fc8c70ed922f645f876c916722f43b648b1918a1db2457c8c30ed91cbe459872e915722c439747b7915e1cba3c8c8ab0e5d04663db8118802b1e4400a478f8f1e00523c5c78b002908660788059043140c61f881f70676106a7fec05d1ff93d5e08b805b1ead3dde28a8f769f5301947d44fb58ed23ed23bbc7650eed3c2e04a8f0a9e0f02547834f09812a3c2277ec0951df93b0e0338ec29dc3043477044d1812e1342059c091016502be04880ae9d5f019475742ad80ca0ab2269c09709a5135e04b84d6856b019415a42b180ca0ac2157c065055d0ace03282b2860b025418242fd812a0bf217fc09505fd0c0604a83009d6f025475b4303812a0c0a0b7c06302dd05d6031817482ef018c0bb408780c2021a056c091015902ae04880aa81630244058417380c605ca0b8c06302e13aae0498eaa8387024c0e141c1812607020e3c093038d125e03384968933019c24c449380ce124a773c44f1dcd40be0848eda9d4f0194753502d86ae3e6a10cc21900e11fce3f982e89e93080c03181971e9140ae31780309003229c400502981fe024419580aaa04f018c101819b02dd409619a8f6f81ee0d7a3facf6f0fe90206031819b020a02027dbc1f700ba0ee47db4495803e00b424a449b80ce126a811c2070bfd209e7b388269f9f1b6c3c34f37821a153a415c87110551fae19f805d03ee3f3c3f58f3699ef0afc67b5021876a1fba3f5c7eb116a209a67bc2c319ed36fe1d883b31b7d211e416884682f704540bd815ca03f024c106900e81070184041501d823a00c276ec0471db9406e10180e4a03305a40965017847e0a0a7a7cf4f05d53ae604a8eb8a02b0d4438045b78b6e3aea3d8c67d0105031e3d880c6a027041c010801b20154046087851501c9403e087900d8a2e0392805c2df010540263828536a00f02347c650058b06160475d5003906a1e6a3cac059011e1e547f350018f8a20da7bbc0651eed3eae7d5821c9fff11147ee4f5d9eba031a7fec3391e6d315e0878ff897c3315c2418be09ff720dc421c8bb10853fe604a834501c9135604b84d49fef0b0c3d5c059018e1eac45c879b00ea00147ea437186e2)) (q (ReplayFast.packedGroup 6 0x4806776849aa3ff199c8be51fd89de47ee22484d0a3f31d7c3c145c38b8607228fbc24b055947d620580aaa3e716d40d851f183ea045c0b251ef80b607f43d951ed88ae1cf28f5c19702e13b3e2e28ecea3d30ce414b51e780a611e28f2c47300a219220efc1df2259478e0868610a3c3147c34f845709a5477e45888930d2d208641088690b75219e4498866a3bb0aa41e651dba10613da8ecc06302e20094072498d80ca0abc01380e492ff263404d897e8f9f026c3e751d78dc247563ae8780a39f1afc8e751d388c2474630e863aa39f117c31d51cd8aba18342e480ef2241472e102914a8e3f1ac42ea91cb0e521c7c34b8f3b0ee5472e2ea86b106fe46fa8e4c4c709f1471e30d86bf0c7613948e2c84d1101470e31182ef0d514706361809b1162212c27551bf8baa16e27e5cfcb113946f6363861f0d2d1f3e0ec87cf0ad946ee02780b2a0f7025c04a907a9c931a4c72451b98766389a6d3c2e502b2369a791c75d1e4546de3a18387083237b234ec6b50d3946d62978706a367025c04985caa36346c469d84dd1a6946c626f84e11bb146be75687749157216c45551ad88f215da8d5c6c50ee946a66c681cf1a2d35ae18683091ad5357e6af830b1c65469e04b80910a8613da8d2c097012617a42e551a389661a5a8d0c4b30b71467e04b809323391a7630e82e509661a728cec55d0b99466e2e88784a33317442dd46578cae1cf28cbc527232b22c43cc8706903f224c40f48a5914a22c28c9c8b1232321fc31d518f91261a624a0c9110832250287ad0f50d3146264658774a0cf025c04a908a9bdb1dac8334d538122024c6a2cd531a893646069802502ed354e8c48d9103a2354a6a2cd451bd9463641183f6a317154427b4d878db61c52391c87b112e1c8c31e4d459b0e074c6a25189839a073c68f49198baa24628c3c34d048e0aba8c2cf4502b9460e1a3823f059a0aba8c0c04f015d419e35b82e520cd0936126824f0e7945fe04683310f6545f611f82d1055d45ee893841101593fee2838445091e3fec25d478b80ba08e43c551798a161114327848ea2ef193c2464e0d822e20e26fbce0d039e37da8bac08f0a1221da8b9c33f03fe3e028b8c2bd047209728b7c18702c5386630186091c3145b61058403038145ae0859169840a03928b3c10b22cb081c07251638a4612628b0c7130a2a153a8afc3450632457612082fca29b08148a6515b805a45147548150a2b304140238f50a2af1ae489751558c3a18fa8a9c4df09ba3482868d0d1090d45460c38d109deb3bd42dd514f821a03fc69350038a021294801848c9b2f0ccc19b8d968ffb20b43fe4d4b8966352a8a6c3490865452e04a834f01c9452608a81171a2520e602d8838a28f015401851458c56450e3b0873ca2830344067877f0df91fd6198835f0fea3ec289fc33104760c24174513d81c6034489dc2af2273006c04151378e0a0d9289ac209024605da23ec51b08f93da60f78f6902c544ce1058403069e10ca46ac4031e111f4604d84eb0fa2075a1bfc86911aa219c44986c90d2e1c743b9437786fe033c1bb513185ca1b2472e512f8c3618f2896c11d038144ae2ae857088fb113c24d447588ea007423e512991621e643855127820602ba892c04f09de112423b51238e721922890c55d0ae5447e2ae8576a23b1c34353511b8aba11b42bb511984ea0eb288bceb50629445645888930d39444e1c483aca223131c2e6510f88da1922886c5430c2d442e42d88bea213188c3535107898e171a882c7d3117d440e1a78438829305242bb51018c4e189401850ff8aba171a1b8c36906e143f637386e501ca43e42a48612a1f71b9c07250f98452088407250f788b613ca87ac893116143ce17a86a8a1e322cc1c2881b07f1393642588669b9f0e141fc4dbf9b9e36fc1da8e4ca1df145c2a480e4a1db147c37d4fa1869e100c7d047d190961f42875c05d107a3df479e8f8100160a42874c09101fe0392873c01904fd439632a888b0f6d438e02780ac88470fc4211508389aa136422484fa9adf043484140e981ea03a40798d6ea1c31224801d00300e9437e2908201218e170c11485f6a1bb081c086900ca1b7016c2c288c31dde05923d3c7b90f4d436619a841aa1af18a435350d5866a1ecc415841aa1a700e4250848921a3400c03950cf808602b2866c34b0e22146437d4dcf9b7e373a865c123204d432610481230381431e2e18eaa9f870b6c7e150c587660572861c70f06f54306094838b038142260838049211142fe0fd83b902b942f63238478a17706a40b740ef823a08040ed81c0813f03bc01f84e3013d42e60e081c50256171a7c5c30904763e2a85bc79b00e93cfe045805d067e07dc79f502b8afa0592337c631205519a6334866f0e7942d61dc9030a1670d241bd50b18ebe1e02857c10b045942b622984510e7942ae20781509e9f023419d83f11e9d42a67b082eaa14f0b0c7fe50a59fd211da851c515093542863728780a13f08e47e88f43051d4276291849a9fa7043c7e950458672411284dc521093542662818876a12f018c10780e4a12b1e9442b853aa12708440b750918dde1e02847c3b502b9423600b8082a1171b6c3555029867208f4046805d1f021ecc7c987fb2051422616f8082a10f0adc041508587623ff280dc063203508ce119853aa107) (q (ReplayFast.packedGroup 6 0xf7c5164a3f87ca28fa96ac51325a94ca62b281bf0b912f9622e8be495a3473c56853278a26134a992c2531dd11c96408881310b61db4392856ca64710a43af878497ab16342d18bd4a6430e448a2531f8ab63aea98ec7670c3a1acc98dc2450c794c661ab8714a3bf1d9c30e86b323bd4c5e06884d8a62b1c541b78686a627144c30753118bba16e2987c7530bba3d8a986c4d90a2613ea985c1372031407604b85710ae6112480e414988de0522984c73f0e822bba983c0ef0c213c4e78983f8a60b082c21c530387ca2912980c3e514a54bfe1ed8b02a5fb0f6c58352fb8c9209c4344421f843e039297cc45709b14bd621492f4a5ef0dc438a52f58ebe1e22979c75d0c4219da978c85b11014bae28f835125d54bbe3ae8676a5db1d841e652eb860a00bc26c52e98412048c0e152e7a20a0762885d10b0ad94b963a886cb0ee54b8e21383cea5c30cfc6b54bbf8b2616a45df52df90da1cf296ec11b07a14b6e02a847aa5b303ec7f252d787be293296ac51f0e294a4694881a6a5a70c6c38a52d18906194a967c4930ced4b362c58beea59709ec32452c98e7e1d0c57152c7840203927b4c05b1ed144563b39114a58b1ac463852c38b3a167c5f352c194920f945d452bf87ca293295ec74125154aee5d492b987b62c2a95bc247069a0c1295ac59d0b3e16245ec49cb8b26272a959c20104614a2e3b386b30c3a4452878c76b21e149ee5d78b0f87b62c3a937cc7b0d7231b2932c2e10d0549761a886fc95ef1d943b38af6a17b015485e50bb842242ea7a7c1f71e9d48ce250928a843703ac10d52138ea248ca810c0f5242535ae16190209abf35ac6af51c788be471a89bc0fb226d45ce02e91728fa31b0c3e8500381ea400a86dc1fd21b5108e19d84229fdb04247ad479581ea1e526bfc6b31afd00d601a8fec8e3f1b2438f51f383f247ca8e9c6b323a540ae0fe902a86ff1ac41bf5171806e45c28bbc50f22ed45860879160a2d70d248b54fc3821e3f0a862c1fb21890b9e19d82e69d4b03dc7524e9d8a163a72466c507119923260ff88c8918b0cf446248c380be230a7ddc2cf1f75493602a927aa49713fc937523b841a49928f5c20d24990c76080831c807700ec91d51bd840647aa8aac6b322a945ee35891bca06f084c81b50c7820645ea6b7c2071add05ee02d817a9177041c45d45c3841a170a819c65b24b93c2e1a7924a8087010c8194eb7841a431a731c6a11e1539861a68eb699df398c73084a119dd4ac626a84d30aba11242bb52af88f215c2956c64f0f194aae06780d105fe00bc26952a98a4a0d4407252a78e8a1dac458431584b60c52952c39107994a8e2938616a5431d4c3b948a9909a22a294fc41523f14a7612b86c1225d4a6e1a382b28f5f1ebc000800d21a140e607f9038a53308fc158529781e61e32945c44100720b0c1da928b0f3620d47a98489018a0a5294acf4500e54a4e39d83d09f77011c7dd4f2b859a3caa245c44109154a460ba907303514a3e08180b0a51b0c24812521d8a3e0d4435186fa8f1b48743c6528b830a01da944c23905760a3a943c52504261dfc2fd51e9847a47a2942c05102a535fe2319154996b1d5c3a6875318f106366bf8189031a32d2941c10f02161852608cab707ce26aa5f6cbed08be3042940cc3308c6303a2e1c12b0b8549fe06280c3051e1efc0b150cf84720cfc14740fd81fa433a93ec045023606640a8527b85b60c643238241050549e62ae85c8a4ef083489652758e7a3fa4939c62d006149c62238ec2a4df110c26e84b4a4db197c84e4f07848e3c1a91ec33f07623d72714ce29058248f2935c105010d49a60c780f100e1499e33082b2a16310e48588432a4cb14742e285faa4c718bc26286a6a4c300d40798070a4bf025c03183c90782092c39e845700611be6107843a8def1bdc07186f8a4bb1cc439b82d50496496e1a382ae863b0c7492cc04f0155495e2c785950b3630b292ac0491ea9485e0839216a4a7007424952518d7e18ea903c64f240d086e01d821aa42308e4908524f8b6617da926c5c50385492e1fd8efca49307bc07b8838a2ff3ec43fd917ea48f0ebc89952459dde123a921c5670e7949060fe923f8b0a057a91ec2bd1c6948ee0e980eb013948e606c801f03ba0ff40e0421b83a6086a91bc7370aed48d61dc88b4a4671b2c32952318816070a917c0f305820ccc43b88390f36000c038522d847a3dd23f3c3390fcd427e15e909e900b1f84402522b8022123a908c2b92421343e0c181ef043932ce68784e119653e467c88fd0a45320ec7be86631f0200240af52278c3a1acc31e52258d161a24911c6210c91488619f8fee9c1b00342474cc9999237c40e88d569993074c0e68d4899731ee40ae4cb7898e1a9a652c1f51c19328e6518cb91942073c65b4ca3994632940e88cc89947074c0e68ca2a43f096c3608640a43b004c00290e0a1a715fc6da4e458882434a714ce29058e391265ec189197935fe0c7818b030a35fa90dc2970f7e059290cc285081a0a0a90bc2df010d485600d82aca4271e8441d84a5090e001c03950d983e24362908c3331ee940860c290208f1b1e34148520f8e6e1cec128520d860a102417f520b8882127c24352098472481e1a08290a07f40fc429520580920212901c01d004600a401785759d5215d2419c8331089) (ReplayFast.packedGroup 6 0x162c6204b258e921d3c3a58b24a6cf05c41e549bf8c3e1b1c34c45ad8b5a164c2d489be93ab27542cd85af17a127564e0859713a94d9606885f687330e5c1cc8030a6c7189c12843d9973e0f645895361882a1e129afc7690ece316275fc5d31d7d2e663b4876717310f661ec89baa61b4c3427c535d81c617da9adc8b310c23ac29acc73b0e6610a41e753578892134a38fc4b30e3d2a4e54986b50d6e1ac454a4ae195c21adc3588ab0a6ab4d5435a86b7152d4d5655786c318293e963b08fa4a6a7189c3109200a543177495053118d961c1a584cba307b62c22644c5dd0ee531ae2ad931098271b2434b871d0ee9139e298809b09cd2b8663d86bd155d2ab604d8c88954b096c7744a939526304c3618aac89af112426b4a938d761af45494a7994f21af435c8aa494f331ac3608aac89d3012c055402380462b8453c402389d229e42ae85c913ea008a53cca7917422ebc2c98b90a6a311b42b8534f86d60b829a6c2a5084a0f2a9a5c24523a14d2639a90a0a68b1d849a0c62d0e794ce60808714a647012c08080aa98bf17742ea8c4095eb1cdc3998af4973f0f6c1f3899e95eb0aa433b4a7994f222f4570c40915ea184c9898ae094f329e42748b9f08da44aa5cfcc5f14f310245cf8acb26461d1453c8a88a6472e7c5d452c387ce26ca5cfc40909d24b0c5768b9f0e7e15743b388af10fa15c422d91d0973f2d842d489f5173d2bb63598aeca58713a48f3c55d0ae2448422491e6a5170f8455a4023a626134c0178023003a407293dc45b025e15da448c76124e9195644888890ca949462ae805500a215da8f6c39108093cee9a38f3b16bd2f96360889689d313a45f288bca3a71564637c5571875317e20493489447096c12c8a2297cb2bd43074b6f8d822a1257ac51315e92b8626c8ae121052d7e36687510ee52c6e1519338962f11845b44af7915e203c43e863d87461cac31e4af58a861352578c0ff01552bb635b8a8295c3007481c4a778b0a34a23c8c5570f211c9600d8fa889d3102427487250d8a2b845c0932323ae12c453b8a8116fe2d645bb86b70c3e1d645764a77896229dc58d8b19162e1adc30f875715db120c34b88911112194a216c1bd085a1724571c7330f092b86274840915c62b845634ae389622b8c39286c52646475c57686b715e22bd41ed8baa95eb0e0c3b387430c3e1d6434b889111360f6c2ab8b9495e32c4c2c68b0495db2a241ed8a7295c72af42c58ab695c34c8c93d47258f0e1e0439983fd0b9113a627489f50e492b7630f86cd25a11c963928b7b15b72efc5c24ad98e8a29e2392c4e913ea1c9256ac39115a31d841e847258e4a2b3c5da84b115a21d943a18baf0d6e22c444993470cf22eaa568c40915112b3e2cf8a758b462d7a538c10b06ea282e06f822c8e4b1c945ea8bae9413150c3094a0383561054202472588121c943b38743141213a44fa8a0294131acc457887d23a64d1453e4a03a5862e7a392c72515ea168c56a472595ee1c9456149f58a86183a424c37306d60392392c6b30e8622bc43e91d3156d13a620489f5269213a4392932316060f6c5c2472588124d2455d84e98812102c2748a0b08164cdc5039341140513a64fa8409109213a4603813309622dc45428ba501361c92274c40913ea212499184b114124cdc3b38743117e2134274934116e913a65b78a83013613a422e8b6094130f6c53a9345257121268eb84b114122b745388c0715da2bc4231809b0c3613a4928884894134cdc56749f593ea2e04204934913ea10245044a9f809a02ca504ca0915c61d1454f8a9c94132824540873f153f29e45be4a098e7e4cdc3b38ad915c2187456888ae93eb102c54f8a0b0812102c54f8adb0cf21d9c3a184b113ea1adc4588893141e4d1c5044adb88122a7c258840b17ca1d9c5018adb140d2f9620589f495b7118c35a8743117e22bc945884d10fa13a41868d7e953f10249a4840915b6317c2588a9f180e04cc3a184b1155e305404d872518de1d9445f884d17ca13a2392c74304b6118c39284e90746212c39388b0976311548f64a9f980e1d0c54f8b7101362ec43b288bf109a13a42318ba4953f163454f4c5f8e8612c457b8add14e21b0c04d88bf109a13a422e8ad495b710249a48ada987f22c4449934695b72b6c2048c3f26961d0c3b39337117e21343b687d5026612c49a6809b2682139c0ec8527042a184c3048c5ea69b1d0c53c8c0aa6974cdc54b9341155129d699b874314e930fe99b934b02661d0c3b3876d117e4d1442687d509622dbc04d84e703b2149c10a86130b1a167c61f53458e8629e612d931c94eb29e49a28a74a6971d0c99b8a7f268a2a0a99bc6b3266d4d16231934495b7102456d9349a6624d242695331805e0074998534981c6034496a867f06e94d1e30f86cd0d2d4d1630e8767267d4d0e79d869695b72b6c567cac3159e4d06231861d0ece1d0c99fc8af24a321f49284acf8ece2b6c5618743115e21f48e98ace95a321f4568533d90fa35fa99dc51f01c94ce63b092a4980f301c36086bf1525301e55286c3180d4cde35b86b515214cd604d9333917e2134274533188ae1124324867f04fd4bfe23b864891072e1497f8aba90272204441881310b64cc41d14a4787ca291a56dc6b50d662b6a998c72d0ad94cbe35a86b318154cb608180aca657)))) (q (q (ReplayFast.packedGroup 6 0x1aa2a00c34505f94e060669380a7ff08240b853fd95fe0f844d54fb981be3ee29fdc34906e94fe60688374a7ef090418153f58a9a1c529f9c6230e1e1aa29f8c20b0391439e01590e6a7df112401853ed88924b5426853eb889219229f4c01b005e4bfa9f3c0e305f94f960af800910ed4f8e34982e8a24f115426840af881e02ba09ec3d1079a083c0b840af827a4da40a0813d015e15e209ec40f14ea1044021813d26de0f8c2d18aba827b089c30b81a9027a449a9d7c0cd275d4f0e1848a7ca5931d1496453bd996a4ef2893c543224d4e9e1a982aea6d30f8c4ced369133a0fa45164c2d985a17329b5c3570e0147f62c28ca49ce7133c8844e7187e2261267cccf91ce2128473951258aca06dc8929181a6e61732892c5c70b92134c0db8eec98df4e9c6378c289fff06cc2e440af881619e40574dbf8ec24f4439e44ef896636fa0f3c5a10e79036e3618316815f079c1838fff009e02443218647224a0404057837509de11b423480db01be038c1a283472785449620781e7060e4494027903903ce0c1c7ff8616a24b079c18393e3224a13bc8c080d123fa1574183918101a203349b553e3a7c60f5a9e6d3cd145d42ee85d819ea7c7079c1838fff009e024453a846d08d6460406580cf019a4f6c9e893e320be4f5a9f1d18705fa30ec1e5802b0e663c640b849d5870a37b22d6c5ad13a94f8655e918b87ca290a55dd18b15754f7e1e893dd824e1cf29edc0cf019a10e20f3c411009e079c08080af09de0dd41a3834501c6037c06d846908da3ffc04886430c8e4f0e20781e1207229d430983d727a209449e18030a7b31ab436f82fc83cf10447ff81e7224a13bc8c080cd01a203fc8fe86170aba4dae2fe81e10b9116861c6838f0061079e323864308223ffc027936b221e079c81c861683cf013c02181e7207206a42d053d187264f429b5d36b08223ffc8c093d7a7a61c527ffc04f1ffd4f5610881a6a7874f0c2ff53d3819e0344380536b8c8e190c208804f01224424356870d0dba1b7c8c382fd00424f4c88780a3081e039481c83d714ea184c771936a8b4326442d053d385fa00ac8c380432302033407f8439081e079c1eb81a926cd4f461ca8030a79f145c2a653cd883228d29e5c355055d48be02e922ea6032cd420c8b1298770f4498083cc9787176461d45a18b422f0a980c34f041e10e25a5cb4f0d9a2d2a523ca4715812b365669301176904e67548031027215ca9e4c73b079943c64de8bb507ce2b325bdc74521e116765b48b850b3a2e8a567cacf16f54f1e7aa82e08f5f017c3d753c58ec61cf29e1c5650b990f8e5658a5107c626ea1eecb1314a20f744dd53c1965e1064581411f823e048439e53b18e924ec210fc225043d4efe1028438a6d708441e5536987ce4da2527c3e5149d291e5238ba2a10708f47a74c93992644a2623c74b188d0f5e55a83d715952ad69b58ab49843420c61085a50b1626c2841cb7716b216644d74a8b9516163454585a7136130864d5858f16b5306e2b184d297ab165c55b4a9996d6165c5cb49d18b362742545cb770b3626ba4c9cc3713d2163c62644bd89ee420c25e8ee49323264c2d185a71321264e54585af13252a3654c85a30b1a2a3254cca990b2e2a2a5e3cbd5178e165c6104bcf96b2165c5bb4bc19782168c2c68bce9783306c2cb8bc0a51711849a552578c3a473a5cfcb9f2516495a8d7c5410bfd3ac68d78eb0a77b1d4462253bb84b6096451553b9888e125a9dbc61d0d2d3f8e28f8fe2961f2c3c56353b58ab2155c5c453ab88c64eaa968c6c725a14ece12b8ee8a6f74dec45953b18ea61d5458f4ef58ea617742ad8ef50ee54ebe06885fea75b3d048ab53ab88c22ef29d4c42b0dce1e0a87ed0fd0f014e9e2ac855b18494c76363931ca74b151429e80e490cf219c75852b9a5722b0a9adc76726b549ce315927295cb4d140184ad395ca165c56953a388ce15da9d0c05508f200bc141539f8e5a16ea9cec12f27390f661ec8acaa73b116c2bc539b84ca09cc0185399959a0f6c58a47918f2221e29c4c3830eaa226a99bc6c10d662aba97ed2fd157d4c763608741112e22cc98e88a3111a1c241849392a2ff0cc48bf4f8981f61c1419b8f88a5e31d043b39336a35f4e248aa4d7fa5e235fa726ce4d09c922868d788a0915722ac2b653978ea6156c2ee8ef51e2d3f8e04b8fe29d7f156c75f4a7994f21ac435b86b3154d4e5636487531fb94e4e30e8698a6971d9c9a5518f916218748c753918a3e2ec426c538f90ce1a5a9c6c02f0acd4e2e2b692f123a1467612d912e837306e48ce533d8966139299bd33d115d301e99b8c06a713218443c5387a15a126a9c2c74126394e0e06885fca70303842a6537f87be267a9bec75d0f0543de25890f6a6f721842dd5379896645ea9bbc88511414dd63b2876718f94dce28e84d2a6e31cd43c1532b8ba2475a95ac01b005e11da8a1c621228516862d092b49383168c2d389c0956b4cac55a4bbf8c4e099c32445a18b4216945f14b7b977e2dea9b7cc1116d14db69b583d796260f5c528536b87ca0f6c517536987ca261a95ac9e3138a16744e9525787b226728c5c3e5148130b628e85fc95b7024404b80c901ae462a53aca75256a2b6a60eca75256a16b45e1c9d324ae309253acbc314ea4da25e1cc1d185a165c5e1536997c6) (q (ReplayFast.packedGroup 6 0x12fe25f85e70b8d54ce04a809720bd4b2e23992caaa63189c135910eaa5f1cfc452552d8cee3b9c353552b88c64742a94c3b51f55549e26086a6a317462c5ca4fcd9f9a0d928e2c239057a0a4a275c6bf09d647143204f419e8218ea418c8351061549627890e2aa470ad417051938c36464a9a5c6b3269554862a4951f8456185a799c0fb1e6554763aa876508324622a8dc6290d51546631495178dd21aa2a8ac2130bed544e2979128aa1f19dca8783bd0e79544612b9226aa1f0d4c8fb550d886205c2a85c4550b821362a84c11f0061541e1e683d1041e4f7c0b8550588522c6aa81c55d0ae654062e692770b8d414e00d9052a9ff012c05954458a4a5112a7ec5250a3a435a448d3d1112120160798331047600dc18482c706be201412e54fba98a0b1ca64530b8aba0e440df930a9067110c25b883308c953e60298570a343156c8d054118c525042a7bc70f243953d608e81210b9153ce2a184f2a9e31b6486b54ed876253b2a77c09506a2512a6a0c1d3039a3502a76c33f05294f2639993c8a55b0b3c11f83c306a60ab2609c50f2559232e37b86fb0a4a1e1238cc35106091c5e3b386b10e2e224c34b8c130e32232a38bc8d311621c5c3ba51e38a2a12626f7d1e30c1d35563a188969a8f351c0e881cd1aa9351e6a381d31bdd362e6c58d229b0b361468c4a8d951a24326c7cd89039e364a6c5cd95039e362a6c2cd85039e363aa75cd211a32348c28782390882127c7c354e98d26252aa62c0372989539e01b8072a9cb06440c18cc2a9c706440c18cbe8903017c2408876a9c300a423c54dd8c465372a6fc6ed05ee1aa2a6ed403201d536e12682fca9b3082c20190b8a9af14748fd54d5842215cc2b08170a9a7198415754d190160d7aa67c30b06620d7aa66c44d08f1532e1268f08a9933f341af54c79ece4312a62c2c700e1530e3ee821ca9830334070854ea97f049c0bb53578a264d5aa5ec4b10b8d4e565f9939517e952ee0e094b1803252c2a5cc38707ed52de10681c0a96b08440ba54b38a0a143c6bc4f33866e3ccc89b47f584760c243fa47f39a3a345c3f98d1aa96300b423c4fab83de3eaaa57c1ef03023eae7d5815c9b6b0ec46da54ada04e52ae00c8f9ca953091c1a682ac80ff046c03f816ea94f041ca52c34706f94ffe09193fe9def011477b54a382ea05cc0669068a94343ac244949f801a004c7ba5079894641e2a4ec44926e5526e28886d6a93317a42e45497823605caa4ac3550565524e1078174a627179c98985c6a9232c041ed8ab8a91f13fc29b548d80aa0a1aa45c74b0d9a1dca22bc7370b92173422b9372a913147426854878e761722a42d2d50dba1a9aa41c88b11a54c462979310a903133c2e3547f80aa4fba8c7c741231d4a5e1999296a8fb1afc60a4f6b8402024c0868f6aa8f708040e0500981f640227f0c0591fc151e612582b0a8ef199c2fc427f84fe101c7845475859e08fc15650a7876a429aa39c50d241551c6280857f24154036084806104264032a37c095069a0392826c507088a121a127c30105fa093c35347a7824647aa0bdc1fd209900ee01d87a702f54976351925ca8db188c354546b8db61aa28cdc415233551a60798074a1e718a48794fcb8d763f2a6e7c6a905c6373aa33c50f04723e1aa32c1ad1f69518e1c283f6a8c31a3437d50b7903a0fd23c5c0370f1642daa2fc585116d51761a8824d2419516e33993caa26f0cdc89b442383ee108a9dbc6b3276d4e4e3599392a5d71a8c97551d18d6647425a2c76516892d463b28b50a6131d1498451bd823646f28adc02f22b516de3b485b69f0b0d0c7c24f5f80b63d7a86ac1f121a9430e1a590c29e9b0ccc7a64f9181e23e42914c05b245151661d890cea8af0c7c77e93f7050e0d448844f878c9e3e1c90350d1895600e403950218fda1e840388005052122de0bf9021094a198c45b801100064342652c08b19492f963a08be48e471d043915455814612f2a29c0531dfe0542a28c75d0dea1e0aa27c05308ed51362f78612a89704347cd54498ef61c5287dc6e521f5511e25f85c6a88b0d2c8b354438bd2184aa20d44118f61aec60a54418d621ad460b489f8baa227aa1fc0cf01a21bf2a1ec6a91cc219daa1dc091012e13e2a1cc093012e1732a1bc47d214613caa1ac3e7158946ce06985fd236550ce0b483d0a8631ccc39a812c815f19fc057542f979e507a584d3ef0b992b065848ac087b32e7c1ec542d8e721cc41e7542b8c4e099ca14c29b04a1251e2cd85af128d50960b58438a83b089c0d453bd8e924ef29f4c6710e7932d62e8861098bf084c21c4c51a77e067a623c55d0ac207225e1cc5f178631424cec62727d10f8e65a8c46815f103ca0e80af133a0f8c45e840b284d2676a128a4708162674a13c141044e18440f485c30ae550962d49302a83b103ca0e5423a6fe508651783e1130d4dfe1f4937ea83b5074a0fcb8516d2162c5ca541d9576168c981cab707ca28f255fd303157d506e1c49144a8331b7ca018714a82f1b7c3544bcf979e16342d18b5aa82b4fe496a4b518ed61d9c5a84b458ed21dac5a2541388d6480aa08c6d90d51503e36186b716e150366af8e54a7d7192402993eaa7df025c9f753eba7d64bfaa05c5170bf9502606480d506e9501e1a28300a80b4cc426953f981c64fe2a01c3450696) (ReplayFast.packedGroup 6 0x8e4944927f0fe220fc9054a2786b608cc69583550cc20b5c8c382af22fa346c00d8d17065a3e741848d11058a15fc51342338d8a55f41198d111d8e34746cb81791ef6346416b957d0d8a08cc6888ec71a3a365c0bc8f7b1a32143c082935b1a42127c905883b1efa198c429922b075e0ecc68f8353242949ae1f6843ca45701840b08163229207ac0fd81fd0126347c6948353201a0394693851d2a8e40227bdc3370a1e55ac32783b5052a1fb43f88663107e48ac0b04ec7aafa143c8448d21093e482c41d883d1efa198c79e88531d8e05e47bd8d190682193c1da8297001e05827bdd0891a420b7c0828f7b075e1c927bdc10523e2058c68981eb016a07f40498ff51a52147428b94a71a4a349c381938e9d8f0b7c9354d97820a365c7638f510da6349a6cbc10524aa3484abe80471a2e365c68c82d7010d365e15c95530c9e20f479e9208846734acabe81050336495469082331a4e40bc7638d17010e006416f82d7204e347468c8d97075e554c7bd92888467066c1199217a42e3472abfcd192aae53aa119cd2b0a1e55f4082819b24aa348422084a3090e3df442982030e0a03ec119557d8afe34440828203033605c400c8ec71ea2349c36994ab85be34728ecc4450a0e41342448f3f1a56193c68c82d70afe3444101819b295605c279fd57d0afe34441018105033605c49ff817523b2006468983af06960d5c1a883551d8e3d4468e8d1f1a36346469382b701f608f479f557d8a4a55ee2bd8d2894ef0414030901b01ca34441038a76aab303d403a4fcd866a347a37cc23f24311b4eaac8fcd1941176e252850f115a3f9c24686d31a4a176c37c8d28a42b4854041472585a61c9404147fd867a0ba43fe86d0aaf31474a85557782d60f3aabac31b1f7155ce7738d22aae33c1c20492b6aadf110c9ad8d20a45b0234916556d811a023c68d8d250a26452aab5c2b90582345c6509569aace40bc6935567857e128cab19565900e44daab1c64f0a1e3df47c984890026481aab0c0fb06820b04aafc4a518254d5e2769356a667084c28b80610212452c1ab877f1dc6025c386907ca153141c2808d251a4e025c8064f0b86663dd4908823d1a2e3c2c68d507583fe07dc69485c51a25215643888549fdf34448a88fee8f4f1e9c689489989b607ac44c8d1f03ee07ec6898d110f4f17143d38f898246102c0e448998a3a02d406081eb0efe412c9b584390e061a3435183ed0a6e346c85488508df3140437c889910823df44278489201210fc009844109b63e2469046f9866e1c1407d85010da21b54346876f20ea12247be88530a76180491d8d1303ee07d468f8d1106a60f0c37c507583d610fc77285c51a2607dc0fa8d1f1a220d4c1e1843a9f171dbc2fe4f898a3a025c19b87050a02535c9b985c50d1a344c85e81f703da07d468b8d1f1a2a34447c48d190c9e0ae4368907505213e2603181eb0e0a03ec1a983c301ca041465082cb1f9a3e2ca548d1a8da7111469284411a420044006843f066e1c1407d850100be1ed406387b31fca215c41687c90ff6136c29d860126661b44369864b0c9e1dbc68c955f1a52535c91d85b31a2642f40d88d1707da44fc68d8e61230e0c1c15b8f88aabf03ec38286030a754cce22284411902320c35a9332aabb0b3c80b555b9a3a3f3619b80fb056e12946098d190e0a0b4468b80371f9a01d2aacc3370e0a0adc07d82d705ba346468b864f24123e4c40383648903083c240816f0032128c2538d271d8e3282240c08b041e018c2538ca103363454251849f03da349c6908109205e3c9428b90892296345c15b82d71a3a346c1848d19066603dc7b787e70902200aaabcedd2aab0aec68b55538c9e1104287848eaaa30fec2088f088cbb141407a82cb0e0a425403c46578cba195aaa7cf25244955362b98f192259552e07290fb2142145c38a4b418ece2d024d6c9ad15720f9c5ba4cbd832a32f2aa4d30117693e3e0788f8e9a5f34bc18683091a6534be697830b1b7136965c28a0d02662b2a5a0c7690ed62d02270d5471b4a1384693554789c61374692503f81ea40fc9c7545b8a46516c339802f09354a069408c68aa8b07bc2bf8162aa87140430484a30a75550600e849aaa7f17b4850553d8a2221daa9dc4dd271e1a4c4288843096d523e1d788c482a7014c0a9538f89ba523a9adc0490105477e2888f1aa367112423d51a9907248a40088486a333088c30a4de9844618426c6c1290381288e5168a231491362e35f8741112d35a635f88969a870ff49ed49578766267a4aac6b526b5241e2ad919891f323e4483423181a603241184933926616342cf895c926725542c98956924f33ac39b943891f323e449d8933124e245448ec2e5012e024404a8093013635a46a184b3035a24726c1c46d2875353e47383e7121d16e625986b5271e16e26a6c7370d5932ae06b91b299531d048ef4ca7a352360a4bbcd4d1bd207446c649738ab616ea4b8c1d11a9d25a66648d8a92c732a44b18ca7061232aa4b1c30b061a33624a8c0d501a610ca38fc97312d225c44bb89630e3e2542846c0c92119400604a8093085247b2675c097012a1ab266eccdd0d2633aa66bc8c3200247ca654cca919ae0c4467655398db64b4ca35523788da48dc88753418eba4d02a9bc02d0ac652de2e694b70b8d54d623384c309f1))) (q (ReplayFast.packedGroup 6 0x66c83455b987e206c2adbc1fb00b60ee490d8f811f1a3e4c0078296a4370024005921aab6b0d4cab38d18a3e30cbc1a383491a32347c11e83b9052e1efc8f852d98e0a4b62ad9c7030e0a154469355b183de07c4ad7cd112b5b0f0c68f55ab878605dc9eec12527b9569611d8339057a0a42901d2031a453d0e7a180749fe7043c69395a901ce041c650810b1a2a569468c808d01a2033c7f98d232b560abc15a82b71e360cec68f9387877a0f149c34ff3821634540838ca102fe07bc0468059021e349c07380d1019a129445b858529ce34a43cd87a50f3e21dc42b8f4d067a347c695904b0efe1c0c7f985fcab5700bc068849aab5313fc28095a79a4a11f469155a583de0ce46b5501182f205fc0b78d109f630cc418490111f6142a62c290a8a19707f40fc81f31a22344c68a90cb2b4748ac65055a18f7256841d783c322de3442ad0c6611d4d567e1d783c32b3b47c46884ed58a063b52acdc5cd0bfd56666b58d18ab2f1a3418255959a4a349c07d8d1d21120b7cac9cd2109ea454c52ac4a914a9555615b810920da5552ac8c0472aa94f96429884f1ece4f92ac7c2b71db6020c68b801d2b1a0aec68c558d8cce44f424d558b80c2041c072441f8ede0ebc1f68429083e347a11acd290af608d2ac4c3ed2b0f072c0e042359a52315c02c80e72b0e2d6c2528d27229e043c68a82351a3a07cc692808f22ea551c199938f1a3d561e115806980d2345211ac841046a315c0688b5b094212946908d270892043c76284ed0a961c3468e85b309a61c0c695868d11920cdc68f86d10786193c68c55858c8e1be2aa3c1f1066a21da034c21500d206a2938c6a324193d36046833b1f01315e0b5806302f20ebc27e83bf1942551c62b8d230a0e143c7a68d251a56346404b835501c9315e27e849900c60efc0d492711a4e328432f8d2b0a1614446928d29012e315c86e82ab1a31315eab980690a4e05ac0bc83af0352018c8a78f4c8fd70ccc19c8d1d18ae346a1dfc19b24e2349c3f58d1f077e0f1cac18d230a1e3b1c1ab8d2aab0742b47615547aa8e06a408492711a4d551e8a792718a0213fc2828d2324b73494901cd2b0cbe11f23f5c7eb021206a27a6c0b9018a13f425385070a1e3494695809701ca0d441a58d1b1a3a08f4160828f1e8601e23f5cd1502d205ac0318179075e030c27e91471a46141c286850f1a4a34a4695809701ca0d541a8834b1a32346c68e823d057e3d343f581cb23d6344a8a3cec324e2480ca175079859640cc68e4f899fd2451a369c065298a01c468b8033047e00e40188fe91a4112d625180f9088a017c27f808f00c21b4c68e9581096a21144298f8103d607c40f981ef03da347c6948d111a26550c04984ff0e061c146958ee322821a3425d85b31f124ba2369c0f9088a13fc03081072112454c3698d2924b607c40f781ed1a3e344468980931dc641e469588531efa12243279135271f0f0c68c525ba112348408382df01f2111402f84ff011e496c2448f7d10a63e049c7832f1e8d496e29384b1211213d48a9810705be192c76d808314aa345c00d82bb24b6346277dc21102e11b4e844915301f213fc303853510a63df4aa344b59efa4134abd84ff088a3df42448f9300c212d40f881ef03da347c6888d13012644d41d783c31a32193c15f8ffd1a56346c3bf8ee308064f6a25ad58109fe11147be84890c9603e402f808f10ee1eb43eb880310861b4c68b8efb1db655f406780cd01a2180478085f71a3216cc15f84b50a620d92369d58100be023c27f80f910ee200c7c986d3058a28f2369d581056e0b5c3698d191a56516490883651a3e192c381904aab030cbc1988333066e346c68c8d2b048e0b5ca6951d9857208e4199850100be03ec06885250a3e34a4692808f23b234540f9860710ee3e043eb8f7d2a8e127469092552afb05e410e51d9811e140402f84a323b220f47be8f3d1f020a3c0fe81f9075e34448658d12a457128c02f8d1d01f60b1c01b80750f363d4c9158d19066608e4ab0828f1a560ebc292851f1a5234948ba81fd03f2344489a8d12a457128c68e80fb058e00dc03a87a510ae1e8c405879b106a48ac325927f1a56149428f8d291a4a551e2bd904ca4ff347416380fb066e556c382918706c60c2468d522b89fa03ec7f38d250a3e34ac38285db8bb614ea854c1771a21409689c80d1005e199c24d4f01847e0b3c1574819858a2062763c50d215234a240ccec71a3206247808819065e02dc06080c506620cd419b81631a36347c6958663048e1e84a628ca11f3a349c251904d091a349432586a30a3e0ad49b58429256d3c0641d883f0cc61e94aa2816102c6345400180b500e2289c65048199d8e34640c48819194203cc25394c50f361ee40b081630022030c24348198312206428084a301f6121c0068f69144e345240cc0650312349c7ce80c30a1e141c28681631a56349469487c106aa025c854882b1016206486e8d1f1a2a1084752902507d61d2435e8f009f3b482c7bdcd2105ae3c92763c18906660ed47bd8239251234ac93f87ed0fe23d4c331883f0f3647c40b081631a26004400180b503f607f4049848700e2347c69484a319420d5c8068d269b2f289c68c810526b634841998189057e0ed46cb8d17205e349ca38883b107a198c79e8161001e0a3a6cbc3b50312) (q (ReplayFast.packedGroup 6 0x44e606f94d29ce33bbc0b1415f994207ac11f8d17006e529c7388d1f040a083c10582131a2a34448a48d2901e215f40388f4502bd39c6650823f294e091c68d8249082a44e468a82011a2610147385139848e346c650823f294e345c01b80f100e21e8c405928d2271529e68b82c7227344e468e526781be529c0b59266a94f033406f8f510036534aa39c203032634522f1c57b28e6178c922c86f1075482e0c78d15040645428efcd110406063c68a4f859f0a34728acc58509191e563cd87b92189056e1d780cd01be0ab4a5482b3047e346c68b808d067a45643ca815b194145661d98d1ea04f0adc6509027033544e606680df1f7d41c60f583430a1e40ac2c28d29041a344c8a4808b1ebd40ae9148f69011a003468d848f0c96461a813cca101e2037c11f91ff22fa348c32586611a56143c7228d2100aa191c90c50139f2a344a7bdc31906f1255e10a81551a3e067c4ab4f65822e022c0f583b31ebd3cfe8328d208f2b08141098d1523be34a20adc29d227100861238d1b011a08fc68b829d1a223cfc1a985851a52084c11b864b1eca34ac28780210f2a34940ad8d27229e043c68a8d1d058e3c6a3cac0d10552091c1248353042618b43ca934108751e56354950a8043345c68885851a5208dc01380210036039428b851d1a4e34940ad878f810632820adc44500be00dc7f38795106e056c3c74f658cc200bc84e857f1a453cfe1238d1b047e345c017802700420cf46958d971dc634a42c28d231d4319cc84e4d97867a34ac1988d1d0cc23fca518c20f02ed175e51885d71a4d28c68448d2107920f04819873d01f634541e18d1f2b620ebc07c8d970cce28c424e8d229b2f0b4c1a39013055d28c632586670cc2348c695805f0a0211041a1848910763df44148f810842106c045877107da344c2e18d28945b460c0cdc2c91a2d03a615b852705ae0b5416886611942347468b8037145a348c25295590f361e8c7cb8825101648ac65080e91a3a0d5437f86fb0ede1a3489f8d1b1d4e0ebc0cd8d110786347c19a841d06be0fb41838e608337066c68e4a2d806e198429385230bf228b4690868d095655643cd8f97105e44fc68d921d1a4a138427f8443096d28be16a8d1c945b0d5429186fa944f0b5cac64a2385be3f4a47fc353021203ec68a81ef211a3c94041900d1a42006c6948441055e1614325924502c520668448d2108820ebc1a98ec7020e03ec68a908d030207bc03084b5093a3494244883b0cc6058c0ae85852292529c1ba8d29041a14741b84725876608e415d833f051e1fb47c986631f0200240ae45399ef604241d980fb1a2a105412981ef02aa116c29c9113285a0b5c2eb8d1d066a192468e82c5145a23fc129805f1446292412d832d1eca461c28786611a55175e16b83471fa514e63928d1d058a0b5c5174233876634420cdc57f103103ee082819b1a4608cc2eb8d2b1a3e03ec68e82df05b30d2c7df419b820a066c68c82d72b1a0074041419b820a3b6c68b828b0a72347c19f8a27056e0b7c68e83b128b21fb47c98663102e201c6cb8d2b05b249b468d801d089e0c247aa835f033628c4aca4d97820a3b6c68b8a27056e14e468f94591f26201c3f688170cc60b7c68e83b1051644dc6938d97146328c46884d97820a3b6c68b8a27056e14e468f94591f26201c16f8d1d226e349c28a8203033641c2518cd1f02aa06240fd83cb07d6058c2be8ea10c1a34a2513c5391a3e0a2c082935b010e020c690819b003a564468883cb077228c42548ec31a4d03ee1198a271a56346407d8d970a1a14046948d270e1a3b826cbc10526b634845138d19046634acac08f3f2416365c41e8d111e7a45622ebc2331a56409c68c902b05ba0b7c68b8d1d0bae14648ec8d26a05708cc69583571d8e3cfc8138d19020a4d6c690920b107a3cf48158d1d0666365c6889159a95a066c1d7915920d34a2468b502b86ae3efa813c105204e0b5c041502785ae006c1a982af0cce198469182331a5514e629c85d6a03711f46924a778936111c690490b8cbe34aa1b0d26d1a550b66291810500c202548e583511a3e039480d833f03d6081c1008d111a520ee48a4902b0f8220ac4058f3d2512345c12082d91a3a0afc14a84210836192c3b783ed0dfe0bf4381830706c10b6616c83191e2103ee0828edb1a2e0adca2c8f93100e1fb433187e91ec20b7c68e83b1067e08cc69580fb1a3602541a8890b01c208041018a772b3a344a485c351012a041403094ef1a4e476407240fb8466041476d8d171902320c184913f06c20d7c35880fb2329175e0828edb1a2e018410291cb1a36175c16f8d1d065a0c248138d23046634ac1ab8ec701ca3cfc485502780c204148e58d1b1db6345c2eb82df1a3a0ce411c82b705160814813828f0fd23d8489f90691a561a4c8f7cee71a49175e0308105040a3b6c68b828b26b6020c00b801d01ca0aec1ab8d2b092653aa29cc5391a320b5c333913c8a73146c69285151a4e148427e8061020a08148348d2b0a72347445d908905be5644ac945398682041476d8d1704720a2c02e8d25011e34a469382bf01f61c148f78d2122a6409c14787e90fe23e4c42188571f02492c2eb8538a3df345c11c828b020a49540cd90271a220a3c79e91eea0d30d5c936852300520392813c3af020a34641da8d11204e) (ReplayFast.packedGroup 6 0x347c07a88c68b6315fc06c8d27094614040368d1900ba07ac64180f90c12060c40187c31ece20fc42b885f090e45dc29a95430b62003435d8f81066654ba401c18300da3464aa28f651f0914e6a6187ec81b3036465080fb1a2a01b468c88031a3a0ccc07b85389007037c511453981b232848178d1701f634540368d190a720604688820f041208447e88d1f1a2634a47c9808b1d4a45ca29cc06d1a323edc6948ea51006022c0048d130412082c6888d1f0a720ee480d4fb79f6e08446884fb7841a344c1098d1f00da34641dc8fb720371efc80d4ea58a1a3a94691501b80da346406c8ca1205e41a2401c0d9194240bc68b806d1a3201740f580c70f66198c79e8fd1100634427e8c06d1a32083c68f83b12511200e06c8ca1205e345c0368d1900ba07ac29c914904161c9468f453980da34640f5908e81b301b468c80d91a3e083c10590131a22344c29c866320b514e606c8d1f042634a4809820b040a345407885391a463a94689808b00da346402e81eb0f423f4468b8803018d3a96288850924b5200e0368d1901be0ce4199901a8a73036468f820b1a26022c1028d1501e2084c694820f1a224524809806d1a3207ac06f850d0b0a490491791fd0cc6347419c87a11a363f447e18d1681b301b468c81eb01c2033419f85391a22082410882031a2634a468a808b01e2409406c8d1d0e26200c3eb821d0c021542401c06d1a3201740f5917510ee3494288850d2405036681285391a22080c68a80f10412344c04582111a5201b468c81eb01c2033416080d9043a18042a8806d1a320cfc02e81eb0e061c347528d2b2a7a200a06cd0250a7234441018d1501e20824689808b042234a40368d19067e01740f587d70fba21dc810850d0c9603646915025a3be14e6905806d1a320ee419f81eb204a14e468a80f11ad540960368d190f823cf4161806d1a320ee40f580df2442433c7fe80f31a2e406e68d8d1d1f870c647e15013840a083c68a817f1a213f6612683049f0b0ee468f40d98a12406a036c06d01b2345407d820322a2328206cc0d902da063c036c0d900da28ba7abc0e1019a1542036c06d0e2303dc07982499a2a03ec650406d81b201b4403879f0e2205b616b8ca080db092406c806d02da348c1688d170cce3a9c68d83311fb105b60b68f570f7203640368f651a3e0cd41af82d1060e0cd46508f571082209412481eb01be345c0af83090766346c68882471d4e0bfc108864b0cc21a346948d2b0ee2526a7b2c1eb041e082c1098d11229248fc6944f578f361c440b68ca091ff0cc41848f6e8e23036416a82d11a3a345c07994c48493036416880d91a2e092451745e39a423b346914539840608046888f571a2509260b68ca1006e0ebc03681eb01e601c43cd88250f7209240af8d1e84930814107820b1a2a404c688415f81e60cd4a7d841b060e0c240af416d85ae03620afcd1b07da39820adc4991a4503660ad80d91942178c0b580cd010d03660ad82031a2a063c06c815b040634540788059042234a41048d13041e347c03681eb019a037c038879b0f461e7c7cb880b02be0ab4a548237047e346c68b928d1e9a0b9c68e85110a060c1c1bc8d2b0e22349a0afc15b00da05ac4c340d982b6037c06c80d3006e00e468b8d21047e0abc1568761078205b47c4415b80da34440af8d2b0a72056c1244539819a23fc2f1815f1a56344406680df1eca348c29c864b22753d9606f902513db199c15742499a2201b40f580df1942482c12480f1242a45bc33187a100f201c425380371a4647fc68b415f82be44e24c2c1851941057e066801b0106344465089851942344410a817f0342057a4c2c185049334541028d1f040e34a41008d1301be092415782ad2272192c1d78d2b1eae14441a187c11eca21c40798f84849334541028d1f04024524689806d01c2037c06c80d31902320c11b8249047e091c68b8d1b080a0fc44c2821f13da07643ea876d061e0b9ca6387f6a42b328403680df241615f42bf8d291a460834103945b1a26345469580f123fe056c7ef9071806e345a813c0e1019a494c04145e3819a037c90a406d83d6033406f82b7204e344410782110406347c6948d1520e201b4a5382b324ce181469585110ee24d6c3338d210bc6348aa53c2b720e201b48138d11019a05ac7a880471a2e0b142eb8d1ca0e30adc066817920e232847a880471a2e0b1490b5071a3be409e15b9071204e32840c2806ca0e30adc06680df055a006c83881791ea2482c6505071856e037c156801b019a020c0365027a04e192c15b80cd0cc2199c6958d230a7223fe0bc80868a73143c066935b1a420ebc07d8d1520e2349c8178d1711fe14e468f50718a1e110407c849d20e2122468f883b0416084c331914902f634a2813c2b7019a037c89d406d81be3284036917d033501b6650805903d6033406f864b0cc2199c3328d2b1a46143c0368d11041e082410882031a3e344c6948d1506861dc404580f11c8a1eb43d98d211ec221c436a8703204e0ab4a5482371a360b9c183835d06f23472813c0d901a60aa416483c102da3e2468b406d8cc234ac3338d230a1e3284a53806d1a52081c81354a79942037c156823f0335409e8138d1480db348c2c28d2b0c9607ac1d781630f8620fc8ac848f00da00340088f5f066e0cf468e95751a35))))) (q (q (q (ReplayFast.packedGroup 6 0x32843038a228fd70d04695806d0a321faa813c77d0d421cf2812c7810e621a9a810d21d1a35406e01784969dab07cc76a50138d26346a57ac39315ea4d1245cc05b00ba4e3c688441f8a0a143c2858d271a46349404b88b8843334540738d1d02fe07bc1d7835500da0b2c7b8882b083e08640ae86630f42531468b866122f908660bf81ef0226000c8a4958704313fde19d8d1a802307ec3cf805b04923d3468d879b106a00240088877067e0cd468c8d1d1fee328480982d5230d404e3258673115a348a7fbc2d30cc2461a7e4c1fb00b609240bf8fd11fb61e6c3cf88350f72057400480111f9234aca2d8d230a0222b47a6864b230e346a7edc249095e01ca7e8c1fb00b609240008007000600dc0ae8d170f863d9c8c1883f0c9622b469186731a563f2628283431f013f0e12482c3032a41427dbc3451f853e6e16094689f0b09242938d2509c213fc29a4f659a3208e469192070fe23e4c41f8f652af605e42948d27049234646918239240e1fc442b80fb1a2a53acaa18705211234727b2c50f0682193c0bc805d2aa6123c2468d21001a01247b28d290a52128c6934f6581f634540f98f8101ce03dca5580829e730b7c81787132a9d3b5e1a58f9a945b03ec6508d190586346432580fb1942129c2878195144a53b490487e71a3e345c68d83491f8528963f88f53107e1e6c244800700ed250e25282490a1e0cf44a181ff03fa07cc68f8d111a2a0d24512864b145928961a484a50492143c5128a2d945a0adc60982d51a3128b6085824906fa1c0c2bd86031dae1232512c64f1a320b541e1929a92871294124850f00be0cf404688770f36250c512864f1a32460c68b8037145a01d2512c08d067a143c4a1805f04921ecc79e87b5107e21dc3cd84a500da1e4c4569159000e34440398a2d02f23464a4781749287017c12487b5107e21dc3cd84a500da192c3c988ad22b20adc0038d1100e605e40b88175005600641ca81270592450c68b8325050523fe2e1950e918f461c1578d1b046e0de619e93e285d30924036864b0a72328425288c71a320d1c16a9183230e263415783791a2e346c292851d046e0c1c01b8d2b1a4a0cf434982e90fee1e7c1648074918f14e4650864b0a02092402f806d0c9e34ac292834b0df6412c3468d1f118e3fe40728d1b012608f47a78d12918f0cfc0318d1103f635aa29cc06d01f60b7c68a908d096a349428e8ff52b1634641a5864f1a5514a608485170412348c030806d205e345c2948d1d05be42248468d2101ca3fd4220849f06963464695955528cd14a68178d170212145c1048d2301f6345407b95810a523c9415b82d71a32231c69593330e1a347c2a881f128b2180429c48c781f6345411c80f700c201b490387ed1f261f7440388ff06ca346cad9914b0c02347c0f8821c8a5340bc68b81090a2e0824691806100da348424f85291a4a025c07282c5118e34aca7582d71479231e1ad8d1706a2346c19693c2917748a424345298412348c690849f2b0203ec68a80f706b640bc68b81090a2e018403682c50a5251bc16b8d1b065a0c2451245299a46141c047805f01f6345468c94eb1a564ccc68f81f11e725162104d05d228e07ae00e88bb1a3a560407d8d1501ee113c692808f088e3484228802d00da349c27a84e109fe1824254853512862144427884310ee551c92581ef03da347c2d98d111a2641840bb932127e1036679e91e880db07ac0368d1901b2349c12488c71eca328407d8d15041234a41088213041a344468f8d1322920cfc1dc808b1f0a3d7c2948faa9f0b082469482111a223d942d8cca101f6060c68a42099eca328406c8d27049216c4691806d1a3207ac07080cd0a0608240bc8fc91eaa345c00e849b0c963edc9089216841303646938f65194203ec68a86070a0609240368d1900ba07ac7c28d11041e082468f8d13067e022c7a54f8581b2349c2818f65194216c469180e11f0a082c68f8fdb1fa13e160368d191eca32847c283331a3a3b7468b82391a2616c469180e1076a416c15d87c11e7a0a4c7edc64b09313e16689808b229203646938503049201b468c81eb076a3d7a7b2c8c701b212bc69348c780da346406c8d27118e140c69482131a3e084468883b9040e3454106914904921824a5748c781b2349c1248f651a2a231c68f820f1a2206041098d290c0e082c8a4806d2a523462463c0d91a4e09244638f8519423edc7b28d1500da346402e81eb067e031c3ee8fd11a220844694860728e608727e8c06d1a32036469382491f6e07ac19f85b11a460ee47ae82b7204d3ede2d88d2301c2023c692844f09253e167b28d1501b2349c124806d1a323e1404580010012344c104820b1a22347c0bf9295217d3e167b28d1501b2349c12485b11a4601b468c80e11f0a34ac32f85f91a423edc19f83390666347c68d8d1d0426404ca7b8d2921a213843038fda9f6f03646938249118e01b468c81eb1fed3e1606c8d27049216c4691806d1a3201740f580e124160d047c0879f21a23cfa7b2c0d91a4e09240368d1903d603ec1018205194234449708d1e849303d407c8248944703ec68a48c78c9616c469180e10931217e161878c8b63036469385b11a22080c68a82111a52181c30a84a3100715ec5e845b181b2349c280806d1a3215fc2d88d1501f608041028ca11a26) (ReplayFast.packedGroup 6 0x1b6c2fe47ad82ea0b4c0918d1303ee02f468c805d0116049c0928015018e1eb428084ff1a463494334847c8f5b00b4092812702ea048c68981f70116005405e8d1900ba0b4c0638025003e01b427e80e50f9a34a440487ed0056349c80781091a3a328416083650e061eb469185071a4a1fe432587e724e2346a3fcc6fb0dfe1a7c3bd873c8f9b143469187ad8cd24272169c01f004a01b4073824901ca146469341758246344c05e8d19003e00940368d2b02ea039c12480e51a4e145428b85131a4634a469285b50af60b4a20dc68d241a346a169d179248a23220bacd2b02ea048c689808b002a07dc05e8d1900ba106c3d988711e7a00b43d68d2905a6193c24b8d2285a71dc405e8d19002a00aca4d868d241a346c8f483af05a51eb605e8d1900ba048c689808b002a07dc20d87b31e7a00b484d8d230c9e0ec491e92892ad60b0c68b8d1d0d9f3b74650441b8a1e142cad341759a5602f468c805d024600b4036864b08361d743b0817505a61214346864b1a56344c0fb808b002a1ecc06388710fba1b5c3b88d2929fa05e40fb801f004a01b407285fd0c0208ac10e8d1485a7048c68980bd1a32049400a802b241a346c1d882d28837192c69581231a2607dc20a80bd1a3201740458127024a0054089802d003200ac39e86290c42483468d8405047a0fc420d82e705d60c1c3498d250d9e031c91687c9056e06c414185b31a2e3b9412b8d290f121dc45a446cf805a1216282850f1a4e3b0c691441b8116005408987f91ec21f243d681b10a1e142c2d98d231df23492169c1f7082a017404582e307e247a42028afb0fda3e4c4148f810d9e108a05ec1231a26022c0938125002a02f41d783c902d20f0c39e8d1f03ee0b4c691805f08360a8c33586291a561f3495b850f1a360fc424287b3105640c2242d2b71a36006400f802500da039c12480e51ea2349c2898ca11a4a41e43498a3888370b4c69180bd0786347c1e481231a26049c00f802500da106c073824901ca349c28985190a2e34942e78d2b1a521e242da877117c230f220dc02b055e0b4c691805f0246344c05e83c31a3e07dc092812707921cf41d7808b002a259c69584851a4e14043d9882b03ee005401590310836346c1f686a10e3112160918d13017a0ebc1e18d1f05a6348c01582af12ce34ac15b805f03ee05a40458015003e0094036944b0a32345407281091942063c4da89b1090a120c7984967856e017c0fb808b002a007c012802b00da143c3d9882b101619d4693896701ca453c0878d151a3a3dbc86c830720620fb417e8d1a92cf349c0fb80150a2e3f1c694467585ae3284336c2d52ab50b4e0918d13017a0f0c68f81f7024a049c1e4873d075e022c00a802d0cda427423e849b1a56349427e85150a42349c69485cf0f1209242da877112ce3f1205ec127024a00ac15a80bd1a4602fe33686750e7902f6093812500560ad43358d2b055a048c6898015017e0b5c6508cd7017a07e469485171a4e0b4caad4cd781e628ba511c4bb02db0fb4acb40bd8cd60b5c6508d2b0a1e017c15b808b017a288a05fc02b055a05b4012801f00da03940738127024a00ac15a866b1a56143c02f82ad056e048c689808b002a02f405f8a239eb200dc439c2d11a2d02fe012801f00da03940fc81ed1a5234548a791672ab502f6036817902e902de32d873c802b0cbc05f8d2b0056005405b8661056902de05f8d2b002a19841ca83af017e34ac05e8015016e0cbc01582af056e0b5468e8331066a346c68f86a107860f1439e8d110256344c0b681851fbe206601b917d1a2d02fe05e8015065e00ac36283371a3a02fc86b87c785aa0aba05fc3371a3a0054197802b017e0b4e16a82ac817f02f419e8d1b0d4a0cdc68e83431a3e02fc6918015018a030405b832f022600ac1d7839507860f1439e8d110aca04ac68982d30c960a8c3e38ca11e72206469347c7830a39140ae8d210cc63b1492687a11a4e345c25294e685a70abc8c182b705a6345c6508037030a3f7a05fc0bf1a4a146c83740bf817a005425880bf1a560cdc68e90330d4d02fe0168ea0817b005405f8d2b067a346c95b8343017902fe00a832f022600ac05f85190a46149428f8d271a4634a469287c7056a0ebc25188731a2216140bd8eef209921ce0158015065e1f1c15a812707920f0c68f945d1fed1f361ca8123078617823e3c661002902fe00a832f003e0094015806d01ca02fc1828d1b0662347433086fb06e60aba05fc025065e007c03680e5002a00b400c802b073202fc33582b50df60abc380837308523f3468e466b8cd64fa205fc02d004a007c00c839907da00541978113005601b409385650256344426c8d131a4a02fc32586731a46178466b90431a5117862048f07080902fe15a8701085248348f640159a320cfc19c8d1f1a360fec68c83331a3a01b4012832f002a562c650833f1a3e007c8b58d150fd6349c19c8d1b068234ac06280b7005a00ac182843322060e543bf90270dd234a4093909d1a22517c69140159a320cfc68f832f00da005421c83391a360cfc05ec3fb1a3d00561a08d2b0a3e34942918d23088a1494694801f0fd6349c19c8d1b0666347419f8d1f018a030405f80bd065e044c015876f0dde0bfc182831907da100c68b8d13047216d48f987c70f9a005443980370bc2)) (q (ReplayFast.packedGroup 6 0x304a05ec02d01e602f42498d22817b05b469282e71a5603dc012801f00da03cc07280e702ea347c05e8d1900ba048c689808b024e0054089802d0c9e143c21d8d1503da031c3d9841b1eba43ac7ba87c910e234a44b383af00261a3424786d70bba1dbc93581b082db0b9c69580f7004a007c03680f301ca039c0ba8d1f017a346402e81231a26022c00a81130056142c1dd876f078e348c327843b1a2a07b406387b3083648b43e488711a52346c8f9816d0dad10ee07380fb229e0fce2518c1319410f1e079906e87770eec69182e71a56142c25880f7004a007c03680f301ca039c0ba8d1f017a34640918d13024e0054089802d0936192c1f9959b1a510eee1738d2b017a3464327843c85cf03dc012801f00da03cc07280e702ea347c05e8d1900ba048c689808b024e049400a802d0776120434685e51a4a19a417387cd0e7a1a8421d8d1b075e08f47fe87e91f263d844218f8105d606bc1e342e780da05d41738d1e8cd301b4092812702ea347c24085e51a4a0eec3258669087a348a2f2c69f05ce1cf2240c3bb01e605d468f8127024a195c9b5443d81ee009400f806d01e6039407381751a3e02f468c81231a260054089850707e634a420d81ed1a2a03ec8a784a30f1a328220dc05d01163d743d994a1075e3cf424043f380ba022c0fc8f5d018e0ebc3e4843d07da47ca1ddc0f7004a007c03680f301ca039c0ba8d1f017a346402e81231a26022c0938125002a044c016802b0efa1dfc39e8d2903f20eec69285090b6a031c3d987b50f923cf442391f307da0f1c1828d1b20923ff21e3c68d0c522d2207bc0f3024e049401680f7076f196469140f7804a01b407980bd1a3203dc695956b1a3a562c2e740f7817a346407981751a3e049c092865701ee346c1db86ff0e021c3c38686a31a3a349c69282c1194203ec25a8d14876f0494093802b204e106a07bc02d0246049409380f3004a007c03680e5017a346432b87cd01ce05d468f805d1a26022c00a811305ce1cf41db877f1a5207e406387b50f9221bc42380f71a4a0eee34f8966876f1bfc38782bf1a390b9e3be83c7087503de0fc8c81190611142da91f309760fcc34686950d1e4dac3b790050bc903ce0ba8d1f017a346402e81231a26022c00a8113004a320464180d109fa03cc1738d1b01ee202469183b71a5640b4292851f1a4e34a469281f90b6a128c22280c71f021ed43e48f7d108e47cc1dd904d09760fcc32686510f59202607b82b7017a346407982e71a3613f4068805d0246344c04580150a42146c2918d291a4a34ac0fc85b50f6a211c74e956f0b9f0b0c65040f7817a346407982e71a3613f40ba8d1f0246344c03680f71a46148428d85231a52349469581f90d2640a207bc0f71a4e02f468c80f305ce346c11e84fd00ba048c689808b002a044c6408c830b9e34ac292851f1a5234940fc85b5094611140638f810f6a3dd43e48f7d108e193432891f3209a12ec1f987ad8b021a3c75d45cf847a13f40918d13002a481c32787f1245a20fc0fc83bb1a5211142dbc51d1a4903de07982e71a3613f406881751a3e02f468c81231a2600540128515205a145c6918d2b1a52193c0fc922c81e702f468c81231a26049c12482d31a4e34ac28a85170a26348c69485cf1a4a193c2da80f7194203cc0788d1d1a2a129c5168bdc81ef092469380fb1a2a03dc211cf391a390edeab58d1d0586555c65042e789fa02f468c81231a26005417381f903da34a468a85250a42145c07d8d2b1a46349c650864f0946217a173c4fd01a205d468f80bd1a3201740918d130116005406387b31f021ed43e48f3d10e23df442382e71a560edc28d85131a46349c32783bb0026481c15b956b1a3a108c3468f470da1108e015841b87f60c121ddc4fd094612221dbc1231a26022c00a84fd017a346402e80c70f921ed442382e71a563e047be87b31e7a03440ba8d1f022600640158d25076e0c141f691f31a52148428b8d231a4e193c2228fe70912328424081691ea90ede6928d2b09fa022c00a805d0f6a211c7c08f7d0f6621c43469109076e16d469485210a2e348c693864f088a1b44244852f096d0ede27e802d003212ec25c844309b611e469042e789fa044c01585230a4a147c6918d291a4a16d48f98445144505d605e8d1900ba048c689808b002a044c01581f702ea0b4c3d687c905ce13f429185250a3e1ed46918d291a4a211c2da91f3088a0fc420d84ba85cf05d409381250cae009400f806d01ca1eb43e4817505a6048c68981f7017a34640938125022600b401587cd15f60b9c69288c9241a3b9468d85b32b710b9e016817515f6427469182d30246344c045801503ee02f468c805d024a049c012801f00da03943e687b5108e1ecc3fd87ad10521f24089802b19021114404920d0e02346c3b7877b047a0fc421182e70e7a3d3c0d883bb076e186435b85b690130174036868d097616cc5f0873d0d4220225f0c77b0bfd2bee0ba82d30246344c045801503ee02f468c805d005a04940938025003e01b407287cd0f6a211c3d687c9022600ac6948afb1a4a16d48f983f11a3648343468b49897611143fc4afb9a2623244b3c5c909b1232602e868d0d4620268418d1a8f9b1f34694850d0ff3427469147cd80da427469185011a4e1f342838d248f9b1fe42a3854926e6) (q (ReplayFast.packedGroup 6 0x6c632587c681ef347c1db8d230226017468880f302f61f0c41f8f67018e34640fe858500de344c094805b002a00ac7c68f4d001a346c247834d0c9605d415a8d2b079e1d7c3b88960818f0eec0638d1d076e348c0d88d2b0c9e03dc02e8d1103fa161400a8113078e486c7c640f7876e348c02e8d1102260d141a48d1b1a3e0ee407b817a8363031c68e805d1a2207f41db8d230b0a01bc6898015022601b41a582d302ea20e47c681b102f20ebc1dc8d151a3e042c21981b5045905d60378d13005a00ac046808f1a3605d469241b1818e34741a582d300ba34440fe83b71a46161400a811307e1031e02e8d1103fa0edc6918585002a044c38880c7194203ec68a83051a5606c41f8c181107106c6015808d011e346c69281b10d461c62182c71100ba34440fe83b71a46161400a864f2ad602f20d8c06f1a260edc691805d1a22044c1f684031a3e0ee40bd882721b1031e38880c682eb147c3518305037e1362063c05d1a2200540fe8d6a817b43aca4f848e80df02f40378d2b018e346402e8d1103ea0054012806d06960b4c0ba958b1ad632820bac06f1a56017468881f501160edc691805b002a13f428f85250a321ed46928d291a4e20fc22285850946121a05ec05d1a22031c68c83b51a3a02f40638d19076e348c02e8d11003e009403681751a3e06c427e85011d8e03948a78ca1116a34520d8cd1d0e221a3a0bac0bd0e22031c68c868f076e348c02e8d11003e009403684fd0a0203946938109229e328491a8d14817b1c440378d2b018e346402e8d1103ea0edc6918113005a01b4071835706a2347c68d83b907e202f434781b10a1a141c2d98d291a4a136437885fe80df031c68c805d1a2207d404583b71a460054327850f0b6219a468e871102ea01bc65083b90bca347a334c5b1076e348c0638d190c9e017468883451a3615fc8f845b1876e348c0638d190c9e017468885b1076a0f1a2d8c05d1a22031c68c83b500df0edc691850f00ba34440fa80150116016c3da883f0f663cf40638d190c9e044c7af8f5d052e55ac00982391a3a122468b806f0d9d0f1e1db8d2300ba3444089801f004a01b4073824901ca349c28b85131a52436c69240c78056031c1e387111a3a0d1c3e343c78356031c2d8805d1a220f1c1a98d1f07661a3a1e3c08b00ba34440fa80150356031c2d883b71a46044c01582b5075e0f1a2d8c3b71a460174688801f004a00ac03684fd0a1e14342808d2b1a52349c1aa944b201e0ad40728395021204b4650856504324eba063c1ab076e348c02e801f004a00ac036866906a61a840638d1d0efa0ab41d78395025a15942d884fd0a1e14340728d2b1a521e3e3bf93ae8b63017468881f5011600540898f5f0f7a16c23bec0c71a3a19a41a986a100ba34440fa808b076e348c02d80150cc234ac16b850f05a2328443b8d170f360614a6240c78056031c16a8fa8818f022c02e8d1103ea005433483530d42016c1db8d230efa349c28080c70cc615fcacf477d8cd20d4c16a8fd28d43192c1db8d2300ba3444089801f004a00ac03680e704921c440728d271a3a145c28982d51f5234a469283af21b519a602e81ab286200ac33487111a3a0b547d48395079d19a602e8d111a3e198469580f3076e348c28786688d1f0edc691805d1a2219a604581f5022600541e3c57f1f190eee02e83b51a210ede1db805d1a220f1c1dd45e586920d3c68e8d1b0e220b0491643c78cce0f1a24ac2c31a31121668f914b1a35120602e8d11003e00940368480878f00b41e3849a890341fc0878d1f1fea0ee468c443d8e061c148258d2a887700e4124903f0a6e349426d8ece8837100c68d43c7876e0ebc02e8d110056038c15a83bb876a34621dbd06f0a4234a402e8d1109fa07f428a8d270492044c00a851b1a4a023c7af817901a200647aa8984846708cc03a42e785823e6c119c005051d03de3df91e881e7017411940bd8f9620ac85a405d805a03dc69583b70ff202f407b8d2b069634741aa8d19057e0d5c68f83511a36421405e80f71a560d5468c805d0246344c1ab8d1f06a2346c1f8823d0696347438880f301c6022c00a8113005a1fa47c98f610f8a3e0417581b10a0e1a3417343b781ee34ac09381250cad03de05e80f71a3a0d241a283471a3e346c68c83b70fd20eec32583b123d10eee1db87e9017a03dc68e83471a320d2468f83451a360eec69183b111890eee05e80e309290ede0918d13017a03dc68e83491a3e0d1468d83f1068e346411e80f301c60054089802d1ec21f1417581b10d1a1a4c173c5b309b2349207bc0f71a320b9c65082cb0246344c05e83531a3e0d3468d83f1076e1c443fa8872876f048c68980bd01ee34641a98d1f069a346c1f882e719420494165840514690b9e0918d13017a03dc68c83531a3e0d3468d83f1024a10140678019210e1c443fa8d17059e28d207bc0bd019e006407b82b705821e3a0bac7110c9e4844ab48d1682db1eac7f0864b007229da07bc02d090a017438880f3017a048c689808b024e049400a802d0f663cf407b8d1f01e6048c689808b017a038c01684931a46193c91e40f781c60d3c68d823d240e0eda079c0bd01c6033c0918d13024e049400a802d003e009405a81f903da07dc6948d151a3e3b8c07d916b06a634ac6508d1d1a320b0432c8d23094e) (ReplayFast.packedGroup 6 0x2e67cb8353017a346c34980b91a46199c8ff8d17227e347406cc2d520360aba05ec50b0d8a12c405e8d1d05aa461c86b9570817b091c04a808f00261c4405e8ea7078622e4688887703ea344c063d55122d902f61a98065106a023c036864b0cce196c3328d2300be111443b84892b56344446181ef1a52345425190dd1a4d02e61a98415088a017c420882f106a3e5c285808f119a1a4c05c8711227e21dc68b917d05a23cb432583c30dae123c68881f5272d02e6285882f088a1a4c25b88cd082a210441a8d1d0172192c36b8489091e1b442ee87530a5e1aec38585531e2d02e616a83531f2e45f494d88c71a2e0f0c1838d111fe60dd205ac1c91a25007e0878ed6802b328405c80c3018a007c02e806d002a0d2c807405d8026009c00b8029012e34942838d230cbe480200fc0652b31005668a8ca11a3a005427e806d01ca007c68c805d017a086405a90ef0cc21bfa05ac155016902f6650817f12ad02d627e806d016a17ea02ecd151942007c68c801502aa017494380b5834201be8908c1c80bb01b487786612095007e05c80c3018a35aa00ac35506ae346491a8d1e802701b4012801f005a017468883b71a4601bc68981290256004c27e850f0a1a141c2808d2b1a52349469385c509b2134434f873d0ef63b2491d8d15274a0d541a583570306346468e8d1f0a5248d4650401380de344c02e8d11002a044c00f802500da031c69482d3016a02f469581750a4a03940098d27229e407c0848d151a3a32840bf9248802702d40638d29017a34ac0ba80f305a6017468880150226004c68a81ef07e1004e06c80b5017a34ac0ba80c71a5203cc16980f71a320edc691805d1a22016c00a801f004a03eca2284a3194234748278013107a20fc79e87a505ce055c03c4013876e348c07b8d190946009400f80bd1a56031c69494451a3a036407d8ca1252e192c02e8d11002a016c16980b501e605d4827852500de344c016904d090e349400985c51132134206cc0bd1a5603dc68c80c71a52007c01282b701b2345407d944519420b0468e40d9816a02f46958175018e34a407982d3076e348c02e8d11002a044c00c81ef116e058441c40bd818e34a405a80f305a601bc68983b71a46017468880150226006400f802500da036468e901f1a4e02f415b81651a2a07bc45b8ca12b16041c28e8f511a4a05e4047883882cb02f415b80b5018e34a400f806f1a26036468e901f1a4e0b4c07b8d19002a0edc691864f004a03ec8b3810b0946328428e93f906fa45dc15e8d250e0620f468b88710632404c36840bd816a031c694801f00de344c06c8d1d203e349c1db8d2301ee346432780f305a601746888015017a07bc68a80fb07e503661db8d2301ee346432780c71a5202d407982d300ba344400a801f004a55ac05e81ef1a2a03ec86e8ca12ac2349a05ac2d301ee34641db8d2300ba344400a817b016a06c4695864f2b6e347c1a4834f1a3a346cab595b50fce349c3f8883f22f2554c6928ec51a4102d607182d301ee34640638d29076e348c02e8d11022602d412487111a4e3474240834b068a05946958d1b0f82193c06c41b185a603dc68c805d1a220054089835706a2347c68d81fb0772401a0bdc2d301ee34640638d2900de344c02e8d11002a044c2e28d25011e05ec0d88d2b06ae347c0fd8fea836305ec0378d13018e34a42e28d250b660b4c07b8d19076e348c02e8d11002a193cadb8ffb1a3e1a4c1a78d1a82f7038c16980c71a5201746888113016a09243888d271a3a12041a5834502ca34ac68d87bb108605ea0b0c179010a328207bc0c71a5203dc1a68d1b06aa34ac0468015068e3474388805d1a22016c1a98d1f03f61ed4423817b10ee1f5c3d9882b01c6044c03681611a2a0fc40fd85f70bfe18043b7821d02b210820bdc06f1a260edc69185b30b8a2334692416180ba34441db8d230afe03ec65080f7068e3474388805d1a220d4c68f81fb069a346c04680150226454441c40f7818e34a40378d13025604a402e8d11002a044c00f8025005601b407982d301ee34ac33581750a4a0ad407283af1f1a07ec68f877f03624eba07bc2d301ee031c69480f3076e348c02e8d11022600ac0da8ca1094a05ec325848d107620fc33187a507760ab41d7818502c10eee1db8d23094a017468882b7060b061403c417b836a32841db8d23005605ea169c3b71a4601742bf8d10836b01bc689812b005a006400f802500560b5c15682af0cb636fa0d8c1bf087105ee33682ae81ef031c69480f3076e348c02e8d11003e00940368d2721ba145c68a80e503de0424650817f0afe031c694806f1a260edc691805d1a22005408988390f5e023c2508d251a42171476240f3803e009403680e70492039428b8d26818f00ac0638d1901e60d4c07b83af055a05ec3888a2e82f701bc68985d101e603dc1d7802b018e34641a982b5025604a4335817b1a360234695864b055a017468881fd076e348c2c2805b002a044c00f88390f6a19d441f8d27118634940c08f6b1a2905ee8ea8fa081ef031c68c80f306a6017468881fd076e348c2c2806f1a2604ac0948015022600ac0bd87c3107e03dc7c6808d011e003468d8d25091e100c32592b7056a1a941e2873c81ef00ac38883c703623472079c0c71a3200ac68f80f301ee1c4468e8347078e)))) (q (q (ReplayFast.packedGroup 6 0x1e8a1e3c06701ca00a424d40f385aa0d1c079864b05aa461c68d806d07de34ac1a3898d078e348c0438ca1206612944a18d290a3a1ab46928693010e32848c18d1705aa0b2452c43ef85aa0d1c7df43c7868e03621dfd1c5006e3d0a1b2c17902dd0d8612582ae84130c241b141f3810644f4aa041eb86c2070207dcf331a55021e07d8d1503e6344402d81ef077e349c1248087056e0b7c16b82dd1a3a346468b81812b020ed494487ed1f263cf433187dd100e05741e38365001214ac3d94087877e349c12480fb1a2a07cc68881ef00b6021c68e9581041234ac1f78d230cbe49b423e801d03d634940428d2922ea181c3eb957c87df021c68e958103e634441df8d2701f63454124800d8a0207bc0c184a30afe0fbc00691a88413021c68e9581077e349c12480fb1a2a07cc68881ef00b6141438282091a46060caa1857f27c90fbe0c184a307dd08261df8d270a0a021c68e9581049203ec68a81f31a2207bc02d8181041234a430383c70fbe1f5c4058877226e023400482bf1a363eac68c83af2951021e07d81f3020e068c04343bf8846007c69581f31a2203ec68a8109030214a46948511205e345c0f7805b00c201b43889581077e0fc416b8d19076a4a243928f931a3e55b47c043f18212020c00e8ec2877f5604388801f1a5607cc68880fb1a2a06042948d290a2207bc69183bf0b0a006c02492291a42554c2208d19091e0b5c325902b075e0ac21e3c71104390efe00f8d2b205e345c0848f5501060adc16b8f6483e703ec009806d02e210842278d231a4e0fc425181f31a52185440141f3802601b40bb8171089e349c07d84211a46345425a8d2503e60f1c68e85d71a3242246908107012e09241df85390a3a08ccaab958b065e43aa0f9cd1500da07cc0f687a71a51113e2108d23002601b40bb83bf02f203ec68a902f003e345c69585291a5207cc302857b089e347438882c5043a3d943ed8f7d1f39113e00f8d2b205e345c84485d72afd108607d8d1504123b9c69481f30842451c69344219a4a149c1e38d1d05be42240838d2109ea454cac78a54878f0fc407d82490a4e0f1c6918421041234a430a850301f634540bc821d0fae560449b893510ed1086009806d02e10f1e25183f1078d107e0bc817087e303ec3048d14878f03ec68a84b51a4a004c1f88d2100c201249f782372b02149c036841f1f2605dc1d783c71f3e346220fc2490fb6064c10e43f1893a03ec68a84b51a4a140402f9581049218240c983f1043a34643ed87df0fae0afcab1880b10ee52841b28d2b011a192c381902087e7070468943f181f6345430484b51a4a127429383c687df07bc2bf88ba878f03ec16b809700c2004c1e382c51a2e08fc76d80470062033c042845528ea497c0d143c78c2e295a119c501093a40ea0d8cd231a3206c468b8239078e34ac9038f932ac906c6199805f049213f4068801300da559c695851f0a4a3494694808f088a128c0d887b310ee3e0479e879b1efa121c85483af04663b6c65041b1802601b40f981fd1a2a344407d857b1942413441e883f1e7a1e9403c823302f206c21e3c35b23b2568a1ddc35b1a56147c69285251a52128c222808f046e017c12484fd002601b46408c83051608fc1238d171a360cc418483bb0f663e048bf87fb1efa44fc24384890d2a42a42c185810b0a439468883ef2b590eee865816583fa07fcad7412b80da14840b2834705a604aa0b2c5211a3a126c2578249005e10fc223844f1a42349427f8165056e461c9e58d1b1a561c14a9d4165888e348401c844f1a4a12bc290824900ea40fc3828d2b06aa05921dbc2c91a2e19848c1436187da4362169c10b1a2a063c16982d525350b4e8c18d17006e042c68a810f1a4e016407395b1059201c416a879f230e56a468d8f4d1fe656ba10cc01300da15fc68883c302ed06d616083330e22004c036879f1f2601e4173817922a206c61d7816e82f7111c388853b0e0a0d820bacd1103f63fba0b2c7a510ae1e6c41784ff0bf234848a98039207e110c80484b70e0651846954161894e12b42f141578c461922094c037066e1c4460980751a321e6c0328f9700da0cdc89f8c131a3651bc68c41138cbe17e4936868108a6192207bc3550cc2263200fc01f0a4e03dc8a78109035214643868ca1022634540c781290cbe348c25389aa825306a46508d15031e1a2434082e10c8e348425689aa822734741658d15031e033c388866122fa1bfc37d8d170d1a53143f9879b1d4e20941d795b10432057cad740f79a3a1c3428c806d02ae04a407280951a36044c68c866101ee1bea089c2bf02ae1c3428c81130fce3ff432583b1076a1bec68f8d1101ee425a089c2bf06661c4408941578e220cbc1ab835106aa347c68d8d1907620afc7fe81139f263d4c403879b06be0c2468b902f1942065403c84ad094e3484691844724d9007e3868519021e044c3258f390cc2197c6508d191a46153c16184a7032a007c69084ed1a4a141c2228489144a20fc3f387a51a3601dc7db9070803f00e4220806d032a0b0c91980771a221e6c0318835003e0174244412b85aa2632089c113025301840318ca1034a454447241138e1a4334036801f01ef54cc34040bd868e0ab41e18d11030a02f469182af0c9601b43308d2b083e391412480f39fa6349a05ec34713d9) (q (ReplayFast.packedGroup 6 0xd6c0438ca12ab61c14074800680eb00dc1638309299201d206cc0d91eee348a06cc0b9069a346c04683531a3e0d54695832f00ee1c440438ca100b2143c07b80d91a4a4d5c22484ed1d8a1a34a36847920ea01543d98d170ff644fa06cc0b9069a346c1aa8d2b00ee1c441ad869301b20adc16887f281b302e41a68d1b06aa34ac34980f701ba01dc388835b01b21fcc0b2c6470d0d03de05c834d1a360cbc03b80871942348401c84a101ee04a6388808719420adc16880751a2e1e8c18494d081ef021c6508d21094201dc1658a3c81bb02e41aa8d2b0a1e0d341a98d1f065e038c06a806500ee1c440438ca10c96199432d82a105560a9c06e8d2501ee348401c84410942036487040f785d250449ab40dd9a56143c68d808d06b6021c65084b10d261abc06c8a3314b2128469080dd1a2e0cb41848a2881bb1c440438ca100b2004c02a86471f120a14141838b060e28e420b8f3481b3021c1658ca08173019403b8087194201b406c8d271eda349406e8d23059602e206ec0d91a4e0194036851501ca00a433390a281730364693806500da02e4694851728de039468d801f1a561a4c00f8d2b0a2e01dc0438ca1094e04a443989028173021c65084a70a0e023c06c8d2700ee1c440438ca1003e34ac19b80b90f263f8432588188173021c650801300da05940ff81fd1a3e344405c816f0f3605e403c40d980ee0d6c0438ca101b2348c06e864b0cc234acaad83370e0a03a416580078e22021c650825f0066001c01c8037115a348468b883d0c8e08fc4058283060e0d8a074c7050a02021c65084a50e221e6c3d2883510ae176a06ec0d91a4601dc1ad8087194201b48be8d17006e0b1c12f87a3101649fc06e82af0776263206ec0d91a4601dc1ad917d1a2e021c65082c7006e097c3d1880b24fe34ac38880e90e0603cc06e8d1a81e70cc410440dd80ca01dc1ad8087194201b4915946e81b301dc38880871942199c8ff812b1a2e34a401b82c70a060364695870508450366333806d0a460f1a03bcd1d01ba01dc68c83470cce036203bc08719420b0c07b8d170492346c68e80f30fce3d4c3cd80771a4e021c7e18ca08493092403b8d271a3a03740338087194201b47fc83f1249a146c3818d211a4a00e4255903e81ef01dc6938d1d01ba019c0798087194201b407b424980ee349c68e80dd00ce03cc0438ca100da0adc16d82d51a2e346407bc0f70f363d4cad292091a3634ac2918ff881ef021c6508037095e556203bcd1d01ba019c0798087194201b46408c830a4e007c389851522c234ac7fc8d1b067a03dc68c823d04920adc16d82911a2e1fa43f88f53006e3d84416879b24d234547708d291d4a065403b84ad1a4213b4692869306f21b441879128849301b406e851501ee34640338ff91a3608f4389801f1a5603cc1bb830704921fa47b0837923dd09260438421194103de16a83470cce263206ec0f70e26037468c82d52949037607b871301ba348c0438ca1049234941748d210942348c06e80f70e26092469282e91a42110400f8d2b02320b62174c4ed0a9d092669180f7003e34ac287871301e611141248489106e0b647b082b706fa0ddc1a283071a3608f41bc42d98a1e3e1ca33823d1a2e3edc68d4249810e129c65040f781ba348c0798087194201b46938249094a14041748d251fce3df442980f71a3602547fa8d19077e1c0c38785371a56454c1a082d9249a0af468b40f785c60ba46928d23010e328469384a501ba01b42298d1905aa40cc07b8ff50d5e53a4695445381e6021c6508fe7107a3cf4210c2c30fcd0ba66918d270a02021c65084a504920374079806d012e3fd468c82e9077e108468d43bf81e6021c650806d068a3fe41bd837d00c60c6415b8d111a2e0ed41df44218672217a1f8c3451ef50ba606e806d012e3fd468c8d271a46021c650870f1a560d0416182d9810e3284124955e8233021c2e740dd81e6348c06e93f9060e03cc06e84fd01c6021c65082d91fa60df46958d270e060c6c1928d1b1a2e08ec4a187fd1a521a4c2db40dd81c6037406b8087194201b415b82db05aa345c68c8037023234ac90487f11ea620fc3cd825f1a4e403c2898d291a4a15ec8bc425f894a556208cc087194200dc009806d003e14946938d290492400c25290a9075e0efa079c0871942004c0368c81190603cc68c8421056e0b6c68b803707e2348c32786510c9a34ac00f870f2186349c1838249094a1404174825f2ab234a43cd879d106a3d4c41787e128b245c468f839f0902147c692808f088a41343c585810b0a42a43db872f075e224c08c8ffd08a512063278d2b0696192c03686fb0d1a411418d8d1a87e3192c1f88d2722c23b3423e84f887e3021c650842105b6345c01b82b70c96120427e851b0a46349469583f10887149c25584e1207e110caac86c70f3620bc25b4481810e328421082db1a2e00dc0798d19056e192c03685f91a4212acaac879b1ea6516468f8349078d114e9c985b5097510860798d190c960b64695864f1a4611f42108d2722c23b3427c442188420d1418d8374889f404468a4423895e180c84a95588843092416c8d2b01e634643278d230c9611f469280871942346c1f783f1a77234821f7c6930a4e142c01c84ab09c2110c419953b0c6a1a1212fc2bd047200dcaac825f0fca) (ReplayFast.packedGroup 6 0x3d14a6240d98016344400380871942042c1698d15054605fc0cf82c911b901ce033800900020ebc0058d1103f6001c07380871942036468e810f0216349c68a84ab02fe461403940d980ce022c6898009075e002c68881fb000e021c650801300da03648a78d1502fe05747d687c1039620ac0f540d9875e002c6888087194203643dc818502b903660438ca10f360b2c05a4067875e002c68881fb000e039c0438ca100b221dc7c087d71ece019c05cc00b1a2207ec00380e7010e328402c801300da349c8a7810f1a2a34747ca90d51a2656247c74067801634440fd808719420ebc03387bd1a3901de11f8f8880cf001c0438ca1001634441d7810b05a634541518fc8801f019c43b8f811ebe1e6c7c98003001e434403982971a42129432580698bf2348a033c007021e349c0058d1101ce021c650808d0012346c0ae924d0cc634843d090d080c7002c14583ca803f0b44156400b800e039c06780cb0192021c650801300da05dc0b8817918ae007c69180631a3a002c68c83c307920f0468f833505961b4c3cd87a3104a08d4405835f00ce345c11f8f891a423914325917c80cf0c1c19a8179075e001c06880cf010e3284036830902be346cad8824705fa34541f6822b1f161072005c0631a3a007c691801300da05dc0b88c5702f20ebc00380e701a2021c650805905160b0419980670c9e02e46958d2702221294115822500f206d43cd8f53046a0a3c2fe800b0efe1d7c7c08d1f254a07dc1f9406780c63474199808719420b0400f8d23002601b40bb817118ae001c073878d094a453c034401f802601b40b88007010e007c8a781a8803f004c0368171000e021c00f805d1a39007e00f8d2b010e32842578527002601b40bb817118ae05e41d7800701ce0d6c088822b059601e43d087a5102e215c03386031a523bcc89083eb0b26167c5bb406782f6348432f847d1f09007e031801f1a39018e043801300da05c4003805d821606a200fc087194212bc009806d02e205e400380e70596037403c4007810e328403b80631a46007c69380070a42148c6948d2b01b212bc301865c800f018c69180871942001c68c80fb00ba34440fd8d1f00da019c8a58d1b02521e6c7a990a680bb007c693805d00c6348c0338077000e3464199808719420b04009806d02ee0ebc094879b1ea63ff414782951a360014325809508fa17e40728d251a420d442218d2a8253007c69380631a46021c6508077000e346416080b51e7d03ee00f8d2700ba018c691806700ee001c68c8333010e3284160871100da03ec68d81291a4200e425580b51fc21e6c047800b1ea63494147851b22960ec468f412980c6348c22380631a46124c02e80631a46021c6508077000e346416087110a36349404784970c9605647858d1e81f7007c693805d00c6348c03b80071a320ccc0438ca105821c4402c808d245a3e04325879f016a3484223909d01f502d601c84ab2ab1007e00f80631a4602d432591e281ef07bc68a40b581ee349469580631a461454036806702c204a48a58d1b0d26001c68c823d00ba01dc199808719420b0400987e70fd21fc47b08843105a0bac36883ed0e06153c26d84b90b6606bc05a416181ee349404780631a46145402e806700ee001c68c8333010e3284160871100da058491681590909058603b80071a320ccc38880f71a4a023c0438ca100ba018c6918515058205b4325816082b3017403b80071a320ccc0438ca105821c4402c801300da3dd47ae8005075e0ee47ac83651a2104a668f851500da07fc0f88d291a2a4184770860d1e4617f207bc0632ae503660438195194101760318d2300ba34ac28591ee80bb03dc6948077000e34641998711010e328416080d902ea347c0318d2300ce017477140f780ee001c68c83330e22021c65082c101b205d468f80631a46019c03685030a2214246938d2b1a4a0d5c7b640e98cbe458a06cc01300da05c4009806d18ae05da05cc64f00e9018e0438ca1094e018c6938077000e3464199808719420b043888c1300eb007c695406388fe01dc0038d190666021c65082c10e2201b4ab081b1094a140469580751a3602541a880e500c6344405c88d900b221dc7c08fe1209e1e6c7c9800500f2056414740b983f6036468f4075800e34640438ca100ee0b0419985010e2212943c6864b2ac234ac23f81b1047a01d468f83570172036468890970126025c6898d2503f21114694877f26d606d434687f7108a0bac0d784ba81b30d5c03681f503de344c68a80932472039205cc0071a3208f40468501010e3284252807706660b043888059002601b443b8f81209e1e6c7c98079051e05e40ac80b880eb001c68c823d011a14040438ca1094a01dc19982c10e220164009806d00ea21dc7c0879b1f2601e41478179077202e60b88d1080eb021c65084a500ee001c68c833305821c44009806d03f6344403a828f1ea61e6c20f807880eb001c1d88d18800f01dc0438ca101720cbc1aa8d2b01b2349c07b8d2300ea192c165800680eb021c65080770e2202e419783551a560d3468d80d91a4e03dc69184a500ea345c1ad955b02ca348401c82cb010e03a465040f781b2349c05c834d1a360d54695832f01c601dc3888087194251dc3338d2108fa00e42558d2502520fba074c25f01bb1e8c4059136800f))) (q (ReplayFast.packedGroup 6 0x64c65e40698d864cd2033c6c30136445a031c6b1137d01663638706807300c431882fb006f131c35640338156033c0818f0305fd00860188ea92745007e279801589f2004e08180aa80232f0c3b9400f8e721cc41e6400b86ae45a2003c99f137a10644d2400581f24262001c6f70dfe147c356400180060ebc0078d19001634440008007000a3cac68b8d971a360b54a544005810e00140008011000d000e04380050002001c00180119a3a044419b80748007003c68c80010016344400380cb0192021c650801305a6004468f80031a36365c19e8d171a563cac11f82cd0ce20ef400f40038022347c0078d190006002c68880871942001468a817f000e039c0098247018e344c7ef8033006e345c166831904fd0046003810f1a4e003c68c8003001634440438ca1000a34540bf8001018a030407383431fa234ac038879b002232e2007c003001634440438ca1000a34540bf80010182001c07380cf0196004c03683330fd60d0419f83391a3a349c6958d1f1a360ed47b88f3d001e344c201916d22be072c68b8f910822471430383010c9634a421c86db2095003e0058d11076a000419c8d1b000e0ccc68e8003010e32840028d1502fe039c7ef8039006e34849268d168007021c65084950002021c65080031a3e0cd41a18d1d076e34aa001c001018a021c650800f0006066a002c001018a001c0438ca10216347419983351a32347c002800f058e000c68b40058002001c0858d1d066a347c1988d1b066e34ac1998d190182021c65080051a4600543cd82192b410056003914f010e32840858d1d000a348c252800b1a22039c182400580020cd468f83311a360cdc69583331a32001c0688673270e3aba000c00b1a22001c07380871942000406180050042453a002c001010e01640038111000a349400a9572800b002c68880870a16142400240598002030c0058d11000e039c0438ca1021e349c010d599002a348c0438ca10a0614146948d2b0ce604aa00ac00b1a22001c04385010a1e1434693914f000b34ac00a8d288007001c067823f056e0abc3b080cb0192021c6508013077a3e241658d21017a3472000c007019603240438ca1002600040028d1900060adc00783bd078a0b2c1648d1d1a2e08fc00fc077017a3482007c2b70016344400380e7019e021c65082ad05663cb468b82c71a3a043c08586671a4e34546918021116d000e0058d11010e32840c2800b1a22000c07b800300d21e8c405879b106a3e5c0058d1103fa34a40fa8d130002001468c8067001e34740038013229e007c1de83c500b2348c0358d1700e6018c68d4073800e039c89f80f30d1a1c0c38291411a5501ae003914f0016344406580c9002601dca388d2080b3001c8a7800b1a2207f469481f51a26021c650812b21be02fa00fc007000601a43cd8f97001634440fa8d130002001468c8067001e3474067806d2266346c00f8d1705a23cb200fc23b1f61000e00080051a32019c0058d11000e039c0438ca100b23d6400180371ebe345c1d7801e80cf004c046808b1a36344c031c247018d00160058d110232001468b823900c61e6c7a983b5051d018e0028d17010e328401b81190016344400380e7030a01c2002c0871942002c688818500c6347408c80010016344400380cf010e32840368067000a07d40fe81ef1a2634a468a914f00d21e6c3d28f5310ae01ac69195611a5640dc3bf83af08723ff420d406b800e002c68881ef1a2a453c0fe8d2903ea344c08c800101a2032c06480871942004c03580731a4210ec382890b087901ce02a8447006208dc148864b0bf101ae003800b1a2207bc68a914f010e12bc6504069800e002c68881ef1a2a453c073808720a23282002c0631a3a04640058d11000e039c06880871942016443b8f811eb248bc3cd8f93000a01e414884830c96056a033c00b1a22001c07380871942023404580bb1a36344c92387ee80c7002c688800701ce021c650810b1a2a07bc6b5400f80163444003810b1a2a07bc0878d2701ce03440438ca100b221dc7ac879b007201e469084a520ca348a000c00b1a22001c07380d1010e328402c8d1f03f6000468e810f0216349c68a817f00c634641dc909f001e345a031c00b1a22021c6508007000234740858d1502fe018c68f80e71e56345c01b80671e3601c4004879480cf021c6508f2b1a2e00dc003800b1a22042c68a817f021e349c0fd80e700b20adca548d1b1e9a1e7c7ed400180c6021c6508001058e0b0405a8d17047e3462000c00701ce021c65080590016344468f81fb00023e047c98f6710ee1f5c3cd806301a2019c69080731a320ee49108f5d05ce02e4325806b04be01a2039c063010e328403980371a2e007e11f8007019e007a039c00b1a22347c0fd80871942016400380e700023dca033c087194200e4039400180c6347c0058d11000e032c0438ca10026023404780010012346c69280671a2e0904a3f8d21016a01cc3cd87b9030a431205ac007019e021c65082b705820ab468c4073800e039c0438ca1002601b405a8071229e113a033cd1f010e32840058d11030a021c6508009001634440fd800701ce0ecc06e40639a3e018c68c806700e63484009808d1a36091c0478d25000e032ca3f8d1700120ebc0058d1103f6039c0438ca101b234748a880dd82ba) (q (ReplayFast.packedGroup 6 0x572404c7830bfd13fe280850509fe3a3a29dc5050e0a14ea401c1212509081e30b82070c1d1ff631186a5065d1fee2b7886c8b73187c36385b887e71e1430883f30c1d054e94281530c911fe607084d08fef19ec31192fa8feb01f4115811087cf2ecc4dc83e715911fce2a487148fe31d943b58b548fdf120c4b44129915204a23f6c63105e61aa20bec18502fa32ea3f5cd81031633123f3d23108091f96730828907991f7e2c689d08fbb159409641f385ae289c333802f03e6033c15747cd812a4aa2200c20b080236323e5cbb917f6118460247c99c62358c1858e368f8f18bc31885b68f8b008c87f47c1876a46e23dfc083019e0ab23dec061008a54223ddc7150f0204249e747b98c5e133c35747b78a0a4b623dac5ad17c616544e2436186ca0d823d9c5ad13ba2f642d58c408f5f170c93b85728f5b15ec2be8dcc8f5713dc92c84f28f4f1e9c60586c315511e9e36086bf152d1e9699b8aa90d6e31b23d1c55b035a0bfa3d0d4fd0bed1e7e35d88b28f37186c8e7479585e618c4a1447938ebe17a43c2478d80fa0b823c5c2f304a11df612486768ef34d4439b910e8ee30e5480c472f8db61e02392c74126951c46298870a8e0f16a455b4703820a41b236bc01729c11b4e10281f88da310e41a493188a2b0d5c21c44378a2a10da367cd5311f91a9637690d68d4306b42ac882129710a5e0d68296811f023c1a984808d1f1a3c4fe469984c609bc018468f8d1e283a34aceff02a51a3e20c89fa8d1b37bc11686108d0b4154453467596d219ce1ed8afe8ce3363478781c08cdb4d0c3bc466b93ee26041f38a0c8cd32ae451f8b748ccb19240ab84568cc74b04561465d8cfe2ea232ac67b07ad19463c2820b03f1193e32d83d08c9b52c4a5b463da9222dd2303d0e30659180e75382b506aa51b22fed313077117e68f085c68bcb2ea49618ac28bc7042417045db8e6a1cec7ec45d9a7621d6c59545d7a1fe2e6a2e7cbc318b916de09b8145006116d60b4889087e704341f945b18a1a4562006c0f90019167e0c195448b0703e4aa14581898654da076c0ed299d137e01584de89731d9425c41f7878607da2a9c0472ab914e60cc8ef68a5718b4a6f407f833201fa294c51f24b9078e3b793bc815b078c056417f83b605fa28dc1032a491426014915a8a0f0e549ef45038d664e2a27ec6bf25e11386120945689bf006489244bb8ece4c7225cc74527110c563608314896f353c49f43e38e920f8a25ac62526a510b62f9842c892b0e4c9a2448981fe438a243d2fd173512162e28ee489031ccc949445388a6129c251849f1a11114e22984ad0952342a229ce87095e34120f0c5cd03c213da211c5d90845113e2f890a088871b049d941298d7604a221ec2a904a110eea5f90730ae5108e20c8f6288430a7c15186fa883f4ba42f0441d835a4dea20dcee709e5105e05f8478880744ac9ab90fe87e7146400543f18e82186c35f8245239d0f1e5048543044608ac87d87810f0e1c543af8349078e10ca1f7c04f20710f1e50485430812008ca7984f7009e03fc8fa43c58c36194a1dfc0a509790eee2ae925104850ee66f7854f0c1d0ede39d83910726070458441a18c2e3c940d043b188ea11ec02784f687172ebc95f8ac686f32b2458883db17650d961b28c770d9a31ea1b2c6c90d9631d21b1d39917690d8663c8c7f0d8e31f21afc6b316dd0d362f985cb0b8e082c3998788868f03942f886ef0b96171c85c87330e6e4bd43c491330d5d0d1604d8eb5062d0d0637490d6867f1d7c1e6950d07a10ce612f82c5057e389a19ac4c72a0215940a8805300964722199c61b25ca520c909432f8d5a1a9c1a886fe864322843834285850a34bc698431985f60942187c38507450c161e783d106a60d8217fc4b310ce1a5a175c6c104b621ec406863c85d3186438e91ab0d510b9e01b873722210b6633786ac85a7186c3ab872e859b1acc94540338c4600dc0ab91c904820134190803285671984a4a42a78eba17b43798780852f3c8414ac8cf103a218c9cf83f6852307040e3820d0b8d0a3e68484df1a0d0a2e8d88dd6850b02646978db70622370212fce33059233c2124d0ad092508f600d802b02a108e61a99080846b033c505422581fe02c210cc04f20d508267c191d083f340f43c241f7841e0d4c21941eb88322daa0eac51309a1018e17280628387051c2b9873b0abe15849cd83ac836b1a6440f83f483630e24a0d8ae4835f44140ea419b823a070a0c9c04b265905fe08e8201038502b607f804b015905ee856849682eb15942b18ec082df2f0c633416d805e0bf4181835124c505963ae868682c3131c845415f8c6200da0adc15b02be333c15e8e0682bf0b1c15c8ccc82b7381466582c11c0505660158019050502160238084825717d41098f22825314c438341198d66463a07dc6db0f0503de0b5839125c503ce36f907681bb11bc2bb40d98712050c1d640cb880e10e2063c5270c29030e2979194817f00b400e814e80cb025c0328355267502f604b851d22c902ee76294d70c1d02e605c89c1139902e62cf89ca816b02d46d9818519a502d60c78181198d023e399873b079d02369a3861f0ca9021e06f82ae80f318a4311868080ef321464392e680eb1ad42598e4d234101ce88494cd0d4d01c6a9f952101c901b6032807680d7) (ReplayFast.packedGroup 6 0x140439e4129887e4484094846526dd1406060866e825310fc19b8145025213fe060855d0bd237bca4c84eb262615c487f860f203a1cc420184ed0a9e0beca354129818210fc8cf84ff0f8e157419b81290b9a0ffc356412981820cdc21f919f028e13fc3e381450aba12c426384cf0b6e0e649a082fb0e7a51ac354875f0d8a3b4c3448bbf08b62da41bc8ac1292204a444e44ff8ece2d92275c0c10bd246941f9848a891f08aca21448d8dd243ca245c5e90f0111962038336888b0304132939b0c5e2062220c4cd068d10fe3b48b5c868718bca44433d8f6a1eca19bc76b16590cc637491d4859f17a4308428f8ed23af2119c4670ae1086e08d817083fb4f740b841fb851e32b20fac4a11ca107ce30f92d083e31f046da8dba83231ad48d141838ba610720adc15b29ca06440c194e3057233020f7c2bd1b79061e4b18187050907a637d878083a716cc268415d8e7615da08bd0c703d104562be8dd281f31afc30d933e81cf186c8c840c5857e3362060c92d1246165c49e40598d62016204fc6290dd24bba04ec55d1d55022e22f809b0a5a13aa044c6a70d5a0d44a6d4085820a4d6c2bc40618d7646d202fc42901f500fe01f8ca680b7024c963403f92ee074c0e68d3e800b07cc02382cf0106033c7808661000900ee55b8a3d07ca2da2006cbcf172a00262c58b84800b08fc02382cf0f7e020c0678f010ec2192c04281790212039c06880cd01923b74381804300c2196c0609585067a001402f800909461404006803b007e37146d68d350e0a182404485830daa3b54427876f1bb6551c2ff8dcb077a206201fc4a30466027c7be8d331a5a214c304853a807734f404f8ddc801b140425183af001a15fc0fe848d1efa214c01d8535007e07d201dc6010076356c04f8e18807f14ec29a8e0909c63542004c7610c9605e41d780e7001236c470b8d591c4615fc220849f0112143c0fe8827194a388441d8df32a1e03142e140098ec2192c0bc83af01ce0344066803f0012031402d857f0b3e1f0c41f808b0a1e38347b4408b9d16127c245405b8c96379c69d8dd90112127c41581f103da374447f8da880131854004857b0a1a2f444ad849f1ed2376201fc3af0c02181401d80099bca3a646be857f0a1e02247b44005808e0b3c0419585021203440668703000a387400486010c0a3a4401dc5f7225629d2004c2cf008e020c08480051d261c0c70e80cf1e02021411f87bf067a377c32d876102f20ebc07380d1019a0024288850b1d223a341a188090b8a3eac08b8dfc8013011c1678083067a04240028ddf0e0638740f780431af2022402d80c101ce0452002c047059e020c11f87bf067a010c76e958501820ebc08480e70e06001469b8d571af635b46bb805b03de1824a5984a90a76214c4278f6710ee00240ae4005808e0b3c0418085067a3b74ac280c102121c0c0028dd50952138c6d78de100760224304803f0e0a1edc38a894c807f05e46e38e6f0332138c10d8d9a8077001402382cf047e3b7404180cf1e02486433c803f03e200ec3828dc7255a39aa01fc2cf008e020c0678f0100c2032411f87bf0cb61d8408480d1019a1c0c19b8dae8077001402382cf0086020cac2810903e200ec6ea92ad1cf100ee25484e309f62eea002c089008e0b3c11f87bf010a3b7404180cf1e021d84030865b2b0a03040bc83af01ce1c0c02d8155000a387c7058e150a0a1c1425484e3007e14dc7f2808b10a207ec6f887a91c1e02741de950f039603e40d1400580b6022402382cf008608fc3df80850106033c78087610cb656140608179075e039c38181ef0c1200ec19888351d12368c01f811f295e343c08b87d90fae38043d48877000a027427f881d1d290cc616780470106039c060860903de016c0448505022b21dc3eb8d0e807707bc044811500763d7c28285de813f08cc19888370c6a1ea480b8307013d0cc6271803f093a1104119883108c9030676e80c10b0a0c7c1984343847e011c16787bf0106033c78087610e06021495683bd0f7a068a062c0d1019a03241c888190e7a3aa453a8615275e10a440440c1818a154c06083319f76101c73040c1a8da0302062c31f059e011c04180cf1e02546c060c2cf008e020c0678f010cb608fc3df87610c9602140bc810901a2032476e80610182031419e8dc30662372219ec2cf008e020c0678f010cb608fc3df87610212034406680c90e06018419bd2ad0782206439e88091d52058e30a8a74818b3b741a1833d066e37049568e548183031406083af0afe058c3e1883f091e123421f844509464f4440c84d91d2e0cf473345858b0a39dc19e8e568b0b0cc419b8e6483fb07f42c28e710b6120ee0f781fb1c211ef604b873d08aa1ef241cc5c10a3a449a41ac1f5001a177e74484e31af507d670d84e31ab903e604985df1032066a045c50500b6022c0fa81170f6e3d7c07c8e0a906706b49cb40cb81a6032a38bc6c90e2d1b5629d88550a0a0cdc38286d489173a4c2458e8a905f2e545da85dd173520b63a08743186120ae22088268afb15f42bf8e8090532c145ca83df1485209e02f850f1efd20963b08820825b0714096482187120f3a40fc55b16f120760e591ea90331cf440bc5650ac600c2406cb0b17520f7c524480b93de27ec1ef8a0c851746c41458d3909c6378a0aec1ef0306)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x142600e85088c571cdc3158a27939615ca4c4c5970b5e26224e5c14d139528965078a238ae615c423385b6941f157c41b85b708de15e2505c62d0e6e18ac4fec5b70ae50866279821909ed27de11181a693db53e42b949c19e22185a2c3c55d1381071e08e81c682ab11fc0aa858693a31dac5f249cd8456002a1a2c6c30689272e09d803083631d8415189c5130a06c24e2c3952865270e0db87dc8de71bd437980e49383494482049bf902e06c24d2c1690061261613980d8913f2bfc1ef8a3c8bab04740a842958832227c2ea81ad052925de46e8b6892c31b0455248dd91ba137457f83df124a28f40e18bce92af133c35348cd8baa3d8a342c1ad0d09219e0a391208f530b8c17447a18dd61bb407241eb95fe07ac59645bb85ca16ea126c24d060501de04d80768ce7475c4668f228cdf17dc0fc46098db61d74314860929e118160d6855b0d3916ee259855b035a3c4c2de41cb96d2072c4ab89ab0b7622f22e1c521049116ee49285c3080e2adc2c2875f0ce5161616985848b3f40042c2d3a900e10b4e2f78de88397255c2e1858503962d844d582d30d821acc35f8a7d16ca2d5c33788bc85a722f455b8b2d070a1cfc094811716b62804481874d16ba06b42ad87a916c6186c169889b1046137443283f70ebe466c2dd412ba3ae04ac3d043bf8bda0efa0e5c8bd12ae170c2c2840d0c0a072c5b08925165a26ac53e8147224215cc2bc81c316ba1554399845b147a06b42cf825716ca1c147588b568d3f229c1d6469d90ce1a722cfc6db0f821a7c1a1c0fb0f02167c1a1495b8dd218a41a0875d0c11232e465878291ff21e444693928b872d845b48b670d721d042e1812912b62adc1ed8aff0ebe0e4421488ff01ee0f3c0b488bd08520e443af84eb0f0a47e43f386c50f9a465411592a289ff44840a284fe92b7101c2e1c8bd16c2256c5b386b90e822cb42e18a010b0a04a44818b5b16ba156c0d6841d1166174440d8935156e1374a31875f26c1256e4d5895796d2166c5ad494da226094c4a1c579127b116c774492d925a444a49bc5d1121524d60a385730af21cec22d9325075924b61398265124720dc2b9490b87e61e02481c55d224252642f4930691ff101c60848e5828e444a46ed3fd16d1236606e8030919b084c9ae843291930d9c1b680e4918f530430948b9819e3b7a271c787040a42c226ec8b916d10a2e06880e1045907ee145818503f632cc26e84e3196107269f881c9118b17bc3c245c38816170a305c5d30c1506e626381b891872f9c4e1859b17a522ee217945091732bfc1ed8ab68b87170c45e48b7a3ce43fa3beceb905121e222e1c585022e103c9b744f18e6e1cec3be4117a84e3c640a082270af2185c308804f09e2170c08b48b5820202c22bac3fb0685030606085748f9b03043e6405b8182016a40cc0c11031205e060881687e703041f947c781821f1a34cc0c10d3116de06085b68b6b03042da43b781820eda1e3c0c1078d2126060884885b3030416c41c38182070a0bac0c102e902f606080bc915b030493941e78182079a0d8c0c1036101c6060807081e7030407948a981823db2453c0c11f112286060947e8017030400540218182008244ec0c12a9522660608dbe91230304880487781825372439c0c11ed521c606090fa843f030410f486f81824fba09cc0c10271218e06090fc8b4303042d0485f81824e9242bc0c127a12156060939a873303041cc4853818249d2428c0c12395213e0608ff88a13030428448478182459a422c0c122950dc60608370908703048744841818243e241fc0c121dd20f60608ee290770304807483981823b02072c0c101c900c60608030906f030475447c38db60bd43e1483585b61c523e1c3430f0116163e18b5888831614356434d8bd2441a1a3c5e92932306c2e5416181821b6c83384c702c21104418834d05de0dc478a834690631b6c2638161196e093c398882b869e03ea413c75f09d5207694793390161110606080e301a2038422047d98db63f3c3c087330e621d7c2e4913328d51f5e060875f0f0a10c487e47c396d216345ad47c18db617a4245850b1f9e1ccc3af946b226652623dfc61b0eae4eb23ded0b90b951ede17292bc8f6b17a427583b90e664c4a1dfc0c1234e150c2f783710e2a1b6c1df90fa8f671cd439c838d01f63c24a3547a9a6561072382c54313ea185c25e80ff20721eac00e8ee48d3f03048d385430db6498c38a869f0bde17b424988490d0e059436ac62928791a7e36d86131f9e1e043af914c8cdf150c36d871506de1a1c31495388c133b9ca1e4605881e28022fed0f7276d177e51e83e9135516c6060953f21de4bda2cfc34f049e15f4a654343a1160d0ca3545858afa1cf22c1c02b271915f63999127107242422a9c6290dd21aba29dc61b263d14de0998153000100e6233846f0071143e23991e50aed143605991bb009615da282c0b3237601340ab443f898e00dc3558629209504a6094876516d50cde263803729b2172a094c76716ca04a421f83370a1e188c286850514e91436094843f0a1a29d229acbcb27562f9a287c1290a1e29d2288c0c1102e5204018450f887e0cdc2f483310a161414340450d8bd213ac39991070bf9142e2f487370e62171c34f848a8a0b17a436d878707f651aa01cc0c108f244440df803888cb) (ReplayFast.packedGroup 6 0x2a6e59e82e5153534ae1728a9c859b1d04166494788ba4702476c40d15c123a64a388ed0b2e23a2081c103246d34a62a183bf0c25040e6c1846d28264c3402680c12a6202ac068810309b23c124ebc61f0d9a2d7c2bd86528b5f16bc2cb89d69a4f23143af91a7194201c2692c8c50ebe348c2f4848b0f7a147c2698347005a0702691c4290f2534863af848a8bfb21ec44785fd23a1123e46282a71176217c24780e49a3f150c25e89f49a2f15745fc84490b992c3e1c8858110ad267e8a288ad11311d363a5874d171d06cea0283470b8e1ccc0d9491389fe240a46ecf2f01561d3e2a286168ad32f3c587874f133e15a468b8147146a23742cb89129a2f1d3c68b8b049a3b360c91b910f026e05144484c2b84ea448c88c4b0f8e9e3a8a0aec15d075924ee6c1814718551d3e3a78b0f178e1d3c49d899f03864b5a68dc63b0e5215b2587c74f161d137644185a309b9342e8868f2f170d308e3108d0a9793308c2cb8bc89a33089c8864ccb8b2e25da5eac8490e291d3e5ea874f1a322f3c4cf8867028e10342b994130af21cec2b0846d1a3620e41d64c3d8eba2df6200873c95db360ca988a0f26a128d62bc8d13010a30f248acb7d0b1a2e323a7c74f179d207e9da881e8e9f34643a7899f0e7e051c2b985790aaa116c2068aed122a0e1c66589390386203248ac407146a24540e14d1b880e23e268cc3db157a345e2cb84dc9a2715cc0d481a50ac2088c0bb4ccb8ece18747a04c2b88da2f345a68ccb0aed2f5620783db17aa2af25fcc55d230249e24cfcbf91856267a623c45b0e4930ae2d793fc97f30f844d5c9b113552e0e5fc853118552d2623585a0965f2d240a8406395022e0c5bf8063165d309e299805898371ad45b94bdb906e0bc490740618d8e01825e6d10f1b06306c91b498f880e263a1dfc5e9077d17663a685d888031cd42004b878a8613ea3fdc44b0ff5137e01684de905b1cfc4164b4d8abe4e8a58cc129272910763b5841c8a471d9c87a41af8ed606ba1dbc395076d0236366808c8227148c089427f848209fa17fc6b505fd04663b3811895cb311caa644e78d86139a43bd53310ed07ce3ab81f294ef1ccc27849d98b5e165c4ec49df94b2134c070912d15c918ae206862a88031cec2009498938f118422f89c69373038453b49a78eba269a315c67b0c55265639e8fe90ade513a4b6c4790af124d639d85610abe21541d640a7814e015a3efd3c1170d18ae33e8a79132a18ac5e7840703862d3449a896c8c5726543ef89b907121d8415183cd07a2083ca83862d02e2009431549b9932a26e24d3c8ad14ad26566898995134e0e243b082a3079a0f4410789df080e444c7d9819905c1277e4c28761054627141c483cd019622b41e8820f10aa42b420389de8197035406549df8a2a19da4d1c9a317b616345e649a7932a344c20383890ec20a8c1e683d1041e3ecc9ed843901c60d5c4d384f1075634524d3d1131eb60b824cac977163226524d1c5970b46309a4cacd13080e25dc53c85970b5e277c4d389a3132a275c4ec838708320b94364861d036934562b98c209a27344c0e58b198b2e3452489c91303862c6268acbcf1262070a5bbc73b27462dda689c9b1039519462ae85e90ca252624d8c5970b5e26c25bbc38d139603742d0481f903e2dda369c5e928861b4c3c24d1196a2240c5a04d0f8abe272a4edc29d13b5342e3ae88189a13157c41c4d0782e6525c2b085729a0b156c2ee841c99b300b426949db85e209423efc7df1846169c4ed4cd78eba13aa0dec1bd0b99334e04d81ad1a9525c66c28d4112e237aa58ec74b1639333e2c68b8e961b2c341ed8ac4974b0a7490749a187c227ea4bfc97f13412bb61af8aed174928d61ef8a348c7f1ca431f4ccd848a455258ec74d0e9e2c72098c09b026117e639885f89997158441c43f9870e0b940d683f8962306ac0eb49b993722c42200c5e9080126e61f089b8998f4ebc309440188021e1265ed0b7119d072630b8ff10c2104c60988000836707240d985e903f12d363b58767169916ee1c385ba9977033c9e749cf8b5e168c4e74cb9880e10d2659c23f055d04e62358138996332843af88c500e117e639b85e90bf2122a656c4312aed329ea36905f0dde1342652c11f02a127be4f78a35035a29121eac75f11960f543c14a85a81e29fc35a8a8487ab0d541ea4ca1885e1b9c8fc4bfb88d62fea643c8370ae132162b08c76990704d44484c3f987e2d7a640c8170b8d31de13b82670061315e41b89fc987f4d1c2e894bc987b06a479286169837189431389ca97a31cc439c8737060a046c0b880df041e2f42609c9c5107130161e081a497f718842398a3897cb14943074be18446067a5eed18727961aa25e9c6dd23f52f4631382af001d2eee0b584270795068e0d181a500fa4aca5dcd37300452de69c08f1c96df13ec5b5c5470a7e03925a4cf0d023d23163af8431118926d6a1a89b4822f102c08b4b0b8d6a12cc61f4b09a24249e4a7a90c928f6069a57fc02f003a0a0a57dd3ff07952b9693c851d14b12b0e8de83ca9573093c3554aa58346069c0228eca94ef447ca5d927894b31574a804a57906e1cf252ac0cd270528fe2ae873c92ab06b44aa4a39906e2262519c16b079528be21780e4945b05642b34425884a109c0724a298ac61594269947b0b95)) (q (ReplayFast.packedGroup 6 0x2f8e2d78ba88227116c5ac8112937326e459482e0822718a421a85710e661574a9686eb02260ee425194c10bfd2d66aa48b970b36001a54dc62920f620dc32b86a91cc20bf4a0080cf278d29e653c8b511dd12a465a382e5155127fe5a88ccd13f5248623d873102d912a65f189210951260e13a8680924329d456d891b84e609941d589228953103c2068be304ea12a41d5826504e62a7c2068407060615a45488435081e25dcaa48a9b0d9e20dc06084d708f252c4148891b124112a62068be304ea2a442078a9f0a9609cc13283ab04a6101c21a8d851aa6362462089ff095222bc43e898319a22d846068b5893072ae431789829b13063c2bb4d5388f252c4437862f1aa5361613a827304ca0eac203907b0c5229d406094b110de1ab43528efc97071e5c7f68f55165213dc06680d114aa119c2b7912d12cd2ca63cb8fed09f52c9e5e6868093734c8c1bd810f09f512a63a08b831651128e2548e7b094639e2254c49f095239fa26bc4d7293a26e49584a9b95362c9a6c0c67b02ae180c4a08c2d009235f6a0182e09af7180c4a08d7780f60b825f1cd77075a1cec2b98a748a5b14b45f14d7794ea35ce0a382be93a7038c068894b06f6091c17047eb93ce27244f284fd13a505f60be87ea9ad73fb466343e187c22c026b1ce591c720c346b8497d9fda185a37ec6fd012a10d44bc890d123e25f44bd9549226135762308c3496972d2c5aa44a59d063a142528d029a571c9463a4c35986a34ac59f4d5b8a66318a6acc27502ad05b60b68bc29aa70cbc0718c2c9aa3033c06886fe9a9f1fc47748ba89a9718bc69c4d4186960dea69fc54d1faa34f603e81a899a30b742504b9799a22e5a699c2dd08a5334658284191661331603e8c998456069a64bc7651fb932362c58c30981b1904606915708c61f2a620c7df03d51a4e5a28c6d18e21ac43494a738d721afc60b4a19943229cc6184a7f8d821afc53f49fb8ad255244fd47dfaa92168c3ef4bed835a28525c1c7431706325a59dc7311a712c863a088af10fa3ba48978bec93f72d1c5908c6d070e27ea58aca1914f744bc8aa8c7493ff1d943b58c8d13fe2cec04d8a7a953711d42a58e9b1cf6396c6998a1914e62a6a4a4c6ad12921a9a539c45d08c2302a50cc45f08c22ff24fdcb471bda2aa24d4ce9b17c525060ab886f011124860b785f5193237e46cf8d7303a2285c510930f1431246e5a68ce7296e132495846cf84621b3a48cc9e7135227a44cc913113d5085e10b8ba291ef037c0668c40831f1cdc6758836816b10d48cf80b4830306040c748f194e62c544fd8b010eca019a0fdc1fb16e923862b484350c0a55240c4c189032a33122fdc6ad0d4a0bf20c2c5ff0c2502d66c880d701a608bc2fd88e1030a02d44a0891b12322482470c8e111e223dc47188db052a23ba24ed1e714b106064d08181093a37dc6b841819c1e06046e6418f9ba206047084185830a063c0c08cc4830b36ac0c28cd09a771d0498d4ab98936427423e80e3157134e69ec86a69a0321bc9ec807299cf00b46044cab81be03341bd4ca39a8a26024d0c9a1141931fe06f80cd05fa504435482b521860b82620c37b2a45278633086a8930712649f38ce68c0b279c4c189dd13c226a44f289c90c0a2662606c641225e118c6064c37899e29625a1c7690ed62d0a617c581195600c2499c93312b225ac2c4895e985b0bf44a547a3942a30a459f8bfd0f463092604c4cf296d2f0e26286ac96531d043a18c2e954f30b42e44a95988227a2548ca950d7a1aec35c8a90952b2a5455386c318112a5635f86c115291a4e3498c728b9f1af43608c7082df2f0c0b785cf0ba6313a593cab118f62d4c5948c37236e31fa27ad12916a62ca4a8e8c7e81ff03fc27a46939436314c5a3868516410876349821c93c7278c593452d9d36305c2968c648957145c2a740db8136036a01fc03f1945128669c8d01094212ac73f4d399cf633f42528e78900b25a465184a11a8e000440281cf1b1133be8fd832e932312ac2528e6e900b364c2508d948f93258c3e484ab094a39bc72f88051c791f264b18cf919de20143e445a59322169269bc35901c9169654e85a5133134c63108bd097e70c041284be397e62ef42988be29a5f03443d549718db21b5215ec6270c9105fe0bf819b2982185a01fc03f057a25c21a2c2570689340667f849d1a0133ce33082e099cf3b9c6734c599dce458c88442b3a9520acca3649e3968231f46368a1d169e34bc62c433d81aa32ca15fc9e3067907d60fa82bf1a6233d467c849d19e534be3a086849313262469749e38b5a278a69ac15710de417a673d1630d5d252e00186a88cbf3b9c32f910892930d4417e49458d521aac04b8500922f014c652490980a611ea47dc94b128a245c48488fb123a2522075c0eb1e951a4e15f82c30d25087610e82cb19cd11668b184589a6730d422e8c1499c72f1c62492cd186907d60fa8ce299f700b400e815099ef124c2294ced81c62022674c2cb05920b0c7124ce399d2338c24e8ce48d2733dc67d869319d934c616181f583ea12ac2528e4e83eb07d47294ce79c8239247234cdd99e6127467a421d99ba339a078c0f1043934be4c5859914cd31064ee89eb0bb21b2419049e393c616ae2d5859113b9278e4f18599188134b6a4994b50f092cf652f84b314d1) (q (ReplayFast.packedGroup 6 0x3242d083ac816b101c0af840f016a1bf2089c00702be000c33f86d70dfa11d2003c0030cfe05cc0af82470006101c21a840d081e25dc60e80070226150ca79847d0945044e4bb8007183a06243cb8977086a0b7416f81131ae238e473483110b49044e0898976831325dc00384350082062423e8437093600bc6a5856903160c0c129823a831322d494780b30e2a128400e909c82e715e40afc40f02e6000c33f81fb057e14ac0018247075605cc33f82bf074e1034207840712ee014c21a800704c2009c82985430c2e23744fa81cf09ee3d2411a828b108e17440c4871513024f4c351815f053a0a5c4cc429d92c6357c2578e5a852f263c4cd8297132d098609d80530ec63fa423c91a7006107ee67d890881cf22c40738d2a82e7098414e8407000625dc130840f02e608f467d8247086a1f7c20383ab0cfe25dc206840f054215a418182db06b2128484e94370e2a22d40c481fa86b3150c2a48189016207ea16dc11b1e92424c30842a195720102130cc1d02e704ec15f8173048e101c20780030cfe053421a840d054215a4aa482611a1644ac0c4860485430afc14e8247080e25dc21a840d16b215c4020855f157109867f682df27ae3d52123c67d0005062e50c818b0fd508ee5c38a1903f6062e67e818b1b3907ee4cc89e51392117c6b141cf840e08b430b418182ba15dc1328273031d059ea01837a81eb053464340ed9db20b82001c00312ed01e621b849880830f84256403da0d6248423a4003800609d40fd4007972e16640034035a7aa4a42001c03d0952101c21a840d081e0e7415b8167000615a40c086f706c2552471d86810c6a01e41d68da10e761cd4020824d1cba08ec13087e30fc2201c3ce80350f2e0b7c6ba80ed1cd900d637b836119362b845a88d03031600d493080f509e906562398b4880f31bdc3408361081a2b84207840700a601e40ca87971de235d4709861124ee37ec0e78a0c832b1bdc1b08d03032a091c76684a71d05091e2528447093634bc23b419588fa4d5c252407980a60e9c0e1813b0ade14ac448873d1a060654257874713d20c844f54003881a101c0fd862300060eb439d8735071a0e3c6c0400383f6188c01e84a9081a101c001910920be0cbc6a88d411cc2146429282e11de2184a001c053074e07ec03c803d09521034203844908ee13b432586230542000c354824705ee0b8476c8616800714a4001829904a10a8631186031afa30b20fdc03d0d0101e601e80790d0233ac239846b0b420eb42b793c482cf00f42038435081a07ec0b385690dee0d84aa48e7d0d0219245df86250606397461a845d093e3a0ca1b8b7483f700f4203840d02ba053409d816703021a040bec8910c91059e01e8d590d0100f64bb803d0ad21034570840f080e05f4129827504e61c5c41681fb02ce116c23d858113fe278a0b3c407081e103401e817d04a609d438b81fb04e6059c00f41fb905a15a450c8a7913f5059e0be8407007a15a4aa4843511c240bc0be8265080e1034254803d030209cc207825304ea1c5c25881fb102e10d42b4954911c2144c9fb83a5075623c41da85810a8a215415082db0cae0d640b3885e83f720b42b48ae113c61a4c0fd8d5d257923c638b8c2091c33b9c6684717880e00f42068181123605f237ec9350ae507ee2b4954914f231b4638871718e506062b480d501ae1bf20bec00d0cf600f4254840f080e06040fd817d0a561fa61d6873b0ae514ae0a3829d9de225f20bec4070ad2552421a840d081e0a741d68d130e760e3ca5b817302fa181447a8b76853b101c2b49549081a2b8421a840f029a051ca4b8a5911c223740c484f70a4e14aa0fdc67b012e4d5c224829d03f6192e7788616853b025c1d68b7709ad07ee0e189cb040e185c14e90af05c1060633d803d0952103c203818102ba05340a38a5903f63d547788d6a83f7101c2b49549081a2b8421a840f029a051ca4b8a5903f6149c0c4852a83f715a427980b303f618120c0c4a9080e00f42b49549081a2b8421a840f012e3b9c0e1864b03021a9649a85768303528c3cb8ee70ad2552421a814d16523bc47f68f550c2650fc955927703022462325c4a10a4e14ac68381888a572a544f344ad9cf2129c67e42a185420014072816782ce2f821f0c4ad093e33fa1dac9770fbe3b9c21a847519a2144c2a78f37021206a46104293a176184a12ec6291cc2278201ec67b007a06160068976822728644e789c708be0f8201ec4a920f6070c203840d081e00f449a8577022609941d281f1114252c426084c709da06148ae825c830b037c11a818484bb18a432b86a883e318a4352915d0d59044e01e907b126a15dc20381c30c5210d4206840f075a1cd41c6838f16ee02240b991bb10de3b9c02486d519e61bb46558ed9218206340038ca2807b101c254897720f6070c3148435081a103c1d383ab029a525c54d852b053a0944171825d007a07c45f1874111e100f6207840d09520e9c1d5840720f6070c0a68a9b0a560a7412e94970c9610d41ce82b70226303401e425da0f6070c31489b90ade195c86b8cb7098213b411bc60f2046185a01ec2370166414c6b88dcb1c9600f41da829312fe1fa44d087e11602026c12e4c0da0f6070c2038b58822712a483d81c307560534203840d074e2a6c14e852b12ee103c22d89b90225) (ReplayFast.packedGroup 6 0x52c44378d4a83ab22846a5416d926a05b40398389081e101c889879d018e07540a6813b0f1e25f411b8501053609444bf92eb0e1e1c344c0c2e10f2e13da4bfc91b06e61c4c0e785ac91eb0e2420783d11f8223d24bed113027605342808389081e101c2ae8ce713960a6c12882f712f924d6039911303aa04ec0a6879d02da1e3c2808389126a00bc14d95070e664aba4bec7dd26ce0f2c10890c924f124d6039911303aa04ec0a6879d02da1e3c28080c7080e063c01889351a71258e39b87dd285a432477d85c892af0b5438a41d5984205b603991130712103c203879d018e26140a381350fc6075401ec6dd0a0208dc0b6829b04a200f42a18a74807b00f4975847b09e500f638a9323007a13ea36ec02908f650ea11bc50102da00c20eac79d080e031c03983892226103c4c28147026a1f8c11b8027005e0a6c31886dd03aa447236ec9270d4e248436e883c924f522449042378f3a101c06380730712444c2078985028e04d43ef89450fc608da490c60f14e920f69d785ff107a28ca11bc6dd0e1a08dc53a47df9cc23c24a0087df07951f8e49385010fc61ccca8084cf099a00c414d825105ee1f741e5927d02d6212417047dda60a317c2e447d9928a0254280895700611e7606380730712101c3af8ca10db6419c07d878108621f641328273106a1e7441f82d1138a16b23ecc0c720ce01cc20383892226103c12787d9029a04ec32647d98ebe03ec21886db0f02419c650823d05fa422c28e80e510921fcc60e424fa2261d7c07d90670db632842038389130a051c09a89450f3a3984a65824f005e15ac2b34073880e15a406380030db6248441a827304ca01cc83387d90fba20dc29f88c31a9624d622485708fbb01cc61047d98756000c41887c10f661b6c41a827320ce103c3ec87eb296a1f742e2908b1976093a490c073018e000c2b486db080e1ecc1d6840f1842053409d89451cc2246c1b98713039e0afa1b5ce610db6246c1b59401005e1c5a48dc7151fda0b822f1c6db20ce053409d85010d4e25142038c370fb213344e585f305ee212407285e30e29230e36d88c306861c54398940128d501ce06380030ad2419c36d8bcf080e051c49a87b3081e0eb41328273106a15dc48d853f1d8a01ca48dc27320ce20c4a5887ea9233000c36d883504ca103c478853f06861cc4a35915d1e12037c7e782dd1ade4a4229fc6db0a8614fc484946b0e6203eca8a87809213457478480df0bee3f3a478c265106223c42678d4a91e31f0436d883520ce215409a87d90be234fa461c34303aa2cea38bd48909a21e1c07090b08ad7419c3ec84cd0be621243c680e4818f15ac1c48717018d16be2d788c28f1f034c0658ceb02e250b2283c2730a0e1cf447488368a0f1d7c78685068c5704ec0a680311fd203d2283c2d1027911168cf9121064330dc4e540c78ad60e243408761054618ac31495070c560a8c3b086290a0e0e241e6841515a2083c207898511e2032c47a8855088a42b453a89151346238433b87490d721b1437587a10f1e2734063832091eb0e241e69113080e3ecc3f048f18c520a8c3b086e925de42b424982a714e923865e4858d0b462f5a45ac915270a2f1a403ccab280e3ecc007825083d317dc0f4442f8ebe10bc7d347eb84ca205c60488548fc7206414d8c3b04a11f861e887dfa4fa0b823cec50100622ec435386ad0de20bf238bc6810ec20a8c31586290e7a541c0a3907b12691bf6349863300621cf42b7943a8dab4ebc0e7469f926a030439e8f0d0d3d1b3e8cf8a3f223e3c34453469388ce2ec400f46578ebe20dc06088a702d240641e78431038919363af85010e7a541c14d8836876b467c1da464b8f421aa221fc389066a131c1d6826512921cdc3989111220e432421f942c8c0b18a4a96450b8a16173a031c0631701173e3c988c50bd2348421790ed0f7916962638265129226141c48445102e05a4a169107087f532c21f450b8ebe0e2446285e91a42469428587bd1032487413294288ad7101c5c580030ad2144c34045538386051c04a80971a9a15ca294c401059e13ac1d685258e6603bca4c45138eba1ba431491d526fa144c2f7867708663b9c1a785528a273984a8c44f58ed21dac59944d78aba052ca8044bb8aba339c8cf80030eba18a451f838d144d12be285855d187a1a021a6cee70da90d0e36d8342866f17a4285834d066e2b8a256c4ad0d7a1b045d344ad950e1ae454144a98ba243fa253d1e72a0512969e987f289374cbca3e44378eca1da462e43e197de1b345f543b58a0228fa10bc9bb042e28321acc57113da402a16dc62304a234d215acbaf09762a22150cc4f13d6163c61c429d8c5a276a14bc9e51862163c62142619cd215ac6cc42478a9e073a11dc5cf15621ae4554418b89ae19320c4c54309f646cc3d54003800606120b9c0f317a9057e50b858b142902d61d6873b0e6a1ce41c6838f02da33ac0448031098201ec63f884905c23a9ca0b82b4800f11f455c802f1a95000e0038003016a057c8d381c282bf02d40038147080e103c0af817305ba0eb20b9c4350e722ddc67585692a921b3a0afc007028e103c37e8d910462067a089d43b0d4902d60018007028e19fc05a86d70df902d60a38578800f3084001815f0226001c8d386fc800f001c0af811308de2d3405a925505ba)))) (q (q (ReplayFast.packedGroup 6 0xd409846d3875a09d420686d306861a02369c8e10da504c609889ba8003351c6c7800091ef091453d43478f820a2e16785e9051628a41a385c711d33364a3d45bb8e6251aa11aca89141a2c4c5ba8b95166a2e6c2dd8bae82632a245068b7502622e120c3c5ed046a211c778818680ef08bc03b46d38e661cc436985770d5a11e426591fa91c31ccc39886d30aee52c4829886f05fa1bc43534193806203544a888ca815b02b40c98616916b17bc2194187a9fe2a2411a8301030d1e6e3a09355116221fc5ba91cf0f36187463a483b8ed61d9c5a742b597662ea415a8baa90132abc3928aa88ff33ae414487828f1308143c2407780ee2a2237fc46b1ab1085e17e8f0901be038c37888090f1101de5068b75042e01da369c01d0e62062435590250d5217cc3c346ab803a006c37886ef05fa1344356420b8d521aac31784d0838b0714105820d0f0917ce784834f086600bc3fc45cf8d861af460b4035881a00d22d6c5f31ffd154626586ef0d4d12d6840878080e729d42f79198806b01cc33d807304ea00d45e68bce83bf4c340258013015613cc06892f8821f1d7c39e85670b9e2b6ca148030806b043c039803504ea103c203911303be154433f8649177e1cdc39886250b5a26140a38135006223d425a8eed019250e416b854f08a623ea2d6c07304ea00d4203810f0aa22efc3249113081e308431289df0da51546087807304ea00d420381df22260e242a8814700a62d4439f90a50cfe1d1c5498a7519c6268c47086c9232e183c2e88c968aa301cc13a80352226103ca29807304ea00d4889810f080e077c207846b13be19fc2d684ab831a4ebc25581ce83bf043c0398275006a444c1c4840f080e1d7c21785510cfe19245df88cb0c4a10c40ef86650dfe26140a3813511223bb425a80c911f60dec2a787e105ae114a37fc10f00e609d401a84070aa2444c3af8389085e19fc465843103be19945df8649081e308431286d391f2272a2a8c035071201cc3af8fe904ea444c02984770ade190c39e410f80e609d401a91130712103c20395331ab2188c33f805301722f34234831d0ebe308409a82370536094408781990796440c10981639bd229d2087c2f70536274c17086ff02ce3b640878cb7275e058a18ec0530e7a047c11b829b0fc209442b38167063a043c78f40b984ea444c6ac8053081e101c05c8147026a4ad43ef8d3481730e2413a91131ab2188c4ca875f00a619fca99840f28a625f423589cb19de03447aa89d2806b101c207856900e6356405c84712a661b4c23485a1223204d411b8275179a188c33f80030aa21aa43538ea705ee13b441d8a311e92066401a8786907720ec0ce861714e915462b486230aa213b426383e30ef624822a8c6ef0de219fca99905f1d4e1544066807d02ee20ea2a8c7ab01ca0b4c2a8483b81da069a369c073017209d42d4cbcd184102e620380b887c73fa492140b9881e01cc13a85690cfe188c6ac9533000602e40ca846b075a051c2b7873d0b5a1ed4116c189031b0ee4070868c83131deca4486a6817301cc13a85691ab2000c95a8eff01720eb40298d35018f21bc17e86f1221102e62b4807304ea356495a86031dfe19fc311953300061cec39a808912821124029804911ee0b840bb81f928063b6441d818d033e522436980b880e7031c33e840700e505b6018885505361e72039c0c707c605b40398189081e16a42a191a70b46443410381c30b5e08b22d4c40f071216b40a391130ae624b43998231035200141e680cb0396165c2d4895c8b47469c0e185a2910b4d3c5f945a3881e0e243af85a305361bf416891128dfb053409d86fc8313031c1f1807314ea443454582270456261405581888f97103c41387048f3b1c4c1704101820206242d7c3730949040605581010949141e8d385430ebe3284462953f20d613cc0728bb10456510c26c43e380e60f8c3ce816d0a0e23a42d78b51180e1f2c1328273106e22123e5c07307c61e740b685070b5e2d4460387cb0e6622162b8845b0e7e464c39289d917d11f2e03983e3222604ec3ce83890f9604f23cec985028e15cc2af896c8a0f01cc0b683890ebe0f8c3ce85a30536141c3e5c07305360e2488988e90c551e76039875f07c605b41c48985028e444c132869f005225b21f1c3e304a605b445a45a38ebe0cfc786950687c705b43ce83e3133630821f1c3e316a2301c39f891513462f045e385a3116622c43928ead110a21fc3e589d716162eda4cdc16d180e103c3ce8b5114ea24544d18bc71336168e2d1859717ee0fc460f499b8e7e22cc45887251d5a223443f87cb29164d1c2e884b11bd21ef23e5c7cb2a562f124cbc0cb102e1f724c7c70d0c1d1e7603983892226103c0b680c718421d7c0bd81cb08ea1e741e887e103321c4c229479d8ebe05ec0e5847519420a6c16b879d118a34940388029126b18cc96f479d88a61c345bc91f903ab0f0c0d3416d880e075449a816d04e609943ce8073131e266409d899693331e3c11b499782da263c1328273031e24d468a41d5880e05b41328273131e0754063498f926a30820eac3ab1b1211e4a5881d4926b154c49a879d00e605b4063840704e6099416883ab11ab1b7411b8169138a50c41e587311a86082c46a897f81e61aa249ac16d04e609940638bcf080e051c6c488a188f2) (q (ReplayFast.packedGroup 6 0x26141c487e30d01110693e83ca831b00d40068003081a001c05c805d051606321f0c81701964f2216ac7a70fe211f447b8186851726141c48275223204d4332856b21490176003800d00060e240a3805d22321e8a05cc0b91841078e6128c3309062f2a0c6c7a70fe2444c0bec2530f3502e6003817d017212720c3cc0b14362aa46218c6911022f9c04d84831acd02e60a6813b000e0034001840d04ea02e44ef846b0cc905f6003855d001a000c889805d0aee09d40c5416d8712444c132827504e61a7a03bc23d0319001e003800d081a00d403b827502d901de01a8007001a103403b816da6aa078c0be8ba880ef19fc0068003006a01dc003840d0bc605b4097818708b6192461089851905061e1b09355168a338c272844080ef01dc1d5816c81eb1b54307407782da051c15f8035001a000c20680070bc605b403b818705160a6c07a428b82da051c0a6800d000e16bc7aa879d039d078e5d48b450e820a2c44b81e3110e0b5422f8c0f182a2b745ff42d583c60f843524187801a00d4003840d00ee19fc22d818717510a2e60c8bf507e231e20c3d35502fb2d14073c74101cd01de006816d000e051c01a840d26aa53fc09784ab00ed05b6003800d000610348898275006a05f4129816d0303286429a416d980e05b20bec00d0006001c8898035081a178c13a8c0704e6099412980c108b605b65a281871751001e3e483ab001a000c0c0800701b230820b1d3bf18be231c21c4007801a000c20680b9030211d43e494ff071200d41ce87a7127e05f40038c21026a14040b187df006234e44a284cb17621b143a386a514ea05b416b82d50e1a0a2a0b6c83d131d058e001829b071200d449f8c21026a140412882f702da49f416f807d079652144228c5f02c505b6001829b005e00d449f8c21026a1404170816d0e1e249c35347c9801a000c2069113006a02e40c082530f4e2d145b48ba914323ba23cdc82d1162353c43f9281225e2ea237fc7412069060600680030712017409d8147029a1e3c28081812a0e1cf414d818e83030034001840d017205f402e814d028e04ec3c785010e66060468085708d4b2f9c5fa8bd917be1d04257c5dd192d0a2e3e48a888303414c2b8417d801a000c206828a82630a6c14f8c2c80bb000c20680b92226099413981811142354a006c40d001a017401a867f03962ea441d879a80bb05f409884af00b919963328649012622422b5c7330e621924a8092b510dd05f602e800d026200d42b58d250bc61d7c1c48135028e050c852868104ea05f22b5c035001a1ed411a44e58e8612d68e9910a801b103400640c78db612d407d400d826201740a1800d018e1a94257c14714e9031e006813100ba04d40a180c70db6419c48c89450fb2140475382f70ad61a9a063c00d026201740a387b514e90036098805d0286051c09a80c7001a072a1b5c8bf232621342728c0e818f356425792b5018d017602e836b0712446437f87a31a4a29d237fc13100ba0dac1c4875f130a444c13286ff081a02cc88c842f006a178c3408a750ebe2314a9f884901ca15243fa46ffa232103401a85e30d3d0dae02e836b0dfe1e8c3f58a7491032a4463647eb826201741b586ff006a1e8c0e58a1908ea1fac2068c070bd2469420083ad04a6099413993f7102e171c258847d11c22c54440884d16ea13942939443106a08ac111887091c331b45a38aa9188631a417284831cbd1fae02e836b0dfe1a023d1c55d0316447a37fc27522321cec39a8739071e1924a5b844909a65274369c51f0f011106619861f0f450dae1b5805d881a04c402e9113088223c4220805d222604c41688265130a1d7c1c489c5079a1fac3ec84312096025c3de46a58f82142a220c40d00ba1d7c1a1828b81721a0210bcc4518661624630405d8262059c02e868082cf10343d989190759017610b840d026209d4311867f1ab2446495a8eff0e761cd46bd816705be017210bd1210516103410b87b305161a0210bc40d075a099413986a5042e110439b862f23591a9639987310aee52c443786ad0d4e1bc48ae428b9ab254cc0ca911882bb277c5d88a58826305740988035051610349aa812f29fe01da0aec15d00de0a2e0ae8131051505760ae82be8c571d7c1e78efb0f09178e4bc88fd123e24344a9891d12c90dae20680350469063667d8934830f1d0447b415d881a057401a81311682072c3cd8ba882bb3084206867f04ea00d40ae838922261d7c09d833f053624fc315415d82620574a4b803504ea14ac0c68187068f01ac4dd4187927e061c4dd415d84ea00d41d6815d127e0652098c347074e0dac1a3840d0f661a0420680350a0a04c2257cd59088b329c224905e86d70d1c1c68445068e0e9c1a3838d0e721cd439d840d042e0e9404486a902ba1bbc8fd4347895e0dac2f18681068e30722f1c2751ab2514c1d644af86d6103401a855d19ce467c35286d3025e53fc09d814d10aa193428084af28d63a9c2f144af8f4e12bc03b46d38d4a0dac2ae8ce7075a447c13984788d4b0dac13a8529057d0dae61086a507561a9409d814d006a24fc280840d0da61b6ca35836b0d4d1b4e34086a5081a53fc09780350c4619fc37f8d59151226542e78189031a01da352c40d006a0eb454f81310da60eb413a82d1067e0094a5886a48da710341d686d3153e) (ReplayFast.packedGroup 6 0x1e944a6896e82cf116c9924131806a044c003876107120a8c1e68ad1041e19eca83821b0e6e444c2bb825308b619f45a18ba91dd62eca089c40f000e000c20680350cf6044c66b882d12b620ec33e823b0eda208c5448a0d16262cd45cd83f9175d044e01a8113127e070a089c00700061d74696840d12b619440e280350ff22a2450689bb16262e5459a8b9b175e06b46d3410f800e22b43ae89a70e7a09945d241018dd2546c198937d05de22d2073c67b000d018e2ae9121233e4d044e5403d99f2264466e4007880e001a00ac85f09ed003693786b32589001e20780e7007a00340318015022629d42068007021e050c08041138cfe018a073c03d001a001c031801500061034889867f04e6040453a403d81ce0eac073800d000e018c00a8003081a0e2433f8113026a050c3f1803c82270034031867f01ce10340038a75021f07ec68540e7801a001c031801500061034889867f04ca09cc61082d111a9003600683ab01cd003600680150006103403180070712444c09d814d028e05b4398810f022604c414f81670b02467c4e5416782ce255c2a182be82cf4f4c380870d0f5603847f1413185c21e741b993230f5621bc27d411385362212087c147029a14ac5c1400d802a000c2068063000e0e24073813b029a051c006878f13321404132829b04a2043c48d871301ea0afa087c70d0d461c3c4c040e7802a000c88980070226116c129840d021e00d46a78ba9016b1b04544406381ce0eac3408015000604c40738035016a10341c4800700c6160461081350286059c49f803082cf0a6c313880704a20b84144844080c70054001813101ce04bc01a80b5081a2b843f881c7184204d425587310c92116c9dc83e1115e22cc42c888d08ae018a098c0070d02043e13a8bcc81cf02d400a8003081a00d48898275056902d63408015016a039c00380030712103413a8d590c4654cc2388c21026204d416d823705ee29d4098810f01c20cbc2768206821f217c88183cb237a185a073c007000610340a3813b029a26641328b26816b0054001840d000e444c13280b501ce10fc26389490e6e1cc4a1c85a481cf02d401a80150006103488982750476094c12240b5802a000c8898007081a044c13a845b04a600d411d8d4e802b103400a40778db6419c5b58bd4802b039c05a8389085e1d7c003810f02ce05b400a8581089e0eac0bd8077026a050c0c986dd109200c414d87e080ef1d7c597801900a6012c31584fb09f210c42a388a8802b043c05a875f01ce001c0b3816d07121f940bd8077026a050c1d5801483271d7c65640158ebe0e2436e906b032600c45d880150431064e017829b03be09420bdc67f021d05b61c48007028e04ec1d5813d179a0a6c37e4167871210bc3af86db20ce03ec218816d16d6093c4ab821b07a1039e05a83890ebe001c08791130cfe0994139816701cd05b636d906716d620d20b3c8310b021b3c31986dd1031039e05a911304e60994087867f0ebe0e2400381c502ce039c83581cb02f634cc009930d176213e2073c67f0ebe0e2401a81cb02f6039c0b6809112be23f44ba82310fdd059e36d831c81cf19fc88980070a86168c36d8834816b02d40b38a74816b064c0a39121006a064c003893b021e051c05a87a51686044c22d80e7175102d600380b50db6099418ec53f1069059e0c98007021e150c0b385e90c1d059e8d3867f0386150c0b3860f074e17bc2f688490e2a1b6c3bd93910431059e2a18167063a53cc5c3879706d600b400e8af105250dae77284d91412038c37284e2863b469c33f81c30a860c74016844909ee1e5c1f78292863b11ec1d882731dca13649a483ac8327043c33f81cb006a05f2087c40d06d6064c4c2800709921604285849d0d02051c09a89850ebe0e24003827515b62244324831d0fca043a264c36b093a051c0c9875f026a1a04255c035130a0e2413a83e3127e22421f1c3e30c9112760c9838922321a020c9c1930d010a2e0a387e883270dac00382751276064c2948a7483270dac003893b051609d401a8193028604d423a86492876224223ac1c7025e116c9dc83e1168622bc42c8b8508af474c2b643e18e862cfc6198c2518522f2c2418bed19210a2e01a8a890d7a2eca0c9c00704ea4464615873b0e6a1ce41c6838f08d211c44a08192848b20b45a18ba9048a0a2a1b5c9830d0216a400342d590be12f2145d12f1755063669d861b1755061e3fc882b018d05f64dd80b98b322e5202ec4eb0bd20b3c399868d04021722003c40f080e001a006c0030aba467c0a38ce7027621544be4007801a00d40038003081a02e44c280b300ba0a2c0c0882d031a04d40be818704a609949fb82d5296e0b441f0418782fa02e40c68135025e00d402e800d0006001c1458181081a2614059838908ea0a6c14f8f07132e0dac0bd83cf030e432422b88190e7a2ebc4ac85550a050dae783829f05361a043d380b30fe21ccca809439096211f4018818709921c044ab8527030220b41b54475801a000c01a800701720174145818102fa1a040c6882d081a261405988f50e665404a1c84b108fa11d41e590c924fa05ac2e482e10a3a212223ac7a70fe21f741a783570692061c38a852706d505f605c8035001a000c206800700ba0a2c3d387f102fa02e40c68135001a000c003805d0516))) (q (ReplayFast.packedGroup 6 0xb8c258905e800f10340038184821f197c3454007800e043c8eb8f23042610cc07182390dc21d74127814709e215ca0d0c2571a75043e12280070eba000c08783dd028e447c08983bb0515044e8cf8621032a28fa087c10f0226091457081a1046a2ea45d981cb10762a243a088b110fe0d7412b9129244e356a11ac00307ba24ec11a41a180062942087c0030d16001c3ae82a70226000c31081a123aa4df411c86770926504c0a3810e8343001c3ae8651054e044c12280030dea093c49d814705a615e421d81a10456178c072424f80060f74122c1130ad1061e17281188227001c3ae8113030e5042089c0070dd21d7408981c780061a2a089c34d2211040e30f81ad05fd03e60d6855b05fd001e20680068127118c07c405d80ba2c7c3ab8b2280bb1d643ad8c44800f000c343800700ba0e9404940c1a236040a049c38f071a1ce439a873b00061924238846910de168477686890126034c8d385cd0cdd017600383a5000e0e3c39c873b00060174098864904fe52dc224827280bb000c3d98688800f044c001800700ba2b3c4168ba914a22cd45c2876b038d0176003805d022604c406085690b39032e2c48b84818320c41274007800e044c6b9405d80061a1c12281310226001c06080cb0ad209d454486b700b909d62b48bae8197000c31186db04ea032c0ab946b09da506438a82fd1f723c4484492910479030608980c1026109160988113000e000c06083ab179a1a1a11bc2cf0a4a13aa089c06f000e044c0a18147026a09141d58529046e0a4c2a191a70c1e224425e83e326465122149c2370ad2001c08983ab0a52051c00188ed08ea489211bc007048a044c1d581350286000ca99823705661a2416d85430db60bdc4e08714848b001c0898135028e050c122827f0bf20eac332856b132903be8d282cf0a5203bc0ba94988227001c001811307562f3411e810f0006188c0ab894909da1a2430b8207039e1b6c85787f28227044c122c0070c4604c43e0827528d617cc7e794d70756055a10cca6313e2299452e8cd3146d001e003806e838f0a5c54440cf9ade3c4438a40c1843209fa01ac043207206a2003c03514ea04c41d6827d04da001c49d80c1038e09fa060d0670c8e030201ac06f075a001c001826d04fa04c4067854305420a4c01a8245288500d601a836a8527150c0168449170e010c81c82928543191ca7940cf8006033c8d285e902ea1f042e485c7226a09cc016947b0382067c0668eda819f033c13fc569046909161e9864709f500d63118034819f000c51a827d04da1b6c31188c328da00b413f82451f9e033c06f941920da05dc306819e852f2c4c5d58b95166a0e1c3ac861b0f224a7213ac6db21161a9c3988186849f1b6c311946d22120914266824e84e7505426942658ad22942127c0cf0a9a5062122d15d133a0bf210cc6db06861cc4a3586a70be63f3c28e94890bee00bc0c1c0df05f901be001868680bb2d0c5cd8b85141a2e5459a8ba3103e1d0c0c14007800e0174037420f800650820e3c647223d07162e78a970d762ac2003c003075a001c098810f0006032c34341b18e2a0c9c8af84fb00aa2512065c6db04da188ca3680cb0aa224220bdd41315fd001e0038003075a2bfca098c208263000c3444007800e044e001810f8ad20f72003c003075a001c31186310506015402680e7170e230a073c0030d05001e00183ad000e1a24065c8c3006b14fca35941922b9001e001824104da51ac3414003880e001c0898131006a000c1c4876105462b441e6820f019610e4071835701ce13c40d840e787122b443b083cd041e05c49ff8565154d00d60738035022604c453a80070aba467c0d8403581ce0e2400382a315a21d741e6820f0cf600d4206813103fa086c30c8629222620ec3d28253224234ec14b40e7838a103c2068131224204c42ae80070eba05ec126919f01ce04ec0a684d7021e16842c091e682f704c425d80068263001c0bd813100060e243b082a315a24bb40b580cb087206c4071835709e104c609881c5822629d2098c17b026226142078389081a044c0038035028e444c33e82650cae41ec56d85e282f7044c003817b00060e243b082a315a20f3409e80cb023624b460e417b82263074003813107120a8c19f8025027624b2098c113000e19cc2078035022604c40738b43175e2ecc3588ba90e8222cc4308b35141a2e545d1816da8ca2e6a098c007081a256a089c00702260e243b082a3079a04c40b6817b081e26144e281c311ea032c1328817133d070e8d28d21091e1ba4692417b82da04c400381130ec20e2415183cd15a2105433d8035081a541c9ff87370c3218a4a4c85cd0b9212c42e8867d0f4a0a845d7866d0d92264a0b6c131000e044c3b0838905460f34568820f02da26144e2817b11ea032c21c8855115a0d5c856867682f7001c08982a307122b443b083cd026205b44e2817b054e10bc207867b081a00d45448a0d175224fc59a8b9b175e207c0d681c30d3a2dd20e1c20f212e217ca8f417b8c521ba483192ef08a2159a0b6c131000e044c3b0838905460f34568820f0cf6103401a95070436444c1298ba90c521e9430c8b43105a4c6a098c1130712001c1518ad10ec20f34107840f219204c4433927904365352098c113000e19ec01a840d168604c42a981c3028e) (q (ReplayFast.packedGroup 6 0x1e2078407081a04c407786e100aa19e40038ca10712064c3af8003004a2bfc01a844f0226072c96d849315ea0a0c00b8143008e03940d4810d08a500d6001813100aa03bc8eb800719420e240c9875f069a04c4077800300aa19e40128aff000e32848ae94110712064c0ac875f006a159c121801700e100d665083890326000c01a4025826203bc37080550cf2001c3af83890006444c06c8147026a009422781c304922bd44df80c928121b749fa4025800e01543af8389026203bc00181210fca19e40e58193222644b40a380d90dc2475c650834d054e141c05984d500e2032401294090bc61ec439e865b0275048631489710cce0afa077c40d01dd00d66588147002e00d2077c06f024203bc02a814d14e905ee3868452829b09b413e8003028e15cc41b80c9046241b40d4412181de0eac0038389026203bc3af80551942064c0908071104e009482c412181de191c2bc40ef800e0154889814714ea015400380ef0a520482077c00700aa0e240c99113225a051c0988ca10ebe000c1e88197033201c40778d27015a185c04a809720ce50242f1870d11f604ee5468ce30b2e087410c4131881a000c34580070ebe0154098813b029a044c0e18389228624cc0ba41138006051c1dd8113223d0536206813b029a0014003813100aa19841d591f903ee06920a6c14d075604ea0a6c13b0262001c1c48003029a05ec0138017004a450c90c417b80061a2c0988007071201543af83cd138a053409d8839215a4bcc53a877f07e5053602a8003027604c40a68027002e41ec90c815d927623e20a6c003000e015409d817b0ebe304c345413b800e0e2402a813101b2444c0a38135081a071c3af91430c420f8c324831d214a070c3f28adb087a308a090d113028e1d7c001812103ee1e0c9e58583049504861c4800310420c142c193a6816f2ebc10e8904806b4864013875f0af24e84485803505a9018e32d8ca480ab101c02a83ab00c63082035ca410b4e261a031c00700d6328402a875f0712000c09d814d016e2f342068693067e18ac218812100de475c031834c8243103400383890ebe1a4c00191a700620aa434340b780aa001c035875f071202dc0ae81df0a12048415489cb081a23e20efc055000e0e243af806b016e057409d8ca1000604841578027005e092c2b7840d057a53fc0ef822f03f610c41a687811f320a2638782d083f70e2431541df99421d7c00188c52a7e3e64346883f06e9048600383890ebe015409d813c81cf039c39e40b7829a04ec1da840d068501ae02a83ab081a01ac60e8007104e015400380b707121d7c035812105120bfc67d886d0e7a07ec0ef428999f618a419a92de816f10340358c1d000e0e243af812105123984a8c805500d633ec692886d016d0bfe31089170c910a26003812100aa01ac1c48c1d118a086c5684121800e0154035823d0ebe0e240018121055e4e9c06f821b079d048602a8003000e1d7c1c482890242046c1824289800e1d7c1c4813c80d7103403581c682e33ae418082890efa037c676406b800e0cbc117805502761d7c1c4833d05fe14248a186210aba15bc193836b1072541c069800502e201ac47588df11e6236c477891d11c50dae02a813b000e0e2419e82ff228615bc911433da6a21de46c18d0885ff01540a6813b000e1d7c1c482ff076a057217fc0550276001c3af838900060bfc39e855f06d620e419e950686d7015400383890ebe0bfc39e87fb0c910bfe00382ff00a90cbe0e38055000e0e24098882722861fec31083ab0c910c9ea99883902ad090e001824285ff000c5e84055880e103402a4247a70a2eba02ac055065e1cdc17f80070ebe0e240018247194251ac3e5836b23ae3c8c15f957908620aa4193834d147e160433c828325b6013427c436b800e0cbc39b824719421d7c1c48003074d091e001868b0262091c17f832f0e6e0154a8b80c11839091e1978055000e209c462868d0bda0bfc39b81312a2e22ecabc81c70182023c012c0250052159a047c85f002a210c30b4055881a023c02a824718390afe37091d70b864bba123c32f000e000c413836a80ab001c197808f0e6e1d7c88983890006541c80b80550af1023e15f8c21011e19e4153832f0abe158419388390192091a047c007065e1cdc3af83890006023c65083a7874e0c9a073c251106d023e04780e6874f32cca83408f865e1cdc003875f0712000c193826d2a0e023c79481270c550dae1938aff14590d06a998244811f1cdc1c480032a0e023c157432f881a0cbc003834106d60c9a1d2c0e109a50dae1c4800302b20cfc1b581f70c550dd667b81ca86d70e243af864f0e790d3619885f706ea035c44e4341865e0c9c20680070ebe0e2400181590d063284659813c866303349b2432f800e0e243af873d0c8a0c9a112c225251e185a193d113000d0bfe2068407000e1d7c1c48e61064e0bfc39b9506864f001c3af87f8863b0cc42e0834085ff1d7ca6594db0de247e217ac5190a2e1e1a16dce2919ca0ae467a4007880e001a168c70d022221c215ac6db0eba1812150d42307b908d611a8bb2852f302c62984b318d90a4e26080e4851704d40a1803084ff23fc913427585ea16ec3e1424f96ea2ebc2598b9a848b1bc437780e4800f103c003423980060f74107d37f041d08d61ae8a88830b) (ReplayFast.packedGroup 6 0xe5e3178bc28467157c119438f8ed61a121c6c76926f50dd68d383c686d71d4c2114243848641021a6c7410f7d0c561cb89da810b3bc4042408d8ea20232126c2e30629092e374937c83171574125818b04990cfe1c8935922850cf624490e30a36331a19ad3af25050096012867b00aa0cbe981859727c10c9e8cf855d225612545fd4319a33e157444c430581a250fc278402580aa01c45e7802505eb045c5c542f190de32020dfd1a50bd2218a012c055004a01c64d88c1080c31d7c0ab862308e611ac42b864d0ac21cf2012cb8b00e22f3c0df80250532344417a873f1162224c3cc80610b2e2d9c5b28b5716c64de45ae406197222e4c5c78b6d00c22d6a16aca4b07ca2b12012c1bf00e2009416a88c51a4a0c9a16ac071037e0b543b2876706310b5617a874d0e7e22c4459888b0f323ab454c82f116b60cbc5b241bf979e54cc0ab846b08e6315c012885700e21a2402a8623060a0c04209407180e2015433f93e10b26291a038c025179e01540df82d51a2219fc19a875f194223140388339921e0f9448043358e7e0ce445888b311163ab419a43398cfe0e2c9f086b505ff165c5ab42d585aa104a0dfc025072206fc3af81930b3d06fe02a8025179e0c740df840908e611ac17f8a8517321cfc45888b311163ab433f83358e9a0e2c9f08acd0b2e0cbe4eb8b62837f11cc23582ff233e13fc0df43278ebe0e4421491f907aa232c0b483510fcd0c66625859717e106fe239846b037e315c5dc88910cfe062418c431d8c921cdc2b841bf837e345a18cc3910aba345c51f9313037a0ffc12882a5079232644c642f18b2e0bc2182c29b0f150bc65c98b8f16da0bc4988430185360c6216ac15708d611cca998c5705e60b5418080ad22410c0631186ad17a651b217fd53318ae0beca36870d046a185a17eca4f15910bd617a8c1b17590bd635d86b116e10bc65c986bb16d90b56a36870f06590b462be86a6857f0be44bf42bd9c520b6c66d42afa79215c214cd503224244ac22489de850711ac2b840b38aba02ca116c55d045a28fa132c2f114710936125911e84730e4c21e41f78ec23c1c1808eb9049a038c27841899e4a07da0a6d0c9060903be39f8749231102ce5728aa6804b009420880ef1d4603bc02a83db016503be2b4814d004a0154a998157156a2e7c08b92b51dfe102c0c480ef0bd214440298049283904e696581388313055c20586230cf608e477f92b5185a038ca0187fd031221ba0a6c025082215a40ab80af0f820532125c0bf13bd08e63118ea70c060a644a5422d9b1a2a9a0c4c04905c102ce3838ad2804b15a40ab802508da2f3a012cbcf00aa00941eb407385e61fb482f86eb09a100962b4815708d6188c05992cb004a54cc02a867f0cf61d8c0c48cef224228fc08f80728313038c4a582f3106e3bb408f857280e71574204839b296e0bcc3f684cd1aa23b443034025845a15a40128a750f821ed2012c56902ae02cc204822d256a015477f839b0d2a055c204844505de08e477f80251842055c22282ef0812188c125801d0092062403994c1086606a417a8f3680e729d461080730c2a08ac1a084e2849729d40ab8eff256a188c23b886f0aa244243bd83b884731b6c11c8449221108b6059856902ae10241168903171508b623585690c464b2ca998ca705de0bcc11c883700622e2c2b989fd045a047a11cc6db0e2e4422059c0550caa02ca11ac223045603ca059c0b30cfe015455a42318e26500c4e0414d8cfe1b6c0a6420383520694101817681672f3c05980550ad2055ca99846b08e60e6420940b38166015426e40b3846201542b481570c46443c23983630eca0de4a4886bb161a1b2c59285690e7e1d8c11a80b3231108c65e780550ad2055c311910f08d611cc5c586232a661ed41188412802b02f400a40ef82ae188c95a8eff01de1bc435582fd1a6908d639e8a3f031e33bc17d80e312950876258821c8463329c17d883718ae08b439e421d8d8a442210cd0c91f5e44b202ac40d081e0152107c2a9087a2b449e481fb82d6440a02ac055179d07de84493d726b507ae9fc8714816302c49e9881c832b183c88688dd045602f427b405580aa23940ca83e91355065600189891479053688481310e2a4fe48fd413b800e000c529800707d226f2098c70d1d8a442202ac407026204345e68054826354cc2b4410d821a04c409d814d032a001caa4882d0f4e4ec43f883810e76000c3b68f6310461744414930f166a0fdc0d585c917350656098810d0e76000c09083dc829b04c40a6813b2762001c3f8810d071e0e3439c873507021cec00184352a92202c4148b850aae1d0c0ca81eb0cf2192422d91bb27721d0c2ab88bf1ec6216c3d6857b0ada43240bb8203199107ae5c287432a9210d43f88377006a355475d876d1c66233c41181eb15120b2415d8cf11c861e5ca54940c83d728ec13287a907e9065600387f100064d540e28649128234e4159845b009212c40ca833928024fca0efcbfd01362a720cac9f314be01a4515414d821a1ce40ca8648827704c40038bb482630154107810d0e7604860a3857282273b9c4b8410d800604340898829170a162c4bb411380aa04361d68147047103bea36910905fa038c8fd40b3972e165c0f540558006011e414858d14820f7c5814035846a2942012c62307c5))))) (q (q (q (ReplayFast.packedGroup 6 0x217c040824105ba07dc0d4822b15e2192c25e860e83ef065c30b4081892a0a6c1c98ad10ec2006c12881c903ee541418290b305c2020430b434f8c6a1a02157c55d055e0d3c99084950b6d0d3e2ae82af01ba0e444cf4281822653c2010c141169a1d8426e82a308de271401088ad10ae08e47d283d102d6072420581f6839308e41a78301087a10e20bfcbcf001e18d40bf800311ca051c9d085788373185c8d7861082ff003c5c58117082601ac31a81ff0ae215e489587330abe16dc07b823f048212040cb86170c2205fc2c291ae82ff045c31a800f00d607fc895857904a6104c53f81c902fe47b420a842903720ed459041c9801e045c20983910c6a01ac140825314fe1d841518ad12a0a161c07b81b91dd2116c2bc8197039113760a0857889af1d8442b83cd079e0aa44d241098af230140364043808641b408484fa88eb09bc1ca412d806220dc096439580f611d2096c39502d204dc0c9812c801f1034007832e899718d434544c98ec22b441e6867702d61452007c411001d088611086808977063c37944ab81be05ac2ed83d0893b1d7c6c393811139126e3af8ca1031e1b6c4e2889d0fda1e043ec8330891f41ec3d08604801f000c007807084430a8c0c782a71176217c07288c9014a1fd20d3cbbb02d60f2c9df81a6801f003c5e7409381be0384380408f82d62f82007c0930ec219f41518221011e08cc2468095012e034c06a80d7081241f421c8493001e19da246c233062b0a8c3b089c514161a6419d8489091a0e4418a8a0f0e79123621c93bf02d61102244c0e306ae4b3a220c2a315a2069c03d885686770a8c7d293c9072627f2047c2a30c6a072c0c7843d1716070c15388bb04661364047859712610abe2ae8581092a16dc46c4221854618d4220833b0442034c06a84090dae10e4157422180d609bc131825305461d844e286350d3220dc2b8932108b6129c110433b80d6094c31a81cb270a165c21e8b908127000c31a868101262e2c8d38543064227d42048cb10c2e2f944e6833b20461c04890829f158511ee1b78ca10ebe11140c782d9138a22745b5826304de0cac01880d12a6a476a23ac0a9028a11bc02b4459906e288a229c46724c6131422c44458db6361c07d878104262daa16ccca10ebe0b840c7807d1139063e2188a32812718d420484a7012503ae0c7831f0ae615c409b93ed0dae0b62049c7410c6a03ac54c809316ae1afc222409388a6024a075c635039603ac049445788524a92220c6b90d7e2dca110cee903731d943b48b9c82e7088411481e509ee025c2608172836f0a1c1209046829315740dc84c70292444488381b70a0232dc3bd8088882f15742f8944687e702f436943e59a2e44aa1f0d41901790ec61229526808f0fcc0018e9f07e6000ca1180470006051c51a433ba34e443411a84130cfa0c820d0c6c10341069686481a48643150c98a42e78a861b6496994108377469c2a184c71e0613dc02780a506520c8c38a82e705b206ec07940398aba00e478142ff8d8a17f2168c321223d07fe829948c835f1cdc168406b80d6009409dcb8d0b2e2d82086ca4907d226ca049c59716d901ae03582ff16d901ae5c5810d179e024c472832f021a01ac5e7802515321d7c20b86bf0e7e04eca8282a709ea072c33e88af0b2e0ee443e8a0517122cc42e891cf0e52107209dc1cb01d7165c5c483e5171d024e035813b00e101ae08686bf01d601ac39f88e5080e00944d8844480d7043407591130eca1afc39f88af10fa06bc03580d9026a1d9435f873f115e216443e9113025e103420383890006024c3b087e50472075c4df881f03fe03bc5409511170107fe526952b1481075e498858d125101ae001806b07d226dca9589ae835f03ac086840d080e444c1c4876f1516036409a81af0c5241ec4cf820f006211542fd41af81d6103400180938eca1afc39f88af10fa024c5408a41253a2dfa077c4630ad903ae07587650d7e1cfc457887d01de0e2c92b930281df1d9435f873f115e21f40868bcf01d600940d781d71636105407788c10ba222dc5ad930f16b9075e3b286bf0e7e22bc43e80ef0eca1cfc457887d081211020d7c7650d7e1cfc457887d179e03ac012844501df165c92b8b9081d70cbc35f810d01d610240d787650ec20a8c58d841501dd06be3b286bf0e7e22bc43e8453088103be1f080ee81d70cbc3b286bf0e7e22cc430876d10461f54457887d112e233c5e787490c0200941d88179094e111422f8597239e3ba455e8b31140a24bc4958b890e520e840d6841d035e2deca3181d70b7e07fc19d80ea888b129c22244538eca0fc42cb8b8e888b1d945008b2d16b634145ae444196c62adc8ce8a7c8763043401284410ec218a415195070e760ec2220c765136a10fe1f8936e81271d9439f8093199d10f63af86e905461812211c75f00bd0fde3af88c50db6419c1fb44178aba17e45be43f7994216c43c0410d87ee0adc55a83df080e24440864101891a04021fcd41129520ad21fbc3f7156a101c480810d881a04321fbc00307e7332c1edcabd07b62c121f2c76907e10f8e12d8aac87c31b1430243d58ab610721a2c35d06890f1e3639194877704242a743b5996a23021d8c57313da105c2b843a78c6a126a14ec26305390e6e2ae8ce6862b18b418a42398c5a08e21ccc67f0fed) (ReplayFast.packedGroup 6 0x3f60078a7300421d8415189c500be18d422d90530c82094c07b807b01fa11e445688372642111c33b82df0e320cb207bca7305c20d6c3928c1517421c4463d40dda242003c539876105461d0430286c501b9039e2af84f50d322f6a06ec16f176a325c3a98b94811715743b086290c0a102411686ed0fba28ca02fc02100be022c3af8003082610a495280b585362892059c253270a07dc56340a1828a119c2b788570b6a0ed2045c05f0042000c007863503260a2405985f5086e0284097814501161e9405a8023003e116c25640b5886e1d0431a87a5115e203c0b782af15960e8c187872116aa2d2c64b408b81420514097800f00be00840c980b3086e1f1c04580b50b6e20dc22940b58722000c1808253016a039a050c00f000602845d78a8915b22b2a050c00f0512017c0108193016605bc21b80030e8218d40458391014215cc2aa8737106e0c0412981b709620524360828f1a76186c62a40a188de0374399873701ee05c42a380a109f505c64bf80f305f20a4c353408b8042022a059c05f0512003c0108193000644840a28b0f082e02cc3e2817114aa119c26184e909f102ce31a87a50e824dd4458887f026e0514617829b04321cc4059912a890b094c07340b38c6a1e9422d8a7b0166094c06f8bf284330f3410c887524f1105e2ae87c7006d0abe565825b151105c6001930b0f8a00c452a829b177605c4a0584850f5500de8838cb7006e444452a820d0f990a26007802100be0d3c0c9c67d0ec20a8c4e282af0006064c0978635047610dc54483371595064e31a823b0ec20a8c4e282af02de10dc001808b03262c6a045c0030825017e010800f00be022a10fcbff18062ce450994651801017e00186350f4e105c1a7821f00be4d7c1f1421f8006105c1a7821f29fe104c3af8391085210b48fc83cf032e06641444417aa0a18d40e580030392117c21e835f8e4a18d41af8808843f18d43d38003043e105a02fc75f00be0d0a20bc34f0ebe0f8c8908b4300be4d7a10fc63503960724001950522422d0c3a086350f4e22c443f81cb08be2a2490f8aca83932ffc2c88c0281cf1d04458887f225e07dc579408b8042003c31a87a70006039c10f94ff0cfa0f8c3b28129039228846338ab31832094c04543e3895a0f8c25e421f81ce18d400787a70042000c33e821f086e029c1f1c741116221fc256912f082e2a5c22f8a8e814f2fac0538c60843f18d488f845b03fe46ec25681c98eca288457c8ab307c63062073c021001e18d40e48681026e051409786350f4e000c3a088ad097e10dc0b780e704a60a1c1c98fa5082a34ec0fb871d1ec62be2073c63500060a8c45684bf0ec21e9c10f839116360fec07344bf8aba0c6499084128977157c27a41c98c6a072434044ad8e8213b48c98aaa8393003c01081c8882f096c31c8adf239e2b5a10fc741086e22cc430816f0bea152c5448acb04b638fc4d48a1f18ca31345a9946518b507263b086350f4e000c2098b1b01ee0ff40b8816f086e064e2bc8741116221fc20a845b0c761c747b18af9060a2aca0b8c55d154d0086208802082cf1d7c15184bb0ced008600780210d8205265508a8f0b222a8a053c5911889008600786350042072c0538aa30b222a82053c40b0042050410f875f001e029c2bc800f0c6a000c2c38b4302cd029e20581410af218d40a48b4302822d34053885703261d7c22d8f190e6e20dc14d920f279205c40e4800309d905260a08b4d014e215c21781930ebe447c2ae8417029228fc25f885301ca18cc03e829b05c20dcc34040218042003c54440218816003c10f84ad0042050426e857889eb1cec39b873305463acc7d28489284913765a281668043102c053802103f620da053c14100f611bc05341fb8536483c9e481fb09010086010867d086e000c0a0857708b613b2256c1410006003c88f840b08b61fc4256867d09d912fe0b489c2895b0504007821f08161fc488f845b264a008631a80210d01087e0078a89001e12b410f875f09ba102c5a1834300061d0425f8aeb15be2b9c5748ebf158d137631a868100061374a82843d08b61c941af421f895a1d7c0a08003001e18d42c3911f0aba102c829845b043e1c941af84f1887a1a02276c74112c2464c579435f90760d7a10fc5ad0ebe328433e844f01ca087c424807d033e0b841e083c31fd21cf407d8632895b003c54481412242003c0018437095a2b2a25fc741116221fc4b0825b225e19f425ecbeb08be303a256c96108b6137224ad0ab222510863b28336801f003c200c9310b2e24921dac2a315a10d7e4b08ac6866f096c0fb430584b63ba49ce81f78e822bda007c1f70006003c1f4859b1485003e00789aa85eb1524a2a42eb897e1d7c46284011a460cdc69094990ce24324370842115a10b76568811b027907de007807083e321ec175927b243d06c62038543081e000c472886702b2443438282350361003e0078bce82ff3de43d54113933e22b4107400f83ee18d4001868703ee051c0bf840f001e101c001863511ca056412980070ec20abc5a2894306be12b408981f083ef2f3c0fb82f502fe003c5c580bd9962150c512910d13ea081c11587ab0a3a02f42ff91210826065c9a641f7865e003c17a817f0c6a2e2c040c681144a0a6c1c9802b003608cc3b0833b14160abc568848902d6)) (q (ReplayFast.packedGroup 6 0x2cc06f85eb0fba2bec2e440b38c520a8c3b081fd07964f6c21c91030f421ee424440a7800600349b7800f1746003400785aa801b0034007893e814317f444340898e823ba445783a110fa216468d400d801e2e54007800d170a003c2c58b6881031dac1f8405780ae309a009c04d002501f63b286cb2329017e58b8b8480b3016402bd37703e500863af8456801b00340018057022e32c40108a25221a006c14d80bd06de098c0a482e1033a15ca010c00d00ae003c08b8cb10c6a017c204836f094e01ec010829f014e0b5c054407b8a822f9438a402186de18d4010807d0ae6158404440218cfa045c31a8409094e32c43f8836f05c2098c13780eb12460e9c097802080bf003402b800f00f60a8c14d86350f4e000c08b8cb10102051409b85b7106e15c443780a100bd02a60b589f6814f17fc6f780e48103448402f407b996201ec040855d090205ac0cb81b8810318d403d807d0cfa32c4053857080fb32c408b800300fa067429c86110c2e0f2c1098541010217fa053c635000607fc3d382e1269e0dcc0d380e52626017a03dc6350f4e000c6589121086e19f41f14057801a18d402b807b044218d4246868080f701ec006875f121617b446280570c6a029c0a280a905360a7c2db883701ca15c4662844d07822652054c6350d0218d4006805700f6029c0a2800f0ebe13ac462890b0bda232453988bb2a0a03945a1807d05c2094c1318837127a15c2053c8c50ebe242c2f688c90ae6158404482a30d0101ee007800d00ae01ec1a740a1853e15c425388b7037a0e442f38fe901ca0f246624081894e22dc2f3842480f729cc00186350ec20a8c50589c5082202040448145023201ec3f884bb0ae20d6422d833d0cee3ba412982e1065a14e41a88163079502262b985790abe1a646bb8478810318d450582a30ec229cc3a0835b06ce0db4040814502321fc425d88b10ae20d6443f879908b619dc84486c523a2069c384848f18f502062b984090975015e00680570c6a045c0404057801a045c31a80570d02000ca82841280af003c0068057069d017e21b83e280af017c0a28137115a0a8c0978117000618d411d807b086e028404480570a723acc56a857108b60d7a044c6350546017c0a28137115a045c03d80a1086e1d84097823b0006029c20a80a9033a14e47598ad5088215c422480888153000c3a088b31d5a0a8c31a82e104a60a1c1208d3b03ee0ba457c40a785461d841e593c90332090c17040a18ec20cd48598d4127920d6433b407b8aba0c6499084a680bf15cc399873b00be2314485842f0bda03941158d3c80bf045c31a8081224210dc2bc845b000618d411d84ad0ae6157c39b87330af20a8c19d800308f207fc244807b01da06a202bc2a3000602cc170402180061214170400d80be029c050800d016a11ea006c05f0142015c00680a7015204dc0a28021001e03740b793750e822ebc5d586b311663ab45af8bb481bb0dbc58784090aba000c61782630536086417087310a7209441e582ed0fb902a63e3808b0abe114a053c05f0042028402b800d001e02a405384090c6a072c1d3874101ba02a42048298814f003c20483a70532029a054c36f026e0514045855f01521d7c07d8465077a126a054c409073605c2050c00d069d022e09b81450b6e1a6442b8794801b19f400780570116017c31a80a1001a02a411980e68153022c246805e814310f40508315098a0e5c19184f8811719f4010800f00be015c0a28137115a046400182a30e8218d4539808b107622c443f87990152072c0c78299033e117c320825301ee01f40ce853902ce11041e58491145d04663b08391053a295a054c00f14e61d049ba88b110fe0a645d7816f033e18748e78b1917b1022e5398145026e22b415187610c0a10f436286eb011605bc0548409087a12ec2b840a98e8210dc459881b116221fc15187610006116c4ca91fb08120e04356831b05c61384170863b0a721c741e58c97082a0fd45aa405780be008431a80570ebe02a4650836f0cfa102408c8b4d08ea111423d8857053618cc51f812c8233017c054867d0042015c204836f001e18d40e5874102320e9c0c9911f01bb067c22f80dc833f2ffc6018a13167230042e983d48327116c06ec83b074e037208ccca10ebe03ec36d8d87093a10c48588b79201a0cc40cf911f07360f0c85e82d88153003c02b805f0c6a02a45a684f1001a1a04073c47510ae1d7c0018741054654147d289c51076105434c8031115a08e417188b31036039c30e87250232445422d86c509624bbc76184f281cf2b1c82b8b4e8153015c0078635039602a45d7872508be0722054c0570c6a13c202bc05f00ae2d340738193223e15dc986856101521a64018840903f5064e22d800f01ce1c945d740e780ae2d3402f80e708de215c07e845881bb1d048c98baa80af017c02b867d0042003c06e911f081205c60b880a7814e10dc3a088b310c2087c1f88bd917ea28445ef8d05166d05c635f8bff180616445de40dd88b6037435f8b7480af017c02b8b4d062a0d3a0a4c26305362f6c0fd40fd84c61e52073cb4d0aee1cec2b08699072a1e546c4405780ae0d3a06ec741224210dc8c980a680af017c00787410ec20a8c4e28a73224210dc458887f0f32037407e805701ce15da02bc2a304de01ec02b832905c1) (q (ReplayFast.packedGroup 6 0x150c57f92db09f6010c026808f0da2135a040c7610996101c14040638022012c207800f0c6a003402f80b30712001c3a084072226239406c87f1025e04d4089899f115a00c44df8451089611542648e610d5a1e9407384cb29e606040318e2d096a30d2031c63504ae2022025c011081e0044206800f002202f4059876100be0e2400686351512031405a8baf04ae2e140258159027a01b480b804d01ba13f45ba404b801e003400880070c6a02d45c28a8904ae2ebc3b08389080e444c097808919f60aac03180190096014c06589630e7a155404080dd970e1a2a065cb85175e31bc986808181022dd205ac0b51315018e00891130ec2018a062c00f017a02cc3b080110712101c3f280c504a6091a062c389222608e428489ca817b0044206800f001a00441c480b30ec218a4a8380070e822a24360840705021fc47308bb3006a1aa436288a4816b299c2c78a608167003431a868680bf0044206805f04a6004406293850166101c3b0800f05022eba059c011001e017c12980b480bf0044059800f11ca444c09a8007080e1fc406c80c5071200345288a890d82095c02f93850ec2044c4cf8baf051611444b840b5800e101c3f88a890d820632059c00f13762e8c2ca8b94814f0aac1e18c5081131d8416e405f9a76186c10b4011801e24fc00680b30022017c65884ca80bf003c565800f001a017c0598011022e2e1456687650112029c33440898166004402f8d190189017e02f800f001a28345668765002218d406280b5170a04cc053866901124e141c582e70d0d02263b280a70cd21d0412c839f14b611841668089071618dc0dd82e7173629ac2ac8751115502d602f80c50022003c0068a0d159a1d9405987410c6a102405a8669094e1afc8c58b9b1a0a2cd205ac543144a081c1c986d10d0e1d848ee405f801e003454486c1141a2b343b280eb01ba2e1201bc8d70eed00460078acb002210440068635016603140088037016a0e2c007805e816b1d7c07d84310db6102405a8161089e0dc46c386870f763f540ea82b4816b04ac3434037802210440088409001a003c01b838b00bf017c9c24037801e003452380370196462a01bc00f001a031402f8a0d159a291c05a86bf0cd2003c0068a0d0e82462c59a80bd1736157401b40bd870a1d4c3b281ad0ab63bd4a3286c510ca21ac44d88230c32373a05ac7650e8222fc77481f710d2116c8c5812f223e05b459a405f84b22942008c00f1596004420580c500be00340078a89277618d405e80b5071502f6006800f14a202f459a405f801a2b340758765001e2a2402f896081d70034566800f15121d943608304817b5444172887904fe206c362929f20ad02d630486868023003c0068a89277603149c2838b082600442118acc8023291c3608723119e4e141c587410eca02d44b088bf1a7602f4097845b10d2186438e8729223e004436286a7096246fc5cd40e78fe21d044f98a3b14de299c5368a690d66341206ec133066d00de2638037222253c439c87310299031631a800d0d1502f66d281f6814f1afc05340b58d821082059c00d26d1029e2318088810f08f404393a725ba04f2043c3cf079a021c10d4039807233a40628cd480730b1415d82c919bd0036001800d096e00e2052c39301f9028e06884c10a7a1eaa050c6c9192d02066bf80ee8073003461080a7001a02041c880390ebe2314214840923f20f3c9ff81fd1cc6101201cc081001e000c0068b95014e1d04878875301422eac051840915121b0401c8baf0d9a02d400190f10d9a1d4c00187c50ba21dcc468888915ba4dba01cc4090c6a102c0528543007203d2052c00315121b04878876507c5028e040800d000643c41a780a1801e00345ca875307221d841518b1b15aa541c20a842704361cdc3148577175e116c07b86c904121dd2040c0a7001a000c0078635166a02cc040875f118a0284650953f109203942a48d8701ce02f48ed80a50146104a05ec9ad17561dac21f40a181660d3a040c003172a2eac3ab874121e202045d786b30d9a028405ac4af173502860018baf01d643c43668757166a18d40c380a08103000c8788b9517561d5c59a80b51736177405e936f010226b42a180f50a8605cc88640bda1e21d045d986b90d96325a05ac00317562cd43b5855d016a037405e89ac81bb000c21f40b5a1e22eac3a08bb30d7202d403e89ad0a5e4dba059c00f001a2cd45ca80a7054602cc21e8baf0d66187407680dc81ef19f45d940dd801e000c0068b9b0ab62ebc05388bb054e23140728b3501ee217c06e866b035a1acc3b587411166107439288610ba2116c2de8613096203fa06ec8c51176217c15380dd01c903de0018b9b0ab62ebc59a8741135a03dc4aa866a81ef2e6c2598b3508221edc54440ed8aba34842f487930b921b1487f841503564ffc2588ad10d2e0e048c68894816700340078003172a02cc5d7867d01d71acc87887530e822ecc3648ca9192e12c42e885dd0bad02ce0078003001a2e54878875305461d8459a876b014e1d0433e862901662ecc5cd86b9115e17742ad930f10ba325c20a86c50796055433b40e7918a1d7c2ae81bf05d6349206ec0a323b50286544841126de062c56e8543014102f62a184c70376078420940b58aba43c4883936f0ba2120c19940b385461d8431495070e76) (ReplayFast.packedGroup 6 0x101c0398007081a000c5e68079028604d4448864908d21a24145859d0a8644341038195032e1b4415283ca80f32f3402a8007081a0e2400180871a621ccc324920508e21a2424a85d5023601e42a189f5221a073c10380eb215e44442524079845e0d1a039c00900de0e241d6807304da09f40788bcf01e2507a03ad1e30932458c0f5407380120e2403783ad04fa09b44918c2080e3177c5b4406f80de0022035ca07100a2d8201dc10d1751008650d8b4718a60a5c44081ad1be900260108411001a002433180790cf20024061807900760264042800d015201c400486630c421d84010832725962bb405980f10cd200bc135839300d60aa411c80730a5e09941e6845b09560e2c881893700e901e6004803b018601e4042c58b017101e600680a900e20024331802115da1a24658840900f2185c30885410e1a2a943d78211107e17fc8e183e480f31a24052807904462b940428aed0076030c24180cb04462b94115912b2a062c2468b91cd0c860f82065cacd018602cc2ee80cb00f6150438783250636183ca3680250a3a0e2c12786cd1d1d032e1b885ff1cea34346ff82cb13dd030e9f08b9481732aec5c240b3957e2e6a054c0090076291c5c585911729017e39f805e814b0b545d5409985fa2eca000c001093e25a2045c57108d616da038c00926d101ae313826b0c91003e39b92cb106d0026004867f015202cc004c0090042018c138800f004a34745e7400fa83e0024010800f00c619ec138804b00d6510418e847308d603c442b829b28560bb417180a50132022c038874515cd02963af890b079a0f4418d85ed0f1a425a04ccc7915f231f41b087450195022e01080630cf609c4004831d277201ac3b783650dee01c43a28c9d15e6120c56b4071804201ac33d876f00965104061406b814a188c96580f0801f29d401080630cf609c40048d1d004a14b4035807117fe31346278ae7188a1aec3a2800f01323122007c75f014a188c1cc8409259611ac09c800f025901c6010800900c609c468e802517660084031827100123474012867b175601ac004802100c609c468e80250a5a01c4a20808b15d6318c3a280998ece0f1a045c02100c609c40048d1d004a01ac03894410a5a16440948ad717de1d141e3407184e20094052862307324b2c235883710ae1cf43af8bf50b22319a035c76f0042018c33d800904e23474012852d0a9601aca2086f706c2327c061406b8012008403180a50c460e6420892cb08d620dc018808b02d2068c3b84059801a2e3402c8b6080c700345c68b610b2e018a030c7690c15016648a8c8c8013008403582710132009433d936f00e20f9c4d68b950a5e0164030800880b30f9c4d6852f00b22eba030c9ad07ce1aec0108271004a19ec038806121e2017c03e409980d6012c6104071936a2eaa035c00d0bc90086010832f004222f4038806b022e2f3a035c09900e2008405c806b04ee099c5e780f198ae20dc14140b9813200840258bce8153003409d4099801a04ec010407180e2008601080b9117a02645ca8117170a162c01d409d828211b42bc409981724da2010c8bd013202e40108cb126d1008645e809900c602e49b4809d0386104c1c8842900420cfc125841e813b02e43444099813a018c33c80b9159a1d945068a8906ee00d45d980990cd200ec04d86bd0a5e02049478c8b2a25026605c88bd00c64da45448bb30d7a00d41bb8b95013a18845668765007603dc91282531e4e010c01e85270a7a151438588a30ffe355418b8313170a0264171832709f202a4078403d883600f207bc46d0011027605c88bd00c64da45ca8a0d15120274344803b0c2e150c33480090a8215242a18527154a18440b5883f0bfe4484895812f0826116c23587d101f206ac5fc409d817222f40319369159a1d945068a890d1203dc29385430cd200ec04e92c9128e2e1204ec22b04461504072860d08260e4421280f9080602742f083cb2792065c2b9409d813a066c2b940f98c460afa07bc063117a02e49b486890456088c5ca8a8901ee19a407c93f927f63fd41e593c9032e00ec2b9800881f3283410a8b950e2a00ec8b180f9170a11746d285570f9d03e638a822b0446183c042807b02f6408c3e680e508e611ac1db864706aa4d8c62b40f78456088c3d580f927f24fec7fa884f01ee0f2a07cc22b0f56088c38a92d50016019411a83cb202a03de0b484130c1e47ac8f640f5820e4d6a078c64b09b103b6311899d25fe19240168d0081d74ebc0bf40b98172507a06ed06108fa125c22885c68173018c33f8acb00c619ec45e8063075e03743af88c50172045c489804b121608942f6906102f20adc3008b6915122eac5d98b9507d628345ba8483102a026c29787db1af20eec30681a9195e355c0cd80f103da352205cc9bb01724dba073c6c70c3e03e206ec063009607143a280c396d22eac5da8bb316ea1d9436580c281b332f43ba40cb8c3e148a062c75316be520c56e40bd809a2bc2059c00d0cb901460289224810332546494063801a2ea202fc7451595012e1198779190a4d42008c30d1cad003e2ae8623147e0e6c2878856801b003c49f8011081a02cc025805f00220034007808100c502d63b084888103132c31a80810f4a001c9ba8253075602d49d0857903021bfc30e8ce2816b0eac20381b1011f)))) (q (q (ReplayFast.packedGroup 6 0x101c00693f7086a34da01dc67f014a19fc0598055015219e438a80090126101c368867f009203e4381864701d212840fa800500750156307867f014a015433f8049064a4fe47dc85fe80ab015433f80490e060c94a0485e9015e29c408c841302ea0eac0d285cc80ab19fc02480090e060c949fc84d3280a00b41d58071012d0126046813d000e01bc203822700aa000c07e86791756088c00485430c1a012420687bd26aa0214528408d827a000c0378055000e089c07e82230cf2183c206808d10ce507a046c5d1175600240758079a6aa021403c8a6e810b2ed41468baf049e0232039c0730165020e3a88757189d012699393570c4a1922020c00516550096002863c801354cc0048543004a05040424025a21a002200cc48317290026004801904ee09f405940198012050431195330c9211cc00c8715004a08d46104025828219e431194850932002433f802500362f745d58649009200646c380af0082013c029801d2a66044401f80cf0c25006600486230c92013c0298049028219e40128bab003619fc5ee80a70032521424c870d026251b404180f70f8202ba07bc041007e0ffc0c181c08107188c32481310e1a51b42a4800900a6050433f80a70032521430688511f9e02bc08c947b290e0eb4209403f807e04d44b44009801219fc04181051d96185a06fcbbd151e284404d8bcb027614dc56b4009801202a633f80f6814f19fc03ac40d016501064f98129057900263118141290a54cc00480a7008237bc428800b28d9010600480a71bde183c3869109008222a4111806e8083050433c867f014e183c386946d22123f3c0048623290a126417c80750262449c2b88149008101d68e1946d05f239cc8e6847700e9029e00481412a661834042c715046a01ba004c1410cf219fc30b870d28da461c88485490c22188ca4284992a66029c06f84cf0bd603948e182f700ea191c23b802501e24484042821b02b600244ee40758c4654cc3248fbd00ea02a206fc70d221251b4311813109a217fc32480df063e3bf42039330829300146204141827a000c311840d046104f633f80b28277006401690e725fd03de07b8b68827308ac03741359756299c2418a5a82674dc420240fd800a2c4a037c0fd00dd02ae7e78022803f4c340559317003d04b6002837882571d04360828e8253285c2418a10823f10341bb4119880e02ca061c61f0d9a030a08ac841022717a424583570f09030e35b82e5070e030a079c0052531033e10680cf01e64422022c045033a3f5c001814e80e709c40398d1d0006043600280cb1106162c06941098eca1d041a24107800a203207fc7530d92322207ec003011d03e63308355196503de002889e81db001444140e7800a4ae2069c00507b62e52067c5c52911032e0658ab7000a19d2066ce43058633c2065c0050006227c5b440c3883206d205cc353091102de35a9346816b04149ad403184f609ac01840b3800a0f5a054c17503cd029e33f80a5800a026600383d6812f103c2068a70811f0014150408984ba027a043c14b028201ba03cca6d14d62cf479d4075800a1d8a039c00300dd01c6002820280df00141ec406d800a15a202cc05907b901ae3a288b080c7150c17f871480b3000c1ec40098012016403182b905b615fc660406399b615fc65f40599c520b1c16090d280a3037c0284009801215fc6dc81ef1985015e3d6811480a303341be403ba79a294a010c2492b0601ca004c2db1c690016002893f00122f3a006c097012a02da004c021000a00340048939081a54cc2078407233e0572010c005001a24e401d867f000a00ec00689390cf600240108051000a2f3c49f4051800a003449c9533233e360c08b8051200210044bd897912ea257c4b2895311fa039c48f4051800a035c06985ff07710086002802100760014006867f127101363a289d480430014010803b867224fa010c0210cf6018a010c03b000a018ca9981d7004100ee002800d007619ec49c403b800a467c06b80d501a6018ca998d8300761d7c0f44021804225d201dc005233e1c7c5c5802192f2257c4bd896b00ae253a004c0050012000c473893f07d22402004c4b7000b01bc002867900a10016004800d000600ec002814700b10016028806f00120034001803b081e001c3b08389080e0eb420682810fca056457f800515a20f340b590c90da210e4761870d205e038c05a8af514ee22b4453804d0aee01ac45c8d6f011e259c2e48915004100160068009000601bc028840d07120eb457f81590ec2101c14080070076103c15586f90cb60014330806d009a1cf4053882502d62dbc13980710ace1ef406781a880e300140ac810880a30024003806f00120e240288071228601d4310838904da101c1074075801201bc3b0807500a20e241458fe90756000c912405180120e240378075011201c415486210ec2450c08f8d0f00f2103c001805102a101e6207891680eb01bc3b0807100120e241d686210e7a09f41368837285d01ce290861280e3071c004406f8012103c0398009075601cc004806f081a01e4a7f8007080e01543f8812f000601c40438143026a2244344864901da01d44ce93eb25fe116c225830326aa54042728a1503c630d40ef8d66810f34c4a29864880e3015400188e502fa01c2042c98914b501e6004806f00aa) (q (ReplayFast.packedGroup 6 0x44c45d74039817a0014000802d080e02dc1ef823f075a5524000823f009e02f4206802d000a0adc65c8039006602dc1ef803504bd013e05e840d081e00b40028001056e32e401c94a9016e0f7c3cb807f15120a141d98d5f00720adc0028001295239541628e2a807302f401982b7023d00b615b80a480471a24027809e8003000400280af0179000605b83df00aa2b2c05b83df056e02940198bb300462e140008005005a3f5c05a8407081a55241bb803504c100b6203840d0059000605b83df056e029405980331766008c5c28743176a1d5402c8001000a2a9453a8615081a174454486bd1ec6101c980400180e202dc1ef8033176602dc1ef82b7017a008c5c28743006624fc060805900020014061807f028604fc456803900ea0144203802c80a302dc1ef8a0d056e02945da893f04f209a45d488190d7202c41c78407166900e615b800500fe00cc1d4803900a205da061c2b7014a02dc1ef8005017a101caa4840f081a4324506802d295a1e5c6a24023816e0f7c02c82b7000a051c51a80b707be016401982b71746032c3458533081a24ec1bb8a89006a152c01140c1816e0f7c02c80bd00021ccc09080b707be0adc0528005226a101c0bb8211081e55245068b35170a1724058882f0d4101c615b80330d110006092811b00020eb405e40018002103405e4001856e439c2038001005b0adc0198377014a02dc1ef80052a9200d40664001856e439c0ac8647081e101c0528005205e52b43cb8edb01a2046c0918127024a00b400280cb0cb2000434784a2806700cc05b83df1752016405e82b70182051c0618007016e0f7c5d18407166a0014aa48bb5056e01c43bb88cf081a274454440c3800a28d2060c033016e0f7c5d48b69017a2e142308007016e0f7c5da8765081a110c54440af800e32e2019c0b707be0154565840d000e02dc1ef800917460adc0028a89015e19e45b48bab018209b43239299080e02dc14683df141a001c5da893f000a10d4aa48b351c960a5406180b1175e00cc1688b7508ba2e12060c0b7051a001c1ef8bb5056e001420384352a922cd40618baf0566055c71382c9058a338407a8e42817b0adc05940b7808e03f202ac2b700a900de01b9056811b095404640b1800a2c1c1ef8b9a81570c2c1888e2e815314c435d815708b63f2c10e9194814f149c8e3409d822e01ba01bc823006d0266003803a80cb039c0328aee812f09c405940938c360682047d3b10bb2313a046c35d01b5007e576809d003d0216115874e8107000c038401f8466030423681452256007a040c5ef0f12513203cc87101ca1e0c1a4871480eb000c08f803880e716440654047800a011a038c005105101b6002836280cb001495d405d8e96020a025cd830095016e58e805c80b3001402c4055800a4db2029c005090d013e087868880931da468240458d6a4cf2020c61f032100fe1bf91a08077001456040318e8a1af445f40238d7a0202005ccd7059e46942f48023001608a40ed94990b961ccc08983f30229002e01182370046001c2f494f5008a469421684eb0e661cc42e394990c1e37bc439842b0f0e002c055824500ca100c0a9928524c9008e00280310076008c01d803f0061008e10280070f8217a424587330b8e5264011843301c601bc0118375044e23a201fd1a50dca2734037403b806217a43c287870e661b9437394990272016a018c0310d01002e08585e90f0a1e1c399834b0b8e147c00540318bd200c42e585c704021ccc3c283fd03f100c62f4803109161e1c3999499226651b4037803b07fa138a01dc227000e038c215947b005a134c03984128063002428f80310df600ec037400ba34a17a402d800b15c6526201dc22b04460d02018c51f02261bc40038733293200c4208840928f600b403984d28063147c089873329321bc43988735000e0d54004921d00624ac40864031800e00248d285e9098607742099329007600c49ab864918ee1a2201dc0bd07de1922018c007234a17a427d847105e24d8c13380b28043187437f40198ab60d32006c54b191d00260068055059e19e433f8009004201c2004c00900922da2004c0490cf22eac00c867f007e00242068acc80130024024803f0076306433f8a6f00aa01e433c8bab006203740588ab3013635941468040807f00fc0248009175d00fe33f80750cf201245d580830c3e1b34329888b11a6221c4478055004200ec0049355187d00c60418a13143a28445108a1715ba221c447858b016e285425884a901890086024807900aa1574010815f1421008602a867900921cec00687330042021439b85630aba00ec01892ff0c92013c004867f0312014c03c803f1d6e1842018c0550aba01e401d806d00620cac54f406d8756200a018c6470e76003402a8733004215742b185650e6e012433f80790076184430b8eb7205e01b4018817501be20140af408580aa00ec33f86790aba02144ce80050561021633c867f01e501e60578055081e002401d84df0822102c00694430bd246942a087d70365015602a800d0c2101c6002876328f101b6048894f100a23f202ac67f00ea01242e880b3000e00ec0048679175601e407e4049801201b201dd10d001b0124323800d07a62e1a006c67f00921c0c33c8009007615042a487130e1a001404783d701324a642b4822304f2) (ReplayFast.packedGroup 6 0x3740228c472875011615382d30eba1bcc50580e501724df200dd07b00350106258804101b9006605d801880831b143658086805f000406f402d8822033a015c0a70c52435c35686c505c60362010c2570016024c03480cb004100a620780de8027029c88486230d5a0d4432480f109f24574205801280330464015400d852202aa003c007001a01cc069400d8016001c09680290032026406e802d00ca001c984800d023600bc25980070ed61e7c65488610d8a1b1c07c91d50ba203f2016c007004a10440178007001a0374079802d01f2017c310876b1162025c425864908b6014c022402d805e12cc003800d0ed603cc363917b11264a9c45880bf0e36040a014c019000e00ec067805101ba00bc00682e501e6001c953804d11261054014869b004900a636286c702261e0a00cc007013200a401680b3001a0194017876b07da001c067807901f201441c2825b0032034a016c00700524c240328099005e0014006876b01e6037c1c2810101f2016c29d80d2805302640038029016654cc0378005019e00b400787ed05a610ec662824480530264003806f060e043400683ed000e045c209400d800e00a4017803b00e2003401480eb01e6001c088840b00be22fc42687d30236033c06980c10136139c25880410176047458880aa8083162407640298052030420580ea80530014088800d01e6010402f805100e2029406788bf10d221340718083005201847da8065039a0cda052c53101c5017e003805e8083001c06f80db000e00ec08d804101a2001c079800d0e8a22fc43480a501d601bc005942f05a610ec09680d3198a156c07780a901ca03e421580b50f0e06ac4834041a85e03cc052800d00de1d1408d88b111260b4c21d8cc501de0102068c00d0e8a03cc458889301ae034407085ed020e1e04020811a820f001c08880f3001a1d1445f87d30e6600b42b98611025e085406781d90136009205ac42b020e09141aa80b509de0372083c42b0f0e04cc2e882f90b720372054c75d054e1bcc072842b0f0500a6054810709cd0036075800701be1da401780070076102c0608111019e044408d840b023e019404d8769005e1c9c00580e7005214c405d850d0019047e08d809b0ed200bc20581110ece0374005850501ce14c40064071801601c208ec12f0209046e00380248223102407540f38016001c088402b81564dcc015404f8e561bfa014c39d019e03cc027825b08c60e8c409881110b600a2078c0a709e5008606e80f1004101f6096805f00f9046608e8291074a44b208ac39d0259044e3ae80f8815322c4054884b04a6139c0c28066822304b435d802480831b14379824501f2010406e400180060002087c51f03a5042e06684b901b502d628f80b4820f12cc06e4105817615ca07dc517249d032e25894f101f102c605d80b0818f006c03740c38906032a05ac5b309a900ae2e4802a8157173401540a7898e00aa040c4cd005501562f5802a80531afc02a401d81020074014403d807a032a01fc4b30bba00fa019d531144a01ba008c0330022359c1848d6c802302ac008406381ba03e4004832100ca1b1438783c500c6221a043d0d701f1000600080bc80ef021c2b94051800e037a005c0cb000e034c003800b0b2200ea01cc3850706030a019ce2f1ac20c2c71a400b801600cc082803880671b6c01980391f46102469483bf06d2138a01cc0a701c500ce36d800b005a00cc01c953f01f60d0c1fd820a8073002c02840338db600242a1803300721cc40b286a72832130403b85ef289a08143c34039a0ce54fc01c4033800e108c0198412814f02d405380dc816b002403280cb08be1c92053c4db0012019436d80c707ee040405a80f90e621a9c06584b1014e54e2063c02d0db6136c00580c70e5e1e0c2ba8342818f136c00586db00a306bc39880510d4d02d6005827507ee031ca9f80b4820b27d48868d1f077e079438240fda342034a047c8cf1e2d011e023808e81f3011c5d540f7808e1fc201ac047006903d6023954881e7011c6d240f1808e4dd2077c047127d03ae0238b3481d3011c5d140e7808e2eca071c04716e9037e0238aca81bb011c5d740db808e2c4a067c047151103360238bb4818b011c60c40c3808e2bf2060c047141902fe02389f8817b011c52840bb8aba00aa05ac2ef0dbe082a019d1a7006501668d3854305ce0162058c5c7005502be93c802a813f0e7403781170219022e3b2828f0d22325a019c75f0fae2314650953f00660392032c10700060192041c08301a500be005802a805300bc01480f0810302fca09407f8cbe316203cc43d0a2501d622f80ca80a714bc065402b8056014a02ac4630c7e03ba015c0030002291200dca250c6200ac00d82d3010a0ec4122805501c9016630b8235064100ce65088c500160bd421180770c1200ca01cc6db0a863e8c040807906e60fe4019402d805a2f3c02c402d805a00e42c580ca80e3001c0964059800e2b2a02ac2f71289014605d857080470acc011404f8002290400180ec8073001c07640338d0e0024344402d873a034a007c00f011615ca000c2b7000a0004a5480bd005a32e42038033016e0f7c20680390e761cd4a3c804f23ed00e605e840d056e001400094a9005a32e42038033016e0f7c01c82b1055a013e1aa951b17662ed4aa48b351512))) (q (ReplayFast.packedGroup 5 0x1c06686c301be1d14041840b01d60014015800a8037039c26d8007019a1d9436180df000601ac400808d017a014c03e867b01f1005e05d9350802304f4001400d800650bc03f846d02ae003401a868906ee008c02180890dd200f497a8f5701f50036a17804b0005002ea17806f022e00ea001c01100ca50bc07186bf0006102400d8025001a02ec1ac400380ca004407186bf0016033404187410006102c075801701d20dac05b40178052000e06780650022038c35f800b019a1d943a080c1002e000c05e810901ce01d40104017819e037c032825b285e030400880e30d7e002c06687650e82019c171804d00ca004407186bf001603343b2874111662184a1780830e7602ec98785dd004a280c4b9401580e603a2008c8bd003650bc0088409002e00bc00a80b11dce003200ac015003600442048065022a1ae4012401780360044204801720ba003600680ea804b002c032874101060304066804901d5005e119942e802b00442a1806f010a185c4fa8207002a150c0378207010a004402c91a7004a002c03d8fa301ca1b8c07c805d00c500568d3836906520052008c001285e009411980cf005a009c04a80170122032406a80d7234e0a1c1bd8493002100b603280cf285e01bc119801b00162894002806d01a6011c06f802d014618c4249800d01d60bec35684b1014e156c2ee812a805b096c3b286c1285e1d0402680dd285e034c05d85dd014204b42a189f5010a55e43d54029813a50ba00dc0290816027c00d8411073a002c00280d3019e00ec07a802c80370e7400d402d80ca1b043a9942f0e821ddc46688cf017607c2015c36b01b500960228029008a102c005800501ea011c07b8065073a00e404f806d01a603ac01d8777006e233c6c58025018603e401687410d820b94466802b01b90116a17800b0002019423f800d01d6102406786c101be011412d806d0eca1d04457880f009e04741d1404f80ca1d04005800100da1d9423f800d01d6102406786c1000a037c457872b0e5a042a026c741115e203c2b98571025e116c02783a2808b002c00080d300da17742ad847f001a03ac20480cf000a011c03280c101b60e0c12d86c10eca1d0445888af0256325c1c6808b1d76200440784b10d8a037430c83a30d5e0744126400d80160004069806d000a0fb407a800d10660302006c00500160fb421a80f5285e0004069800d0ba202bc8648056801b001400580f5000201b4023808f285e02ec0378573026e0034005800100da1d94032874110f601146b48024808b50bc05d857108b6029c8e880dc803701b4005c00b0d02019403788bd000e50bc04282330036) (q (ReplayFast.packedGroup 3 0x4141dc80ad00aa0cb443b9403108e185a003d42f0006002c0004005800650bc00a80dd0002001400188bd00121024a17808301ce038c01f80bb000e007400c8572800f50bc0028003117a0024073808301ba038c01f80bb00ed00160018001285e0014003800b9b0600ca003c0070189001626d800701990006000800b019a004400280e301de50bc0098017018e003200bc00501c650bc00a80028027000ca178005002e038a005c00501c6004407380cf0d7a000ca17846d01be1d140418765006222cc4348ead0016004c00ac01f00dd002e07f92a1008231aa002c083000600140048014800b033c00d80c109b6) (ReplayFast.packedGroup 1 0x1081a00042088007285e000c00080050c4622f40778009003a01bc007826b0fda0bcc356810f0102)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38416 : (runProg 6 (evenMask 217) (s38416,get4 s38416 0) p38416).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h44 h46 h64 h94 h96 h100 h107 h116 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u108 := (R u44 Z2242 44)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s38416 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3531,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z733 71),(R (R (R Z4979 u32 32) u96 96) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1485,(R Z5730 u124 124),Z1485,Z1485⟩,⟨Z2454,Z7382,Z2454,Z2454⟩⟩,⟨⟨(R Z189 u100 100),Z3782,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z912,(R (R Z5237 u32 32) u96 96),Z912,Z912⟩,⟨Z1771,Z6029,Z1771,Z1771⟩,⟨(R (R u116 (R Z2713 u100 100) 116) u124 124),Z7779,(R (R u116 (R Z2713 u100 100) 116) u124 124),(R (R u116 (R Z2713 u100 100) 116) u124 124)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4140 u32 32) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1073,(R (R Z5432 u32 32) u96 96),Z1073,Z1073⟩,⟨(R u7 Z1984 7),Z6851,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2877⟩,⟨⟨(R u28 Z552 28),(R (R Z4738 u32 32) u96 96),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1235,(R (R Z5613 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2200,Z7044,Z2200,Z2200⟩,(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3595,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z788,(R Z5056 u124 124),Z788,Z788⟩,⟨(R Z1578 u32 32),(R Z5757 u107 107),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u121 Z2535 121),Z7480,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z286,Z3826,Z286,Z286⟩,⟨Z950,(R (R Z5283 u107 107) u124 124),Z950,Z950⟩,⟨Z1822,Z6713,Z1822,Z1822⟩,Z2758⟩,⟨⟨(R u65 Z422 65),Z4420,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1108,(R Z5497 u124 124),Z1108,Z1108⟩,⟨(R u71 Z2021 71),Z6893,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z2941 57)⟩,⟨⟨(R Z594 u108 108),Z4802,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u28 Z1302 28),(R (R Z5634 u32 32) u96 96),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u44 Z2255 44),Z7144,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3661,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z843 65),(R (R Z5117 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),(R (R Z5800 u107 107) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2586 u52 52),Z7567,(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R u7 Z314 7),Z3875,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z976,(R (R Z5345 u32 32) u96 96),Z976,Z976⟩,⟨Z1900,Z6751,Z1900,Z1900⟩,(R u62 Z2790 62)⟩,⟨⟨Z479,(R (R Z4468 u32 32) u96 96),Z479,Z479⟩,⟨(R u7 Z1148 7),Z5562,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2064,Z6919,Z2064,Z2064⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z646,(R Z4842 u100 100),Z646,Z646⟩,⟨Z1381,(R Z5664 u100 100),Z1381,Z1381⟩,⟨Z2332,Z7227,Z2332,Z2332⟩,Z3428⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3733,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z888,(R Z5155 u124 124),Z888,Z888⟩,⟨Z1726,(R Z5845 u124 124),Z1726,Z1726⟩,⟨(R u116 Z2646 116),Z7662,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z331 71),Z3992,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1017 u92 92),Z5376,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1931,Z6809,Z1931,Z1931⟩,Z2856⟩,⟨⟨Z517,(R Z4619 u107 107),Z517,Z517⟩,⟨(R Z1204 u32 32),(R (R (R Z5592 u32 32) u96 96) u100 100),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u121 Z2119 121),Z6952,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u94 Z686 94),(R Z4881 u124 124),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u28 Z1404 28),(R Z5686 u100 100),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2425,Z7277,Z2425,Z2425⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3548,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z742 71),(R (R Z4986 u32 32) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5740,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u44 Z2472 44),Z7436,(R u44 Z2472 44),(R u44 Z2472 44)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3787,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z916,(R (R (R Z5245 u32 32) u96 96) u124 124),Z916,Z916⟩,⟨Z1788,Z6047,Z1788,Z1788⟩,⟨(R (R u116 (R Z2717 u100 100) 116) u124 124),Z7802,(R (R u116 (R Z2717 u100 100) 116) u124 124),(R (R u116 (R Z2717 u100 100) 116) u124 124)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4208 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1077,(R (R Z5436 u32 32) u96 96),Z1077,Z1077⟩,⟨(R u7 Z1992 7),Z6858,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z2900 u52 52) u64 64)⟩,⟨⟨(R u44 (R u28 Z556 28) 44),(R Z4759 u107 107),(R u44 (R u28 Z556 28) 44),(R u44 (R u28 Z556 28) 44)⟩,⟨(R u121 Z1265 121),(R (R (R Z5617 u32 32) u96 96) u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u44 Z2243 44),Z7060,(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3610,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z799,Z5069,Z799,Z799⟩,⟨Z1592,(R Z5766 u124 124),Z1592,Z1592⟩,⟨(R u121 Z2544 121),Z7494,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z292,Z3831,Z292,Z292⟩,⟨Z958,(R Z5301 u124 124),Z958,Z958⟩,⟨(R u44 Z1829 44),Z6719,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u65 Z430 65),(R (R Z4432 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u94 Z1116 94),(R Z5506 u124 124),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2035,Z6898,Z2035,Z2035⟩,(R u57 Z2945 57)⟩,⟨⟨(R (R Z598 u92 92) u108 108),(R Z4824 u124 124),(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨Z1322,(R (R (R Z5641 u32 32) u96 96) u124 124),Z1322,Z1322⟩,⟨(R u44 Z2259 44),Z7183,(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3674,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z851 65),(R (R Z5121 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1692 65),(R (R Z5812 u107 107) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7587,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z318 71),Z3879,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u28 Z984 28),(R (R Z5349 u32 32) u96 96),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1908,Z6764,Z1908,Z1908⟩,Z2827⟩,⟨⟨Z484,(R Z4484 u100 100),Z484,Z484⟩,⟨(R u71 Z1163 71),Z5576,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2076,Z6925,Z2076,Z2076⟩,(R u57 Z3019 57)⟩,⟨⟨Z651,(R Z4857 u124 124),Z651,Z651⟩,⟨Z1387,(R Z5669 u100 100),Z1387,Z1387⟩,⟨(R (R Z2344 u110 110) u125 125),Z7247,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3446⟩⟩,⟨⟨⟨Z141,Z3739,Z141,Z141⟩,⟨Z895,(R Z5170 u124 124),Z895,Z895⟩,⟨Z1744,(R Z5855 u124 124),Z1744,Z1744⟩,⟨Z2651,Z7697,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z335 7),(R Z4004 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1046,(R Z5395 u124 124),Z1046,Z1046⟩,⟨(R Z1949 u46 46),Z6813,(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z2862⟩,⟨⟨Z522,Z4656,Z522,Z522⟩,⟨Z1212,(R (R (R (R Z5596 u32 32) u96 96) u100 100) u124 124),Z1212,Z1212⟩,⟨Z2136,Z6976,Z2136,Z2136⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R Z700 u110 110),(R Z4901 u124 124),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u28 Z1414 28),(R Z5698 u100 100),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2430,Z7293,Z2430,Z2430⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3569,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z749 71),(R (R Z5000 u100 100) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5746,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z7456,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3805,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z940,Z5262,Z940,Z940⟩,⟨Z1803,Z6265,Z1803,Z1803⟩,⟨Z2731,Z7824,Z2731,Z2731⟩⟩,⟨⟨Z386,(R (R Z4320 u32 32) u96 96),Z386,Z386⟩,⟨Z1088,(R (R Z5440 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u7 Z1997 7),Z6884,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2914⟩,⟨⟨(R u44 Z564 44),(R Z4772 u100 100),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u121 Z1274 121),(R (R (R Z5621 u32 32) u96 96) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u44 Z2247 44),Z7073,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z808 u96 96),(R Z5090 u100 100),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1598,(R Z5777 u124 124),Z1598,Z1598⟩,⟨(R u121 Z2551 121),Z7507,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z297,Z3840,Z297,Z297⟩,⟨Z967,(R Z5310 u124 124),Z967,Z967⟩,⟨Z1871,Z6725,Z1871,Z1871⟩,(R u62 Z2774 62)⟩,⟨⟨Z453,(R (R (R Z4436 u32 32) u96 96) u107 107),Z453,Z453⟩,⟨(R u7 Z1132 7),(R (R (R Z5512 u32 32) u96 96) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2044,Z6905,Z2044,Z2044⟩,(R u121 Z2955 121)⟩,⟨⟨Z625,(R (R (R Z4829 u32 32) u96 96) u107 107),Z625,Z625⟩,⟨(R u28 Z1346 28),(R (R Z5649 u32 32) u96 96),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u44 Z2267 44),Z7197,(R u44 Z2267 44),(R u44 Z2267 44)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3690,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z859,(R (R (R Z5125 u32 32) u96 96) u124 124),Z859,Z859⟩,⟨(R u65 Z1700 65),(R Z5821 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2633,Z7607,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z322 71),Z3883,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u116 Z1000 116),(R Z5353 u100 100),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1919,Z6784,Z1919,Z1919⟩,Z2848⟩,⟨⟨Z488,Z4536,Z488,Z488⟩,⟨(R u71 Z1171 71),Z5583,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2081 u100 100),Z6935,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u57 Z3029 57)⟩,⟨⟨Z657,Z4865,Z657,Z657⟩,⟨(R Z1391 u92 92),(R (R Z5673 u100 100) u107 107),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2401,Z7260,Z2401,Z2401⟩,Z3455⟩⟩,⟨⟨⟨Z162,Z3756,Z162,Z162⟩,⟨Z903,Z5204,Z903,Z903⟩,⟨Z1757,(R Z5860 u124 124),Z1757,Z1757⟩,⟨Z2657,Z7707,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z339 7),Z4024,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1054,Z5408,Z1054,Z1054⟩,⟨Z1963,Z6830,Z1963,Z1963⟩,Z2866⟩,⟨⟨(R Z541 u107 107),Z4696,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1224,(R (R Z5604 u32 32) u96 96),Z1224,Z1224⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z7001,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,Z3231⟩,⟨⟨(R u7 Z713 7),(R Z4912 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1461,(R Z5704 u100 100),Z1461,Z1461⟩,⟨Z2441,Z7300,Z2441,Z2441⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3586,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z779 u32 32),(R Z5034 u124 124),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1566,(R Z5752 u124 124),Z1566,Z1566⟩,⟨Z2507,Z7465,Z2507,Z2507⟩⟩,⟨⟨Z247,Z3821,Z247,Z247⟩,⟨Z944,(R Z5268 u107 107),Z944,Z944⟩,⟨(R (R Z1816 u100 100) u107 107),Z6589,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2741,Z7847,Z2741,Z2741⟩⟩,⟨⟨Z410,Z4392,Z410,Z410⟩,⟨Z1103,(R Z5464 u107 107),Z1103,Z1103⟩,⟨(R u71 Z2013 71),Z6888,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z2935 57)⟩,⟨⟨Z574,(R Z4782 u124 124),Z574,Z574⟩,⟨(R u121 Z1280 121),(R (R Z5628 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 Z2251 44),Z7119,(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3645,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z814 1),Z5111,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1603 u96 96),(R Z5788 u124 124),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2570,Z7531,Z2570,Z2570⟩⟩,⟨⟨(R u7 Z306 7),Z3866,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z971,(R (R Z5341 u32 32) u96 96),Z971,Z971⟩,⟨Z1895,Z6733,Z1895,Z1895⟩,(R u62 Z2783 62)⟩,⟨⟨Z473,(R (R Z4448 u32 32) u96 96),Z473,Z473⟩,⟨(R u7 Z1141 7),(R Z5540 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2054,Z6911,Z2054,Z2054⟩,(R u121 Z2962 121)⟩,⟨⟨Z635,(R (R Z4835 u32 32) u96 96),Z635,Z635⟩,⟨Z1358,(R Z5658 u100 100),Z1358,Z1358⟩,⟨(R Z2316 u46 46),Z7204,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3422⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3710,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z879,(R Z5134 u100 100),Z879,Z879⟩,⟨Z1706,(R Z5833 u124 124),Z1706,Z1706⟩,⟨(R u116 Z2642 116),Z7652,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z327 71),(R Z3927 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1008,Z5363,Z1008,Z1008⟩,⟨Z1923,Z6795,Z1923,Z1923⟩,Z2852⟩,⟨⟨Z503,(R Z4584 u124 124),Z503,Z503⟩,⟨Z1177,(R (R (R Z5588 u32 32) u96 96) u100 100),Z1177,Z1177⟩,⟨(R u57 Z2089 57),Z6941,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3033 57)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4872 u107 107),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u28 Z1397 28),(R (R (R Z5678 u100 100) u107 107) u124 124),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2407,Z7267,Z2407,Z2407⟩,Z3470⟩⟩,⟨⟨⟨Z166,Z3775,Z166,Z166⟩,⟨Z908,Z5216,Z908,Z908⟩,⟨(R Z1761 u100 100),(R Z5868 u124 124),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2693 116),Z7769,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4072 u32 32) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1064,(R Z5417 u124 124),Z1064,Z1064⟩,⟨(R (R Z1975 u110 110) u118 118),Z6834,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z2873⟩,⟨⟨Z546,(R Z4716 u124 124),Z546,Z546⟩,⟨Z1231,(R (R Z5609 u32 32) u96 96),Z1231,Z1231⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z7017,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u7 Z720 7),(R Z4950 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1472 u30 30),Z5711,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2450 u107 107),Z7367,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3545,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z736 71),(R (R Z4980 u32 32) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1487,(R Z5736 u124 124),Z1487,Z1487⟩,⟨(R u44 Z2459 44),Z7398,(R u44 Z2459 44),(R u44 Z2459 44)⟩⟩,⟨⟨(R Z190 u100 100),Z3783,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z913,(R (R Z5241 u32 32) u96 96),Z913,Z913⟩,⟨Z1773,Z6031,Z1773,Z1773⟩,⟨(R (R u116 Z2714 116) u124 124),Z7781,(R (R u116 Z2714 116) u124 124),(R (R u116 Z2714 116) u124 124)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4144 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1074,(R (R Z5433 u32 32) u96 96),Z1074,Z1074⟩,⟨(R u7 Z1986 7),Z6855,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2878⟩,⟨⟨(R u44 Z553 44),(R Z4749 u124 124),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u57 Z1239 57),(R (R Z5614 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2206,Z7054,Z2206,Z2206⟩,(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3596,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z791,(R (R Z5060 u32 32) u96 96),Z791,Z791⟩,⟨Z1579,(R Z5758 u107 107),Z1579,Z1579⟩,⟨(R u121 Z2538 121),Z7482,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z288,Z3827,Z288,Z288⟩,⟨Z952,(R Z5296 u124 124),Z952,Z952⟩,⟨(R u44 Z1823 44),Z6715,(R u44 Z1823 44),(R u44 Z1823 44)⟩,Z2761⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4422 u32 32) u96 96) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u94 Z1110 94),(R Z5501 u124 124),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u71 Z2022 71),Z6894,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z2942 57)⟩,⟨⟨(R (R Z595 u92 92) u108 108),(R Z4804 u107 107),(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨(R Z1313 u30 30),(R (R (R Z5636 u32 32) u96 96) u124 124),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u44 Z2256 44),Z7157,(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3663,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z845 65),(R (R (R Z5118 u32 32) u96 96) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1666 1),(R (R Z5805 u107 107) u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2589 116),Z7579,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 Z315 7),Z3876,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u28 Z978 28),(R (R Z5346 u32 32) u96 96),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1902,Z6753,Z1902,Z1902⟩,(R u62 Z2792 62)⟩,⟨⟨Z480,(R Z4469 u100 100),Z480,Z480⟩,⟨(R u7 Z1149 7),(R Z5564 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2070,Z6920,Z2070,Z2070⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z647,(R Z4843 u100 100),Z647,Z647⟩,⟨Z1384,(R Z5665 u100 100),Z1384,Z1384⟩,⟨Z2334,Z7237,Z2334,Z2334⟩,Z3430⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3735,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z891,(R Z5157 u107 107),Z891,Z891⟩,⟨Z1729,(R Z5848 u124 124),Z1729,Z1729⟩,⟨(R u116 Z2647 116),Z7668,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z332 71),Z3996,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1023,(R Z5380 u124 124),Z1023,Z1023⟩,⟨Z1937,Z6810,Z1937,Z1937⟩,Z2858⟩,⟨⟨Z518,Z4632,Z518,Z518⟩,⟨Z1205,(R (R (R Z5593 u32 32) u96 96) u100 100),Z1205,Z1205⟩,⟨(R u121 Z2126 121),Z6954,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3069 u107 107) u124 124)⟩,⟨⟨Z689,(R Z4887 u124 124),Z689,Z689⟩,⟨(R u28 Z1408 28),(R (R Z5691 u100 100) u124 124),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2426,Z7278,Z2426,Z2426⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3550,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z745 71),(R (R Z4987 u32 32) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5741 u124 124),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7437,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3789,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z917,(R Z5248 u100 100),Z917,Z917⟩,⟨Z1789,Z6057,Z1789,Z1789⟩,⟨(R (R u116 (R Z2718 u100 100) 116) u124 124),Z7811,(R (R u116 (R Z2718 u100 100) 116) u124 124),(R (R u116 (R Z2718 u100 100) 116) u124 124)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4220 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1079,(R (R Z5437 u32 32) u96 96),Z1079,Z1079⟩,⟨(R u7 Z1993 7),Z6864,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z2904 u52 52) u64 64)⟩,⟨⟨(R u28 Z560 28),(R Z4766 u124 124),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u121 Z1268 121),(R (R (R Z5618 u32 32) u96 96) u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u44 Z2244 44),Z7061,(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3611,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z802,(R Z5071 u124 124),Z802,Z802⟩,⟨Z1594,Z5768,Z1594,Z1594⟩,⟨(R u121 Z2547 121),Z7503,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z294,Z3833,Z294,Z294⟩,⟨Z961,(R Z5305 u124 124),Z961,Z961⟩,⟨Z1831,Z6720,Z1831,Z1831⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4433 u32 32) u96 96) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u94 Z1119 94),(R Z5508 u124 124),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2038,Z6900,Z2038,Z2038⟩,(R u57 Z2946 57)⟩,⟨⟨Z599,(R (R (R Z4826 u32 32) u96 96) u100 100),Z599,Z599⟩,⟨(R u94 Z1331 94),(R (R (R Z5645 u32 32) u96 96) u124 124),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u44 Z2260 44),Z7193,(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3675,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z853 65),(R (R Z5122 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1694 65),(R Z5813 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,Z7597,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z319 71),Z3880,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u28 Z987 28),(R (R (R Z5350 u32 32) u96 96) u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1909,Z6779,Z1909,Z1909⟩,Z2830⟩,⟨⟨Z485,(R Z4500 u100 100),Z485,Z485⟩,⟨(R u71 Z1165 71),(R Z5579 u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2077 u100 100),Z6926,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u57 Z3020 57)⟩,⟨⟨Z652,(R Z4859 u107 107),Z652,Z652⟩,⟨(R Z1388 u92 92),(R (R Z5670 u100 100) u124 124),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7257,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3447⟩⟩,⟨⟨⟨Z156,Z3741,Z156,Z156⟩,⟨Z897,(R Z5185 u124 124),Z897,Z897⟩,⟨Z1746,Z5857,Z1746,Z1746⟩,⟨Z2652,Z7698,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z336 7),Z4008,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1049,(R Z5401 u124 124),Z1049,Z1049⟩,⟨(R Z1950 u46 46),Z6817,(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z2863⟩,⟨⟨Z525,(R Z4668 u124 124),Z525,Z525⟩,⟨Z1215,(R (R (R Z5597 u32 32) u96 96) u100 100),Z1215,Z1215⟩,⟨(R u44 Z2151 44),Z6983,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z705,(R Z4903 u124 124),Z705,Z705⟩,⟨(R (R u28 Z1419 28) u32 32),(R (R Z5700 u100 100) u124 124),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨Z2431,Z7294,Z2431,Z2431⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3570,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z751 71),(R Z5010 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R u94 Z1547 94) u96 96),Z5747,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R (R Z2504 u110 110) u128 128),Z7460,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3806,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z941,Z5264,Z941,Z941⟩,⟨(R (R Z1813 u100 100) u107 107),Z6513,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2735,Z7826,Z2735,Z2735⟩⟩,⟨⟨Z387,(R Z4336 u107 107),Z387,Z387⟩,⟨(R Z1098 u30 30),(R (R (R Z5441 u32 32) u96 96) u124 124),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2007 71),Z6885,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u116 Z2923 116)⟩,⟨⟨(R u44 (R u28 Z565 28) 44),Z4774,(R u44 (R u28 Z565 28) 44),(R u44 (R u28 Z565 28) 44)⟩,⟨(R u121 Z1276 121),(R (R (R Z5622 u32 32) u96 96) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u44 Z2248 44),Z7074,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3322⟩⟩,⟨⟨⟨Z35,Z3635,Z35,Z35⟩,⟨(R Z809 u96 96),Z5098,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R Z1600 u96 96),(R Z5781 u124 124),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2556,Z7513,Z2556,Z2556⟩⟩,⟨⟨Z298,Z3841,Z298,Z298⟩,⟨Z968,(R Z5312 u124 124),Z968,Z968⟩,⟨Z1879,Z6726,Z1879,Z1879⟩,(R u62 Z2777 62)⟩,⟨⟨Z459,(R (R Z4440 u32 32) u96 96),Z459,Z459⟩,⟨(R u7 Z1135 7),(R (R Z5513 u32 32) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2047,Z6906,Z2047,Z2047⟩,(R u121 Z2956 121)⟩,⟨⟨Z629,(R (R Z4832 u32 32) u96 96),Z629,Z629⟩,⟨(R u28 Z1347 28),(R (R (R Z5650 u32 32) u96 96) u124 124),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2295,Z7199,Z2295,Z2295⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3691,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z864,(R (R Z5126 u32 32) u96 96),Z864,Z864⟩,⟨(R u65 Z1701 65),(R Z5826 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2634 u52 52),Z7613,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z324 71),Z3884,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1002,(R Z5356 u100 100),Z1002,Z1002⟩,⟨Z1920,Z6790,Z1920,Z1920⟩,Z2849⟩,⟨⟨Z491,(R Z4548 u124 124),Z491,Z491⟩,⟨(R u71 Z1172 71),(R Z5584 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2082 u100 100),Z6937,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u57 Z3030 57)⟩,⟨⟨Z663,(R Z4866 u124 124),Z663,Z663⟩,⟨(R Z1392 u92 92),(R (R Z5674 u100 100) u107 107),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2402,Z7262,Z2402,Z2402⟩,Z3456⟩⟩,⟨⟨⟨Z163,Z3757,Z163,Z163⟩,⟨Z904,(R (R Z5209 u32 32) u96 96),Z904,Z904⟩,⟨Z1758,(R Z5862 u124 124),Z1758,Z1758⟩,⟨Z2658,Z7713,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z340 7),Z4036,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1056,(R Z5410 u124 124),Z1056,Z1056⟩,⟨(R (R Z1971 u110 110) u118 118),Z6831,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z2868⟩,⟨⟨(R Z543 u107 107),Z4700,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1227,(R (R Z5605 u32 32) u96 96),Z1227,Z1227⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z7006,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u7 Z714 7),(R Z4919 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1464,(R (R Z5705 u100 100) u124 124),Z1464,Z1464⟩,⟨Z2443,Z7302,Z2443,Z2443⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z780,(R Z5045 u124 124),Z780,Z780⟩,⟨(R Z1574 u32 32),(R Z5753 u107 107),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u57 Z2509 57),Z7467,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z267,Z3823,Z267,Z267⟩,⟨Z945,Z5271,Z945,Z945⟩,⟨(R Z1817 u107 107),Z6597,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2743⟩,⟨⟨(R u65 Z415 65),Z4396,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u94 Z1104 94),Z5468,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u71 Z2016 71),Z6889,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2936 57)⟩,⟨⟨Z577,Z4783,Z577,Z577⟩,⟨Z1282,(R (R (R Z5630 u32 32) u96 96) u124 124),Z1282,Z1282⟩,⟨(R u44 Z2252 44),Z7121,(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3647,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z817 1),(R Z5113 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1604 u96 96),(R (R Z5794 u107 107) u124 124),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R Z2581 u52 52),Z7538,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R u7 Z308 7),Z3868,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u28 Z972 28),(R (R Z5342 u32 32) u96 96),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1897,Z6739,Z1897,Z1897⟩,(R u62 Z2786 62)⟩,⟨⟨Z476,(R (R Z4456 u32 32) u96 96),Z476,Z476⟩,⟨(R u7 Z1143 7),Z5541,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2055,Z6912,Z2055,Z2055⟩,(R u121 Z2963 121)⟩,⟨⟨Z638,(R (R (R Z4836 u32 32) u96 96) u124 124),Z638,Z638⟩,⟨Z1359,(R Z5660 u100 100),Z1359,Z1359⟩,⟨(R Z2318 u46 46),Z7206,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3424⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3713,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z882,(R (R Z5136 u100 100) u124 124),Z882,Z882⟩,⟨Z1712,(R Z5835 u124 124),Z1712,Z1712⟩,⟨(R u116 Z2643 116),Z7655,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z328 71),Z3976,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u116 Z1009 116),Z5367,(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z1924,Z6799,Z1924,Z1924⟩,Z2853⟩,⟨⟨Z506,(R Z4595 u107 107),Z506,Z506⟩,⟨Z1182,(R (R (R (R Z5589 u32 32) u96 96) u100 100) u107 107),Z1182,Z1182⟩,⟨(R u57 Z2095 57),Z6943,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3034 57)⟩,⟨⟨Z679,(R Z4873 u107 107),Z679,Z679⟩,⟨(R u28 Z1398 28),(R (R Z5679 u100 100) u107 107),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2408,Z7269,Z2408,Z2408⟩,Z3471⟩⟩,⟨⟨⟨Z181,Z3776,Z181,Z181⟩,⟨Z909,Z5234,Z909,Z909⟩,⟨(R Z1762 u100 100),(R Z5869 u124 124),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2696 116),Z7771,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4076 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1067,Z5427,Z1067,Z1067⟩,⟨(R (R Z1976 u110 110) u118 118),Z6838,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z2874⟩,⟨⟨Z547,(R Z4724 u124 124),Z547,Z547⟩,⟨(R Z1232 u96 96),(R (R Z5610 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u44 Z2194 44),Z7021,(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3254⟩,⟨⟨(R u7 Z722 7),(R (R Z4953 u32 32) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u94 Z1475 94),Z5712,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2451,Z7369,Z2451,Z2451⟩,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3546,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z739 71),(R (R (R Z4982 u32 32) u96 96) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1499 u125 125),Z5738,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u44 Z2461 44),Z7400,(R u44 Z2461 44),(R u44 Z2461 44)⟩⟩,⟨⟨(R Z191 u100 100),Z3784,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z914,(R (R Z5243 u32 32) u96 96),Z914,Z914⟩,⟨Z1782,Z6041,Z1782,Z1782⟩,⟨(R u116 (R Z2715 u100 100) 116),Z7790,(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4184 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1075,(R (R (R Z5434 u32 32) u96 96) u107 107),Z1075,Z1075⟩,⟨(R u7 Z1987 7),Z6856,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2888⟩,⟨⟨(R u28 Z554 28),Z4754,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u57 Z1242 57),(R (R (R Z5615 u32 32) u96 96) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,Z7055,Z2207,Z2207⟩,(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3606,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z795,(R Z5061 u100 100),Z795,Z795⟩,⟨Z1590,(R (R Z5759 u107 107) u124 124),Z1590,Z1590⟩,⟨(R u121 Z2541 121),Z7490,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z289,Z3829,Z289,Z289⟩,⟨Z954,Z5299,Z954,Z954⟩,⟨Z1825,Z6716,Z1825,Z1825⟩,Z2764⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4424 u32 32) u96 96) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u94 Z1113 94),Z5502,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u71 Z2023 71),Z6895,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z2943 57)⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R (R Z4813 u32 32) u96 96),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R u94 Z1319 94),(R (R Z5639 u32 32) u96 96),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u44 Z2257 44),Z7158,(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3665,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z847 65),(R (R Z5119 u32 32) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1672 1),(R (R Z5809 u107 107) u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2590 116),Z7581,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u7 Z316 7),Z3877,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u28 Z981 28),(R (R Z5347 u32 32) u96 96),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1903,Z6755,Z1903,Z1903⟩,Z2825⟩,⟨⟨Z481,(R Z4472 u100 100),Z481,Z481⟩,⟨(R u71 Z1158 71),Z5565,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2071,Z6923,Z2071,Z2071⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z649,(R (R Z4847 u100 100) u124 124),Z649,Z649⟩,⟨Z1385,(R Z5667 u100 100),Z1385,Z1385⟩,⟨Z2336,Z7240,Z2336,Z2336⟩,Z3443⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3737,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z892,(R Z5161 u107 107),Z892,Z892⟩,⟨Z1735,(R Z5850 u124 124),Z1735,Z1735⟩,⟨(R u116 Z2648 116),Z7672,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z3998 u32 32) u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1032,(R Z5383 u107 107),Z1032,Z1032⟩,⟨(R Z1945 u46 46),Z6811,(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z2859⟩,⟨⟨Z519,(R Z4644 u124 124),Z519,Z519⟩,⟨(R Z1207 u32 32),(R (R (R Z5594 u32 32) u96 96) u100 100),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2128 121),Z6964,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u94 Z692 94),(R Z4892 u124 124),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u28 Z1409 28),(R Z5694 u100 100),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2427,Z7284,Z2427,Z2427⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3564,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z746 71),(R (R (R Z4989 u32 32) u96 96) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5744,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2489,Z7453,Z2489,Z2489⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3801,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z926,(R (R Z5249 u100 100) u107 107),Z926,Z926⟩,⟨Z1790,Z6067,Z1790,Z1790⟩,⟨Z2719,Z7818,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z369 71),(R Z4248 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1082,(R (R Z5438 u32 32) u96 96),Z1082,Z1082⟩,⟨(R u7 Z1995 7),Z6866,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u116 Z2910 116)⟩,⟨⟨(R u44 (R u28 Z562 28) 44),Z4769,(R u44 (R u28 Z562 28) 44),(R u44 (R u28 Z562 28) 44)⟩,⟨(R u121 Z1270 121),(R (R (R Z5619 u32 32) u96 96) u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u44 Z2245 44),Z7068,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z805 u96 96),(R (R Z5075 u32 32) u96 96),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1595,(R Z5772 u124 124),Z1595,Z1595⟩,⟨(R u121 Z2548 121),Z7504,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z295,Z3837,Z295,Z295⟩,⟨Z964,Z5307,Z964,Z964⟩,⟨(R u44 Z1833 44),Z6723,(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨Z436,(R (R (R Z4434 u32 32) u96 96) u107 107),Z436,Z436⟩,⟨(R Z1125 u118 118),(R (R (R Z5509 u32 32) u96 96) u100 100),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2041,Z6902,Z2041,Z2041⟩,(R u57 Z2947 57)⟩,⟨⟨Z609,(R (R Z4827 u32 32) u96 96),Z609,Z609⟩,⟨(R (R Z1338 u92 92) u122 122),(R (R Z5647 u32 32) u96 96),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R u44 Z2261 44),Z7194,(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3677,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z854 65),(R (R Z5123 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1695 65),(R (R Z5814 u107 107) u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2629,Z7599,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z320 71),Z3881,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z997,(R (R Z5351 u32 32) u96 96),Z997,Z997⟩,⟨Z1911,Z6780,Z1911,Z1911⟩,Z2836⟩,⟨⟨Z486,(R Z4501 u100 100),Z486,Z486⟩,⟨(R u71 Z1167 71),Z5581,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2078 u100 100),Z6932,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u57 Z3021 57)⟩,⟨⟨Z653,Z4861,Z653,Z653⟩,⟨(R Z1389 u92 92),(R Z5671 u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7258,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3449⟩⟩,⟨⟨⟨Z160,Z3750,Z160,Z160⟩,⟨Z899,(R Z5188 u124 124),Z899,Z899⟩,⟨Z1755,(R Z5858 u124 124),Z1755,Z1755⟩,⟨Z2655,Z7704,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z337 7),(R Z4016 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1050,Z5404,Z1050,Z1050⟩,⟨Z1951,Z6818,Z1951,Z1951⟩,Z2864⟩,⟨⟨Z531,Z4684,Z531,Z531⟩,⟨Z1220,(R (R (R Z5599 u32 32) u96 96) u107 107),Z1220,Z1220⟩,⟨(R Z2161 u46 46),Z6985,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,⟨⟨(R u7 Z707 7),Z4907,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1447,(R Z5701 u100 100),Z1447,Z1447⟩,⟨Z2435,Z7298,Z2435,Z2435⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3583,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z758,(R Z5019 u124 124),Z758,Z758⟩,⟨Z1553,(R Z5748 u124 124),Z1553,Z1553⟩,⟨(R (R Z2505 u108 108) u128 128),Z7461,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3809,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z942,Z5265,Z942,Z942⟩,⟨(R Z1814 u100 100),Z6515,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2738,Z7831,Z2738,Z2738⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4372 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1101 u30 30),(R (R Z5442 u32 32) u96 96),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2010 71),Z6886,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨(R u44 (R u28 Z566 28) 44),(R Z4775 u107 107),(R u44 (R u28 Z566 28) 44),(R u44 (R u28 Z566 28) 44)⟩,⟨(R u121 Z1277 121),(R (R (R (R Z5623 u32 32) u96 96) u107 107) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 Z2249 44),Z7075,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3642,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z810 u96 96),(R (R Z5102 u32 32) u96 96),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R Z1601 u96 96),(R Z5784 u124 124),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2560,Z7515,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z304 7),Z3854,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z969,(R (R Z5314 u32 32) u96 96),Z969,Z969⟩,⟨Z1893,Z6731,Z1893,Z1893⟩,(R u62 Z2780 62)⟩,⟨⟨Z469,(R (R Z4441 u32 32) u96 96),Z469,Z469⟩,⟨(R u7 Z1137 7),(R (R (R Z5519 u32 32) u96 96) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2052,Z6909,Z2052,Z2052⟩,(R u121 Z2957 121)⟩,⟨⟨Z631,(R (R Z4833 u32 32) u96 96),Z631,Z631⟩,⟨(R u28 Z1349 28),(R (R (R Z5652 u32 32) u96 96) u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2310,Z7202,Z2310,Z2310⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3694,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z875,(R Z5127 u100 100),Z875,Z875⟩,⟨(R u65 Z1703 65),(R Z5830 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2635 u52 52),Z7634,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z325 71),Z3885,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u116 Z1003 116),(R Z5359 u100 100),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z1921,Z6793,Z1921,Z1921⟩,Z2850⟩,⟨⟨Z493,(R Z4556 u107 107),Z493,Z493⟩,⟨(R u71 Z1174 71),(R Z5586 u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,Z6938,Z2083,Z2083⟩,(R u57 Z3031 57)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4869 u107 107),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1393,(R (R Z5676 u100 100) u107 107),Z1393,Z1393⟩,⟨Z2404,Z7265,Z2404,Z2404⟩,Z3458⟩⟩,⟨⟨⟨Z164,Z3759,Z164,Z164⟩,⟨Z905,Z5211,Z905,Z905⟩,⟨(R Z1759 u100 100),(R Z5864 u124 124),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2659,Z7715,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z341 7),(R Z4044 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1058,(R Z5413 u124 124),Z1058,Z1058⟩,⟨(R Z1973 u118 118),Z6832,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2869⟩,⟨⟨(R Z544 u107 107),(R Z4704 u124 124),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R Z1229 u96 96),(R (R (R Z5606 u32 32) u96 96) u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R Z2186 u108 108) u122 122),Z7008,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u7 Z716 7),(R (R Z4924 u32 32) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1469 u30 30),(R (R Z5707 u100 100) u124 124),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2448 u107 107),Z7337,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z783 u32 32),(R Z5052 u124 124),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1575 u32 32),(R Z5754 u107 107),(R Z1575 u32 32),(R Z1575 u32 32)⟩,⟨(R u57 Z2512 57),Z7469,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z269,Z3824,Z269,Z269⟩,⟨Z947,(R Z5275 u124 124),Z947,Z947⟩,⟨Z1819,Z6649,Z1819,Z1819⟩,Z2744⟩,⟨⟨(R u65 Z418 65),Z4408,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1105,(R Z5476 u107 107),Z1105,Z1105⟩,⟨(R u71 Z2018 71),Z6890,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2939 57)⟩,⟨⟨Z583,(R (R Z4786 u32 32) u96 96),Z583,Z583⟩,⟨Z1288,(R (R Z5631 u32 32) u96 96),Z1288,Z1288⟩,⟨(R u44 Z2253 44),Z7137,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3649,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z823 1),(R (R (R Z5115 u32 32) u96 96) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1605,(R Z5795 u107 107),Z1605,Z1605⟩,⟨(R Z2582 u52 52),Z7539,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u7 Z309 7),Z3873,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z973,(R (R (R Z5343 u32 32) u96 96) u107 107),Z973,Z973⟩,⟨Z1898,Z6749,Z1898,Z1898⟩,(R u62 Z2787 62)⟩,⟨⟨Z477,(R (R (R Z4462 u32 32) u96 96) u124 124),Z477,Z477⟩,⟨(R u7 Z1145 7),Z5545,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2058,Z6916,Z2058,Z2058⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z641,(R (R Z4837 u32 32) u96 96),Z641,Z641⟩,⟨Z1378,(R (R Z5661 u100 100) u124 124),Z1378,Z1378⟩,⟨(R Z2320 u46 46),Z7216,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3425⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3719,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z885,(R Z5139 u107 107),Z885,Z885⟩,⟨Z1723,(R Z5837 u124 124),Z1723,Z1723⟩,⟨(R u116 Z2644 116),Z7659,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z329 71),Z3979,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u116 Z1012 116),Z5369,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z1925,Z6806,Z1925,Z1925⟩,Z2854⟩,⟨⟨Z514,(R Z4596 u107 107),Z514,Z514⟩,⟨Z1195,(R (R (R Z5590 u32 32) u96 96) u100 100),Z1195,Z1195⟩,⟨(R u121 Z2115 121),Z6945,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u94 Z681 94),(R (R Z4874 u107 107) u124 124),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u28 Z1402 28),(R Z5682 u100 100),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2413,Z7271,Z2413,Z2413⟩,Z3472⟩⟩,⟨⟨⟨Z184,Z3778,Z184,Z184⟩,⟨Z910,(R (R (R Z5235 u32 32) u96 96) u100 100),Z910,Z910⟩,⟨(R Z1764 u100 100),(R Z5871 u124 124),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2699 116),Z7775,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4116 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1070,(R Z5429 u124 124),Z1070,Z1070⟩,⟨Z1977,Z6848,Z1977,Z1977⟩,Z2875⟩,⟨⟨(R u28 Z549 28),(R Z4732 u124 124),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R Z1233 u96 96),(R (R Z5611 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u44 Z2196 44),Z7028,(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3255⟩,⟨⟨(R u7 Z723 7),(R (R Z4966 u32 32) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u94 Z1476 94),(R Z5715 u124 124),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R Z2452 u107 107),Z7378,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3547,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z740 71),(R (R Z4985 u32 32) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5739,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2463,Z7412,Z2463,Z2463⟩⟩,⟨⟨(R Z192 u100 100),Z3786,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z915,(R (R Z5244 u32 32) u96 96),Z915,Z915⟩,⟨Z1787,Z6043,Z1787,Z1787⟩,⟨(R (R u116 (R Z2716 u100 100) 116) u124 124),Z7798,(R (R u116 (R Z2716 u100 100) 116) u124 124),(R (R u116 (R Z2716 u100 100) 116) u124 124)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4204 u32 32) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1076,(R (R Z5435 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u7 Z1990 7),Z6857,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z2899 u52 52) u64 64)⟩,⟨⟨(R u44 Z555 44),(R (R Z4755 u32 32) u96 96),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u57 Z1248 57),(R (R Z5616 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2215,Z7059,Z2215,Z2215⟩,(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3609,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z797,(R Z5064 u107 107),Z797,Z797⟩,⟨Z1591,(R Z5760 u107 107),Z1591,Z1591⟩,⟨(R u121 Z2542 121),Z7492,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z291,Z3830,Z291,Z291⟩,⟨Z956,Z5300,Z956,Z956⟩,⟨(R u44 Z1827 44),Z6717,(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u65 Z428 65),(R (R Z4428 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1114,(R Z5504 u124 124),Z1114,Z1114⟩,⟨Z2030,Z6896,Z2030,Z2030⟩,(R u57 Z2944 57)⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R Z4817 u107 107),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨(R u94 Z1320 94),(R (R Z5640 u32 32) u96 96),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u44 Z2258 44),Z7176,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3670,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z849 65),(R (R Z5120 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),(R Z5810 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2602 116),Z7582,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3878,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z982,(R (R Z5348 u32 32) u96 96),Z982,Z982⟩,⟨Z1905,Z6761,Z1905,Z1905⟩,Z2826⟩,⟨⟨Z482,(R (R Z4480 u100 100) u107 107),Z482,Z482⟩,⟨(R u71 Z1161 71),(R Z5575 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2072,Z6924,Z2072,Z2072⟩,Z3018⟩,⟨⟨Z650,Z4849,Z650,Z650⟩,⟨Z1386,(R Z5668 u100 100),Z1386,Z1386⟩,⟨(R (R Z2342 u110 110) u125 125),Z7241,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3445⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3738,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z894,(R (R Z5163 u107 107) u124 124),Z894,Z894⟩,⟨Z1743,(R Z5852 u124 124),Z1743,Z1743⟩,⟨(R u116 Z2649 116),Z7673,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z334,(R (R Z4000 u32 32) u96 96),Z334,Z334⟩,⟨Z1044,(R (R Z5388 u107 107) u124 124),Z1044,Z1044⟩,⟨(R Z1948 u46 46),Z6812,(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z2860⟩,⟨⟨Z520,Z4645,Z520,Z520⟩,⟨Z1209,(R (R (R Z5595 u32 32) u96 96) u100 100),Z1209,Z1209⟩,⟨(R Z2131 u107 107),Z6975,(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u94 Z695 94),(R Z4899 u124 124),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u28 Z1410 28),(R (R Z5696 u100 100) u124 124),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2429,Z7286,Z2429,Z2429⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3566,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z748 71),(R (R Z4990 u32 32) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z5745 u124 124),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z7454,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3803,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z938,(R (R Z5256 u100 100) u124 124),Z938,Z938⟩,⟨Z1791,Z6083,Z1791,Z1791⟩,⟨Z2729,Z7822,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4264 u32 32) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1083,(R (R Z5439 u32 32) u96 96),Z1083,Z1083⟩,⟨(R u7 Z1996 7),Z6869,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u116 Z2911 116)⟩,⟨⟨(R u28 Z563 28),Z4770,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u121 Z1271 121),(R (R (R Z5620 u32 32) u96 96) u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u44 Z2246 44),Z7069,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3620,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z807 u96 96),(R (R Z5089 u32 32) u96 96),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1597,Z5776,Z1597,Z1597⟩,⟨(R u121 Z2550 121),Z7505,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z296,Z3839,Z296,Z296⟩,⟨Z966,(R Z5308 u124 124),Z966,Z966⟩,⟨(R u44 Z1836 44),Z6724,(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R Z2771 u125 125)⟩,⟨⟨Z440,(R (R (R Z4435 u32 32) u96 96) u107 107),Z440,Z440⟩,⟨Z1129,(R (R Z5511 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2042,Z6903,Z2042,Z2042⟩,(R u57 Z2948 57)⟩,⟨⟨Z615,(R (R Z4828 u32 32) u96 96),Z615,Z615⟩,⟨Z1341,(R (R (R Z5648 u32 32) u96 96) u124 124),Z1341,Z1341⟩,⟨(R u44 Z2262 44),Z7195,(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3689,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z856 65),(R (R Z5124 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1698 65),(R (R Z5816 u107 107) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,Z7605,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z321 71),Z3882,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z999,(R Z5352 u100 100),Z999,Z999⟩,⟨Z1914,Z6782,Z1914,Z1914⟩,Z2839⟩,⟨⟨Z487,(R (R Z4508 u100 100) u124 124),Z487,Z487⟩,⟨(R u71 Z1169 71),(R Z5582 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2079 u100 100),Z6933,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u57 Z3022 57)⟩,⟨⟨Z654,Z4862,Z654,Z654⟩,⟨(R Z1390 u92 92),(R (R Z5672 u100 100) u107 107),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2347 u125 125),Z7259,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3454⟩⟩,⟨⟨⟨Z161,Z3754,Z161,Z161⟩,⟨Z902,(R Z5192 u124 124),Z902,Z902⟩,⟨Z1756,Z5859,Z1756,Z1756⟩,⟨Z2656,Z7705,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z338 7),Z4020,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1053,(R Z5406 u124 124),Z1053,Z1053⟩,⟨Z1957,Z6824,Z1957,Z1957⟩,Z2865⟩,⟨⟨Z540,(R Z4688 u124 124),Z540,Z540⟩,⟨Z1221,(R (R Z5602 u32 32) u96 96),Z1221,Z1221⟩,⟨Z2171,Z6987,Z2171,Z2171⟩,Z3211⟩,⟨⟨(R u7 Z710 7),(R (R Z4908 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1458,(R (R Z5703 u100 100) u124 124),Z1458,Z1458⟩,⟨Z2437,Z7299,Z2437,Z2437⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3585,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z771,(R (R Z5027 u107 107) u124 124),Z771,Z771⟩,⟨Z1565,(R Z5750 u124 124),Z1565,Z1565⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z7463,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3818,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z943,(R Z5266 u124 124),Z943,Z943⟩,⟨(R (R Z1815 u100 100) u107 107),Z6581,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2740,Z7836,Z2740,Z2740⟩⟩,⟨⟨(R u1 Z398 1),(R Z4376 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1102 u30 30),(R Z5444 u100 100),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2012 71),Z6887,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z2933 57)⟩,⟨⟨Z573,Z4776,Z573,Z573⟩,⟨(R u121 Z1279 121),(R (R (R Z5624 u32 32) u96 96) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 Z2250 44),Z7106,(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3644,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z811,(R Z5106 u107 107),Z811,Z811⟩,⟨(R Z1602 u96 96),(R Z5786 u124 124),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2567,Z7517,Z2567,Z2567⟩⟩,⟨⟨(R u7 Z305 7),Z3861,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z970,(R (R (R Z5340 u32 32) u96 96) u100 100),Z970,Z970⟩,⟨Z1894,Z6732,Z1894,Z1894⟩,(R u62 Z2781 62)⟩,⟨⟨Z470,(R (R Z4443 u32 32) u96 96),Z470,Z470⟩,⟨(R u7 Z1139 7),(R (R Z5530 u100 100) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2053,Z6910,Z2053,Z2053⟩,(R u121 Z2961 121)⟩,⟨⟨Z632,(R (R Z4834 u32 32) u96 96),Z632,Z632⟩,⟨Z1352,(R (R Z5654 u100 100) u107 107),Z1352,Z1352⟩,⟨Z2313,Z7203,Z2313,Z2313⟩,Z3410⟩⟩,⟨⟨⟨Z87,Z3696,Z87,Z87⟩,⟨Z877,(R Z5131 u100 100),Z877,Z877⟩,⟨(R u65 Z1704 65),Z5831,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2640 116),Z7636,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z326 71),Z3886,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u116 Z1006 116),(R (R Z5361 u100 100) u124 124),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1922,Z6794,Z1922,Z1922⟩,Z2851⟩,⟨⟨Z499,Z4564,Z499,Z499⟩,⟨(R u71 Z1175 71),(R (R (R Z5587 u32 32) u96 96) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2086 57),Z6939,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3032 57)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4870 u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u28 Z1396 28),(R (R Z5677 u100 100) u107 107),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2405,Z7266,Z2405,Z2405⟩,Z3469⟩⟩,⟨⟨⟨Z165,Z3763,Z165,Z165⟩,⟨Z906,Z5212,Z906,Z906⟩,⟨(R Z1760 u100 100),(R Z5866 u124 124),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2665,Z7717,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z342 7),Z4048,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1062,Z5414,Z1062,Z1062⟩,⟨(R (R Z1974 u110 110) u118 118),Z6833,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z2872⟩,⟨⟨(R Z545 u107 107),Z4708,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1230 u96 96),(R (R (R Z5608 u32 32) u96 96) u107 107),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7009,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u7 Z719 7),(R (R Z4939 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1470 u30 30),(R Z5708 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2449 u107 107),Z7362,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3594,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z785,(R Z5054 u124 124),Z785,Z785⟩,⟨(R Z1576 u32 32),(R Z5756 u107 107),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨(R u57 Z2518 57),Z7473,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z270,Z3825,Z270,Z270⟩,⟨Z948,(R Z5281 u107 107),Z948,Z948⟩,⟨(R u44 Z1820 44),Z6685,(R u44 Z1820 44),(R u44 Z1820 44)⟩,Z2757⟩,⟨⟨(R u65 Z421 65),(R Z4416 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u94 Z1107 94),(R (R Z5479 u107 107) u124 124),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u71 Z2019 71),Z6892,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2940 57)⟩,⟨⟨(R Z593 u92 92),(R (R Z4800 u32 32) u96 96),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u28 Z1290 28),(R (R Z5632 u32 32) u96 96),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u44 Z2254 44),Z7142,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3651,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z840 65),(R (R Z5116 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1659,(R Z5796 u107 107),Z1659,Z1659⟩,⟨Z2585,Z7558,Z2585,Z2585⟩⟩,⟨⟨(R u7 Z312 7),Z3874,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u28 Z975 28),(R (R Z5344 u32 32) u96 96),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1899,Z6750,Z1899,Z1899⟩,(R u62 Z2789 62)⟩,⟨⟨Z478,(R (R (R Z4464 u32 32) u96 96) u124 124),Z478,Z478⟩,⟨(R u7 Z1146 7),(R Z5549 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2059,Z6918,Z2059,Z2059⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z644,(R (R Z4840 u100 100) u107 107),Z644,Z644⟩,⟨Z1379,(R (R Z5663 u100 100) u107 107),Z1379,Z1379⟩,⟨Z2321,Z7221,Z2321,Z2321⟩,Z3427⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3732,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z887,(R Z5146 u124 124),Z887,Z887⟩,⟨Z1724,(R Z5841 u124 124),Z1724,Z1724⟩,⟨(R u116 Z2645 116),Z7660,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z330 71),Z3984,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u116 Z1015 116),(R Z5371 u124 124),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z1928,Z6807,Z1928,Z1928⟩,Z2855⟩,⟨⟨Z515,(R (R Z4616 u107 107) u124 124),Z515,Z515⟩,⟨(R Z1203 u32 32),(R (R (R Z5591 u32 32) u96 96) u100 100),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2117 121),Z6950,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u94 Z684 94),(R Z4875 u107 107),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u28 Z1403 28),(R (R Z5685 u100 100) u124 124),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2415,Z7273,Z2415,Z2415⟩,Z3473⟩⟩,⟨⟨⟨Z188,Z3780,Z188,Z188⟩,⟨Z911,(R (R Z5236 u32 32) u96 96),Z911,Z911⟩,⟨Z1765,(R Z5872 u124 124),Z1765,Z1765⟩,⟨(R u116 Z2705 116),Z7777,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4139 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1072,(R (R (R Z5431 u32 32) u96 96) u100 100),Z1072,Z1072⟩,⟨(R u7 Z1981 7),Z6849,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2876⟩,⟨⟨Z551,Z4736,Z551,Z551⟩,⟨(R Z1234 u96 96),(R (R Z5612 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u44 Z2198 44),Z7038,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3257⟩,⟨⟨(R u7 Z725 7),Z4978,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u94 Z1481 94),(R (R Z5723 u107 107) u124 124),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R Z2453 u107 107),Z7380,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3528⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38416 ok38416)
