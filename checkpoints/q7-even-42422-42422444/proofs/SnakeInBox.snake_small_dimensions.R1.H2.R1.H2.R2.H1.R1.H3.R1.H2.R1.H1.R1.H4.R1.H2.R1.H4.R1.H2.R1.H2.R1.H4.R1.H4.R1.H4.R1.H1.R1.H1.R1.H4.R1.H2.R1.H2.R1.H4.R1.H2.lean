import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
private def s38349 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424633) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 125356406571108) (lf 1351717) (lf 1351717)) (node (lf 663621) (lf 8855473106447699329120) (lf 663621) (lf 663621)) (node (lf 1908841) (lf 828753601907441700) (lf 1908841) (lf 1908841))) (node (node (lf 112711552868493) (lf 1008918473160097803) (lf 112711552868493) (lf 112711552868493)) (node (lf 1342130966160039946) (lf 123157786034272) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 14966972615) (lf 882806691161735176) (lf 14966972615) (lf 14966972615)) (node (lf 62129856913457) (lf 909828291610361904) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12147990675) (lf 918833290231250968) (lf 12147990675) (lf 12147990675)) (node (lf 12282388643) (lf 1026922981836488758) (lf 12282388643) (lf 12282388643)) (node (lf 8120967255) (lf 7453340366678639755276) (lf 8120967255) (lf 8120967255)) (node (lf 17114783935) (lf 7674755369545411149892) (lf 17114783935) (lf 17114783935))) (node (node (lf 120409073901723) (lf 100067102130230) (lf 120409073901723) (lf 120409073901723)) (node (lf 516129) (lf 9150666036628746534988) (lf 516129) (lf 516129)) (node (lf 6510223393) (lf 828753601236353050) (lf 6510223393) (lf 6510223393)) (lf 3244331))) (node (node (node (lf 1335443) (lf 1008889888475185176) (lf 1335443) (lf 1335443)) (node (lf 15369281669) (lf 125356809224292) (lf 15369281669) (lf 15369281669)) (node (lf 129206375243971) (lf 9150666050922397696102) (lf 129206375243971) (lf 129206375243971)) (node (lf 16175145189) (lf 7453250308979743342630) (lf 16175145189) (lf 16175145189))) (node (node (lf 81605370723245044590002182) (lf 1080981567373705302) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292645) (lf 981901279079645268) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178595533) (lf 7674728314962298044424) (lf 132505178595533) (lf 132505178595533)) (node (lf 1085498367650955440) (lf 891817192172601406) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 954862087250788484) (lf 9150404799263056248856) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 101717107957911) (lf 9150611981338590085174) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909840411) (lf 7453178242589612261398) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162371) (lf 8560289163674697580624) (lf 3162371) (lf 3162371))) (node (node (lf 6375612447) (lf 117659825045590) (lf 6375612447) (lf 6375612447)) (node (lf 1613893) (lf 8855464092651374805076) (lf 1613893) (lf 1613893)) (node (lf 15772475619) (lf 999900282681540634) (lf 15772475619) (lf 15772475619)) (lf 3227975))) (node (node (node (lf 13221601413) (lf 12483723275) (lf 13221601413) (lf 13221601413)) (node (lf 127005875298467) (lf 1117009267364134996) (lf 127005875298467) (lf 127005875298467)) (node (lf 1495239061920104516) (lf 7674521149379438624776) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 129207784521898) (lf 8560145025396877279270) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 5435957261) (lf 1053967664244621323) (lf 5435957261) (lf 5435957261)) (node (lf 7449468971) (lf 1008926175378800730) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 8781695088973470040072) (lf 14698586323) (lf 14698586323)) (node (lf 8121147479) (lf 1071965575314260038) (lf 8121147479) (lf 8121147479))) (node (node (lf 118209782210711) (lf 8855392002071987912728) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416622745) (lf 1144030866067931220) (lf 12416622745) (lf 12416622745)) (node (lf 53332690034767) (lf 7305703369191469744150) (lf 53332690034767) (lf 53332690034767)) (lf 3293453)) (node (node (lf 14966841503) (lf 128655343976554) (lf 14966841503) (lf 14966841503)) (node (lf 1026932878448541828) (lf 9150566962934502342742) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 127558718603428) (lf 7453277327278972731424) (lf 127558718603428) (lf 127558718603428)) (lf 3490139))) (node (node (node (lf 10268778629) (lf 136351522545784) (lf 10268778629) (lf 10268778629)) (node (lf 12416491657) (lf 1144040760733057126) (lf 12416491657) (lf 12416491657)) (node (lf 5436465223) (lf 7674566185375712411656) (lf 5436465223) (lf 5436465223)) (node (lf 132507192058063) (lf 936849888971980842) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14027202705) (lf 1053928084913078296) (lf 14027202705) (lf 14027202705)) (node (lf 1369155862660497424) (lf 1117018063994028132) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 52232641372183) (lf 7453223273088327909388) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577650871) (lf 8781532989073698357310) (lf 16577650871) (lf 16577650871))) (node (node (lf 101715094462601) (lf 8634085116382599184408) (lf 101715094462601) (lf 101715094462601)) (node (lf 8523341879) (lf 8486457149184428113996) (lf 8523341879) (lf 8523341879)) (node (lf 122610245099727) (lf 7453376400973216923670) (lf 122610245099727) (lf 122610245099727)) (lf 3293467)) (node (node (lf 1008894837821472912) (lf 1035953269090599012) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 127008023109831) (lf 8412724223781565628506) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407277777063) (lf 7305793446681575456800) (lf 131407277777063) (lf 131407277777063)) (lf 3441003)))) (node (node (node (node (lf 286731) (lf 3187075) (lf 286731) (lf 286731)) (node (lf 160535408844804) (lf 136351522848888) (lf 160535408844804) (lf 160535408844804)) (node (lf 565257) (lf 9372063005305799114848) (lf 565257) (lf 565257)) (node (lf 66528037642343) (lf 891813892295540772) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 112711552966797) (lf 963886877550231636) (lf 112711552966797) (lf 112711552966797)) (node (lf 129204361732267) (lf 131953879056496) (lf 129204361732267) (lf 129204361732267)) (node (lf 1712209) (lf 999900281473581064) (lf 1712209) (lf 1712209)) (node (lf 1657386792662138928) (lf 7231979457584931782704) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 12147990681) (lf 1008905282778824728) (lf 12147990681) (lf 12147990681)) (node (lf 6863008549520194945170) (lf 7896161326730020814902) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8120885273) (lf 7674737324360576057356) (lf 8120885273) (lf 8120885273)) (node (lf 140204310388959) (lf 8560289157077627813956) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 981886983952629915) (lf 117659288174678) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1597507) (lf 8634040113371674230868) (lf 1597507) (lf 1597507)) (node (lf 15101321377) (lf 7231889373497756303386) (lf 15101321377) (lf 15101321377)) (lf 3211569))) (node (node (node (lf 872488965) (lf 1143997876691730443) (lf 872488965) (lf 872488965)) (node (lf 8412526040113556504708) (lf 136351925502072) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 129207314800843) (lf 9372063010803357253738) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925227) (lf 855785095410728998) (lf 1925227) (lf 1925227))) (node (node (lf 1695889) (lf 1144031961552699403) (lf 1695889) (lf 1695889)) (node (lf 792728653582860428) (lf 1053958873117704276) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080987069898670284) (lf 7674737322161552801800) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 811091) (lf 1044939579503476798) (lf 811091) (lf 811091))) (node (node (lf 47832447000599) (lf 1080966175351767064) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968320663) (lf 9372062982216054931510) (lf 135801968320663) (lf 135801968320663)) (node (lf 1558295504352788506) (lf 7453205264187376533526) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3318163)) (node (node (lf 4228112407) (lf 126455918067814) (lf 4228112407) (lf 4228112407)) (node (lf 6778626117) (lf 8855473099850629562452) (lf 6778626117) (lf 6778626117)) (node (lf 15772442787) (lf 7674728324857902694426) (lf 15772442787) (lf 15772442787)) (lf 3457357))) (node (node (node (lf 1105927) (lf 116560312827915) (lf 1105927) (lf 1105927)) (node (lf 12416508069) (lf 1053959972092461142) (lf 12416508069) (lf 12416508069)) (node (lf 1495239061920055308) (lf 5903651732698609958920) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 69826572574827) (lf 7453376409769309945894) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 3288604689) (lf 1080992560946429963) (lf 3288604689) (lf 3288604689)) (node (lf 11879702695) (lf 1080983769416859738) (lf 11879702695) (lf 11879702695)) (node (lf 14430134467) (lf 6272586616372495335436) (lf 14430134467) (lf 14430134467)) (node (lf 8523800631) (lf 1071967774337515594) (lf 8523800631) (lf 8523800631))) (node (node (lf 7896026205551489900678) (lf 8265105198911463276568) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1116994424628740248) (lf 1053962172055240794) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 69825364451415) (lf 891813891356016662) (lf 69825364451415) (lf 69825364451415)) (lf 3260687)) (node (node (lf 6509830169) (lf 1117004868243882060) (lf 6509830169) (lf 6509830169)) (node (lf 5302181955) (lf 8634085150467459645526) (lf 5302181955) (lf 5302181955)) (node (lf 1892455) (lf 855785095008075808) (lf 1892455) (lf 1892455)) (lf 3490145))) (node (node (node (lf 221195) (lf 963870384875814966) (lf 221195) (lf 221195)) (node (lf 15637881009) (lf 954863188640956470) (lf 15637881009) (lf 15637881009)) (node (lf 6375989323) (lf 7453223270889304653832) (lf 6375989323) (lf 6375989323)) (node (lf 131407411994799) (lf 7453340383171314171946) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1237139) (lf 98967590469656) (lf 1237139) (lf 1237139)) (node (lf 11879686289) (lf 1117019163505655910) (lf 11879686289) (lf 11879686289)) (node (lf 122609976533143) (lf 7453250294686092181516) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130793) (lf 8560181067388035842110) (lf 16712130793) (lf 16712130793))) (node (node (lf 828750302635278472) (lf 8634103130781108699160) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 105015911309487) (lf 9371900864724097204300) (lf 105015911309487) (lf 105015911309487)) (node (lf 140202699579599) (lf 8781541974282720559126) (lf 140202699579599) (lf 140202699579599)) (lf 3277089)) (node (node (lf 2885984291) (lf 1144040759659315302) (lf 2885984291) (lf 2885984291)) (node (lf 1035945575865442438) (lf 9371954915616207143002) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 131407143526567) (lf 7453376406470775062560) (lf 131407143526567) (lf 131407143526567)) (lf 3285391)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413499043) (lf 954863188104085558) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047094281) (lf 9371981942711529554020) (lf 7047094281) (lf 7047094281)) (node (lf 7584161893) (lf 7231979450987862016036) (lf 7584161893) (lf 7584161893))) (node (node (lf 918828892453707908) (lf 1080980466318344203) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 102816082649251) (lf 963882482523619404) (lf 102816082649251) (lf 102816082649251)) (node (lf 7583965263) (lf 7305766411889671651336) (lf 7583965263) (lf 7583965263)) (node (lf 132507192074417) (lf 7453376415266868084784) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14295670937) (lf 1080962876816883736) (lf 14295670937) (lf 14295670937)) (node (lf 101167217918116) (lf 8855401025763917086774) (lf 101167217918116) (lf 101167217918116)) (node (lf 991317) (lf 8560199054298754662412) (lf 991317) (lf 991317)) (node (lf 1148553160883421374) (lf 8560226107782356140102) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 88521223397517) (lf 128654404452458) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161584323) (lf 8634058127770183745620) (lf 14161584323) (lf 14161584323)) (node (lf 6913040483) (lf 8191120065332397817882) (lf 6913040483) (lf 6913040483)) (lf 3408183))) (node (node (node (lf 4630618117) (lf 126454307012619) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912193109417990) (lf 1117004869317623884) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1053962173398221003) (lf 7674476113383164837896) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1630363545428901930) (lf 936849888703545382) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1433759) (lf 1080983764853276683) (lf 1433759) (lf 1433759)) (node (lf 96768634421388) (lf 981902378591273046) (lf 96768634421388) (lf 96768634421388)) (node (lf 1080987069898670224) (lf 7674755336560062316552) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023603) (lf 936856486981271620) (lf 2023603) (lf 2023603))) (node (node (lf 84023517546408279781031942) (lf 8265060162915189489688) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076626847213796245654) (lf 1080976073238118476) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245001371) (lf 7453223278585886048278) (lf 122610245001371) (lf 122610245001371)) (lf 3211529)) (node (node (lf 10805829783) (lf 139650057601150) (lf 10805829783) (lf 10805829783)) (node (lf 125907840311491) (lf 9150639019429028773972) (lf 125907840311491) (lf 125907840311491)) (node (lf 1603338648727339076) (lf 7674755346455666966554) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3391829))) (node (node (node (lf 581639) (lf 119858847760395) (lf 581639) (lf 581639)) (node (lf 11879637129) (lf 1026940573351444570) (lf 11879637129) (lf 11879637129)) (node (lf 114912724033677) (lf 7453178234893030866952) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826572574767) (lf 7674755353052736733222) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10805715085) (lf 98966516727832) (lf 10805715085) (lf 10805715085)) (node (lf 12819226795) (lf 1035951071677956192) (lf 12819226795) (lf 12819226795)) (node (lf 8043744303020015894674) (lf 7305604284502109274124) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130791) (lf 1044957171689521246) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214797335) (lf 9150548914451132366872) (lf 2214797335) (lf 2214797335)) (node (lf 102816351084699) (lf 1144037463137697888) (lf 102816351084699) (lf 102816351084699)) (node (lf 105785658228184424395685918) (lf 1044936278686892054) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3211543)) (node (node (lf 123705863954585) (lf 1117010365802020950) (lf 123705863954585) (lf 123705863954585)) (node (lf 47834057990211) (lf 8855464093750886432854) (lf 47834057990211) (lf 47834057990211)) (node (lf 61029808136231) (lf 936849888300892192) (lf 61029808136231) (lf 61029808136231)) (lf 3424613))) (node (node (node (lf 1206973497100812292) (lf 112162668904459) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1044936280432230564) (lf 1053942380443287606) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 7449862223) (lf 7453232278088559411208) (lf 7449862223) (lf 7449862223)) (node (lf 9372026984762366017742) (lf 7674755355251759988778) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10403111059) (lf 1008900884732313624) (lf 10403111059) (lf 10403111059)) (node (lf 1080961229026328720) (lf 1144042960293183594) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1108003719927611542) (lf 855785093665898508) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2089087) (lf 8560199081786545356862) (lf 2089087) (lf 2089087))) (node (node (lf 10404368998033136959498) (lf 8855473066865280729112) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 140200551866527) (lf 8634058123372137234508) (lf 140200551866527) (lf 140200551866527)) (node (lf 9371954918371161194654) (lf 8781559988681230073878) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3162407)) (node (node (lf 12013838499) (lf 1144050655263965304) (lf 12013838499) (lf 12013838499)) (node (lf 7047012421) (lf 9371981937213971415130) (lf 7047012421) (lf 7047012421)) (node (lf 131407143297191) (lf 7674755349754201849888) (lf 131407143297191) (lf 131407143297191)) (lf 3441009)))) (node (node (node (node (lf 1597573) (lf 3506559) (lf 1597573) (lf 1597573)) (node (lf 11611185285) (lf 1116992774689718326) (lf 11611185285) (lf 11611185285)) (node (lf 113813212455107) (lf 9150666049822886068324) (lf 113813212455107) (lf 113813212455107)) (node (lf 136904835916005) (lf 8560181053094384680996) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 647185) (lf 1008923973335646294) (lf 647185) (lf 647185)) (node (lf 1053937981860438178) (lf 1080976072835465292) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 7584096337) (lf 8560145008904202862600) (lf 7584096337) (lf 7584096337)) (node (lf 16175145169) (lf 8191264192615101841456) (lf 16175145169) (lf 16175145169))) (node (node (lf 14295670917) (lf 7822239225953552613400) (lf 14295670917) (lf 14295670917)) (node (lf 11437512784544503578646) (lf 8486511180285328752694) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 794649) (lf 8781695091172493295628) (lf 794649) (lf 794649)) (node (lf 2040049) (lf 8781695123058330501190) (lf 2040049) (lf 2040049))) (node (node (lf 1302559) (lf 100067639001142) (lf 1302559) (lf 1302559)) (node (lf 15235342531) (lf 9150593983432754987092) (lf 15235342531) (lf 15235342531)) (node (lf 15504023779) (lf 882806692369694746) (lf 15504023779) (lf 15504023779)) (lf 3408193))) (node (node (node (lf 11074084997) (lf 123156845821963) (lf 11074084997) (lf 11074084997)) (node (lf 15503515811) (lf 1008922876307046484) (lf 15503515811) (lf 15503515811)) (node (lf 44535388921925) (lf 7010438362724686807048) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411765419) (lf 7231979452087373643814) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1187857) (lf 1053965465221333003) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 1053959972629332054) (lf 4228259887) (lf 4228259887)) (node (lf 6107603027) (lf 8191291192222633558024) (lf 6107603027) (lf 6107603027)) (node (lf 135255098540210) (lf 909835988728627270) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 118208171548823) (lf 7896161310237346398232) (lf 118208171548823) (lf 118208171548823)) (node (lf 136901614297269) (lf 1008922877246570580) (lf 136901614297269) (lf 136901614297269)) (node (lf 122060489179290) (lf 8191102048734865047574) (lf 122060489179290) (lf 122060489179290)) (lf 3178765)) (node (node (lf 12819095707) (lf 116560716070996) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311429) (lf 9372062998708729348180) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108474425541) (lf 7453223284083444187168) (lf 128108474425541) (lf 128108474425541)) (lf 3359067))) (node (node (node (lf 1630343) (lf 128654940913671) (lf 1630343) (lf 1630343)) (node (lf 15637733513) (lf 1080989266438127716) (lf 15637733513) (lf 15637733513)) (node (lf 112713499443340) (lf 7010483398720960593928) (lf 112713499443340) (lf 112713499443340)) (node (lf 132507192090855) (lf 8781650069469870669862) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 11879456905) (lf 963856092365504536) (lf 11879456905) (lf 11879456905)) (node (lf 16040583343) (lf 1144037462735044704) (lf 16040583343) (lf 16040583343)) (node (lf 1761367) (lf 8781343810401557757964) (lf 1761367) (lf 1761367)) (node (lf 17114783959) (lf 7453367415764194721854) (lf 17114783959) (lf 17114783959))) (node (node (lf 10268893321) (lf 9150566928849641881624) (lf 10268893321) (lf 10268893321)) (node (lf 102816283967642) (lf 1117021362931564650) (lf 102816283967642) (lf 102816283967642)) (node (lf 123710025162959) (lf 8191210135125922136086) (lf 123710025162959) (lf 123710025162959)) (lf 3162395)) (node (node (lf 123705863905425) (lf 1053965468576858208) (lf 123705863905425) (lf 123705863905425)) (node (lf 98531217821735768159698950) (lf 9150639020528540401750) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608643271) (lf 7453340377673756033056) (lf 128108608643271) (lf 128108608643271)) (lf 3424615))) (node (node (node (lf 95117487743109) (lf 128655343566859) (lf 95117487743109) (lf 95117487743109)) (node (lf 1044936280432214152) (lf 112162669756492) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 16040730831) (lf 7305703361494888349704) (lf 16040730831) (lf 16040730831)) (node (lf 9372026984762097385646) (lf 8191291210914331230250) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14161240211) (lf 1116987275789402136) (lf 14161240211) (lf 14161240211)) (node (lf 12550840499) (lf 918836590779400246) (lf 12550840499) (lf 12550840499)) (node (lf 712789) (lf 936849886958714892) (lf 712789) (lf 712789)) (node (lf 1720444884563509310) (lf 8781695118660283990078) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 102814874558611) (lf 9150666008041444212760) (lf 102814874558611) (lf 102814874558611)) (node (lf 1144019321196298398) (lf 9150611993433217990732) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1843297) (lf 7305631313796454940698) (lf 1843297) (lf 1843297)) (lf 3309863)) (node (node (lf 15235080355) (lf 116560313548884) (lf 15235080355) (lf 15235080355)) (node (lf 5436399625) (lf 8855464099248444571744) (lf 5436399625) (lf 5436399625)) (node (lf 8781695141208057757862) (lf 8191291205416773091360) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3424627))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 155653) (lf 155653)) (node (lf 160531180961796) (lf 126455918198886) (lf 160531180961796) (lf 160531180961796)) (node (lf 7047094341) (lf 9371981940512506298464) (lf 7047094341) (lf 7047094341)) (node (lf 62129454243941) (lf 7453232293481722200100) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 95118293049477) (lf 1053954470104891403) (lf 95118293049477) (lf 95118293049477)) (node (lf 10994736874783047434250) (lf 125356809289828) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16040714439) (lf 891813890416492552) (lf 16040714439) (lf 16040714439)) (node (lf 62129856716849) (lf 936849889374634032) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14295474323) (lf 954862087250280472) (lf 14295474323) (lf 14295474323)) (node (lf 12282388627) (lf 1035930181091246134) (lf 12282388627) (lf 12282388627)) (node (lf 6510272537) (lf 8560145011103226118156) (lf 6510272537) (lf 6510272537)) (node (lf 17114718431) (lf 8560199085085080240196) (lf 17114718431) (lf 17114718431))) (node (node (lf 120409073868947) (lf 12483657884) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228259873) (lf 9372062994310682837068) (lf 4228259873) (lf 4228259873)) (node (lf 1585320401457250336) (lf 7453232287984164061210) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3260715))) (node (node (node (lf 1597587) (lf 1035911484024225803) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 126456320852070) (lf 125906229502117) (lf 125906229502117)) (node (lf 129207314784459) (lf 9372026979807314968678) (lf 129207314784459) (lf 129207314784459)) (node (lf 16712016101) (lf 828759099599880230) (lf 16712016101) (lf 16712016101))) (node (node (lf 1187975) (lf 1080981565829988363) (lf 1187975) (lf 1187975)) (node (lf 97318390292621) (lf 1008922876843917396) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353741) (lf 8191237149027105013768) (lf 132506252353741) (lf 132506252353741)) (node (lf 974947) (lf 909831590682116158) (lf 974947) (lf 974947))) (node (node (lf 954862087519223940) (lf 954865385785163800) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 105015777091735) (lf 9150620988537844842550) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558297154224275530) (lf 828750302432985110) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195139) (lf 8781650092559614853200) (lf 3195139) (lf 3195139))) (node (node (lf 2080595991) (lf 119858848301146) (lf 2080595991) (lf 2080595991)) (node (lf 5167947843) (lf 9150611997831264501844) (lf 5167947843) (lf 5167947843)) (node (lf 15504007363) (lf 7453340374375221149722) (lf 15504007363) (lf 15504007363)) (lf 3293511))) (node (node (node (lf 1351813) (lf 112162266251275) (lf 1351813) (lf 1351813)) (node (lf 127005875364007) (lf 1144030865128407124) (lf 127005875364007) (lf 127005875364007)) (node (lf 12248998395249496195084) (lf 8191029983444245594120) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1071985919098699946) (lf 8781505954281794551846) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 2214731785) (lf 1080989262411497483) (lf 2214731785) (lf 2214731785)) (node (lf 4228243495) (lf 1026940573888315482) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 5682272791614206427148) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 936859785516154954) (lf 8121147447) (lf 8121147447))) (node (node (lf 6715326495144419672198) (lf 9150539907251877609496) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16711622837) (lf 1008923976758198358) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701915) (lf 7453277321781414592534) (lf 69825498701915) (lf 69825498701915)) (lf 3162383)) (node (node (lf 8191210140627843104918) (lf 131953878859888) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1026937276495052932) (lf 9371927891819419615318) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1044961022799544484) (lf 7674638256163890004000) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3211615))) (node (node (node (lf 10268844169) (lf 136351522422795) (lf 10268844169) (lf 10268844169)) (node (lf 15637880997) (lf 1117021361992040554) (lf 15637880997) (lf 15637880997)) (node (lf 6376005711) (lf 8191075019440519381000) (lf 6376005711) (lf 6376005711)) (node (lf 132507192058031) (lf 1044936280029069354) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7674638256168252833928) (lf 1080949682677350424) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702701) (lf 1144039661758300260) (lf 11879702701) (lf 11879702701)) (node (lf 122609976631495) (lf 828753600296828940) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372063017957162926262) (lf 7453376422963449479230) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10805780617) (lf 8855446045267516456984) (lf 10805780617) (lf 10805780617)) (node (lf 8523341871) (lf 8634031101774372962380) (lf 8523341871) (lf 8523341871)) (node (lf 140202699612375) (lf 7674737329858134196246) (lf 140202699612375) (lf 140202699612375)) (lf 3178785)) (node (node (lf 1008894837687255184) (lf 1080989265364385892) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 963883583311200390) (lf 8486511200076538052698) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 135805324288199) (lf 7453367399271520305184) (lf 135805324288199) (lf 135805324288199)) (lf 3457387)))) (node (node (node (node (lf 548875) (lf 3219847) (lf 548875) (lf 548875)) (node (lf 11611185315) (lf 139650057732222) (lf 11611185315) (lf 11611185315)) (node (lf 7046995977) (lf 8634112179761805312100) (lf 7046995977) (lf 7046995977)) (node (lf 7584161895) (lf 909828290805055524) (lf 7584161895) (lf 7584161895))) (node (node (lf 774704907479523460) (lf 1008922873824018516) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 102815948431523) (lf 136351925567608) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465229) (lf 1044936277747367944) (lf 5436465229) (lf 5436465229)) (node (lf 1657386792661942320) (lf 7453340386469849055280) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14295474329) (lf 1026919681288339480) (lf 14295474329) (lf 14295474329)) (node (lf 12416622771) (lf 9150539923744552026166) (lf 12416622771) (lf 12416622771)) (node (lf 794709) (lf 8560181039900245147660) (lf 794709) (lf 794709)) (node (lf 140204310388927) (lf 8781695121958818873412) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 981886983818403986) (lf 123156846313568) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 5033730115) (lf 8855401042256591503444) (lf 5033730115) (lf 5033730115)) (node (lf 15101206689) (lf 7305676349792728727578) (lf 15101206689) (lf 15101206689)) (lf 3309873))) (node (node (node (lf 2483101701) (lf 12080873607) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 139650460385406) (lf 1368103) (lf 1368103)) (node (lf 129207314768067) (lf 9372063014101892137072) (lf 129207314768067) (lf 129207314768067)) (node (lf 61030076604459) (lf 882806693175001126) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302663) (lf 1008926169741606923) (lf 1302663) (lf 1302663)) (node (lf 96768634470564) (lf 1080980470881976404) (lf 96768634470564) (lf 96768634470564)) (node (lf 1008921229322190992) (lf 8191246156226359771144) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1666396739890462770) (lf 1071961177267748926) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 84022336846697872777953286) (lf 1116994972370796568) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7010591510958326464662) (lf 954875283671515212) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765570287405265141786) (lf 8191075027137100775446) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3350935)) (node (node (lf 6375596055) (lf 128654941323370) (lf 6375596055) (lf 6375596055)) (node (lf 6778691653) (lf 9150621005030519259220) (lf 6778691653) (lf 6778691653)) (node (lf 8634112179769926238370) (lf 8560172040397571784730) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3490125))) (node (node (node (lf 73735) (lf 117659824873558) (lf 73735) (lf 73735)) (node (lf 11208532105) (lf 1080981569856733270) (lf 11208532105) (lf 11208532105)) (node (lf 114912724082885) (lf 828747002958528520) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574823) (lf 7674737338654227218470) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5436088337) (lf 1144042956669141003) (lf 5436088337) (lf 5436088337)) (node (lf 12819243183) (lf 1117012566435889242) (lf 12819243183) (lf 12819243183)) (node (lf 14430134419) (lf 828747003226963980) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 999913478834339920) (lf 7986798679) (lf 7986798679))) (node (node (lf 7896026205551422750854) (lf 8412679151501408124952) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015911276715) (lf 1080983769819512922) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825364451407) (lf 909828289865531414) (lf 69825364451407) (lf 69825364451407)) (lf 3293455)) (node (node (lf 10625756950164884619280) (lf 1144026466008154188) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5839118407) (lf 8855446079352376918102) (lf 5839118407) (lf 5839118407)) (node (lf 61029942616135) (lf 882806692772347936) (lf 61029942616135) (lf 61029942616135)) (lf 3514795))) (node (node (node (lf 352267) (lf 1008906378532012043) (lf 352267) (lf 352267)) (node (lf 15637815433) (lf 981884786405228598) (lf 15637815433) (lf 15637815433)) (node (lf 7449731147) (lf 828753600028393480) (lf 7449731147) (lf 7449731147)) (node (lf 140203773485263) (lf 8560145027595900534826) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1269907) (lf 954857689203769368) (lf 1269907) (lf 1269907)) (node (lf 16174686381) (lf 1144040761269928038) (lf 16174686381) (lf 16174686381)) (node (lf 1108007568553951430) (lf 8191120057635816423436) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712130745) (lf 8781541996272953114686) (lf 16712130745) (lf 16712130745))) (node (node (lf 1269787) (lf 8855464059666025971736) (lf 1269787) (lf 1269787)) (node (lf 105015911309471) (lf 8265105227498765598796) (lf 105015911309471) (lf 105015911309471)) (node (lf 140202699579551) (lf 7674755344256643710998) (lf 140202699579551) (lf 140202699579551)) (lf 3178789)) (node (node (lf 2886000675) (lf 1117021360918298730) (lf 2886000675) (lf 2886000675)) (node (lf 8486466157489704943750) (lf 8486529214475047567450) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 127008828350631) (lf 7674737335355692335136) (lf 127008828350631) (lf 127008828350631)) (lf 3342703)))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (node (lf 125905692565667) (lf 963870387358842934) (lf 125905692565667) (lf 125905692565667)) (node (lf 860169) (lf 8855491123045232099428) (lf 860169) (lf 860169)) (node (lf 8121032805) (lf 7453340379872779288612) (lf 8121032805) (lf 8121032805))) (node (node (lf 139275) (lf 1117009264881107028) (lf 139275) (lf 139275)) (node (lf 129205167055019) (lf 981896881033134156) (lf 129205167055019) (lf 129205167055019)) (node (lf 6510223437) (lf 7453340364479616499720) (lf 6510223437) (lf 6510223437)) (node (lf 16175194321) (lf 7674737344151785357360) (lf 16175194321) (lf 16175194321))) (node (node (lf 12147990661) (lf 1116991673835913240) (lf 12147990661) (lf 12147990661)) (node (lf 1499191) (lf 9150548930943806783542) (lf 1499191) (lf 1499191)) (node (lf 696345) (lf 8781559983183671934988) (lf 696345) (lf 696345)) (node (lf 2089209) (lf 8781587036667273412678) (lf 2089209) (lf 2089209))) (node (node (lf 10537361549) (lf 131952939335792) (lf 10537361549) (lf 10537361549)) (node (lf 15235326147) (lf 8486511196778003169364) (lf 15235326147) (lf 15235326147)) (node (lf 7181475939) (lf 8560054946807259938842) (lf 7181475939) (lf 7181475939)) (lf 3277119))) (node (node (node (lf 4630814725) (lf 128653330300939) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 1144026467081896012) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1053962173263995074) (lf 5903633718300100444168) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1630361895557480490) (lf 999900283486847014) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1695903) (lf 1144034161180262490) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 1008923976355545174) (lf 1433647) (lf 1433647)) (node (lf 1080987069898653840) (lf 8191264170624869285896) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1859795) (lf 999906881764573252) (lf 1859795) (lf 1859795))) (node (node (lf 100615582834835) (lf 8412634115505134338072) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651826838) (lf 1144026468021420108) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410684874907) (lf 828753600967917590) (lf 120410684874907) (lf 120410684874907)) (lf 3227913)) (node (node (lf 12819112095) (lf 102266796474422) (lf 12819112095) (lf 12819112095)) (node (lf 125908377182403) (lf 9371999948313946046548) (lf 125908377182403) (lf 125908377182403)) (node (lf 1603338648727339044) (lf 8560199061995336056858) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3424597))) (node (node (node (lf 1122439) (lf 123157383012448) (lf 1122439) (lf 1122439)) (node (lf 15637815463) (lf 1117015864433901664) (lf 15637815463) (lf 15637815463)) (node (lf 114362968260804) (lf 7674539163777948139528) (lf 114362968260804) (lf 114362968260804)) (node (lf 69826438324327) (lf 8191264187117543702566) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 11879456909) (lf 819740904289386520) (lf 11879456909) (lf 11879456909)) (node (lf 16040452267) (lf 1053965470187470944) (lf 16040452267) (lf 16040452267)) (node (lf 186922681647172) (lf 7453178237092054122508) (lf 186922681647172) (lf 186922681647172)) (node (lf 16712130775) (lf 1071978769453793374) (lf 16712130775) (lf 16712130775))) (node (node (lf 1677910025) (lf 9371909843336049639448) (lf 1677910025) (lf 1677910025)) (node (lf 104466155454634) (lf 1144039662160953444) (lf 104466155454634) (lf 104466155454634)) (node (lf 123710025195735) (lf 1071957876451164182) (lf 123710025195735) (lf 123710025195735)) (lf 3227927)) (node (node (lf 88521223381137) (lf 1144034162589548634) (lf 88521223381137) (lf 88521223381137)) (node (lf 56630151012419) (lf 9150611998930776129622) (lf 56630151012419) (lf 56630151012419)) (node (lf 108203214782563847118798918) (lf 999900283084193824) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457381))) (node (node (node (lf 9887797105876965343236) (lf 117660227125259) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1044931881714614408) (lf 1080963978207559734) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14027448523) (lf 8191102041038283653128) (lf 14027448523) (lf 14027448523)) (node (lf 9372026984762366017710) (lf 8191264189316566958122) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12013723795) (lf 1026915283241828376) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 1117024661063794800) (lf 1466419) (lf 1466419)) (node (lf 1108007568553853078) (lf 882806691430170636) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 69826438225983) (lf 8191291221909447508030) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 87421711769747) (lf 9150620972045170425880) (lf 87421711769747) (lf 87421711769747)) (node (lf 140200551833775) (lf 9150593979034708475980) (lf 140200551833775) (lf 140200551833775)) (node (lf 9371954918371161129118) (lf 8781695096670051434518) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3211559)) (node (node (lf 15235063971) (lf 100067639132214) (lf 15235063971) (lf 15235063971)) (node (lf 4765294601) (lf 9372026973210245202010) (lf 4765294601) (lf 4765294601)) (node (lf 135805189808295) (lf 8191264183819008819232) (lf 135805189808295) (lf 135805189808295)) (lf 3457393)))) (node (node (node (node (lf 1204359) (lf 117656804573195) (lf 1204359) (lf 1204359)) (node (lf 15369347237) (lf 116560716202068) (lf 15369347237) (lf 15369347237)) (node (lf 120410416455883) (lf 9372026978707803340900) (lf 120410416455883) (lf 120410416455883)) (node (lf 15638257893) (lf 7674755351953225105444) (lf 15638257893) (lf 15638257893))) (node (node (lf 253963) (lf 1008923970718318603) (lf 253963) (lf 253963)) (node (lf 1053944579064430763) (lf 1117004869854494796) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 7583965201) (lf 8781505937789120135176) (lf 7583965201) (lf 7583965201)) (node (lf 16175145137) (lf 8560199074089963962416) (lf 16175145137) (lf 16175145137))) (node (node (lf 810733705035399300) (lf 7896026202248525037592) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 11437512784544503480342) (lf 8855446061760190873654) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8120967193) (lf 5903651740395191353366) (lf 8120967193) (lf 8120967193)) (node (lf 2040033) (lf 8191291228506517274698) (lf 2040033) (lf 2040033))) (node (node (lf 2214846491) (lf 12483723420) (lf 2214846491) (lf 2214846491)) (node (lf 14161633475) (lf 9371954912317672259668) (lf 14161633475) (lf 14161633475)) (node (lf 15772459235) (lf 891813891624452122) (lf 15772459235) (lf 15772459235)) (lf 3440961))) (node (node (node (lf 13221568645) (lf 128654404042763) (lf 13221568645) (lf 13221568645)) (node (lf 12282355879) (lf 1026937274816561236) (lf 12282355879) (lf 12282355879)) (node (lf 44535388921869) (lf 7231799291609604079624) (lf 44535388921869) (lf 44535388921869)) (node (lf 130857656139978) (lf 7305766428382346068006) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1140957193) (lf 1080987063388209163) (lf 1140957193) (lf 1140957193)) (node (lf 7449485359) (lf 1080981570393604182) (lf 7449485359) (lf 7449485359)) (node (lf 6107619411) (lf 8560226073697495678984) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 936857586492899398) (lf 2023543) (lf 2023543))) (node (node (lf 118209782161559) (lf 8265096191712208519192) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639129) (lf 1053958873520357460) (lf 12416639129) (lf 12416639129)) (node (lf 120410617757850) (lf 8781397859094644441110) (lf 120410617757850) (lf 120410617757850)) (lf 3195149)) (node (node (lf 14966579355) (lf 117660227698774) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182341) (lf 8412697199984778100822) (lf 125908377182341) (lf 125908377182341)) (node (lf 125909316706469) (lf 828753601639006240) (lf 125909316706469) (lf 125909316706469)) (lf 3391835))) (node (node (node (lf 1677860873) (lf 128654941151338) (lf 1677860873) (lf 1677860873)) (node (lf 12416589989) (lf 1117018063457157220) (lf 12416589989) (lf 12416589989)) (node (lf 114362968211596) (lf 7231844327605877866504) (lf 114362968211596) (lf 114362968211596)) (node (lf 140203907735787) (lf 8781695105466144456742) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14026940553) (lf 1008892088639291416) (lf 14026940553) (lf 14026940553)) (node (lf 1450033) (lf 1035953270701211748) (lf 1450033) (lf 1450033)) (node (lf 6376054855) (lf 6272613637970259607564) (lf 6376054855) (lf 6376054855)) (node (lf 17114783927) (lf 7674728344649111994430) (lf 17114783927) (lf 17114783927))) (node (node (lf 12416393367) (lf 9371927857734559154200) (lf 12416393367) (lf 12416393367)) (node (lf 855786745484361882) (lf 1117024661466447984) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 140202833862871) (lf 8560145016600784257046) (lf 140202833862871) (lf 140202833862871)) (lf 3195163)) (node (node (lf 725166411895472272) (lf 1080987066341130336) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 118211393151171) (lf 9150666042126304673878) (lf 118211393151171) (lf 118211393151171)) (node (lf 128108608643239) (lf 7674701306558673305632) (lf 128108608643239) (lf 128108608643239)) (lf 3457383))) (node (node (node (lf 112709673787525) (lf 131953878499339) (lf 112709673787525) (lf 112709673787525)) (node (lf 1400875) (lf 116560716267604) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 7453277314084833198088) (lf 13893198023) (lf 13893198023)) (node (lf 9372022478413690945710) (lf 855785096081817648) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10537345171) (lf 1144008873553674264) (lf 10537345171) (lf 10537345171)) (node (lf 12148170915) (lf 954865387798429750) (lf 12148170915) (lf 12148170915)) (node (lf 8120885333) (lf 1044936278015803404) (lf 8120885333) (lf 8120885333)) (node (lf 1720444884026638398) (lf 7453376426261984362564) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 120407060603027) (lf 9372026936926361485336) (lf 120407060603027) (lf 120407060603027)) (node (lf 1144019321196232862) (lf 9371972922318135263308) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 6510338129) (lf 7453205266386399789082) (lf 6510338129) (lf 6510338129)) (lf 3326247)) (node (node (lf 12013887651) (lf 117659825176662) (lf 12013887651) (lf 12013887651)) (node (lf 860231) (lf 9150612004428334268512) (lf 860231) (lf 860231)) (node (lf 9076843046387410583718) (lf 8560226086891635212320) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3252619))))) (node (node (node (node (node (lf 286725) (lf 3473785) (lf 286725) (lf 286725)) (node (lf 160535408844834) (lf 128654941454442) (lf 160535408844834) (lf 160535408844834)) (node (lf 5436383241) (lf 9150666047623862812768) (lf 5436383241) (lf 5436383241)) (node (lf 66527500755045) (lf 7453250307880231714852) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112710479093893) (lf 1080976068271767563) (lf 112710479093893) (lf 112710479093893)) (node (lf 96218878664867) (lf 126456320917606) (lf 96218878664867) (lf 96218878664867)) (node (lf 16040845519) (lf 909828288926007304) (lf 16040845519) (lf 16040845519)) (node (lf 62129454063665) (lf 999900284157935664) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14295670931) (lf 963869286505037848) (lf 14295670931) (lf 14295670931)) (node (lf 12550824099) (lf 1080966177365033014) (lf 12550824099) (lf 12550824099)) (node (lf 991319) (lf 7453367388276404027404) (lf 991319) (lf 991319)) (node (lf 17114718399) (lf 8191291225207982391364) (lf 17114718399) (lf 17114718399))) (node (node (lf 837756402579759250) (lf 112161730035788) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 401441) (lf 8265105231896812109908) (lf 401441) (lf 401441)) (node (lf 15101321425) (lf 7674593216869081333786) (lf 15101321425) (lf 15101321425)) (lf 3309867))) (node (node (node (lf 1597603) (lf 1116976279532273688) (lf 1597603) (lf 1597603)) (node (lf 125905692565637) (lf 128655344107626) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410416439491) (lf 9372063008604333998182) (lf 120410416439491) (lf 120410416439491)) (node (lf 16712081641) (lf 7453277330577507614758) (lf 16712081641) (lf 16712081641))) (node (node (lf 1302673) (lf 1117010364392734806) (lf 1302673) (lf 1302673)) (node (lf 95119232770189) (lf 1026937275353432148) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085556881) (lf 8560172030501967134728) (lf 123709085556881) (lf 123709085556881)) (node (lf 974931) (lf 936853188446388286) (lf 974931) (lf 974931))) (node (node (lf 954862087519273092) (lf 963872585039921176) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 135802505339063) (lf 9371981917422762115126) (lf 135802505339063) (lf 135802505339063)) (node (lf 1558297154224275482) (lf 7010483406417541988374) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227907) (lf 8781695128555888640080) (lf 3227907) (lf 3227907))) (node (node (lf 4228112411) (lf 123157383184480) (lf 4228112411) (lf 4228112411)) (node (lf 55530505150531) (lf 9371972926716181774420) (lf 55530505150531) (lf 55530505150531)) (node (lf 15504007331) (lf 7674701303260138422298) (lf 15504007331) (lf 15504007331)) (lf 3375437))) (node (node (node (lf 1613957) (lf 116560312827911) (lf 1613957) (lf 1613957)) (node (lf 8486322024707295297670) (lf 981902378054402134) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1495239061920104460) (lf 8559964864919107715080) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1957999) (lf 7305793449980110340134) (lf 1957999) (lf 1957999))) (node (node (lf 3288473609) (lf 1144039658134208523) (lf 3288473609) (lf 3288473609)) (node (lf 7449468967) (lf 1035947773143072858) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 6272568601973985820684) (lf 14295916691) (lf 14295916691)) (node (lf 8523800679) (lf 999910180299456586) (lf 8523800679) (lf 8523800679))) (node (node (lf 7895918115861830975622) (lf 9371900836136794882072) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 136901614280857) (lf 1144031965579558998) (lf 136901614280857) (lf 136901614280857)) (node (lf 69825498701911) (lf 8560081966206000955414) (lf 69825498701911) (lf 69825498701911)) (lf 3211535)) (node (node (lf 1318945) (lf 136351925371000) (lf 1318945) (lf 1318945)) (node (lf 8412670172895966150788) (lf 8412724221582542372950) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 125909249589412) (lf 8560081971703559094304) (lf 125909249589412) (lf 125909249589412)) (lf 3277151))) (node (node (node (lf 684626317392527492) (lf 139650057355275) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15637717129) (lf 1117024660526923888) (lf 15637717129) (lf 15637717129)) (node (lf 7449747535) (lf 8560009900915381501960) (lf 7449747535) (lf 7449747535)) (node (lf 140203773485287) (lf 7231979454286396899370) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1204243) (lf 1116978479696379928) (lf 1204243) (lf 1204243)) (node (lf 132503030849709) (lf 1053968768722354278) (lf 132503030849709) (lf 132503030849709)) (node (lf 118211661586583) (lf 7453232280287582666764) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 7674737351848366751806) (lf 2039929) (lf 2039929))) (node (node (lf 12416458905) (lf 9150593950447406153752) (lf 12416458905) (lf 12416458905)) (node (lf 8523341855) (lf 8855392030659290234956) (lf 8523341855) (lf 8523341855)) (node (lf 122610245099679) (lf 8191246163922941165590) (lf 122610245099679) (lf 122610245099679)) (lf 3211553)) (node (node (lf 1335331) (lf 1117018062383415396) (lf 1335331) (lf 1335331)) (node (lf 1035941177349128326) (lf 8855446081551400173658) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108608413863) (lf 7674728328156437577760) (lf 128108608413863) (lf 128108608413863)) (lf 3506539)))) (node (node (node (node (lf 286739) (lf 3416479) (lf 286739) (lf 286739)) (node (lf 12148056227) (lf 102266796605494) (lf 12148056227) (lf 12148056227)) (node (lf 860241) (lf 8855473108646722584676) (lf 860241) (lf 860241)) (node (lf 8121032807) (lf 936849888569327652) (lf 8121032807) (lf 8121032807))) (node (node (lf 918820095555379332) (lf 1026937269984591883) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 129204227498147) (lf 139650460450942) (lf 129204227498147) (lf 129204227498147)) (node (lf 53331750412365) (lf 1071957875511640072) (lf 53331750412365) (lf 53331750412365)) (node (lf 1657386792259289136) (lf 8781505959779352690736) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 12147957893) (lf 1035926880543096856) (lf 12147957893) (lf 12147957893)) (node (lf 12148170917) (lf 8265105215404137693238) (lf 12148170917) (lf 12148170917)) (node (lf 8120967253) (lf 7674755338759085572108) (lf 8120967253) (lf 8120967253)) (node (lf 140204310257855) (lf 8560199086184591867974) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 981886983952621714) (lf 125355869569124) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 13356277955) (lf 9150548947436481200212) (lf 13356277955) (lf 13356277955)) (node (lf 123709957996704) (lf 7453250302382673575962) (lf 123709957996704) (lf 123709957996704)) (lf 3326257))) (node (node (node (lf 4630585349) (lf 12080873483) (lf 4630585349) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 954875282731991116) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 981897982156300482) (lf 7305541231908302716936) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1630363545429098570) (lf 891813892429758502) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1433735) (lf 1026940568519524363) (lf 1433735) (lf 1433735)) (node (lf 96768634470540) (lf 1117009267901005908) (lf 96768634470540) (lf 96768634470540)) (node (lf 1080978823360118928) (lf 8560181037701221892104) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2023651) (lf 891820490707484740) (lf 2023651) (lf 2023651))) (node (node (lf 84023517438318590189256710) (lf 1144016570135068696) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651925158) (lf 963882482926272588) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245066955) (lf 8560009908611962896406) (lf 122610245066955) (lf 122610245066955)) (lf 3482023)) (node (node (lf 6375858207) (lf 131953476206704) (lf 6375858207) (lf 6375858207)) (node (lf 55531042086981) (lf 9371981933915436531796) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 7453376403172240179226) (lf 1876069) (lf 1876069)) (lf 3342673))) (node (node (node (lf 188423) (lf 117659824472075) (lf 188423) (lf 188423)) (node (lf 15637733541) (lf 1117010366875762774) (lf 15637733541) (lf 15637733541)) (node (lf 114912724082829) (lf 7010456377123196321800) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856897103) (lf 8191246172719034187814) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 5436219409) (lf 1144046255204073483) (lf 5436219409) (lf 5436219409)) (node (lf 16040468655) (lf 1144034164200161370) (lf 16040468655) (lf 16040468655)) (node (lf 14698569923) (lf 7010456379322219577356) (lf 14698569923) (lf 14698569923)) (node (lf 7986667575) (lf 1044949475108126800) (lf 7986667575) (lf 7986667575))) (node (node (lf 1253401) (lf 8634040080386325397528) (lf 1253401) (lf 1253401)) (node (lf 105015911276699) (lf 1144034164602814554) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364451359) (lf 936849887629803542) (lf 69825364451359) (lf 69825364451359)) (lf 3326223)) (node (node (lf 88521357631641) (lf 1117009266290393172) (lf 88521357631641) (lf 88521357631641)) (node (lf 6912860231) (lf 9150593984532266614870) (lf 6912860231) (lf 6912860231)) (node (lf 61029942616103) (lf 891813892027105312) (lf 61029942616103) (lf 61029942616103)) (lf 3375461))) (node (node (node (lf 614411) (lf 1053942375476805643) (lf 614411) (lf 614411)) (node (lf 15637880969) (lf 1008906384169500726) (lf 15637880969) (lf 15637880969)) (node (lf 6375989319) (lf 7231871349203642138632) (lf 6375989319) (lf 6375989319)) (node (lf 140203773485231) (lf 7453367404769078444074) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1466515) (lf 963864888458526744) (lf 1466515) (lf 1466515)) (node (lf 132503030833297) (lf 1080992565509881962) (lf 132503030833297) (lf 132503030833297)) (node (lf 999917328870719638) (lf 828759097855049740) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712016057) (lf 7674755366246876266558) (lf 16712016057) (lf 16712016057))) (node (node (lf 1270031589404983306) (lf 9150611964845915668504) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 140200551866551) (lf 9371909871923351961676) (lf 140200551866551) (lf 140200551866551)) (node (lf 9371954918371161194702) (lf 8191264178321450680342) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3195173)) (node (node (lf 11208532131) (lf 1117024659453182064) (lf 11208532131) (lf 11208532131)) (node (lf 5436399685) (lf 8634103167064992415834) (lf 5436399685) (lf 5436399685)) (node (lf 135805726941383) (lf 8191246169420499304480) (lf 135805726941383) (lf 135805726941383)) (lf 3375473)))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 1204357) (lf 1204357)) (node (lf 125906229436579) (lf 1053942379906416694) (lf 125906229436579) (lf 125906229436579)) (node (lf 1663051) (lf 9150639028225121796196) (lf 1663051) (lf 1663051)) (node (lf 8121098345) (lf 8560145024297365651492) (lf 8121098345) (lf 8121098345))) (node (node (lf 253969) (lf 1144030862041055239) (lf 253969) (lf 253969)) (node (lf 129205167022243) (lf 1008918478797406284) (lf 129205167022243) (lf 129205167022243)) (node (lf 7583965261) (lf 7674701293364533772296) (lf 7583965261) (lf 7583965261)) (node (lf 16175194289) (lf 8191246178216592326704) (lf 16175194289) (lf 16175194289))) (node (node (lf 14295474309) (lf 1144013271600185368) (lf 14295474309) (lf 14295474309)) (node (lf 34638307581975) (lf 9371909859828724056118) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120868889) (lf 8191291194421656813580) (lf 8120868889) (lf 8120868889)) (node (lf 2089201) (lf 8560289158177139441734) (lf 2089201) (lf 2089201))) (node (node (lf 10805813389) (lf 136350985846904) (lf 10805813389) (lf 10805813389)) (node (lf 13624729795) (lf 8634085149367948017748) (lf 13624729795) (lf 13624729795)) (node (lf 6778806307) (lf 7453277323980437848090) (lf 6778806307) (lf 6778806307)) (lf 3309887))) (node (node (node (lf 9463472261) (lf 12081004555) (lf 9463472261) (lf 9463472261)) (node (lf 11745419427) (lf 963886880033259604) (lf 11745419427) (lf 11745419427)) (node (lf 1053962173398212802) (lf 6272568599774962565128) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13355938164155175485482) (lf 1044936279760633894) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1695919) (lf 1144034160575987723) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 1026938374865059926) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 8560199052099731406856) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 1044942878038360132) (lf 1859763) (lf 1859763))) (node (node (lf 118207768879251) (lf 8855355973274968883224) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653868811560468630) (lf 963886880972783700) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122060489244874) (lf 7305658333195195957270) (lf 122060489244874) (lf 122060489244874)) (lf 3260681)) (node (node (lf 14966595743) (lf 1116992773615976502) (lf 14966595743) (lf 14966595743)) (node (lf 125908377247941) (lf 9150666041026793046100) (lf 125908377247941) (lf 125908377247941)) (node (lf 1603336999258325028) (lf 8560226083593100328986) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3473749))) (node (node (node (lf 1237127) (lf 125356405981195) (lf 1237127) (lf 1237127)) (node (lf 12416508041) (lf 1144037462198173792) (lf 12416508041) (lf 12416508041)) (node (lf 936861435992506508) (lf 8559982879317617229832) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 69826438291535) (lf 8560199068592405823526) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14026940557) (lf 102265051611160) (lf 14026940557) (lf 14026940557)) (node (lf 12819226791) (lf 1080987067951743072) (lf 12819226791) (lf 12819226791)) (node (lf 14295916741) (lf 7674539165976971395084) (lf 14295916741) (lf 14295916741)) (node (lf 16712130743) (lf 1071984267011932264) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214797321) (lf 8265123213309972791320) (lf 2214797321) (lf 2214797321)) (node (lf 104466155454618) (lf 1117019163908309094) (lf 104466155454618) (lf 104466155454618)) (node (lf 123710025195727) (lf 7305766419586253045782) (lf 123710025195727) (lf 123710025195727)) (lf 3277079)) (node (node (lf 123705863938201) (lf 1026943870812586080) (lf 123705863938201) (lf 123705863938201)) (node (lf 56630687883331) (lf 9371972927815693402198) (lf 56630687883331) (lf 56630687883331)) (node (lf 108203214782563847118798886) (lf 1044936279357980704) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3506533))) (node (node (node (lf 9887797105876965343236) (lf 119859250413579) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1044936279761125512) (lf 1116992775226589238) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 14027448519) (lf 7453250292487068925960) (lf 14027448519) (lf 14027448519)) (node (lf 8855513644349823500462) (lf 8560199070791429079082) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161207443) (lf 1053936881006100504) (lf 14161207443) (lf 14161207443)) (node (lf 3691405331) (lf 1144046258828066928) (lf 3691405331) (lf 3691405331)) (node (lf 9076798001593970114710) (lf 891813890684928012) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1720444884563640414) (lf 8560226103384309628990) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 102815008792731) (lf 9371981900930087698456) (lf 102815008792731) (lf 102815008792731)) (node (lf 860289795624386718) (lf 8486529206778466173004) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 9371954918370892693662) (lf 6272613645666841002010) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3227943)) (node (node (lf 11476983971) (lf 12483723436) (lf 11476983971) (lf 11476983971)) (node (lf 663623) (lf 9372063002007264231514) (lf 663623) (lf 663623)) (node (lf 9076870068535266394310) (lf 8560199065293870940192) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3482023)))) (node (node (node (node (lf 1335431) (lf 102264782127115) (lf 1335431) (lf 1335431)) (node (lf 12148056197) (lf 119859251085402) (lf 12148056197) (lf 12148056197)) (node (lf 129206509478091) (lf 9372063007504822370404) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175145191) (lf 8560199067492894195748) (lf 16175145191) (lf 16175145191))) (node (node (lf 385035) (lf 1026938369496236043) (lf 385035) (lf 385035)) (node (lf 1053944578930204834) (lf 1144026467618766924) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 101553901350691461298487312) (lf 7305793433487435923464) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132506789224625) (lf 8781695110963702595632) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 954848893111255172) (lf 8264961083723387158552) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 105015777091763) (lf 9150593966940080570422) (lf 105015777091763) (lf 105015777091763)) (node (lf 991257) (lf 828747003898052630) (lf 991257) (lf 991257)) (node (lf 1974497) (lf 8560226109981379395658) (lf 1974497) (lf 1974497))) (node (node (lf 2214846487) (lf 112162266906700) (lf 2214846487) (lf 2214846487)) (node (lf 15235375299) (lf 8486529211176512684116) (lf 15235375299) (lf 15235375299)) (node (lf 15369789635) (lf 909828290133966874) (lf 15369789635) (lf 15369789635)) (lf 3522881))) (node (node (node (lf 1155205) (lf 139649520484363) (lf 1155205) (lf 1155205)) (node (lf 15503581351) (lf 1053958872580833364) (lf 15503581351) (lf 15503581351)) (node (lf 42336231399437) (lf 7305586267904576503816) (lf 42336231399437) (lf 42336231399437)) (node (lf 130857656139946) (lf 7453340380972290916390) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 2214731789) (lf 1117015861950873696) (lf 2214731789) (lf 2214731789)) (node (lf 3154468903) (lf 1117010367412633686) (lf 3154468903) (lf 3154468903)) (node (lf 6107586579) (lf 8781587002582412951560) (lf 6107586579) (lf 6107586579)) (node (lf 8523817079) (lf 999907981276201030) (lf 8523817079) (lf 8523817079))) (node (node (lf 118208171532435) (lf 8412670144302153367576) (lf 118208171532435) (lf 118208171532435)) (node (lf 16711622839) (lf 1080980471284629588) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 7453250300183650320406) (lf 1826911) (lf 1826911)) (lf 3244301)) (node (node (lf 12819095703) (lf 123157785837664) (lf 12819095703) (lf 12819095703)) (node (lf 1026937276964839618) (lf 8486484176279750525014) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 128108474179749) (lf 7453232291282698944544) (lf 128108474179749) (lf 128108474179749)) (lf 3440987))) (node (node (node (lf 9739988966106397196292) (lf 128654940913675) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879620745) (lf 1080990365949755494) (lf 11879620745) (lf 11879620745)) (node (lf 1695823) (lf 7305631303900850290696) (lf 1695823) (lf 1695823)) (node (lf 132507192090831) (lf 7453277332776530870314) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 11879587985) (lf 1026906487148806168) (lf 11879587985) (lf 11879587985)) (node (lf 7583703087) (lf 1053967669210726500) (lf 7583703087) (lf 7583703087)) (node (lf 6376054807) (lf 7010483400919983849484) (lf 6376054807) (lf 6376054807)) (node (lf 16577781975) (lf 8191237178713918963774) (lf 16577781975) (lf 16577781975))) (node (node (lf 88520954929289) (lf 8412724187497681911832) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564735) (lf 1144046259230720112) (lf 1564735) (lf 1564735)) (node (lf 123710025162911) (lf 7305793441184017317910) (lf 123710025162911) (lf 123710025162911)) (lf 3244315)) (node (node (lf 1008894837821505688) (lf 1117015863360159840) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 127007486173379) (lf 9372026971011221946454) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805726957799) (lf 8191210140623480274976) (lf 135805726957799) (lf 135805726957799)) (lf 3359083))) (node (node (node (lf 95118293082253) (lf 139650460008459) (lf 95118293082253) (lf 95118293082253)) (node (lf 1342097980609806346) (lf 117660227895382) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 14966972619) (lf 7674638242969750470664) (lf 14966972619) (lf 14966972619)) (node (lf 1974385) (lf 882806693846089776) (lf 1974385) (lf 1974385))) (node (node (lf 12147957907) (lf 819754098428919832) (lf 12147957907) (lf 12147957907)) (node (lf 12148170899) (lf 963872587053187126) (lf 12148170899) (lf 12148170899)) (node (lf 5839167513) (lf 1071957875780075532) (lf 5839167513) (lf 5839167513)) (node (lf 17114783983) (lf 7674737355146901635140) (lf 17114783983) (lf 17114783983))) (node (node (lf 120409073885339) (lf 9372062965723380514840) (lf 120409073885339) (lf 120409073885339)) (node (lf 1144019320927797406) (lf 8855473095452583051340) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6510338081) (lf 7674566195271317061658) (lf 6510338081) (lf 6510338081)) (lf 3162411)) (node (node (lf 15235113123) (lf 119858848432218) (lf 15235113123) (lf 15235113123)) (node (lf 581641) (lf 9371972933313251541088) (lf 581641) (lf 581641)) (node (lf 9076870068535266164902) (lf 8781587015776552484896) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375481))))) (node (node (node (node (node (lf 155659) (lf 3539321) (lf 155659) (lf 155659)) (node (lf 1315106069256880132) (lf 131953476337776) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 860229) (lf 9372026976508780085344) (lf 860229) (lf 860229)) (node (lf 7047274597) (lf 7453277329477995986980) (lf 7047274597) (lf 7047274597))) (node (node (lf 112711552835717) (lf 1144026463994478603) (lf 112711552835717) (lf 112711552835717)) (node (lf 102816082665643) (lf 128655344173162) (lf 102816082665643) (lf 102816082665643)) (node (lf 8781650092566125297862) (lf 936849886690279432) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1657386792662138960) (lf 1044936280431722544) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10537345157) (lf 981883685014552600) (lf 10537345157) (lf 10537345157)) (node (lf 12550824083) (lf 1116994974384062518) (lf 12550824083) (lf 12550824083)) (node (lf 712729) (lf 7453376395475658784780) (lf 712729) (lf 712729)) (node (lf 17114587327) (lf 8560226106682844512324) (lf 17114587327) (lf 17114587327))) (node (node (lf 981871590655615122) (lf 116559776546900) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 175926021586976) (lf 8412679184486756958292) (lf 175926021586976) (lf 175926021586976)) (node (lf 123710025113761) (lf 828755800259641370) (lf 123710025113761) (lf 123710025113761)) (lf 3178801))) (node (node (node (lf 873787397950718084) (lf 1143997877296545816) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229436549) (lf 131953878990960) (lf 125906229436549) (lf 125906229436549)) (node (lf 129206509461699) (lf 9150666053121420951658) (lf 129206509461699) (lf 129206509461699)) (node (lf 1117024664621465828) (lf 8191147093527231856678) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1433745) (lf 1144031962157006934) (lf 1433745) (lf 1433745)) (node (lf 97318390243469) (lf 1035944474608189524) (lf 97318390243469) (lf 97318390243469)) (node (lf 132505178579089) (lf 7453376393276635529224) (lf 132505178579089) (lf 132505178579089)) (node (lf 974899) (lf 999903583229689918) (lf 974899) (lf 974899))) (node (node (lf 1237015) (lf 1008908581313708056) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 9150666024534118629430) (lf 100617327796375) (lf 100617327796375)) (node (lf 1558297154224209946) (lf 7305631311597431685142) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293443) (lf 8781695136252470034526) (lf 3293443) (lf 3293443))) (node (node (lf 6375596059) (lf 125356406440036) (lf 6375596059) (lf 6375596059)) (node (lf 5704884293) (lf 8634112170965712289876) (lf 5704884293) (lf 5704884293)) (node (lf 15772442819) (lf 8191210137324945391642) (lf 15772442819) (lf 15772442819)) (lf 3391821))) (node (node (node (lf 13221798021) (lf 116560313245780) (lf 13221798021) (lf 13221798021)) (node (lf 11879637157) (lf 1008923975818674262) (lf 11879637157) (lf 11879637157)) (node (lf 1495237412451287052) (lf 8781325793804024987656) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129856929895) (lf 7453367402570055188518) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5435957257) (lf 1117019159478976523) (lf 5435957257) (lf 5435957257)) (node (lf 11879702699) (lf 1053962171652587610) (lf 11879702699) (lf 11879702699)) (node (lf 14698602707) (lf 7453160222693544607756) (lf 14698602707) (lf 14698602707)) (node (lf 8523800663) (lf 1044946176573243466) (lf 8523800663) (lf 8523800663))) (node (node (lf 7896026202252887867526) (lf 8043744270026546003992) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16711622809) (lf 1026940574290968666) (lf 16711622809) (lf 16711622809)) (node (lf 52232909938767) (lf 855785094336987158) (lf 52232909938767) (lf 52232909938767)) (lf 3244303)) (node (node (lf 2214797329) (lf 1053954473460580428) (lf 2214797329) (lf 2214797329)) (node (lf 1026937276964839556) (lf 8486511197877514797142) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 127558718357668) (lf 8781442900588476366880) (lf 127558718357668) (lf 127558718357668)) (lf 3318163))) (node (node (node (lf 106507) (lf 918834384642424843) (lf 106507) (lf 106507)) (node (lf 12416589961) (lf 1144050656337707128) (lf 12416589961) (lf 12416589961)) (node (lf 5302214727) (lf 7231862342004387381256) (lf 5302214727) (lf 5302214727)) (node (lf 131407411994831) (lf 7305766430581369323562) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1812127763) (lf 1144000077460652056) (lf 1812127763) (lf 1812127763)) (node (lf 16174686383) (lf 1080990366486626406) (lf 16174686383) (lf 16174686383)) (node (lf 135804653068487) (lf 828755799320117260) (lf 135804653068487) (lf 135804653068487)) (node (lf 206716307161192) (lf 8191246185913173721150) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12416393353) (lf 9371954879332323426328) (lf 12416393353) (lf 12416393353)) (node (lf 11732696719070564040734) (lf 9150539935839179931724) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 140202699612319) (lf 8560181045397803286550) (lf 140202699612319) (lf 140202699612319)) (lf 3244321)) (node (node (lf 2617548835) (lf 1117019161895043174) (lf 2617548835) (lf 2617548835)) (node (lf 1035945575395639430) (lf 9150593986731289870426) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407143526599) (lf 8560172043696106668064) (lf 131407143526599) (lf 131407143526599)) (lf 3244399)))) (node (node (node (node (lf 548899) (lf 3359103) (lf 548899) (lf 548899)) (node (lf 15369281699) (lf 918834391085056054) (lf 15369281699) (lf 15369281699)) (node (lf 663561) (lf 9150621013826612281444) (lf 663561) (lf 663561)) (node (lf 66528037642341) (lf 999900283352629284) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 918828891648401540) (lf 1035944469373550603) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 129205167038635) (lf 954875283268862028) (lf 129205167038635) (lf 129205167038635)) (node (lf 62127843434573) (lf 7231979435594699227144) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194345) (lf 7453367408067613327408) (lf 16175194345) (lf 16175194345))) (node (node (lf 14295441541) (lf 1053941279052611608) (lf 14295441541) (lf 14295441541)) (node (lf 12416622757) (lf 8412679167994082541622) (lf 12416622757) (lf 12416622757)) (node (lf 6510256153) (lf 8191264172823892541452) (lf 6510256153) (lf 6510256153)) (node (lf 140203773386943) (lf 8191291226307494019142) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10805813403) (lf 126455381196902) (lf 10805813403) (lf 10805813403)) (node (lf 13624713411) (lf 9371909876321398472788) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 7674611231267590848538) (lf 1859683) (lf 1859683)) (lf 3359031))) (node (node (node (lf 2483134469) (lf 123155772399712) (lf 2483134469) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 1008918478260535372) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1053955576194228418) (lf 7453115184498247565320) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1630363545429098538) (lf 909828290939273254) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1695879) (lf 1053962166686400523) (lf 1695879) (lf 1695879)) (node (lf 95119165653132) (lf 1144030865665278036) (lf 95119165653132) (lf 95119165653132)) (node (lf 8855446076609906966672) (lf 8781541966586139164680) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2023635) (lf 909834889216999492) (lf 2023635) (lf 2023635))) (node (node (lf 84023517546408279848181766) (lf 7896125281440327368728) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076653869361651925142) (lf 981896881435787340) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066907) (lf 7305649325995941199894) (lf 122610245066907) (lf 122610245066907)) (lf 3178761)) (node (node (lf 10805829787) (lf 136351522717816) (lf 10805829787) (lf 10805829787)) (node (lf 117111747289283) (lf 8855491114249139077204) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731139018789) (lf 8560181047596826542106) (lf 57731139018789) (lf 57731139018789)) (lf 3375445))) (node (node (node (lf 319495) (lf 119858848129114) (lf 319495) (lf 319495)) (node (lf 12416589991) (lf 1144031964640034902) (lf 12416589991) (lf 12416589991)) (node (lf 112713566560397) (lf 7231817306008113594376) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574799) (lf 8560181054193896308774) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9731940489) (lf 94568470216728) (lf 9731940489) (lf 9731940489)) (node (lf 11745452199) (lf 1026943872423198816) (lf 11745452199) (lf 11745452199)) (node (lf 14698569875) (lf 7231817308207136849932) (lf 14698569875) (lf 14698569875)) (node (lf 17114800375) (lf 1071971072872398928) (lf 17114800375) (lf 17114800375))) (node (node (lf 18143619768329) (lf 8855401009271242670104) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911211163) (lf 1117015865373425760) (lf 105015911211163) (lf 105015911211163)) (node (lf 105784551419033653416149022) (lf 999900282413105174) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162391)) (node (node (lf 123705863954589) (lf 1008923974744932438) (lf 123705863954589) (lf 123705863954589)) (node (lf 6912925767) (lf 9371954913417183887446) (lf 6912925767) (lf 6912925767)) (node (lf 57731273252903) (lf 909828290536620064) (lf 57731273252903) (lf 57731273252903)) (lf 3391845))) (node (node (node (lf 1155085) (lf 1080963973643681803) (lf 1155085) (lf 1155085)) (node (lf 828759099600830600) (lf 1035927981933772854) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7449731143) (lf 7305658325498614562824) (lf 7449731143) (lf 7449731143)) (node (lf 140203773452463) (lf 7453376411968333201450) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1728659) (lf 981879286968041496) (lf 1728659) (lf 1728659)) (node (lf 16174686353) (lf 1117021362528911466) (lf 16174686353) (lf 16174686353)) (node (lf 1108007568553951382) (lf 7453277316283856453644) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905708339384) (lf 8191264200311683235902) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1270064574955216906) (lf 9371972893730832941080) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 140200551866543) (lf 8265123241897275113548) (lf 140200551866543) (lf 140200551866543)) (node (lf 8265145767599913156766) (lf 8560199059796312801302) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3227941)) (node (node (lf 11476967587) (lf 1144046257217454192) (lf 11476967587) (lf 11476967587)) (node (lf 581701) (lf 9371972930014716657754) (lf 581701) (lf 581701)) (node (lf 135805726941351) (lf 8560181050895361425440) (lf 135805726941351) (lf 135805726941351)) (lf 3408241)))) (node (node (node (node (lf 1335429) (lf 3473791) (lf 1335429) (lf 1335429)) (node (lf 12148121765) (lf 1080963977670688822) (lf 12148121765) (lf 12148121765)) (node (lf 58829979623499) (lf 9371999957110039068772) (lf 58829979623499) (lf 58829979623499)) (node (lf 132506789404901) (lf 8781505953182282924068) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 385041) (lf 1144030862041055243) (lf 385041) (lf 385041)) (node (lf 837765199746654370) (lf 1053954475071193164) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 62128917192781) (lf 8191210127429340741640) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507191877809) (lf 7674755358550294872112) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14295670941) (lf 837769596450029592) (lf 14295670941) (lf 14295670941)) (node (lf 11437260579116744491030) (lf 9371927874227233570870) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 991329) (lf 8781650055176219508748) (lf 991329) (lf 991329)) (node (lf 2089185) (lf 8781650087062056714310) (lf 2089185) (lf 2089185))) (node (node (lf 87971467575436) (lf 139649520730238) (lf 87971467575436) (lf 87971467575436)) (node (lf 14161600707) (lf 8855446078252865290324) (lf 14161600707) (lf 14161600707)) (node (lf 7181492323) (lf 7674638252865355120666) (lf 7181492323) (lf 7181492323)) (lf 3350935))) (node (node (node (lf 1122437) (lf 117659288002646) (lf 1122437) (lf 1122437)) (node (lf 12282290339) (lf 981901278542774356) (lf 12282290339) (lf 12282290339)) (node (lf 1679437) (lf 828744803935240200) (lf 1679437) (lf 1679437)) (node (lf 131407411962059) (lf 1071957877524906022) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 927837191354318982) (lf 1035951066443415563) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288719399) (lf 1035945574119817302) (lf 3288719399) (lf 3288719399)) (node (lf 5839167571) (lf 8781559980984648679432) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 1071964475802632260) (lf 1728691) (lf 1728691))) (node (node (lf 100615985504407) (lf 9150503878454858579992) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416639157) (lf 981901279482298452) (lf 12416639157) (lf 12416639157)) (node (lf 122060489244826) (lf 7453232285785140805654) (lf 122060489244826) (lf 122060489244826)) (lf 3293449)) (node (node (lf 10671579287) (lf 112162669559884) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289221) (lf 9372026969911710318676) (lf 117111747289221) (lf 117111747289221)) (node (lf 1603338648727093284) (lf 8781587012478017601562) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3490133))) (node (node (node (lf 1368199) (lf 126455917625355) (lf 1368199) (lf 1368199)) (node (lf 15637880999) (lf 1035953270164340836) (lf 15637880999) (lf 15637880999)) (node (lf 114362968260748) (lf 828750301493461000) (lf 114362968260748) (lf 114362968260748)) (node (lf 110620845065368920025317422) (lf 8560289140584953397286) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10805715081) (lf 954848893110747160) (lf 10805715081) (lf 10805715081)) (node (lf 16040452263) (lf 1117015864970772576) (lf 16040452263) (lf 16040452263)) (node (lf 14295908548) (lf 8191048000041778364428) (lf 14295908548) (lf 14295908548)) (node (lf 17114783975) (lf 7305793463174249873470) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805780631) (lf 8412697165899917639704) (lf 10805780631) (lf 10805780631)) (node (lf 104466155389082) (lf 1144040761672581222) (lf 104466155389082) (lf 104466155389082)) (node (lf 123710025195679) (lf 7453340372176197894166) (lf 123710025195679) (lf 123710025195679)) (lf 3293463)) (node (node (lf 123705863938193) (lf 1035951070067343456) (lf 123705863938193) (lf 123705863938193)) (node (lf 56630687948871) (lf 9371981935014948159574) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407277777123) (lf 1071957877122252832) (lf 131407277777123) (lf 131407277777123)) (lf 3359079))) (node (node (node (lf 1207006482650996746) (lf 125356808634379) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 1044936280432230536) (lf 1144014372990861366) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 14966989007) (lf 7231916385199915925512) (lf 14966989007) (lf 14966989007)) (node (lf 9372026984762365821102) (lf 8781559999676346351658) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 12013756563) (lf 1080958478770372632) (lf 12013756563) (lf 12013756563)) (node (lf 12282405043) (lf 1144050656874578040) (lf 12282405043) (lf 12282405043)) (node (lf 6510272597) (lf 909828289194442764) (lf 6510272597) (lf 6510272597)) (node (lf 1720444884563640382) (lf 8781587032269226901566) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 120407194837147) (lf 9150638986443679940632) (lf 120407194837147) (lf 120407194837147)) (node (lf 1144019321196298414) (lf 8634103159368411021388) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 9371950412022486253726) (lf 7010483408616565243930) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3260711)) (node (node (lf 12013854883) (lf 112162267037772) (lf 12013854883) (lf 12013854883)) (node (lf 7047094343) (lf 8486529217773582450784) (lf 7047094343) (lf 7047094343)) (node (lf 9076870068535266394278) (lf 8781559994178788212768) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391859)))) (node (node (node (node (lf 1597575) (lf 963853892201398296) (lf 1597575) (lf 1597575)) (node (lf 15369412773) (lf 123157785968736) (lf 15369412773) (lf 15369412773)) (node (lf 120410282221763) (lf 9150639029324633423974) (lf 120410282221763) (lf 120410282221763)) (node (lf 16712016103) (lf 8781695104366632828964) (lf 16712016103) (lf 16712016103))) (node (node (lf 647179) (lf 1053959967663112203) (lf 647179) (lf 647179)) (node (lf 1053944579064422562) (lf 963886880570130516) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 123709085573325) (lf 7453367386077380771848) (lf 123709085573325) (lf 123709085573325)) (node (lf 16174948529) (lf 882809992917844030) (lf 16174948529) (lf 16174948529))) (node (node (lf 954862087519273106) (lf 8412535036313332006936) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 101717107957927) (lf 8855464076158700388406) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 7010456384819777716246) (lf 1794139) (lf 1794139)) (node (lf 139654621692128) (lf 8781587038866296668234) (lf 139654621692128) (lf 139654621692128))) (node (node (lf 4228128799) (lf 116560313417812) (lf 4228128799) (lf 4228128799)) (node (lf 8338874188302428700867) (lf 8634103163766457532500) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789603) (lf 936849887898239002) (lf 15369789603) (lf 15369789603)) (lf 3547567))) (node (node (node (lf 11074117765) (lf 100067638165515) (lf 11074117765) (lf 11074117765)) (node (lf 15503646887) (lf 1080980470345105492) (lf 15503646887) (lf 15503646887)) (node (lf 44535388872717) (lf 7453160220494521352200) (lf 44535388872717) (lf 44535388872717)) (node (lf 130857655943338) (lf 8191210143922015158310) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 3288473613) (lf 1144037459110920203) (lf 3288473613) (lf 3288473613)) (node (lf 4228243499) (lf 1144031965176905814) (lf 4228243499) (lf 4228243499)) (node (lf 14430150867) (lf 8560289124092278980616) (lf 14430150867) (lf 14430150867)) (node (lf 8121147495) (lf 1044943977549987910) (lf 8121147495) (lf 8121147495))) (node (node (lf 118209782145171) (lf 8634031073187070640152) (lf 118209782145171) (lf 118209782145171)) (node (lf 136901614297241) (lf 1117009268303659092) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332690034775) (lf 828759098526138390) (lf 53332690034775) (lf 53332690034775)) (lf 3260685)) (node (node (lf 14966579351) (lf 125356809093220) (lf 14966579351) (lf 14966579351)) (node (lf 954875284410613892) (lf 8855419057754612645974) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 127558718603460) (lf 7453250305681208459296) (lf 127558718603460) (lf 127558718603460)) (lf 3473755))) (node (node (node (lf 9731907717) (lf 131953475846155) (lf 9731907717) (lf 9731907717)) (node (lf 15637815461) (lf 1117019162968784998) (lf 15637815461) (lf 15637815461)) (node (lf 5436465227) (lf 7453205256490795139080) (lf 5436465227) (lf 5436465227)) (node (lf 132507192090799) (lf 909828291207708714) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14027071633) (lf 1035913686403563544) (lf 14027071633) (lf 14027071633)) (node (lf 7583703057) (lf 1080989266974998628) (lf 7583703057) (lf 7583703057)) (node (lf 5839052823) (lf 7453205258689818394636) (lf 5839052823) (lf 5839052823)) (node (lf 16577781943) (lf 8560172060188781084734) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715631349911) (lf 8486511163792654336024) (lf 101715631349911) (lf 101715631349911)) (node (lf 4228309023) (lf 1144050657277231224) (lf 4228309023) (lf 4228309023)) (node (lf 140202833862815) (lf 7453367393773962166294) (lf 140202833862815) (lf 140202833862815)) (lf 3277083)) (node (node (lf 1008894837821505680) (lf 1144037461124431968) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 127008023044291) (lf 9372062999808240975958) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407277777095) (lf 8560145022098342395936) (lf 131407277777095) (lf 131407277777095)) (lf 3391851))) (node (node (node (lf 112710479126669) (lf 981896874993221643) (lf 112710479126669) (lf 112710479126669)) (node (lf 10994736874783047434250) (lf 119859251150938) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16040714443) (lf 855785093397463048) (lf 16040714443) (lf 16040714443)) (node (lf 62129856913489) (lf 891813893100847152) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14295441555) (lf 102266662223896) (lf 14295441555) (lf 14295441555)) (node (lf 12550856883) (lf 1008908583326974006) (lf 12550856883) (lf 12550856883)) (node (lf 794711) (lf 7231979437793722482700) (lf 794711) (lf 794711)) (node (lf 17114783967) (lf 8560181070686570725444) (lf 17114783967) (lf 17114783967))) (node (node (lf 102815008776339) (lf 12081004700) (lf 102815008776339) (lf 102815008776339)) (node (lf 516145) (lf 9150621000632472748108) (lf 516145) (lf 516145)) (node (lf 53332689952801) (lf 7453223280784909303834) (lf 53332689952801) (lf 53332689952801)) (lf 3195179)) (node (node (lf 8338730055520019054755) (lf 123157383315552) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047012361) (lf 8634112177562782056544) (lf 7047012361) (lf 7047012361)) (node (lf 9076870067985174806694) (lf 8781695102167609573408) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408249))))))
set_option maxRecDepth 524288 in
private def p38349 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x422606881b520ff06540b281daa0470314050906108da35ac6b08f4b0812357a80cc06902dd3f4e161804f1fa6363403590189fa70b0c0278069203206941618fd31cb90e8e1d1908920fe38947108c7119ca0ae403580c50052408c140507f862a41fc6905089874642241d18069034a423c7128e2118e234dc15c804b05021e043fd875302a640b2847c1a500d2013c161908f18f639746a18cef03d6039c05d802905061e043bf87fb10161c943a987750e8a0044098823301420f4e1c483d309b2172422e90919d220fae02c83eaa11f0b0c027806920320b0c0d28fd39fa634f2846c0df09610f262a380a0874738f47458da31cd2324c6ab8d01009e0adc03481eb018a068c073802904fe40043c0877f0f0a17243fd880b0f8e1c943a287890e82004405082e100ea0e8c1e4908b89223b647718f4b1dd942266c18cd31b1a013c16180672031421e0b8902505053f4e63a80c502a63f4a842c5730aea420e263853aa1030a04812d0250ebd41fe03482c3062a350c61f8d3d198e03140f5907d8052408c141507b81be12b23cac7c70f2941e67179077862a352a83ac545148941ce4048758a0e3019c05f802f00e141be0dd9058a0db008c00a83c2a0d704e42784f4580763d12834c2d30cf5419e0a68064a0cb013c117506380a60192830c0cd08c6028282fc26105551d263a480a0a0bb05840325039809e40e282dc0e108ea02da82cc0e120af11dc05b505583ce08b2829c2e7016d3f2e02a8fca9fef3fdc0c6505186760cb2827c00500b91e2e3c580a0a09b0af47e0504b858e02da824c2ed016d3fae0508feb0259411e02b82c9016d411618a8fd2a0870a0c006816ca08300a403a503fa0161e027e4cfc9014140ee025814f02591d0e3a180a09f873f0c11747f7a0760282355c80d0fee1aaa81ec04b005601727fac57f11353eee0258fba9fa7012c39b87c70ef208b400680051fa51cde02587370eae3fd23c5c78b046140ee3a487938fd21e4a81cc0e7034601ac18a816d205a3fb43ae50378f8e1e1281ac1ef055940ce0748322a0631d14050502fa0161cf2816c0e7025540ae25d853f0a4940a6165837a96eb2fac20b8b7484fb01ac13e50279fda1d9a812c7e90f05408e03890038f0a1f1c3a047ad81a60a9c801472b8e561eb2810c6bd0dcd407e40987bb901a1eea80ecfed0f0120064018800a0371d2c05047b1901a1ec280cc1eb1fff3ffc7e050178d8e151437c50158c0a3cf27f4c0d11fd1203e408880f1f59404e23c80b6a02312142b9432380aa06f419181429fb309fc0508fd90efd1df6404877ca01f1fec3ba500d8ece402e3fd8732a01301340508feb0261401e1c7845a9fe31dfc7f882e08e77202c39d4fbd9f7a0b82802cf310f99400e01f808aa00301ac02781eb1ff23ffe13f87731ffb202c3bf478b8f161dd27fdc04f1ff11d3601a808a8e570284395874c8e8f1d1c05047a18ff61e827fcc1eb045d3fde010829e9eff00dc7bf4ff580ba000c0954ff38e763fc640587889fdf11cc05b4fed8ff61d4a7f5c7530f171fec3a347298e521e2a7f4c1951f713f9e404874e9fcb013401580c3029e3eee02e80a11f761cba7f1c7e90ebd3f3e7e787709fc3068c0954fdf90121dc27eec80b0eb53f6e0f7829e9fb3202c3a247638ec6072a7e4cfc90e953f5e07481429fab1d543f487769fa704ac02e8fd18e9e3f3e404872e9f9b00d47e5c15d00c93f261168fc78e521de27e2c8130fbf20343ef4fc38ef20284394874a9f8307ac1164fbf81e206327dec0a10f0e3eee40487429f7300f404547f3902e1a24396c72d0fe53ede06780649f6b14144764f3389de13c4240857086f31af4799437786f202c41bb4fb381660dea0fcc1f703f21ae27d8c13b06613ebe03f845a9f5b1af437c4fab83820dec05a85749f533dcc0134fa78d921be23c7c8110f1d3e9625d85248ff31fe435547b390061eca3dcc8110f713e8e3dc88110ff93e861aa8357060a0a627cfc6b91f3b008401185aa9f3701fc0eb81969f330b3c14c4f978846114a7cac6f50d0e12ce40788110fd912a625480a909653e4e00a8023077d3e460f881ef06b13e3e1aa83591f1b07bc7c5c2d105313d561ca8f549f1311ec1ca84349f0f3e0c65d83fb19513e1624081bf09d215ba7c1c40d07ea32b27c0c05907ca1b741f14f7f80a6035c0b180649efb1fa43aa4f7b87ca3de62ec85e30d713dde17c83109eeb02bc0134f7383e207cc35c44ed8dba13b402c847b07c93dc602c847b07c53dbe23e84349edb1b3c369856c9ed7035c0d8815d03b53da624280b69ecf1ab435984ee9ecb1b443774f638a86160a0f1c0e9023907760f180a503b93d862c38f5f88ee12c27aec0b103bd3d6e06e82f09eb31b3c36b86269eaf0b3433c4f5588f610b2279c4f30d5e13b27a9c477096202942b94f51843e171a7a7c1b503b53d3627784ed0dba3d2a7a1c38f1e853d2e23a857180b20e341f2456d8ae202cc2b64f4988ea12c27a3c4770ae53d1602980db00c93d0e225847308593d0623a83e2844f089c10a80269e7f07d414b4f3d8dce16cc79dc7ff0f9f20343e74f398d6e1abc19d823f06613cde20b85289e6b17c47954f338dce1bdc3fe8f319022203a797c0f9030d3cb626184c5004d3cae0fa82cf04893ca629f84bb0a452dce24a849916e5) (ReplayFast.packedGroup 6 0x20461c983910d711d6e02e8fd10eb5202e4058e2e901b0b64382837c901701943a9c1b302ca1d522a3c76f0f01019603285470ea6397474581eb057e1cca3a9c75306fe39a2404c0df0955200e0f382028ff71cec03847f789b209fa1e5c04f045a1ddc7e38f7d203604c422e84d900220f2c1c4816f1cdd1d4e2a382b700ca0c4c7db473386261fda199c03520c50cae19586b10665151e71e8e211c4a0afc2a38ce5017e0a0481b87411c5e1ccc638802900e11cce67280bf1c42360c1308e0303d21de22a3ce3d1c42389403283130e6631c43a98d830a8e34dc7e98d830a8e34dc0d88755832a1d52399ce3d1c4a033c3998383006a3f2c6de43a3835a0e8a1e4c1ab07911de615f87788ff3013c7e1478b809e1e2a3fac0591ef51fae01b90628fd306747f244ed89da13ba2a5c2bf0a951f8e3008f868fbb016482d47db833a40ea3ecc06720811f5e15e90008fa7103c7c1405d809601720b6c06902d908b6027822c82e301a40b8407180ce01c21ecc05107b108ce02782328463013c1184131809a04c2096c04d025904be026812e82570134095407380ce01ca03bc06700ed0a0e0358282850301ac14047d190061fe23e5c8030fb11e9e40187d08f3f20343d347258ff61c923b7c7fb0edd1d0e40487428e432024390479d8f3e1e723e4c7cb0f911f063e587c08f6f1f2c3db47ab8f961eaa3e3c7f50fc51f163fa87da8f531fd43d447978fea1f4a3c3c8110fb91e1640887d68eff1e5c3f5476d8fd21f123b4c7e90ed11c8e40587228e4f202c3b640118e4e0042392c72500211c8e39180108e431c840084761809e41323adc0e7009a3f823a6c0591e811d1606d8f4887d3037c7b043e780ae3cd2122c05704890f9602c83e4828701540a1414980aa05220a5c0550295051e02a8146828b01540a243e380b20f9a13fc05907d105be02c83e282c3056c81940a1872a3dc203ac0571e55019603a816f1c7a3a2c6d18e69056e01a40f58fd71bb203240328d0104fe1e143e3874100e200a4017874d192501967458fd71bb2368c0cd8e6900d2019464980a102b63a8a050c0e9019201540a181bf1dde07ac15b804f04fe40043bf85c910161d14050906108da3bb47718f4b08123b62032c06502c23a8a032c035019e0154032422f80aa3f320b7c22f00ea1d6c6ca8c7b1c4a397403481a500960b0c0f582830efe1e1440587c70e8a1d943b08e810f0e370406180a102b603a4061806900aa050c0df8e9902de15043c4c15503951e1e02a81b102be050c072854a8eb701d43ad87890f0d378e2d380268f133f040af8e5e8eeb098c73a475b845e01d47ff877502b61d6a3bac7530f1207ac027806b057201540d282830f021dfc3fd880b0eea1d140748143037e402406280a11ff217241c18df320c211b46f88de91e9610246f150098706317a7ffc0751faf055c7e04fd382be38ba7e0c1b10ee301547eb475581a2076a117c075045e36547128e5d058607ac3aa8cef01d21d5c6e080bd0ef11d5e02a81b102ba050a3aac7571d0108be03a87550ee208bc3c3c3831b7d1dc611787710f0e1e261c18d7a8f0f07ac15c838319be02fc3bcc06b05061e143e387410a96000c03847718eae1d6e1c18dce8eaf00d4067805520b9152e03581a50a951d561178753870636f23a7c06b0ed21d943f4880b0f061d6c821422f80aa06c40ae8143002a01540ae80d700c901d611780751c7a3a2c6d18e691aae0adc03481eb1efe3764064874f1a0209fc3c287c70e8201c4017874c8e9f368c7bf8dd901ce068c0348035019e0324029906703d60adc027805304fe40043c0877f0b921fec40587530e8a04b405084d907ae11743a7474d9c260984751407580ea36547128e5d1a861d2e03481a501ce0b0c0f5854b8eaa0a0a03ac2b90e9a152c3c48d8d1a7a33a403481a501ce0c5403a8e0504c2397a03ac0bf009e014c0f3802f045a1de43b887c710121d2c39387410eae1e1c050801100ea04c4170838907a2123c26c8e6f1e8239c23c4c2b900d607ac7e08cc705061e043bf87fb10161dbc3ba87891a9602fc0f5804f04c234c40178ff905c2081c301826d1add3f0618a81eb00d6013c15c8ffe8eab1e143e3876102d91d3602980cf006a1ccc3a68d8d1a7a419c18a87950eaa1fa43bb82b91cbe013c13090551c093ede0f587f780d6013c7ff474d83d601ac15c82830f021fec3ba804f05723f0483c8315211e0654067905f0e991e560d2804f062a40b2399cd830e6605343ae475f9c060984717475d806a014c7db47339c4234dc073804d034a01ac15c816d0eba1d7c3fd87e90ea61e0c816828320f207a41308e02845f08bc71e8e8b1b4639a46498d5702a6068c06281eb00d20adc02787328eb301a439788090eb205b2399d00104fe17243c0877f0ff6202c39987450f12017405082e1005a0f34845474f87d23b8a39bc069210d08be1178e250a9738846c18d3700d60694073854b02d90f263c0877f0ff6202c3a98745079204b22a5c06b057242022a3c153034a031402582b9205a1d3c404872f009601ac39b87c70f0a413c14143a387464024098854b0eae1e541b343a38a92151c3fb8366845f0e8c02782c31fa641e418a8d211a8630fc69e8069034a07ac14187810efe1fec40587750e8a08bc2e490231ada4224847c3831a51)) (q (ReplayFast.packedGroup 6 0x1ac02782b50022066c3a9901b0ede01dc0188c851d5e3d14761848f1c8d0cce15a8d9d050207ac15b8065050640dc3a087830ed202fc035804f056a00440cd81cb20361dbc03b857908ba10dc2468c851d86036c2554065856a367415a8cf700220a0415a8065066632140aa819b0712352c0de80c903d601ac15b804f0506391c3eb87811ffa403c81887610c9a0c4c7c34721a01a072a1e9c48102dd0e2607383d28667033c01a8333029a418a199c3890006004414082b500ca0ccc1e9c19b019207ac03582b7009e0a0c72387d70f023ff433e85c91fda40c4096845d0c9a13747648ec507a31c3c8014389856a0ccc15a828107120042199c0cf066605646a54389809e0324035819b056e07ac1418ffd206211743c08fed01ce04b439284d907a20e240b78eb8856b019415a87211c4a365472e8cef00d21dd46e0819b017a1f6c63d87e9005205841e98d428fb733bc71282bd1b8202f47a082611c0d1dd672e8d9519de3dfc63d80bb005205846a181a302a61fda3b7c02901763cd2390c3850e411d6e21f80728ea7032479a472185020adc15a87211b1a334c0f580bf0ea63fc4628475384c21ca67a08d7e8e430a0415a8065002233a46df872118ea1ca40a987528e531c8463a80bf056e1ca43a9c1611a791ca6014805d0e5e3f9c0d98069009e068c073875b025a1d0c18987291ce2037c0b281e10b0e1374739472988ca118c73b880b1ce51c8605f82b704c238140f3802f00e21cf43a0876f201e1ca4103906505c2180c1368e7485030a0471042b580ca402415a8e251b2a397463d87531b821fa43ba8e970fd2030c0cd80690e421f6c3fbc06907a7039c1e94721857a07ac027802d1d1e0a0c3eb8ffd0b9240c47a583cd1d210f4e15e81eb009e01743978fe71fbe1d0c390812d07a63fea3f4c14f0fb51dd6061819b0eea1f6e0b08d428eeb039c03487750056381c20882631d351dd615e81eb009e01743978fe71fbe1d0c390812d1ff61174230838909b2172484843d588ea12aa15ad00900ca0ad47108d8d18ea0adc03480c502c234f40d180e70ea636fc1ea8e0508261dd21eac14f009e079c81e802b0fd21cbc398872308ba3f9c7ef8389025a419426c83d50b920fac73742b59b660a048048065204a1f6c62881611a42053c0ce82b48fb736cc812828100ca3f0c0aa816103360ad606480d503d6013c15a806b05061f5c72387811ffa172433e900b1fda40c402e845d000600b41e684ad08a2357c77d87f70fb539261c683be9c3700941e04db3a01201948128e1b18a20584690814f1c9235fc20982631b65386e812828100ca3f0c0cd80c903d6013c81681611c36053c6b582b500d640ca70dc2631c92103c70d50338506391c7fe8491206140b60cd81eb056a05842098d6f204f039c7f2502580ca00443a98d7aa04715f426e81cb204e04b2804c1670eb91d8e3a18762a0070b6433c5001820208340134fc380220a040328fc3019e0584800475f80d61d7c7ec4fc380ca0a0400881611f86400661f80e7033607ac15a8fe48ebf1174231846108ca32cc6538cb7038201643af4fff8c82166c2d482289ff301740148cf699c307ac3aac77d050500463aa8011050201940f58ff119c233dc0b08153198d33860f58ff11c92338467b8263082634427f8c0c5056a01ac83e47558eaa373c3aa806500223fc40b081531a513fc63aa8011050201946e780c5056a058469481a301ce07ac027806b0fae0a0c2e487811ffa3fb4818812d08ba0ff426c827f1bd13f960b6902505051d56008875500c93f867b982289fa7120c2b8475583661d540b281951f9b03447e0840f1d85392606282b51d311d560d987549b7306540ed401185020ad403280111c923f3466f8c5f017e36e27e6c14d1f9a033405f8c2f1a1a3d146828cf703d60ad41308ce1050600cc3c0876f040e16bc1368d109f9b06cc0f5804f056a01ac7e687d70506391c3c08ffd201e08b41898fd7187e068c818864d101a32da7e6c14d1f9900e601c90629f9b035c3f54e4980220534724875d18bd3f2e0a68fb69c9301940d98011029a1d52008c011017e392466f8f7f185d3f0e0b383329f83162c0ef4fb78b1607827c3c80d1d91004614082b51c92004466f8c5f1b733d046dc43d7837a1dc2008c1eb009e0ad40358f7f185e1f5c14185c90f0240dc7f6900f045a0c4c7eb8c3f0346039c096901b09b20f5c22e8ca707d60e241c680110062327a7c1c5911e79392614080651f06317c7c38e4903d60ad414188f50f02403c31f8641045a1c1435a831306b20dda7c3c1671b9d3e0e0d980d1032a076c0b181651909391e15a8ff1050536e67238db89c930aac723c2611b9d202e38782d906f91d7e16c80b68503202c6de80c900ca1d7c638828119ca00a4038873d1c5e402c02e814f02c234da140ce2f01920ad401e81611a6e053c74c8e0305021cbc02e802d0826103c1fe8e471caa394472485bd08a23dee1c683c085031df41404f7181aa11440474f618b7a3d261c683c29d3307a40158283207e01723afc80b1b7a032415a8e9919ca1d7c7a0c02f03d23cd6038900305053a663ae81671c5d202e032880b1d3238ba795c393004d3a666728e991c0605841308d3718e200a405f80710e7a402c0a9805c9d330ad401781e905061e04745c76f0405) (q (ReplayFast.packedGroup 6 0x2646c6848d18ea030c06380bb1b7e39c46748fe9032a0a9c7e08e05036606c40f38e691a7a0c543ca8fd504591236008822f0133003404b80b91b6607ac04c80c3018e02ec2468d7b1b62334c0ca858b05063f040ee8781036606c40b2900f0eae368a246c00d013202ec06180971b661cd466f89291a0233dc0b0848d198d24a60f582830f023fb480787950efa331a39ac00d0132030c04a8097017236cc39a89291b9e07ac0b090271a5124a60d981950e823f3239ac00d0132031c0618db303d6025c00887351bb237c414187811fda403c3ca8ffb1a52373c0ad83570d3e09a4494860b1be91cd60f5819505061e047f6900f0ec20c4c7eb873519c235c683c8ea299c3059463dc58b03b91cd677687951ad516be40883be8aa311d41f240998022026479a45478b5e151a04cc00d1b66004404c87351b72099c2a882cb017206cc0b187fb83c21c5c6ca4755897e135a39ac735190a058461f80e703d6025404b8fe48e8306cc83f4735807a02e47478097012a099c0f590271a95154667b80bd1b9d0f263e887bd0a4502660068db300221cd404c8755079230bc05e8c5e879300dc133874081331cd46d9800d0132025404b80110ff6317c0658cb1190a07ac14187830eda1e0480783c901d2056c3b08ffb0626050c0a380b1016606fc659855104d232d22a8c4d90b92173465b86970cf21bc42be85508ff700f41338ea30e8307ac04b82830f02403c05c87611d1e41da39ac0111b66003404b80b90e6a1d04642809702c6097413587fb1a02384c77880c1005e151c77685af1e8a3b623fdc1eb05061e04807877d1d2d1d060f5809704ce1d02399c7331fad1cd60ca8e9b0e6a32123aacd01017a376239ac15f04ce0f260f58c93187e1e5480e8282801b004400683c90e6a397c3aa8d8c8eb301743fd87308eab058469e80e70346096c702875920791cd60068e5f001a36cc1e480111b1a39a43aa8ce90052017439a8769034a0b0c8228d3d04b6381463d831302b603a47eb81431b7e06fc0e5857d1ce51d5673487551b1931ee0f3903d1f9e08b23aac0d3058606948228d3d00aa01a4027825b04d2381473a81e7005640f439787311fbe1d0c393906508ba17242e685cf1cee39bc16680b7037e39cc2318e711e9639b42d782068a830bdc18843c9801a004463a822f84ce397a006cdb30022003411787550792338415e8ec8879333841e48d711c16034c0d3819b059615046f980551c4a31ec2408df107f237a2670c2bd19c21cbc81e8e1c9d9333843978ff89c4b01540de80b687933b2402e80030791387612d826908263872705ce251c153b26764872e9df7161c0f0422f801a08bc00887551b653b2615e8ce08eab367415e81eb1d921d543974ec9a07a096c6bf4e9982b6046a0afc1b102bd37de0df814282bf057c0ed477d8ec20c4c7eb422f802236cc006877d1d461df41178d71857a3a62117c25b1c2500366d98011001a3cd411780d901ba317c6b8819b057a07ac813422f845e36e62468d71987e0584642477b9e82096c63443c9857a07ac7f2422f9df608ba1c4c59b0b7d08be11783c9045e014c0de82cb016e117415e8d710336069c6f9838918f612046fb8df11bd217447fd877b0efe195c33f826b1be935c602981bd059636e21e4c2670a82014c16582bd03d601ac02783c91b723f640e08d6d01660b2c238846d08c635c46b08ec30d2e1d1438b87748793099c2a0805305960af40f5806b009e36e40e08ec507920a0a740c69705e136e605b845d0e9d0f263c18fe301ce0f240b845418336068c694422f8a8208bc764474f857a07ac035804f1fb115066dc848d857a07ac0d19026801b36cc15e81eb00d6013c008854101b2034c06e80e118a2324c62f8c2f1d0232c43a78fe5050600340e580031ffa1ce4818848d00e5150600885411e6b31441338d9c8a8336cc0f580110a823bec3bc8c929df70af47a0825d04ce382a3a0cc9320720a0c61f87810e823f5a74dce9b057a07ac1418781201e3dac74bc2670eaf41e43b045419b660af40f5806b009e00443ab8e811d2e324c62f90390e9e0a0c61f81cb0f063ff402a85791fc640c480c845d0a3e150465981bf1f0a02dc65382cd08de32da74bc0111d9236cc0088e9b006a40e47478db984ce352a3abcdb30eae324c6179039187e06c40ab8db88eaf36cc15e81eb1d2e34042a590390506039466387810eae1d0680787409d2f065474b4ec984ce33da74dc2671d453a5e6d98011057a07ac14187811fda3dac1338ea30f2a352a748c1a50346355a747c15920c53a060d2819b1bb1397605d802900b9395605a84aa9c8f03742c584aa9b83161c0ef477d801a1cbc02e8003000a152a006c2bf20e61df46e0800d050536ce6d98e2e9c4b06cc16580d3054e0bc438a8d949c0f096c7014dc1834a05b26d9c011056a31c420982691ca936561bd8d4386fa0bfc1ac42b5856a38ba63dc2cb038241623fbc1c10711151e0f482830a8e081a3f4c0d920c51f6e08e812501da0c423bac6790cee1684320476f8cba02da15ac26700230ad40088e808ea703a40a5474186261d82326c73b0ec9004615a80111cbd123e40883c287a312141e8438985b23da2199c48109d209fa140c59b0c8101962d085fa80230ad46ce8333029a0a040f582b700ca0a0c81b8741017e) (ReplayFast.packedGroup 6 0x6d405b4fc3890609fa7e0c2c705423ede0f78296901f203c3fe4f87897214927c2c60f1ed716dc79dcf3b0dcd3da626484e707321ae2353c0550d4d3d3e2638d309e83164c2da4f358ef618ba777c6891ddb1cb44024d69a03e1492353c05909e50c6e6b38d690b9a34d218bc3170d4e0c6a764c04302413b1605381e082db068c073816c9d370b4405b4c4781ee063261fcc470c5630fa74bc04d1fd53a4602380269d1f168c73bc6df0d7139ce04082ac9ce33fcc1704e6f890209fa447c47b111d39b60dc834f05a20dd2734c62f1cbf0d74729c27b06a539463e088190f7e1f1c324862d0d461bd271ec2ff06a50d161a286d314fa266c0858a7b09ee1c6c54047f38fe61bda1a2c6b1068a04241888217130538962c885b29c3b17543c287cc9c27085c1884e0b898e14da092c0eb0309047e0928015023d381e32486f69c0b1acc2df4d5785a20df245bc4c109ad223e1ca83e490af1804418c5b10f4e1f82411c8231062223a411c8230a1622da418c831022e215a1e3cd57088d0ef61de8019078d380e22684a89beb01042278de3871e0efa6ecc6b50b89231e1d585b09047208c38d88c69b9f108c0634dc1875a111a6dfc5490a5536f637084f49b731b841974db39aae35b26d1c7c70c65367635985c10b7e011c1c883be9af70ed42e248239062215c08b8109111e14544114d6f851e0d626b6c6490c6135ae2cd863a9abf108c29a4d578f0e1e9269bc6e1027613ba698c17d0a6d34a62cf802699c3150c2934cb385a20dea653c3a10b61324e2cf859d004d31ee260853498eb01b4035863098e30b948244c6983ae073c05b4c51843e0c423fdc28f0c791ea62cd85c08f470a3c1a947a18f521efa3cac2f906a51e4e0f782988f0701b403387788efb01b403587608ef720043f04779892e1112386c70d06a91d862c986328ebf010c1884757897214a23a5c6d90e211d0602787a30f423f1c3a3800920c91cde1c6816e8e67010404647298862401c21a469781be370232ac1b501be415a326c5a10c75179e68985d11a0d123601a808c891715841e9c4c70a690f2e0db80f103090ad62978f2e854f168433b422f80e219340e541c7836e06260ad814282bf1ae47b980270b3a08a2063c4c70aa614d202dc0eb035e063c0c2402d871a13a41e94011830a062407c8534801b0044006802d1c4208bc63a805b02aa36fa04ac0b50959016e72f822f18ea053402d80c7017639c42468ce880b708bc63a8d8d012a33a4014815f1a7a05847eb8e6906260b0c12d8e0503ce08b402d877308ba1cec03984370916391c738415f845e054c63a409581ba01a47f481950e820a9c0af8e691c0a34f474882c303ce00ac07383150795016e034804f058606947e4402d801a00b402d8094812f06c40f04095812a00b40068011012e321401680b918d2003204bc267038e317a04ac095012d07ae0d981e0812b0ad415e81eb00221d5c399802d012a0ad415e81eb1efe409c61f43a389060e7a04bcf7f190900b6008800d012e00b40aa83a28a8f02240cb43a39b9e09a42098df486cf1a5c25842bf8b52378a141c5e70bda1ae2016c097056a0af4006814d002200b414181b102a63482141cd9d01ba076c0ca825b0e52334a016c01101ba00340a682bf005a06cc7db402d8022003415a8097057e00b41418199036206d475182bd03d6013c03590791d8a0e8c6a5428381ba07ac0a681db032a3a8c3bc8cf6805b19540cc81b1036a00b40a98d56805b09a415e81eb009e02641418781201e0d9c6b68d6f08da35847fd85c91e96096c6af8d31005a151a1b3c1eb057a0a0c3c0900f06cd195606e8fca857f004400682b501ba053415f82cb03661fea2a5c5ab0d710afe0a682bf0a9606640d881b50caa3a8a2a5c14d1d4607ac02781a50132152c07280e71d861e546a58463028a13a476242bf857a07ac027806b057e06640d881b50caa3bb477784631fb1195615e81eb009e02641418781201e0d9c32a42bf81ba0af40ed8195057e0af40f5854b0506039c3c0900f0efa331c7a0825b1a610e8e07383a2857f096c15f46559ad6118c6b64367862a1d8204bc2b5001a004439b809718be32146288367192605840a88c3e86cf1d7c15e819b03d6013c0a680990e960a0c61f87810f06403c3c981eb057a03a41b3805508ba038405b81bf196611c465b86970eea1c5c258436781620b340a18cb7062608cc32a83668ebf32146588c7119260af43af80d30ef51d7e0cd875e8ef71dec617475f857a07ac027875e98e3066c0f5804f029a026423184611966329c3a58c3f01d206fc2748144812f004404b800c98d305343f547959d463b0c75c84610131025e0a680968e6f0ad415e800d029a004406e8f7f18a21cdc3ca492985960bc239bc2bd03d6013c0358199036606c40da8c93187e32cc073831507470e8c39b479583b606546178f4118d2096c642475784ce314215fcd011e82384a15ac00d056a31c415f81551b791cd61cc83970d710afe15a8c71001a053415f80c701763944672848d832a31ea15fce2f0022003415a8c71009605342468ce5057e38f40b08734857f0afc7a08e068e6b054c69b448d81ba3fa40ca8741054e3d3c0ed81dd1c7a162c7018e53033239440f48463013301ac15f8fd8812f03643f5400d802236cc00680b9012e)))) (q (q (ReplayFast.packedGroup 6 0x11b402c85fd0a7a1a9c02a80531d2511b62fe853d0d4e016402a805308da320c61b84db07f6322c74a8f1688db17f429e86a708da31cc0b2888909b63c5c412488980b201540298f3288db17f429e869d0d4e11b4444858b1c31222602c805500a630f465684dd0e361c74685481b87f6101c64e446d8e3a14f4353805900aa014c2368c79187a137405680ab00b2014c37687170b16229462e851d070631f440f446d814602bc256853d0d4e015c02a805308da136c1f7881b114220dc63b86ed0b16229462d851105be222413184d7187631b40ce8c670d66171241bc263106d3c5e05780a30962226433e85171e2e22927fdc57d18c13cce61e8c5d09ba15f444c482580a6136c1fd88990afa319234ec5fd0a7a1a9c05780a300b2015402988251c9a1a746418c370d3e12c474ac58b02d2433c62b469d9c9a14f435380af0146016402a805321961a742588e9387fa352426e8153103e162c0b44e4d80b24354620c3fd081e3aea412cc411049392e02c805307fa1f8c1fa8cba988317f405780a30d3e09a4258825b0e36162c62083fd0bfa14f43538e198bfa015402984db07f6319462290cf10970d044254c41814602bc256853d0d4e016402a8053188230f465684dd1a17228430a88a4988310dc02c88a708a2104c02c80551bde38646b38d0b0186053c015903d205e01ca453c40908263bfa412c2db00b2014c13487d3104a3104654482587f60ff465d45fd8bfa20944534d65857a3fea637c64b1d81209e3708f32904b016441283fd104e31042c28e95082609a478a4c4180b24344134840f1d2520961fe805900ae209c4128e4d0b0a31ba413cebd081e161475d4825856e3594062841302a6103c41281a92089209638d8717015a02ac02c8c4106fa209c407833b1049209e19d88269acb016402a8d65081e16146b14c419dca161477348a78bfa016402a8053114e392c3f190d5188230f465687170e3616241348c5d18f2054486b838300a6016405680ab18fb324419d837c9883435402c80530fc6229c02a83f5188232ec38b871b0b1209a46308c7d02a2435c05680ab00a60e0c19d837d1929435e41388250706203e4079020a1ab016402990d399060fd46434e4b8bfa16144534de5995a0fbc65248a7815e028c02c8053191232ac35388a707ea0fec1f78cb9197e328c131871d04d212b441bc451056220da445c17d215920866f083f91bc917f62fe8869117a2084288888a904317f443488bd0a3a2084085882e98df016402b8c6f1c95434620784131e21433e0a884df103d17f62bc88690bf943361f88ca0912716642e048618d661ab427845fd8a2e142c28c8893104a044443045f98bfa1ab42fc50cb88260ff475f50c987e63ac2863c6990d3e09da862c6bd0de9430e211863aa183022422d4c678c4e09a413185c918ee319c0f390b29d2f068c74b50bf9c7e320a85bc5910b613c5e31288a09c7f0fe42028eac9a731b5419c90b69a571b4c6214c6f80b2015c02983f5081e31ba434d0bf10d131ce63985070a322262639c82109fe207a621c05900aa12fc278486990d2310c453805500b20ff46b24c4390d2229c0a98c4309fe2082621c3472181229e02c805500a6310c26f8caa90d3015402c84f3218202b405588990e2631cc4538d2b103e0cfc1be8f1710d134ae05580a300a605340e481e118c50a9e2fd82a70bf9229e02a805909e61c4c4538899218202b40558d391a56207c19f837d10d20d846ac4d2b8156028c02a814d039207846954d3980aa016427990c1068e054c40f4c7380aa016427988a7015a02ac02b805318e634e40a9881f067e0df443483611c7d430602990bf191242fc02c83fd1d7942fe05780ab00b2015438985750ae61b4c26384f0a17b054461b413184663f540984f278e3212c26e9c14f1ba53c5e02a805318860c5464b4e599e2e395c72685cb1cb13c5e7938f150b9a3c5a793c5cf0ba23c9a85dcebd0ba23b4a85cc2ff06f537661118dd9062142de02b805505ee0cc285ac5990bf542ce15b87f8a1631acc35b81fea15f0a7c856c2ff06a942ae1629064a153135c09050a79eea0f92852c48307c9428e33385a10be94286227909f871e10b284ec52f0319426e0688191011542662649097873a1ae284ac0a3071e0114013509382ae0512848c5311ea9423e02283c0a117106c2455089832e03ac0c6508788fe18dc1ce842ea1031f1c3df507f8ffe1f3c2d8507d897e41e637086b8a0ef0eac833c5930b6141862638535111e13d282fc3a90c2616c282ec1b31d35415e2a190570d521a9482dc62d1f8a1bd282bc5431ca2410282ac42308b1413e3d587d49bc717042df80471bc5413637084eaa093107422b50438c92164c418862ca083150c291503f8c8e165c316503b81120ab281cc64b1d5540de16d8688a0673adc64683f31d8140b63d387f08553085c15450279a7e388c18a8e7aa04b1254343501d9e621bda80cc6d90add403632286f6a017164c2d95009882e18b2803c4170a453ff620b86329ff3130429d45d78bae1ae27f9c217055d3fc625884569fd7150c2924fe98fa22052799c13b097e3ccc26b4fe783f607f435c4fe5860a3f8e35c81fd06b13a5e0738e968e8701b42348742835b0b0c0d687469be715ec2c08df29f9f1b1437b4fcd81ba3f2e0d980b69f93) (q (ReplayFast.packedGroup 6 0x192c5d351599346415c4d651578c92194c60051558c92194c5d451538c92194c57351518f82453e25c9040a29b009c18387e389961ae23e9c7e30fa5452638e9148a29715245e34dbd899604fc6de5149933e142c4d251478a86203a8a2c69908b5450e309880ea283008c00c8122a22b3cc487e4fa389461ca26d1c7571f461b9a417c7b90ead015e2c98da30f7d004e417841f083602240098057032e14dc2679115056207bc0219132a22b13dc16380dd053e412c00b81cd0241015e009841b083e05ec0bb805690a71d4c0b440578112015c15884f705d2412a27bc01d015a0a7a02bc1ef043244ca009c0890836107c143817d05163d3c0cb853701de424c35786b706aa06cc88a801300ae04840ea816506620df4389884709ee214a88ac0271f9a445289fc0b103c144f600e81ef18e20ac289dc37d02ca0cc289cc6471759441e1e785d2905f20bc88346358b2e194c31a513783de1712883d107133544d60b785fea2670a7c0568026a25b3cc4892512b8c361702883c5370d6e0d541ae8e0b04f61054896912b220e1c6c4d589b1135a35b432487c7102e1bdc35e86c71579441e895835d082a26ac4d889a5220e26843e39131902e405a897cd6d0c921f1c40b86f6a2571c5c389912aa25b382c38e87192257267c88189a4a2530ee4889c2250b8920be41791131335449e4009020a2270a2c0c1841b083e20ac8868027094a020488951258c963f3a888c1af016d441616d82b091130ee422d482f91122a0414581831112441420d841f222220bc89251118516060c44491050836107c22d882f221a44440134889a20a2222890c21b0b892226444850b1371446e10d85c691130a2c0c1911b0836107c89384b10146448227bc50d09ee2222893c41b094e20ac8865125a21a448688b8026a237448488d9118a247086c2e051218516060c22d841f22420ee441580268ef71dec6b6512188b6106c20f83c30026011c887910ca23f184483b511d89fe2e22167c1f5059e0a7a88dc017002a0a7c0588184a23303ac091511781c2445610c82b0a227116c888c047221f0ba41585105883e021c882510d850e060405b510b95ce194c57a510985a619da882d1050306266a883c9ad1ada26c253bc6bd0d8629da882c82b004e0a2c4cd51038a1a13dc55e422f817a08ba800c21d2001408e0d090228133069404c4d358c0634d263bc60518ed20963628824835b013c0d6478981861e22880c0db0fd5411624490448e430ffc39048a787fa229a82bc64920ad200e01588028eb703043ad4fcd85963f326dfc4bb1b7d359e0dd8d66987b06ec61e4d2781a6349a849c1b1212543fe3018e24a1fb0d847d3480b8382202a0e3c0f1038d1a5e0da86968fb302ec3ec4fd583763f5215ac1bb05693cfe1678f3ea1f700f404650f9a1ce43cc04750f78c3a0f9287ac431085e00941cd8d31053943ce00b801921e30a6405a842ea1df1aa429450ed82fa14e2875c17d21d314dc35b8358a1cf029c0548299004a10ba872c48521c70b4c05b489f80da227c79488aea1c31ac41a950df90021b9a86ec17d1d29436e17f832ca1b31e9c2d950d7a09a3f5a86ac6b50bf5434617c8354a19f11fc16986390ce943362b18e0aa197010c0914ec79d8e3b543158e62a18f235c28888e4a1571b2c36086c71849427607080dd0b1941fe308860b0c2a303a822c3f911413fee36f85990be91f8e7fd87e28fa73fec3e98cba9ff70ff48684b7f97560eb45bf475980521d627eac0f921393e667ea812e891b033c2464f33806e03a40ac811c9e2f0a341574e95898214da749c1bb0249393e35c88111c9b16940134e4b871a1d32722c5df214938760fa8f988eb302ec3ac4e1981f214cc0c64d6788fa14c42b9432381e20c8a6b1c5a7084218ea6b0c0e9064206226aec1bd06f919ce0f682448ce319c405a86729a830a3c1554d358b2238943258e1c9a5f1c9c3b94d278546342e020808a98fb13f42818509173131e601d906298ef1afc2c8907f0dcd31ce2e890aa98db1dcc1164c678a3e15ba44cc269113130f6298818698771c541be48bda18e12c2452c71d09592286450840508163c42450cefd08223bfa44cc25b0b8101760ce80c300b9222635388a49097316c63083ed18b91cae02c80570dba17ea390c3f7219901760a7872100b91276395849c906f079c11648258c96174a40fc05900aa1acc35684f48e87192c1b08fce8e5f1adc34ec6b109e917f62368c8308123ab2236c3fd07de3202024c5fd00923934236872f1c9614f4353805307ea136c34e8c73113205947fd469d8d4e1a72397c05900a61f8c29e86a700aa32a461e8cad0af6137444c869d8b1a1bb40b288a50a3a207a236ce4d0a7a1a9c02c805507fa103c6b1815309ba207c1a38165114a163428b8898809311b41fe85fd0d3a11b4412853d0d4e02bc051805900ae01540248d350812104c26e8e45106e393a024c5fd0d3a11b44128889015e028c02c80550092212c6a084090826031415b8d5d1ace1a64131858b095a34bc693844b005605540d08d6100ba1d0c39748378d3220dc256484b88da054c2fe88250a7a1a9c26e884b103d222629e86a700b2104c1fe8c731112226478b857d02ca37ba444c4ff0a0a0d1c45e482588da17f429e86a700b20154865882507fa352426e8f16904b) (ReplayFast.packedGroup 6 0x21c8b2c43508e6116a5fdc28b184609ec38c915b1356007c20a84d70742112c1c78435004e11fc07f8bfb0ec21f843d390670c020bac3504bfb97f6458e28b851d12b92fee5fd851912d9456e00c83b7010e10d4250845aa27b02cc1be513389ae112c2c6509d81d6009c1c784d69eb315145dd4c238982107c20d8537184613dc7ac910d011205ec0bb8115226607bc1428fe7227a0ac405b8f8101b2038484e871f0dd21f4a8a8c0eb02353d6626085371846106c20f910d02f605dc38b87151eb20a7c89980a7076e12c48604f598e2a022427b81fd03de0a147f38d7b056202dc7c08f5901b2445e07087d2a21b130429b899b1847106c20f817d1056060c145910d004e02041db911708b5231e611860718351e1e05981428c6b04e4279401380263e248b180890f0e18d47fd90cf031a065c8a881d502ae13cc463841522b62a8c54f87130a022ab28a8cec902420ac400b82c7053d433e0108023053e42be05a84349ff702c405991949f4706e41bd48c78a22231c38b827b17d63e8c8cd862315153e8e044841523823e8c8d480b1016a422421a81d51fef008c00c81209f471c6c5654beb8e362bba463c8c70a1a2a02463d19f1f121054463919b17d646e431190ae97d71c4c54548c7a33e0b3c7c4827b082a2fac46391c10fca1f0454691bd229e2a02463cac715e246bc5698add22d2453c36885f90f7a17fc30087a70b1e231a5f5c27b082a1c4c57791c5159518d63c38a7b0026458c3c38634909f194c5f546358a221c74427871504f6105453f8a8d1f46368c8cd87190c2e2b5c31a8ae89f471d843f291511501368e38c8ae0909f022438c91af15de3e8c86780b501663fda3c3d16300261e1a00fc01f236d211e26480268fa30bac158478785160a1c7c4827b082a1e1c8a287d12302211c4278da322ca2aac5578aad1ada192435e87e10f8e200440b904114d21b9c30086091ff62a9a8b2c415235214445798d6d15ed42be579917d15ad368e5658ac9159a35b432486bd0fc21f1c4008817208229ac37386010c123fec562484f955214445774847a28a46047c4841522ea1c6c8ad9169108e46a4318863322a6165c57548478e36022442791b322e51f461458787050e022413d8713235a1c5c3e88847236643042398435073a44823e8c41523621c5c3e88f89235218cc2c78597230a2ba42868ad08fa346fc5504787850e09ec20a87d1215e368c8bf878723821f7c8d487ef154a2aac5578aad0c1e45928e0c6330b262b8c6b68ade8f0f2b0c5658ac9159a183c6b691650f0e1fb28bfd1811f12105438d915b237a46a43198593159e45fc56f51a98972022420a87e10fca1ecc3e0875702d6134c1d090c108e610d400f8023003246a28decac315922b343248d6d0f8e1f7c40b87ef208229ac8b286010c0646f28b2c64920861a1c1d084892181410636483610ded368e044841515ba2b1c5548aed15e2410457791af0d7a183c867816b1b45433e0cb81d50a2a243a820cac7155212e45788aed23023e2420a871b22d22b4c2a190410f7a1efc3e087a70e5a20648b290fd0bf208fc53850af8fa209ec20a8713215e433c8d091c30e2e471c5528aab155a470453451c7a38a471c8e4c50d159d471e2c986330fc220042868ad514da183c36186e6a38b12e457085930c661f843d983ab09a5470e5618acb159229ac8e0c5930c1e1b0c86f8632a19f0a1c044847f219e10d436b801f004600641cd839d071e43048d483510d7146a60cb812101be46460e680b6a15f1c4c8d847d185160a1c7c4827b082a1c6438a91a90fa22a945508aaf155a164c31987e50f8e1f0440b90af0e3a2a8a857c54319c23eb487e816b06ba42bc53447d18e3a1c640448415238212e402b91c30d7a143456785930c661f843f287d10f820bcc3ab852302d615240cb8355156606cc28a837d232224228e1c50d15b1015e5708af700ae2b5a8e0c719237f2b2c2868ac0a37b2b1411f85f8a35346a455451bb83a604828dcd1af22ea45a28a2c0890e3a45141d891b3236f02bc21a5145811243048a284730b7e46d61ce8434a3430db48d051b387620ee421a8027015202cc0bc819701f607828d8c717235f469c55451ad8e2a1c5c044847f0dfa433c21a859907360e3c35c90c106a212c48d5c0df032d46a638c871d234f2bbc2868ad2a34b1b7427551a38da613aa8d0c6db0e211ede3db87d4a33f11fc1699194a33b1b5c2ff519ba32e0a7c05a843523330e741c785bea32f07f40f785c0a32b0a7c0128434a2c7458c8ca899ea2b72a848ad8aa8a32b14444d751938c12459c893d1271029464609d84f2a31f1acc35684eaa31b0cbc8c5c1b701e2061a8c4c36114e1461e28689a4a30b1b5c30d85f4a307183c344518188fe19da8add15b155d437e86f87e0a2ff2b0c82b8ae2a2fb2b2c82b8af680af015c8a7517ba13210d28bcc3a109a545de1ae816b06a945d630c859922b945ce311911aa2e305ac1ae87d105e60d528b7c7df22db1fbc343516b89321a1a8b4cad315da2bc45548ac715ca150c8a7901f22cf1b1432586f4a2b72aac82b8aa28c6b453c8408634975f456c5d751658c02459416d82b104020eac2db51658c021264346516380261c4c8a484150e3626ac8acc9a522b226c28b0c36b065d457e13b82a104e9457636885f4a2b7))) (q (ReplayFast.packedGroup 6 0xd740c98fa0a29f1acc3579208a15f009421a84a1060a0ed4857845b03260d6279dc0131846007c79d915b1e5a2fec8db84d69e77004c611801f12fe3cec8a791ad23c245fa8d6c473094e1a7c34c8435003208a4085834920c609e28a7c01f05fe46b47c58179229d478604283b708b5453e08a8027071e064c22d4f8b86b23e2c1aa4f3b803e0ed48a791e1215e483422d843505fe021479d520d876a453c8f090af08b610d41ac808502f23dd2857d1e1215e015a905c2ff20f9481e2d2920706a61abc1be9209848217fa903c021060a393c1a986df06f94816206840707f63bf2901c549178946de22791b6a3f71ad41a951f18a0a2f128f4c4c109ae47761c7908ea21b167c10785c09847308c8ee801321ba44344bf51b38b32185c2df510d8026130486e85370836107c0c091d9221a01248d951dd9846004c86e897f0026130486e91d90e3a26948e6841523ba1c544d489b122923f142a28361134241344cc51dda3b6084c8ee51778dba1ae27d6c33b0d39308e611801321ba25fa611cfad0026130429b818123b243746119176a38f0bfc8d8c36906a545de20d841f105646c286fc6df1c9d3eb600990dd135e004c86e87151362130429b8fad0e3a26948e68715030210544d385931056437c4cc89a922ee47a41a986b10d6a47ec89b517789820a2c28d88d1021e42727d6c01321ba1c544d882ff002613048ec90dd082a269c41590df13521b7c8e786b9085e1694054802721f61f4602187d08f6745dc7d6401380261ecc5544fc58ca643c47e28fcea34f0bfc36a86b880af015c14c514f88e6478421a50f386fa0d4a86fc6bd0c0a437c878435b85fe0d6a79dc0b501661064013837d060e0d4a76ecf3b20cd1ece38e87150f66004c5508aa31f12105455785431dba453c8f08435094243ca8a7cf89082a10c423990f388fe43cc8a48aa69dbb004c55187b315422abc2a18415154a45245538edd240627e276ec7b300262a845578543086210cc54780b501660e6c1c791cf155e29a41be836107523b728a4d0f11f8a440a009c715002512de25c84b7178145161cd84eaa26f18742fa40138e321c7400940578b3e44da009d1a70e321c743d9805700263e248f0843508fe10cc25090f3141610548a24e3d86ba38f28a2c9fd13fe453c2a1850d0f822ba440c91038ca61b1437a401380ae1ecc00991c70865004e8a487b3228a004c0448213055d1a7611f91f080af015c4ff850d1411015e3d992031f1210542188433016a0e6c2888acb15ae015c13d869d2205480e8a4801324030bac81d51ff85320d4a8e2c6d30d7144c617983589a87061c6a18356a02b0dac74d47858f0a1ff23d9c7150f65368e2c886bf20291ece3d991c51b4644c48dd899ea2631c7420a8da31552267c5578aa5154605f47a790eb0a6e2a7c13d86b70ec20d543e3835d226147f62cb8653220d34a62e385c1077234a28fdc6450c5a3f148204da3a38a1ecc6d1897f2377476420d817d21d614dc35986b71f1e0d542e282d1089e0ee414c81972376007482e51f98d6a3e3a8fbc2ff23eb1b7c19851f38a661ae26d1c71d1b4547be05881da9b4747bc8e28da30e32298a6d1d1ef238a10546d1897f02fa3d3c87587190a6e09ec35b876106aa1f1c1ae881715ae2af480b8af6a3df471438e91eea37701fc8dd8196a0a7131c69b42ef85de414a8f7c50d13fd41de3099076a09f08fc8284447888e413c2da51d5a09e419a89dc6bf23a91ece8e287b321d625fa84bc39b212d43ce30b91db0bf2091c35050f18b2e194c31641fba1e243cc87c8e1d21ea05f47a78197016a02cc2128f750a6e3e840fd86af0242424c89d47b38f66471487891ef04f610545478aa9154a164c3b087190fc22ab43d3905ea3e31b7c86d47b3a38a43c48f7827b082a281450089f712fe0eb43b0817d0fc214dc3d984b509a543c6010802321e147be87991e1085e3dd40fe81ef077e17128f6c03f011947a68f4837ca3d70bac15550e185b60aaa34ed04d0d3a13ac1be90e0a3d3029c05a82e5085e0ab400c808ca3cf0bac8e151d381aa02328e3c39d0c42378a8e2d1c50e32474c8e3899ea3cb09e48f1c48d056147861ce838f23bf18842df51dd8b32185c2e085bf044a0e3c7ba842ea3b7166430b85c0a3a747148e3871d23a5476626781830a6d475e239842ea3ab181437351d3a30e26ba8e8c6dd0be9473e17f8e8ea313462457851cd872a11ec21751cb8d6e0d528e3c17d0a6e43a4267839b051610bc38e80a901663dd40418197020e07828e2c01321d645228e1c21b055547061c791209a87061c6a1469da38206e40de869d06b147061a983570d6206dc27a51bf85fe0dac1a951bd86b246e61a981b9030d46ce63891b304260aaa8dbc2eb055946ce6388027010e0ab28d8cc7105560ab4043820b004d46be1cd80f91eea10d28d6c44b08e6135c26184c1086946a679684d6a1af435c279519b8db21ae28cac473096146160548434a2d31b742ff4c2393362fee6119169003e0a2c5fd917f9e5a135c1c7917d8206009a5fdc28b1846007c8b48f2d17f644ce1da84d697f70a2c611913317f545ce2a4852297f72fec4d791598a2e26925fdc28b1846007c8b48f2d17f626ac20a871322b144ce00f91691e5a135c899838f086a009c05480b301fe076a8b4c019076e) (q (ReplayFast.packedGroup 6 0x207e2a190572292145c5d5861717690856560801f24da0be4089926302f2142c5218a37147a0be45168543082e45245928517042a2eaa395c7df1e6248ba10ac5990dba1cac35c84c92525007e311881f24ce1c6400f83b1042a27fc40f92670e32007c1d8821515824a3210ad19705f21e541ac81b902f208547bb8d29067200749284215842a34e4113481f903e4a54517481f958210dc947881f252e28e4084929989f2144c4a45297886e4a56560928f103e0424948c50b2529207e17c81131582498c0ba8179103e4a44949801d1a7334e4928529589fe146449c5293877e089c2e1529189924a42928c02724a202b41be8794a5231b4c40f86b8a51f27fc946c50b13f1498e9318f8b1f1e005c01283bf0b854a2e3249040a5130cf4377401fa4ce007c93a85bea4e30cfc3774d5786b2355c1aa405782fa2b0417f8056a4a7005c92951f98c8e300a8ddd1bb0a7a21a431191f9077249c2943c2c706a539a63f787ed0fbe3cc437a86fb0d4639a2942c6490d921bd27d0c37d1f414a0e23e842e80af0d641aa82d100ad481e0be92070a714a06263921ca4ff09ec3175231941648c44fb4781847217ea392c33b1f6109f60f487250f0209f2898c27b2261015e02b829924fb005c01283bea4f700ec1395279a4c63e3c2e04e778b3239da7f5c4b91fd549de31082210b8d49d62cf859d248949ce2b18f4ea4e3498c2df85c107623e44922526da4da1444504526f8092490a936cac113f149ae289925a9e6b3cd43734b938a2e2e4a934cf8909d522260428888a4cf006404283b922c92e6e28b8b9aa4cb19241bc481f82f205d40be859f0b3a3dd440f9244a4c71ad42cf8f8aa4c31afc575525fa4ba2b5c2858aaca4bb145c2888aa2a4b725942858942a4b311dc20d8452a37746ec876522d88fa15d2592d22d0a16145c5925197a32e494292bd24306a531f6916850b0a2e250c63e8b8ca45b495c288922ca4a349449225257970a14145cc525582de17e2929c021024148ce06f8faea45b13e45e6401f8146007a592c4ff171902be35e86c30d7e2c9200fc0af003e485e25884529a57167c10785c49a2b05e47c74ac1822e345490b83b307762b0425f8d2b0da648cc9224ac1a42e1c4c68a83b5242e1c649168ac102163db290bc117242d48b626090dd02fa14ec23e9238a42f042c4ff85170a32244a68acd150e26045c3aa9216a453185450352178216493c56b8abd0a06244a8efc5970c8e18ba68ac8b71a2945d62fd85f5047a19da68ac1171a293db628c84ff1209345692991df0eaa1c6490b8ac1247e042c7b684a922ea126478283f108163c3c65c8f550eba3c6c68a843d13ed45d691f9229245a1b447c49174a45b2a645648aed082e48b2929d1df0eaa1c6490b8ac1247e3db4254862324a61264790523fa47e2b3429f8abea4532aec54c8ac915da2bd4573853f2451494e55d8a9915922bd42a484931e4148fe2a285431561485e91f84d6903f15cc40f4ac195822acc54a8ad315b22b5420b9216a4a302b414c524fa49a24242848ab2a49b146c2808904a497185457651df8e3e135c35991dea493490c1aa5247897e466a922d243004e05e47c54ddd8a3a14144a44ddb9bb63bcc2c08ddc9bb715f42bd8ddaa4870c141838026a48307840cb47879f1210c43c384f4a47f130c35b86b31af63e3c0c99165a2ca116291ec459247703542585239876a48de1c7842ea46b19248624f6d8ada1d541dd83b30ada12fc29e8f6d10d2040c0139233860a167c35c5231882e415a917c5970ca639a47e7522d89263c6a915c6df047e166430d85f6a453105c8a4504f8dbe413a913c59f0b32429a912c16b1e6d47e62df91f90b8d488e7779020a4430d74611521f8c9618243434e5385fe394a90ec5fb0bee486e241816ea43302c40e08fa0a2eb166430c9174a42f12ec2a48e510a4545d68ba85fb08fe0b5c33b5173897645ca611c6d505fe0d4c1aa8e1d02ea05e461152158c3e3d92909c2ff06da0d52908c27b241f0bfc1b68352a26b1b440be8f4f21d6107c20d85371c3a44243599134a41b188c3775209873a16fa903d0eb237607ea900c027060a393a8d6c38f0865468e25f91a2a29f18543098c1297f7063c0c3485797f6453c2198019004a007c42b801322fe26aa8adc14309e92fee42b8013140a2fec4d58857240228128a7c01321ba26ac42bc71910ad3d662a18f5898470cd486d833f0289215e38e87151846453c219838f073a0e6c218847f10ae3e2420a8acb15ae2bdc2a1914915d246cc8e7913715c229d435886dd157a3ca43df87c10f8e20643b08e5f1f4d453e38a885718462b2c56b8013003e3e2420a8af70a86453c8ad8bfb135e022481d82af0d2a1a6c8bf81ed229217e4574514f90ae2822878c6df215f169435c4fe5807a034c0454f3b8a92150c5e648578026308c42b8433071e0e6c26b48578e2a308c79d8021004a10d405a80b310ae0a2c9008d4290af308c79d8025086a11fc25080b3016a0c1400b8013003e3e2420a897f215e282c7f283a121e2215c5014fe5860a282c012843508fe02cc05a8f8908b646b47f286af0d66453c50151b79c3a0d4a7f2c1931f423f941be86df140542be8578a0090af481c2c9827b1c3a1d8442b85f8a1e3164c87886051061453e2ff914f1c3a43ca8d6c4151f8a) (ReplayFast.packedGroup 6 0x147449f49398a22147449c52ad8a0a14744764a35946a13ec28a88ec946b28d428488eaa5572e24284893ea55314442828a34a2db45b49495219802648640e7858ca2db045c80e8d691482298c5338a6522da2862953c51312f94a9636e85f6a547290c3248a3e92872e342838942a54313e44a8529f9482293427e88f8a53b13c46fb84eaa363164c82f51538b5605d40c781931fce46c48a9529b9baa3a1c1c18ea8a4db09ec936529782fa14ea949cd691411454e80f9152a51f073c0c78d5690d321a479b526d882a18ca922c0a7014a0df291fc39f248548c61c683e2a443164c316403984ee00e413851f98c0e30828ddc2cb06f946de38e8012a32f397c0fd517b949e0c428b6c649223e401482051078c8e441a8b5c5531e9d455e3e7916ca2a716342ac917b08ad44d636386c9162535a638d80128deb1b1c2a484bb1ad21bd2898c0a90aed43e6009817d1f163e6c00e80b70836155487650f586e205d41aa5075897212ec5c6501f894a127c05b501d8e2e004a80bc3610d551e1e92887869f4f130c90e4f638dba1ae4726c5a31c991e062d28780984705f41aa48f78a92149247ac5151471004e47b8013022e27fa3d9c10b11e914963ff87fd0f763cc43d985248027004c611851b0a1a27e408588e89e833a3c87892449cd305f47348f4e8027308c0094ec586da1b6c4794e698aca355a611c11711ed293e106821d004d292e1be82d905aa17e2392c6e10e49292626485a322ed29162648e8e947b150c7f5901f1f4d28ee39a84f4946f033434182bb1f7923de47b89ff146e143447b80138026282251bc9f911ef042447b8a37252623dc0098a52946f28e447bc10911ee004c2868a158a1e23e247bc109002623da509c3a918ed23de475851b148121a68cb8f408edb40743f647498e921db42a7401390d2004c4ff48f385fe46dc86d48698026042408b8a390a2623c2355c6c7097615246b486f88ac3093437742f5a2ae47e4603401f897a0bd43554013803e004c4348a008027004c50980130212045c2b0850f0e3228fa2b0c71911ed004e2b08713146e004c9188a048ac3007c2b08a010ac2007c434c1171476042428788f28ac315844348a138e32281a434c7190ac2042408b88f70a1e28fa2b0ca37140a284c009854310d228dc2b0850b0c9228544fc4013946e004c4fe4a379426045c0098a370a86142c17c8a45147928de2858a36942b1d5408a83af24862852522c649142b39a4308916a94271c4c50981091415284e3898a0b0e2623ec08b850f148523be1a386ee8ac315840b58719002623bc0848a13140e042483a89fd142a27ea509cec511df15840b587190026293c4778a4b0a0623da477d07511de28544768a490392192450988190f9212647b14a13a1fa1bec9108a12942b1b1c81587c1103243f480b86f506ba19246118a1491df23bc2818a44977f150c2a28bbe949f1c4c527850311f5158687a8561021246ea87ac7130026158487a90f8a0eb150c83a50f5a1ea042491f8719140a164c4fe89f3140e27ec36490fd0c9212ec40987df0d5644c40fd50f98ac23b160848ec4a1eb0bfc36a810b21f13e861d784d6928f150c2a289468ac3158417c8f6c9d8b1c4c50545618e263e2c1ac81fd0e3215848d38d571fc60a4405282f11c3a005c7c790630dd209ca2b0c0131f16009401084d1022e3db20fdc5930c5d015e8a9864715d5004e389817d0026015c3698f4f098e15942b0853b1fc6473421782f905fe0c1c00c838f1f421d540538121011e065c0ab84f080af05f493686af0d6e13042678f8b06b2015c00b8e1d021207ec90c85751aae02a419f808f0662424c0cb401382fa1c4c00986d31e9e131c2b2853d0a7621a420f8fe305fe490c0428fa1020e3b140cb4fe39fc63e2a009c17d0e26007c94786b7098213347c580170786004c90c92590ae9004e0be8713251e1adc26090f502120d541ae8539002644d40be8539082a142c94b50f582fa1c4c94786b71f16005c7c784cf098243d409041fb82fa07ec29c526d82fa34c429d92192459015e0be83591f1e49b402b8f7724320ce46ab5297955e2aa47e28aa6a51f05f429d8d31083648642ba528da05a1a32936d2531f15490623e856ea41b1d5c903d0810c591ede26987b720cd46ee00f8a009ff305f47fc50f99f160d6401090f8a32f1ee43e650f9804a13447f350f586863dda560c4ef09e212042b94441892a110200fc01f21ea2b0451c50f5803e2b0494789f8803f007c8cb89fea1cf02a42ba40578a7243d487c90e70166490200fc01f02fa2b04946926d23764a34936801f0e2649b40be8ac1240e486402b8d570d6e1ac4183853b239a11f4217857500320484278815b241945e625c91790b894a5605984aa803f007c94a871324d94a569478ac11472465e8cb928f043e3ddc1a092938a2a23c2947d197251a2b0410f8f770682146c475528d8a1a465e94682f9232e294a946c2f91582142c8cb8a40a4f302cc257527586ba09ec3ca52638992466a928c47d0861465e1a18c509a73087c2e14a2d89921ae210ac4730861007e00f82150e3e49b43108a2c945f10543ab4a2d80920be493c8179022649d42df85c10762089a40fc4150742114a10acac1042a28e410a801f0a22294a10acac1003e08542858a43146e28f440f84171459))))) (q (q (q (ReplayFast.packedGroup 6 0x23d4478850d11d528565208a1514a523d628d88f48f8728d494f454f8a9e05c47ee87c2a79f12541d4902d8d0e40b42d853cd8dbe4f2e2d085f6a7930d74115832ca78f1f1440b53c58b3644aa9e1c42b0a694f061008f3ca77f132c27853bda24a401487f53918b261e5c3e393910b6545be8b7862ca4d33dbc93453bb808e4c2a9dcc56307a5015602a924901e2009a9dbc5d10b9a3afa9dac7b109a54ece149828700254ec60c981869e4f1c6c79353af85360a5c0fe863a8f1315f40d08788a75b18e488453ab81aa11cc226808d003210b29d4c59b0c794e9e32d863ca74b16843fd51cb82fa472a386c6b10d5e05f43868d30a7470cec1954dd39a9e374c64453a19d561744750539f882a18ea9cec639085d4e6e1f98f06a733080487f53978d6a1ab4198539598d6174464153938f9e1f7c712939183f6080413d82aaa71f1fec14791fa9a6b1b1469a538d811211628cfc639233d424e07490929d2f01a474b538b85d6085c13c5389808a3e4c08e5387808a0efa9c2c0df20254e0e05380a90ced4e0605880b30ced02b631080ad26ff087c9bec11325bf012496f40ad8e3a02b41738621221a497c9b4934ca6f701240135379911e15442295377827e4dd627892fb09dd4dce09f8330a6e30cbc1248334a6df03ac79d413382660cc2972c13b1a6e1adc6dc5277a5a64b928bec3b50b7d0b9e1dc927682bf0b9c32f86a0815b1884886815f04360bac8ed85c70b820ac435a86ad0b3a166c020807d0e3a16bc056801b22f94db636f823f24394dae067808ea6d316741d985bea697171c2e0859d077d057e310910d0c424d2c02493671e5a4da42e385bf0d6a1ab4081815ea6d34d2c0249367076645f29b3c3bb24ed4d962cf820f046e0c040ff53638d6a1ab41975361846e07fa9afc5ef0d714d7625c84d2a6b71b8409d84f0a6b318848ed8599047e4d3c1108e48a6af07041bd53558a6a14ec24581bb016d4d4e2e086b50d5a4d4602285aea69f1b7c2fd534d809245f29a5c71d24bd4d2606d8276a68f167c10985c0a27f029c89f5345832e03ac7644f3b808a04825f3c30303192f0679d8bc117cd1a6e34d85c6a6873f0414f80a7016a0b4c25586a0a683009c0bc9248a67f13241cf533d85fe4b2a8e0c18d0156009a516c6e1145942ae85591c0a6770abc15882e5053d4ce60d98d56a66f154c7055335882e3f12999c6590c791f8e36e87e2a66306cc997d2e903c14cb674f8eb30de63ada995d2d50d414ca62b98d67264f07041aa4a0d86c22832992d2d320f14c8e8418539264311dc2ba531f82120782940c6af25014c762fc92a501414c6e0bd92a0a0f3131c83c5255a54a495298cc2c7059a18f294ac0a525294c5e0db8144a62b011c2df475b80621d6a989c1ef05394c460db80f102854c3e0dc818ca61b1ee4670530b871e009a984c5170a222ce2983c0b5052d4c16168829ea6070e6c216530186620cb497fc1bd02891a462cd8690a47f1adc35a923ea263029489852fda45a14ea33dc2d90cf54bee24083e4a5f313cc59252d1883e114a056cf75004e12ac05692d0a5ef154485286a0a5e7133c0bd92f325eb4a0c29d52f38a6a14dc217817b1ee94bc60bb8536a5df05d41b581cd026e070a976c6df25a61ae2975c38d25b5377628b8ddc81eb0cc407a86b8a5d3029c052837aa5cf0fdc2088c82a5cb1b843f152e38b821ad418852e18c82197c14b52df8b8216742cf92dd8202009a96dc2fb05fa009a969c30125a53dc60208f70a5b3294c2858a40a5af02cc1f252d5814e02a433d46918d2218f2969c303004d4b4633d86a0a4d73a942c08dc8978315145e0525b828613ca5ccd26b24b614645cc4b5996b2194c5aa52cf8dc2132c18186b8a59b142c27f8a9e973714445cd52cb8dc23ec2964c08908ad4b1e09d832aa58b1adc1964afd86c22bf2961c1d50b19251e4a389550a922522960c95b257f14fc4a94b97972e13e45e552bd8dc61ae2583c361160d4aee0bb853aa57303b407786b8a26b1af489a52b7815202cc0f052b1836a15d28c8c1d323214aae0d9837a8d23166c34891229b2b03ac0cb46918b36190423f821b05561a446ca52a398d202dc03e9088a543133c29b52618a222aba8e0c6bf17ad43a6373902124c136562e082ab0c363d5a508c59b051e18f4508817d21d20d5c16c870f03823652508d1c114214a4e2498a98a4cb0d8451e51c1851e454e044821b055d449e25d8528a18b449c862501580fa0ab27a0c70b0d71310e258845a94230a3c2cd86410c7a11fc8e0842c93e7144c4ad48ed9a6243b4266842e8f671ecc4f98a111886141428e810b11d9310e80a92929423284417f8013097e1b8483e811509ae3f8c6218f41075e454a90cc5051575465e8cb8e06a02b045c4f9c9f30a2240528b6d22321f30dfc1bc501593f2042495749f393e64a4a7cdc5051715290e95584fb0a2a2532508c2ff002605f45088f9b06b23e2c1aa849f003a405251fc509128128460be83591f16486414890f893e7004c084871b1287290428988f891f7250c28992a08f67004c38e916d203a284408b88fb13e614743d948fb8a3a042c47d4a11a2da40749588a050a2228424f9ca0713e60d8430792649423290c9518a3f14224ad6307836106f14ace28e8902a56304248b692af8a221474475493f8a22) (ReplayFast.packedGroup 6 0xf8a113c4cf099a089a7d8c6dd047e3ec4963813b267a1adc35a84ef09e24ba424081c107be02dc97682cb00c2010c13750a18c820abc23f90a0a98b2f04604507fa0fe47e4309860d181947e683f91f91831530e2ab92f0a3f316b483f91f8a983009414b829d05a6358aa5fc60f06f1458664985c29a6f0a3c1574be9873a10ca427cbef109e2fb25e1c4bf09864db209bc13705fe458258bc65927491dbe32f876e92b70eb42d848b38e2e1b0435f86c30d7a1aec4598be917862c5c5f8851d12b604ec11f8f39067634dc27892cb065615641ef92d300c2010c0b48fcd04dd52f62d183df0be952ee10b9414a97312242c654b78046006408d54b588e611342184fc988fa3f22a59c54317952fce29f8bdc977b2ef42a28be297cb2f945df8bf2a963008c216524183764902a57c1bb03192f9e17f8be69ca3105c7288526a05b180c2c8902ca7e735ac9f9863aa95b2b943048aeca17b03847af4d23a17a348aa55c715015952a625f9132a94f0bfc91648f7897623daa52c42b0c75528e3688b24a9430e8420a938ca06f4d741558645206d48b66989297264e48b2a4fc1c10ae952761478640a93741541d79499804e16a414a949788461902a4ac0a32466037c9dd8456a927114ca48c459291f03540454bfb835e03ac5fd548d810a0edc22c548b843644aa7e5c2d91f95522622791aca76303ac9d84917922e0d844964e81859a3a02a43c041261540f6338867908fe19027e8c085268104ae0958fd12079521622584aca907016405b4f998b361712722c5df0ae2391431383990b891d061c68e4487b303847cc400b8e82002c1ec51318e1e44c2116c31504591c2638486b8a9030d5414f535f8bd617cc35c50138bd24d7a7ccc2cd202508c618a8f99046151fe7f3829ea8fb168431c85f687d7120c1f54131800e0024098547b8e6a1d32748c8111d2150ae23e942aa46f112c91b45d78bba175a5cccb9928f3144428e8517127551de59f850f169d51d6175943c96030d845804b0386c22c0a506ca0d145519ce33982789a47315c0a98d22960f2c1c5af4a1591d62852a39c14128e31b842774c0f8976148a5bfcb7f181d51be0ce84df025d51b60228122a79719649e5546b86b206e41a9546983a21632a33c6b906961902a32c2011a812bfe1b08afe830b03dc0c2546387f20fb465254619bc60ef2a2fc20f0f51517600b80250785516e25f9176a40f087c8ed4523882e481c29154598d621ad42fa52898eea18fa450c60107fe228286ac6d5251130fe35890d4986b30fc61a54578782135aa2ac6b70d6213aaa12c6d70b425092a29c88f0aa2115aa28c02500460c22857c6d7215d13de15782b109ee412aa27c023099a4fb629d93ed0a69513615182cb06b206e405b504388b6115c1d084152085512ea24828b24ad512601381832491511e2cd8023051e0c1c3fd828106b211fc0c1842ca2270eec8895445851e3504a21c2af2883034c046543f8b3e084c6bd543d842e0aaa9e7c611279d50ee1d69066a05f11fc80147d9a05e1f62a1ccaad075a2a6aa1bc44f0e6550d63e785b6a867113406a8473095950c615b9064a58311443994947928e4b044b3542d8dbe0cd29aec5a10c793cd671a8d51062a3aa24aac5970c8e182479a48f1a85a25949ae895d0e2a258c30788f112120cdc48e86c30dce1ffc3d889272862236c939811712aa24eaa18c90911b6045c94c893aa1c309ec870542f80fa0ac2a16c8f1068624229c8c2db272123c6478871312c950ae1cd852d08694f0695c802691e34f044b086650b4218f4493828f11e14f0649393c10d8650ac48e53c192124d744ae85930e2a258c30793c11eed50ae1b6869c9d2714ec7498534a853187c783542785160d62a12c6650be9386e00b8e1aa6bb166430d912311e149de93b8026a51b4a342db495592ba25541d5935ca847108c876532783764c9aa10c6d70cca17daa0fc4c72605441e3059106a83b031406480cd18c10076012801d002e495a9b5c4bf26b500d601a936aa83712fc69b5419808a135a803c4bb200d505e324862ea3e747cc1ac5403890a500a999c5a126651dce3b9872704054a8607592a0a82b0cdc2a054138c06192c3628f94a8231964326538585a64e126d3c19b0342067c6d3540f9d42173c7144231858608c2962c6af2589364e03580691b25503636e8781253e009aa05c2d3053d502623a827ea80f18843d45405875216c2032c67700ca19e2a01c2d90ced42f60aa90bca803008408d53ff81ce04b29fec0e702e14fee7f38296a7f306e41a78010a7ef11f484f53f58a3e061a9f9c3930781347e0cf8d1ea7e303842564e9981d23a629f7c0a5016612b291bc473246d4f9e00a93e6a7db06ec0c253eb808e009c1d993d2a7d301ac0348cc8a7cf008c1e049d7804a008c184881091bf275c0e488dea7cb035c04b523fa47e0d4a7a3c1bf1e8d1eb63d682a303fd4f8e2cc86190b814c5e0789316a7c300dc09047f981ae0782007c47b072a0faa005c00b001e1fe24efc1c911b1239e4ef81c911cd44ae2cc912aa7bf1d7413753dd884614ea9edc15b27b303a40a353d7827605a27c1c6bf1f054f5694f92d325954f4e0238228a7a30d0c10f92e2a53f168c1ef85fa9fd303f40134a538d6614dc29d839d250529067f486f891eb1adc35884ee91d7)) (q (ReplayFast.packedGroup 6 0xf2c277449b89362762920c21b0f51489e2638e0b079613b28d7c48d04dd463603a824505ae4ea288dc50b169d2d4e310911a96032c045a951898d621adca3f516d8c26278a8a2c6b50d621adc7f382cf281617da87cc0f7031543c636186bd16291b3689a86cd16512fd65e08bf4a1c703fc08780268397066c0e550bf81be5432161c6c529f908b6161822ca1570544a37507187ee518a828c41f289d3bee0da8efa95e300845784aef8d662bba3d9c5ad0f650d9e0708366a063014ca6848b38af222ca811c3472429406e36e94bc9d030384740470f8e1e500a7dfc5a128413ea60ae93e49e9f1b7494f4f2b88fe4eb2572c6e515c93bf60ca933c9ddf019c9f44e8b897e50620dbc1b71f7d39c631193d09cd303549604e5783de4d0a713c47d26513376263935481eb0c0c07a4a3788ca28da5f5c39522892bc600a92f295df13349404aeda4e639a2572c6bd215523ee49c88fa95bb16749134ad3860243c2563c533235d2ae60508e4b08ad2a5e31d86410906438a339c67304ed2a1e068873294e314c4920490f80863ea20e5c0bd039523b608d811f008a22da42dc1a327fd21660b39100900f01340d4901a8f3b01041c7844f07811e6e23994848f1f02fc7de478b82a2408a038c0bf1ce201c2355c6ab07fa0fd41f78ca08d571aac204840119511aae77e840f1939194685f8eba8c9f1ab435a92c68a9b04540818e4c8937072447044918c8a48aa1c2c3850d190c6616d84890d1901de03b8ad30a32142c4878319155111260f7940a86cb188c4774319821626aa16fc24103fd01de03b8bea85bb1b6c90982ff06da463203bc0770e2e2bc2093ceef0dcd01de38e924b00ed03c6242867680ef2a1c38e8aed00ee14f4862864b15ca40843ff87bb101e0d74378885b23120bfc4d5835502d605f40788ac71f0e2aa2078c6df047e0bfc828833506aa0d4c0788f2b262d01de093837f0e362bbc38e8aed024e281438b8af100ee2a5c16e948b15ba183c35e902106f21ffc34187cf0f3e112216ecaed15ca52b43258378824f26ac16e871715e21c6c57786bd0e3a049c1c3879b1002492c3734127838a0b7438e80770e2e2bc438d8aef0d7a2814543849b158e0b7c35b82f30d620bfc538950b0ffa3cc43c786f90632152409384ef15710b7e38d8aef0e3a2bb42c6848905be29c4a8588050e5a492c34642df8e362bbc16e8a8705be147448742df80ee281424d8ac710b64bbc16f836909222ae409d833b06c9126e8ec90ed21d605f469888ed0516533c1cd8f7489231c5c578871b15de1c742a4924b101d0d969eb91bd0b1a036c05b42df8e2e2bc442d835506a605ac0be828b158e1aac55c86e1027613bc7b384c9020e453216ec9ab0e2e2a1c1ae918905fe0d540bc871b15de0b74487810b0a222aa216ec717150e0d748c482ff06a61c6c577885b0a2a14245548f2b157101de38d8aef0a3a0d9424d8ab9121e1c7438d8aef249610dc38b8af115da216442e885b204220143fe872d1e62487c346868715ca281416d82dd05be193c2488a71231243f42a690310e760e144d580770112075481d81971cda33722a6c54d158e2a1c7a789aa89230cec248449b8e36141457744918e2e3ec21b2c4891d162b7438e8aed0936124438d8aef24961c5c5789021100a201c3e2879d20e243e43288683150e0d941c381c50b190d965728af110ba0d741b2918906c21bcc34e878b047e395c1348e26a1f31c74576871b15de1c5c5789021100a1cb487c9182a0e31af43258c7707da541a745c71d0e362bbc925871715e22bb4502948b15ca192c8b6473da68a0ac2259c6f709661a2a2cad4b7078111261d4940508923e142ca9071005e3a2c39e55118c961b143b6550f916e48dc63d550d88f23f2aa85caed0d861b9c30794ad140a522c56e5359a6b246ca8b0c20f22c1542616b8276aa0f164430385d2aa0b53ac03a8352983f307c6108653184d307e324864b183d30a66128c2b0c8e30a2a81c41f076211621b3c47906cd1dce0f3802f0ee5540636e84f0a9ff04347f454fd8b2e194c2ea54fba6aa10a405b85658aca4bc2a7cc6650c994a662d085a5053d03ce0798308a52318848915157971e14544a950df8c92455c83350d78c8218ec16986788edb1db43434b858c9640b249cc505127124ee94892991276141c5c24fd980d63f62353c4c10aa64cdc063941901d61a9c1c7923709da16347eb83cb21ae0bfc86f888e9e571b8425f920b2832135c7f38f2aa9ef16648bb54f581ba0782a79d4510e6953c627880e9253953be36988eea78f192c89293c70ba953b614a81fea9d70b5412254e983720df219cc3390a8144b689687cca9cf08046d14d61897e135c02283c100460e4c1c684eb09e206fc0ad81431ac241f2829c56320a553962b184c71abd40362c786a3201a18f2a71c2bf0c8153861d583a916c94bae0ce81ca80b3016497554df8e6a05baa6ec017004204728f7c0a723dd536e010802524fa34a41e154d98226040472654d7808a123aa6ac30f1d914016942900520cd534e32481faa9a3035c82e54cf807a065aa66c2372595211e0778846a37b15642c6847509e541a61479447142246f233dd0690cf60d4aa65c3431c2547561d4860723aa1122a64cc9304461712a63c0eb030d474e01e91d2a67b034487d52c78e6a) (q (ReplayFast.packedGroup 6 0x14e2013c0490dea4f0c013549980920f049ee818329313eb61b68facaa271ae415fc049057d54362668534aa1703f48bd55078cca4e92a7ec113025545ee024917aa9cf01241068a4f0b4e202aa68c1df10a552fe03e93c0a2c301248b054bd85160224a5e839107361162a5ec04901de009a095c04921d634c414586f4818b031409552dd8092044c96e54b180924f04147949d0c7e1ad4a3583d8a8cb03a40a251078b2e441a971c22325c54fee11182b0a74f0fcc6f541278c12049a9cdc51f08594c0e77c8e430b9e3baa093c6bf024d35666a0837a824f191c0934d1b9a363562960c089056149de17c8c22a487191c343520f8c7a004a8f9c5910c0616c28a7c6b70dea43c614a8358a0e30a3c6b783570d6a0bfc0e0880d0ff541162608f2e995b32b465d939b1e2140de60f8ef89de318ec32082d327f532b6822907119590d9636983648c5b18b43434e6b9df23bc43158e6a9f074ae426a890e83db167c0f685c08037008c00d900128293ca62f585f30472014a676d14f182a184461340bf817e33e40668cec817f02fc0608e829c4b11eca0f80a09aef224c1e14cd380ce01b4669452d8a5a11f4981482b8c7620aa6a2c6e109e2218435b8a2c9a7f1b048784d1f80d6019c0368ce8945b28b493b4d1b89ba137c7734c3d9a5a356c1c18d4492ab351c1c18d3e90570b3c156480b8d721bd626784cd004d197e96090d68a47165c32385228c6f432ca3685c481471afc4aa407980f2028c2d086f5135a196c40540a380f225fc4cd828f0ff64e9c3328d1a80f325fc4cd828f105618dca4e8079014a51ac18380a305d64f046a08dc7084247b2051c99b12fe0a3c31b87fb0cbe52744d6903d206e30f44d34079933625fc31b87fb0cbe028c61d949d051e20ac1be80b706a60d5c1838079030d197e334865f1a371bd44d64637814625fc4cd828f0d6a16841a9946b0dea0df44d682d91015028e4bf899b051e20ac17f91bf06a60da431b8d411a6e034c05b8c3b0b4e168437a89ad0ede028c31f4c3ba93a11fc3fd4637933625fc14782ff06a60da48df882b0c6e52743fd847f016e30ec4d6903d1a3e086c4d34c3b92fe266c147882b18e24f0404080791a3518de100899b12fe0a3c17f835306ba26c42cd85a1134e26a437a86c5135a18dc31f86450dee204c3e78e250c0a1c644d746378b421bd44d6863710171c644d489af0dea26b44bf899b051e20ac31f93a90ff6269c35a85a706a651ac4058999241e0da4a7380a3851e3504638841d0852511400a80a2901718141898f83040235041728c3a8deb26a44bf899b051e20ac33e880b0dea1ad42cd8d6f06a651ac4d38d77135e3ca4322864b0c7e26c41b78f830402350469b80d3016e10742149445002a061a794c9af12fe266c35f81271f060b6ca324d778cfa26a440586f513523ca43258d769e53266c4bf828f0d6a0d4c1ae859b134e26a4794868905b6350410093bd1aed3ca61ae87ed1e623f3c6bbc7131361202e4bf86090c063ca44d746f5933625fca4e87fb08fe19144d4828f135a20ac61e89a710161a243f787f10f9e200487f82011a8234dc98c8f5701a602dc1b8946b22760d5c4d781810de9202e4cd897f293a20ac16d93c11a8200fc1008da3135e35dc405842b248540de4bf899b051e4e9433286451362347c17f89992082205c39691f30c2240da8f9c99b12fe4e9433289b10c8a347c17f89992082205440086c9060e168441594b10c1e47caa58c97f10561b9c8f9cdc7135e10ac4054d1f933625fc9d28665136219142d0828f06a635dc1ae94bf135d30f64bf899b0436350469b8f9901a650da405c97f133635dc35886b71a3e1fec322949d051e1bd41ab880b05b21c4c61e4f29a502269a61ec9a3133210544d88d5d2082204c3dd871b134a3ca48f946f59346266c18386b10d6e05ac61e918b0e2626c437a91f389de26826bbcd1f0ff60a3c1a9946b1019347ea4e828f234e1b5417f91bf23e63cbc6b740a39a8602cc216407985d24f0403c8d41014610ac6e39243030635ba68dc0a9014a029ca588d4283531474282894e834b16a4146863c8337066c0d1819d035235da0cdcd1b033606946924d1b9a3e346a9e0c28f055928fe27d8a3ea73b11fc9ce53b79ece4a92977c4dd10b5480e05280b309612ff69018bfc8c5b10e431650f9a5de3d9a029c053006e4f02589c4c709dd2c2e76a93b71c692c260d981de923702842ff44fd961213f449084fb123513f627e851516252c2648c8b090a122c2a0c2c3772486355a055c18521f202ac82892da985303842584c1f983e30a2a56c28f2751355626d84dd1aa9521635886b50bed342e22b8d0b08a551ce0449164a8df181c2c89404a8c70a342d49360a89f0a340ff5421a9be17faa01d1330d6635ea9ffc28d0b5207fa9f4c6c50a861be29f2d3e50a32144c55153e59212142c48153d187ca13d29d6c4bf26d6438c1c684d6a6ab11e42585345a5a6009c2d4907ca68711fc2164aeba9162baa99ec55d28e54ca6144863ea5e7144453d52efa5f62182960c6690c993d860238f60a53f01a429084690e91371e1058219004d370e25f8f4d09ad1a1672087d71cd508c60d482308cff19fc6e186811bf919fe342867f1b8d489e2639226a503166c925c6232245489e913853493b3131c2b190cd0db2) (ReplayFast.packedGroup 6 0x4b3cacd559d8442083c9bd559b8c0244ac886822126f556660778f3a8b8718042e195978b3a167c97f55958b3218042e0556d8b320eecab65355a7064d52120c71d0481564e056897ea6cf07042b94b399cd22ce2995c21f28292e4e32e909e96731ccc069932a8cc72cd42808b3884871b7c33182430bed09061208b930c02278c88686e5173237749b493671e5a56469bd93778dc24ddaac7c2b112fd2e4e4f18601221a2e4c9b490e2972709043068511172556361c685beab174a0c42b5589a3da0ab2ac3ce690d41561630085c70b820eec64955838c02560a702c3b51c0a44caac1d37b192656061d885be9a53171c1d88d28a6b317c422d4d9d8b3a43e22f8c4a7094202da120c9e30c021b7c8d991db0b32011c2f8824113c64d642f88d9d13c555fe05480b303bd17c64f191b323b6011c2cc86012afe17c49b484bf25d955fe8d991db008e0ec496980470b32083c5164241a6d24874120956c9b3b46cc2cc860107624db22f8c6df077e36747a7901b07be17c42754f9d9f3a4ae25bacb75181555f67ce92ceaaf704244c14d0ba1ce342a99ac0130b4e28b24f1c60d0c26278c56d94bb14ad25a608b898292af0bac147903a926725a44ab896f266a24caabcc4bf09e92ff65fe8be08acb131c2b253afa75e18fa749c4c11d2555de79686b8aaeb1acc29a5573814a02a42b950e7814a439aab8c4c10d7155bea0c937aaadb3cb4976556b85160aaaab3c03d056155961b4836b016d4276a0c909ca5ff046497f555faa02556e26b83af21c5540626190e2a8af15d40dd853aa7ab1acc2d19079a832515a2f5c6b30bd613d22f8c5f10bd254040a0832720f240424f1c9e32ab64f54ab29566a7ab4f5438a955eaacf145cab355699d160f043aa527b808e49ea9eac23f0dbe180419d93d500c2010c13a555f847e1b7c300955eaab7278c38e955aaacb1c744f15157a2ae13ec2848944aab7556c6ee555f85ee0cdcaaf555baab6559428095678c262b3aab2c613156947c628b861323e1557eaaf832d06624ba40de90290071556e19d823f0dbe04cc300955a9f630cec7d8555b85ee0434726955a831703ac0c549e38c26278aab1c1d91f95558609f8d44a5ff04149bd49e38c2a4bfc4f14133860604ca97fc6e520fe185456f86df02120bdc300801b066e505411f9001065a0cc47a792feaa8704549a642dd8db60db4aa182dcaabf3ddc10e82ff0c021b7c11f833101d245ec7268735269d55760748330aab74d3c39a936caab303d49805177908e45daaabc4c91ec549d63fe8f310ffe1f7ca6992751c0d555610e8f8f2aa703ac08e54cf8842524a876c3df2349308e3fe8f310ffe1f7c0be90fd0a7a34c487590ed0d6e09ec20a8c231aae1d840d994cf009201daa7ec2f9022635bc0bc951ea4ef05f417c927729fa07046ab55518aa62c4aaa7c4f309da0f7c447554d8c923c22aa5c6670cd202da02ec3bd07860e3c22b402b80560172851c667214611ec326491b92361932aa4c2ff03760d52aa3d18b0669551625f8f62aa87539c4794095814e0252aa0c2e305d202daa9fc0a705ae418c1394f5d814e3d72a9ec6d70cca1c42a9dcebf1d9a0fb475a41db815202cc0ed4cf38ad202da21fc2bf0c8510e6a9d843f087610e4679443f9d5e10fc67b553b99f23b0c21e8eb0aa7347a47fc431986324302a9bc9d7078154d68f48c7aaa6708e48585531a5ae1dc2a97c1bd09e954b6313952b84ea1fa413855298cea1c42a84cc7904dd5086166950897871acc5e1514f8d661adca1040498092453a7c1c0491f05439602490e4a22301248884d4580923512405c04910151bd602486f4945b012451653ad80924eb29a2c0492689243e024890e9b8f01246e350e38092438a0c2c04903092a5e0248a968a9b01242a654fb809253ea85fc049217d53fe02494fe85df012417742278092089aa64c04929913f260248fc8a9b70124a6d48478092211a726c0491c993d8e0248f62a9b30124a6c4fb180923ec29eac04927a91dbe024876e9fa301247e84fef80923fbaa43c049290d3a460248e90a77701249dd43d980920f627e5c0491f955136024944ca8970124a2552ed80924bb2a24c0492891324e0248c92a29b01248a653eb80924faa8d4c04923515036024940ca70b01249c252578092495a91fc049247d3fa60248fe8a68301249a051918092464266ec04919b94c2e024930aa64b012499252db80924b6a80fc049203d4b4e02492d2a54701249514a4f8092293a924c0492491480602492009a530124694509d809242728bfc04922fd393e0248e4ea0bb012482e504b8092412a74dc0491d353f360248fcc98e301246384c69809231a232ac0490ca9400602490008fef01243fb506f809241ba82cc04920b102de02480b69e5b0124796552784025452a92c17d2425548e2d39262aa430be41a08e12aa3f0afc3fd551da8d6531aa8dc7050ff5546619d82dc8023004429c54e38d52256a9c8c089055d3c2639693910d113c0ea128f5529f136ae7848f030a4236aaa4cc3af076e526203dc04927ba060c6af8423069e538c31f87f7094e01ec22b51fb851e47eca4e549b8092526c1db9054a397472c94b55178d6e4a5aa8ac3411eed0f461e8834f27b94fe6242908487a3108ca4b863f0b420f429e1cd5f28461acc211949727f2)))) (q (q (ReplayFast.packedGroup 6 0x145c51c55e5808a1f6a27ec4fd2bca55ec27e95e52b5e579e08892a8abcb0424a909275822249d246bc5a525fd13f646b84fd022e4aba27ec8d709fa260c17c95c7255d3d8eada94149247147446a48d791ae13f47b185110a3a248aaf1c51511a93d8ea5d86dd097e041408c94f12b121d5246bc4fd11ae085c17c811329b204047b148d789fa578c288851d11ad578e17c95c689fb377427e8a352bc3045c284c8cf0a122622ae0c61b2b812496af084fb0a2a2492af0c9230a122cd293ac511137113f627e8d3f8a3a1414492494d8a3a14144a644fd8e3a1c5c09e94bb1a7e1b9c3fe8f3109fa085c17c948b020a0464726934b2aee1c74a5d92750351577e11e82e304dd5776040910eabb70064903c087008a45927b1d177240e3d8aaecc3a916c543cea3590f2abaf3ba464c83f31dbd56ee36e86b52b764b6aaeac2171c260bec8ab87db010e574e1588a43055d455e9c892c114870b8c14f4a3f87be4cfa27ecd3f0dca28fc8ab84fd2586290a1e2c04507895536810954d100957466979064ab9f01141e155778dae55daae6c6b9102213549c355cb8a2214744a255c987560ea459555c7897e3a2c0828f6295f72d041b08afa8f1f019c3c755779c9a55daae1c2f9020a5512adec5110a3a2502931c5a324c556ee1ef85feab6b0bdc36f8337047e0cc409f8a45149d567e2828511171d49d669f813d0a0a14744a9894b129a49d4810558980b23d8a8b6c02307be45b2ac1c3df175123c628b851d11e10dbe1b8836f016d5556aaa8f76a9d30d0496d94e8aa6709ec0ff534b84724d2a8adc23d270203c48ad550b831e1632a74cfe9004245eaa25c8c90efa230a885d10b00ed4dfe1a0950aa6a73e24229534b851607fa973d2071e5928fe51f8b8b0a2a253a971cabb0a1224424b7c6491821247e4b78361123d481e1459532a3e3351c0a98c7ea2fb11e433b480d83722032868d0d10f2a05d49d980b68fa3020c3e84fd98c563f6285ac2eb28ea01d410b90b4830306048a585390d6e4c9a8a5c1810a7505fe011801524ae4924143817f016d2d5e42b853896072c0c5ab4e0b8206324a5decbbd0a86452a5d6cbad0a2a25d21e5c4c71c1614d41e591cd09e540060dc81249673400459c45658aca131c98d915aa2db132494e4ba98d6e0bf494e4b398622044c96d4a5d838206f42794971802627d2173c2f91eee0b9ca748f8e85cf0be47bb879306a50b2e1659286827b04f417386e520fe2ce430086150c1a297497183410a3a25c252ec13d05ce18543068a5c85cf04f459c8ba90c020b9c9bf8613027a183459c8a571753090430089e1a8ea085c1758075056209cc13883410eb90b9e1738b391752087c082958485cf180409e82e713c22ce410f93531ea12786306861313c10b9e59c8ba90c020b9c10f910d2b06170417e86b30d5a260c0758fe297531834309813d13c12ce65d4813d0dca184c306959f15b652ac309860d15b6180459c860d14052ce68b682eb16a6086c1588715167145b61da8b52993b56241554ba9827a18543068c9d0a222ea264ecc9d0c1a184c09e860122da2b6c175821b25824d2c158516d8c1a04f44d44c9d8c1a280c09ec13d2916327209ec13d0c2a481c8b68117140d45b630a813d132545362cc917c99530ecc17d92fe993b04f430a8613240e2b7c08b916c827b1c74ada948b2b6a04f410b813d240e041464e82f9023255148f84c9dab6a04f430082eb28ea56f415882cf11431d74139413d827a47c2390c8a10e4232742018ca8827b570cada92070c021b74add820b027a453487183df1e9e104c1fd82490496320a8a6d5b50432082c90382eb0e2a09043728601069245341ef8f4f04961a4c9738c8707fe3aea8a6c4bf0dba18049379013050600e40529245289601548089578827b1b74add821904160bac38a82410dca180480d86a11b8e49bc8a690e3069204f494a80eb1aad04f630095b10dba129c2f88039027a4c9c2f555bb85d60904372860105560ac414595bb0216556c2468d6104f1571675083ff18fd570e28b8a80aab712fcaad4bef97de14fc5ea55b5ab6a476c10f95bf2b6956ceab483df29e1565635e86f6a40f56cca4592072b66087caca55c1843e224a961c3611c0d48a629e84892585481e91495b3291656cc90395b32b7f1b9438a9592ab731b9438e8b24970f14142888b86ab6b184cada8a20ab6756ccadc86130c02185449e8511174256f610b9521068251d48a28310ab771d741a48278ab73184cadbc511154956ce3098a212b6656d68db898cab67185452c55b1814e08f401c55af86820be47bb820d043a03f47269176927b1474288893cab5b39342fb46618cc20f842fc49e387664d32120c9e3265609025f3cbe7066956ae98b9370ab53076c2c6534b81064d2a8f1c0a905e142d68f182728483090485a87152b3d4b3e174806304f142d64f1859904821b6c967823f0c0242d42df55a7a7520a04335842cab374ae408e50b58b3242d41c6921ca59f566c96789e32656567a830c56320c1568e2659376ab371c54120556d876655b2967d2cf13c5170e10f85c2ab1b1314ace42418c2a278c99589e30482568cacd86010dbe166411f90b52b1a4db2ad2c6f50a69568e30a89e304824b3c995959aab430bfc917559f8c2a566e3068ae6a59f18042cc823f1e9e) (q (ReplayFast.packedGroup 6 0x26022e9c01f0ba623862888a688447088c6ec8311021a246246dd5211365174e00f88d311b604444cc401f8ba6007c47089908ba7007c2e988e111a654844e0494582fa294a470c8d30212174e00f80768797538c9da42c1840216ca00fc3cb11a6007c160951507960b044bf43cb91a604242e987170582274c361813d0795174e46982c111c1007e361813d0dce0b044e9801f100a1cb43e2898d0b26174c76e401f91a6042400f89450583007c46989bd137e007c16089bd2952274c361813d0dce1ff4798925d0e2e1444557928b155526f646989bd13d249d44f489bd133527a646989e92a4226f44e9813d0d861b9c3ff87cf135a447c4d349e991a654844de82c10d8604f4575899e937b007c4e9813d11a6042436186e7137a042c3fe8f3115be27a4945871715c5274e00f89d314360b0428894a90dca52ac4dc4a1b93a6234c50d87612b7d286e37288d30582007c4e994ab2a42286c38e918694375484a54899e93a7234c54c89d313061444469810b1532286c4e9c13d236e25fc4c686c313a52a6681f813d11a6007c54c9275133540fe4699521027a234c160801f1532579c3618aeb8eaa0e8476e89a695331b0c4de871d021604244f4d1c91549274e37387ff0f9e549c80549bf821a03f4a6483b129d126f637387ff0fbe1f3c0e3494593ea1ecc50041c78b263b74af8900a803f234c00f81c7022204242888986838f007c0e3897e87971b9c3fe8f3114164a2c50341c791a626f400f96090e2e1b0c09e8a0b140e48a4373401f8582234c4de801f07960424b0486c3027a1b9c3ff8223038e1ff479887df0e2e25144df89ca928b4a2c4a249bf93de274c20b948b207e27a24a2d52113850f2e361813d0dce1ff479889bd2c120f2c4d6928b25090f2e16089bd2c12007c38b86c3027a1b9c3fe8f31079645ac54c86c3027a1b9c3fe8f310ffe1f7c4a290412516522c885494595ea2b3420b903f15d50f2e546928b1511007e361813d0dce1ffc469801f02220f2c97a87cf20ee26fa1e5c8d30212007e361813d0dce1ffc16088d3128a582c09e88d3058226f436186e70ffe2514b048717003e1b0c37387fd1e620f2c54cca9d25162a621e5c6c30dce1ff479887ff0f9e50ec1e5928b15bd007e00f8a8e928b1f3c0858944ac17267c4ce86c30dce1ffc3e7943b134d0f2e36186e70ffe1f3ca1d8ae2838f154c0e38f770795582638e89bc838f4cdc0638553239a071c27955e78a22267a942c7171361470e13d82db238548a63fe8f31100a1cb43249285234b48a43434c23a39a46924dec8d3137a308c4bf898b0a1a04444c3551d9436143450f49bdabce308c469951d2c1254844de56098a1a4bd2af3d1591847234c08488d3108b042c92e401f8d861b9c3ff87df108a2a9453d85931dba3cf401983a51846007c5504c23a4e6308c557401f882e007c13e55158ec2260aa17cc71285e02da160c2c111a6579cb044b35930e13ec4c442c191a6582408481112a420b0459a4761843e5452160c4fb137509f63be92210ec20b0413e560991a6582454fc511153d582608589a18a0a2682559c5170a0a2aca59ac505166957a637294aa953f141454f556ba586438aa80d43f2a0244caa8ec11111a526fea9089bea5eb54844dc52c3860a0a2c6a5d51d06b124b601282eb1b8e55aa48cc3b125b5240eace912a91c304244b848dd89824bd474a48db8216234a46cc0ad0e3d234e469893f11a61474af688e091a7147446c88d30a222462469c8d90a3a234c28e88d9022e23f246cc8d9255e147446c88cf022e23a246cc6e512061474863851d1a96240c361813d11b6236411195972bd21c5caf58ca907660c4497f82690dce4fec15587fd150e474c1458f310b1a245c29e86f91259236628e89030d8604f437387ff0f9e23643aa83a120ce237246cc51d1206236246dc51d1206145c46d492f8a0a24ba46cc50511b1352e28e890311a125163aa83a120ce269a481cd4b0a3a1b0c09e86e70ffa3cc448181170e3a144438b8945258625026a5c903022e51e2481c6e5069214746a585111205581e481850d1211352e361813d0dce1ff479886e52c0a352c48594ab0e2e244496189149a9704f437387ff0fbe1eec2c98edd1e7a0e84100875509ae22dc93693d9120a130c48384331202401c20b84dd1a95581628b8908ac07192481256018b32516aaffc3df25393dbe7b78856abfb35ec705c1151c1557ee860930b25910c6618c92c09f3b3e7408e52438776278a2e9c13d12fe264c27e898f0c8e490c1f685d2ab671b7425f95b299e715ac67955f9a2020fcc64555f785d64f7aafac62113c157ce03a826eabe308041d0926c85930b241224d2b8b8a34ac2ce9542abdf1c5448a53df85560ac403a93deabdb045c03b5597ab2e35ea4edc1c913b557ae0828119299157a69b4934725fd56661f1839709ad25c64b8897ea6ff0be49bf4d9d8b323672aa4c36b2a9117ae35685ea8d9b1b043664131813a04c2ac0c4d52b3153ee2ae94689df7037c77d4af180462bc2a6dc59d2b01334e0348cd2a143428431e549580fe5252722c4831c89153e0d3854ea5b3131ca7d5107802e536a098c09b026128e651c92d897d71b4c5f546cb8d96441a8a6c61b229905269f78148840f34bc103526da72249b49c649d591ba07244ea4a398a22) (ReplayFast.packedGroup 6 0x2c1a942c9831c261adc358811909ae0164a7893d911ab348c46a51e99cd24fbc1ec82b09c7f32a46284c99a0fe189c4c2cc9907fa3ba221fd3ef095a02d414b843e887338fc10b91e90fb600f470982f92a2a4a144c295d509525794aaa8651111e10e2aaace1305f20bec10b95df2aa947a671f8e13042e1adc17c9515250a0bec4c2811925fe59047d091e9242a4f7c17194412aab0a7c15751e985f658344db96109d2747a474949b78d62560a21cc439136d38fe4c28e3f13060be4aaa4e3f930a07744c182f905ce0f5c0538e3f1a46233ab20c6b71952135ab12d5bb04b2406aae1c0a704894e2e30f871ea23f02d48f14985930a384c10b86b70d620bf4a8a9285223e1f6c00c95c30d621adc9c59625253a24eab12c3e325f623d2ae1d3d90ee253c405983e5271748545cc5285842e57dc30e938aa23f261470982f90d6e0bec97f911d042e1ac4a8a837705fa1ad40ee8ef1028e15b4b088d23242a1bbc48b894727be4a141298ddb223e2472a8ac7eb0eba533e06c82b09de353c41ca83db07be435a6f2c93b0da653c24c2c9851276589410e89851bca3bc490a820d0da6533c96d937b099603ac9e8951529e14f466ab80b3264e4f42a8ac3e5214a223c05a93aea99f0874a8a549b814e503296bc18525ae2972778c1e301d21adc35886b505f24b6c0a38ba9072a3bc26f2cb99130b261438c8de5119d4fb67548ea107ee3a9262bc3af299d2a6654c8c56a5c34b8431d4985ac4a083410e92ff0b4e008c796898513060be435c93ed0fd6029487380272c7d4fb60118f2d27da10ac8a580270aea4c842408c06a7db008cb1f80b324065844368827f180d447601193ec930b5894106821d25fe169c0118f2d043e260c17c95c30d721b4c83f8627223a1fac3ae80db014a58fca4d8ecd132612544c2511dac4a083410f821d13060be4ae18f2d25fe169c35c86d30c4e541413b9285223a135ab1fc1871aad0f5e98883d706a958967bb8982a60f09fc98392f4ac1b189cb12952aaa5f1ad48ad92da982b30743248c14977b2ef45df54c5aa9617e2a06c29720794fb621593ec9b4305546ea41ab8356368297ec6b10d6e0704a97515b884219027acc47d0c7d2eb66d18bac98831f3c87f496f8c8e25ba5fed2fd0a6d2fd6423940d0dba58b48ad901a97e331044bc448b8852122a2f5c5eb22ed2fbeb068bd7991637540a78d50977b2fd45de86031eb22fba5decbbd17e214fc5eb4bf597ea180c5fe4bf5977a300a5e0cbc1298a2fd429f8bdeac7b1cd427855ff84224b72876c0230dba57fa078c2cd0ce203c48765619ac3232825cfc6272aae2ce25bbcb9f074e2ddaab4c755071a55a2b1dc421050158e61d58e9eac6f4ddc15f511ba2362cfa2f2c2790bca09bab1acc1f1da958ce6a68ea5062a38c2b14d2fb07ca58a42775631808a0162b17d311032d586688e83c2a4d30404089830b19261ae2724cf89253a008c93447878f0e008c2194de58a3214744ee4cb58a4232d2652c7d31c9232866528413080e103465048a78b362a5a40dc8a710363792863d0c72c320fcc2028ee4a18f3b6c64783f91dad273686385130a3a2732b16c5a122ed58ae84f90d699771684a2d4ca5994a10242008cba994b32942078f0692874abc4a155318d661ab42ce8d9d2a6253c2b14c0b30ee1589e229888f0e4158961648278ac47045c1de479580260a543ca5621816a0a6c0ff561f8952028423a845900fe12c2b0ec5a50bf207fc169917cac37130c97f561999220fb464a4935871e4bfa2f0c5e104dd24c649a8963092a24c297ac0a125e9585e0508fc31ad558564bc861112d9584e4a889590a9225f249ac493093224d2b08cddd1799583e2b6960d928e3b42b05c26b04a230fab04c42129d157c625884791ac653a2adfc6af073d549e0a98d32aa2b008c08e550baa1617342e78ec0aa1738b42e58e36a9c73e649858280a863109c05b443f895a11e47f7843ea76b12b49f787dd08f217e297acfc30c854a1625483671ac540f681e863ca4eb02842ef8d6aa46b0b4c14b5229857e18f28e4c0452b3546961de8650a30f00940b74a999532374288fcea71a9e0c54719511d871a1f4a885c02300320472869c2f91015433e23a8c28a19304347bb822327f60aac04680a728fd32b62f187351eea537a390c7211959295e305861114ad37964538de4a0ef23e42838a4ca07f120439b4e8f8492487271fc11920c531064a8897d0d9a2bae324876c8ca3194457590c9190d2f365e6851909fe25425e6c9650a0e2f32611cecf1d8618ac7304c079882434a5f9c3b509512f960f3877328612f2625486aa977f2efc5e44b8d8d6a0e7a3f9cba3171a2ee430886490d8e1fca5c0c49317012f265e58c070a922f925dfcbbf17e62f92575ce3f07da320254cc4051b9512be06f84ae83c70c4402181e29437286c28584f91791286e88e8b9493d31b8409d955093a7324c969907c8f0b1e1437349c18a3a14144a546a78eaa031c99b85530d4e48dca85481f8f9e1f7c833881f244126fe26088dd071e14ea4dece8f1c9a4bb24d9d2c127220b1ca3f4999a772433420f817b26f526462a6920a92334b0481d90c1259207bc023838f27764d0498d90ce91b70bac11f861d11420ac2469c649234a48d22e9c553018e131c611401f91a6007c2e9810911b6))) (q (ReplayFast.packedGroup 6 0x206c031818b27de12b4b1f847308ee54320c5d20504063c1c1fa8efe815703c438d80591eee099402f876102220ef4078810d26fe008c01282f90c4e56bc05593ef2c7e214c26681d907d241ec29a80b51fdd03c60788719031503c602f80592a424dfc3b0811105f203c40c581d104460e6444787350da609fc05a80a901662a5c1734223877a1bbc369898709524814254850b09f2080c5b58b97092a3c1a101c40107de3c420e8cf770ec24dfc17c826503a21cd4369827f015202cca6841d1822212a48d2418b80b2017c0889521147103c690a871e8157099465686aa80b3017c08689831c26085c35b86b10d6a044402c91232522522c6ec8e71044653a41c7838d015635ac86b8479015202cc24290fb09d60ac43a9826b1f6a0ddc0e88d55137502ae0868217044641ac70982fb0d621adc52190c880b3017c4c182170222384c17d86b1021a02ac38c871b0316577474994e901e20e8c3778e1304f219c417d86b10d6e085c1bb805902c6056413582ab053e02c405a8ac10ade12c450d8ddb05ea3aaa02cc059040626e202cc6b10d6e01641f342798d621adc13c805909e205641f3405980b2223c1ed921687cf13ac27883dd9e8e301a1d1d215015503c602f810d1306062ca748e130156044435887190d6a1adc1bb960922b6358c144921501e2435c7a480b3090a13ac3a9827913763554753427995f6080e27c89ba83a3325c77383f91de5062e02f8983042e02ac38d8e1305f604340c5906b053e029c05880b521f613da0cdcc9b1dc2101477b418b80be04344c1821720d6384c35886b5022202aca74921505121c641de84a90dde03c431d83950d56123413582b081e31ad435b8639074619e2055c377206e1c74055801f160e03c460f86710c4e41fc77c40f180be260c10b8111206e384c0c5871d021a53a482880ab003e279458382fd05f61ad4358837701e2066cb1289eb03a20aac8a286011d56080c1d584b70f6d080e5da86491771074613582512909066e38e95df053e0aac15782db0336074480f858b02d204e44f58203075612dc27c87b70c222f6a101c7f317690746b0c845304a63d242ff419b9f124c2c9d590c681e3414400f89e50d6e4e04a0582ab05c603c41ec91810cee114c1ee89eb13720e84b0587d3096e18043db40ab80be04344c18217206e384c0c594e90e3a0bec35a96091ac602ac31390d70592121424f81630b1902ae02f8983042e044481b8e1303161c7408694e91f6a358c32286b522b6582482880ab2bba1adc1bb954b03a2080c0cd827902b2070c29e855d0b0a0f9c1d089b9096e134c3d78f310df627c213cc5e104f1066ea748d630e3a191435a915b2c12414435886b705b60a8c22c845707423d24244858509d6066a101c3771c260744322810d042e53a438e81110d6a1adc1018159038614f42ae858507ce3d249f686450c024314acf420383a205a409c81bf28d2080c15184510bca0e7a101c37708b23d24acf95c506f1062e81b871d0315066e4dc84b709a61ed4396868b1385062e4c1805f02220ddc1de8fb50316007c5b3819b03d3189c83f8c1f0ce23c2a0cdce1305f6085c086814d0b92446c70882e328820a7c67f8e65005e07a4101876b0e4e3f7c3988d651cba38e41288c8e8317017c4c1821702223ed41de90370af2384c17d8377021a53a47f4818b03362e1c7da83bd06ee279449a8e9e83370534313907f259e0b2470a8edf21f6058c0ac80331a06377c0cd822e970f3ed41de8377170e446e158848d23a617948634b878d6a1ac45c3864d072a17fc1299458970f0ba47da86672a9612b4a7d94690a7a2e1c8a1959ea0d7510c155503780be0444984911a9c8b189c83f9036974741ac59243e7873e115472283e7054609c25b3c93516ce2e8a8f7c48d2be544762a992269fd353a437a911c9f6b2c1c2888afa859309e416482749d2741447f44b798c8248d431d4b67874e0eac5bc493587520eac5b345dd8a2a2e822bbc35d087326344cb8993277a263a186c18b0386041418682bf25090c3697f85a7298a4af202fc5dd0fd6029402f830d0fb6085cac1430d887217747bf87eb01b61634054924500be02940539641041a087c132824b25fe3cb40118fa109ae0c3449a838d0726085c38e871b0b1a1dc42bb963f018e29344b58fb523dd2936283851d149915de7db8e930c821dd42bb801f13d645a458391f91cd559061888f77020a1adc358964125b6135c7d080591d264a742bb561587da3b7ab06c3f707e23b6aac1c98305f2554c6ab496b92d658528f7cf3512412a1e593812917b5177621c871b150e0be41eb8f77043a10e42ee811d221603ac6ab8355264e06cc2c6958311f5177621c871d150e04147bb820d05f210e410e8f2d09ae3a4497f838d126a3e8410f8e132c1a47bc1d085dd27de58fc2c295348bbb16343e9853d0c02189c2ee864d003e590e4bb897912da2484802897cac1b2a1c7bb821d041a3cb497f8fa1043e0be4709810509ae3a441c6893507ae348c8f7c1db23de0b9c83d87d30c4e17743264a8788722a1c38d89ccaaab555448b55e5803e2712ac1c8f51ece13cc8bd87e30aa14a160c58f5503862a5a723cb07183e3aaa4b5c6150c2625aa543c9831c26085c35b82fb02324bfc26b8fa100b24a140ed8a870562391c60355558a3a) (q (ReplayFast.packedGroup 6 0x9a427c0590212017c38d8059022e23ec02c810900b21adc35886b51de22ce23dac2c92a56570c3f5408f853a023a3d7c117021223ea14ec05902120a7402c811700be1c6c47d44b7822e23ea14ec059053a0c44084820d043a040425b8b3907be2fd225bc059053a0404188821d18a2017c38d8b9e853b01640848059136e2ce202fc0590212045c02f893a841305f4266842b0a75017e02f82f900b22ce470980130b4e07641044205816a44f20ecc4c92389066e17c835521a2064c0c780e2811f17943f581d880bf016459c82050336017c02c808f053a384ca3a914513c10a7602c819b0e3202b402f8205011e007c5838377053a296c25b8ef90c0e2d52398cef91dd60ffc64d429da0360a72047c5a7011e18ec70989e1072a5162102c19b00be0ddc02c86250c3a0814398808f003e1ebc427838f071a1a6422b807f0f6a042463c484f83361ebc02c873100be023c00f82050c42189430e8377022e296c427893307561a6422983951dae431c51185d104b238e2499cbb11756194c5dc484f9dc20eac59f47af80b2066c398805f011e081431086250c3a588c3d747b5896e1ed23dbcb5916bd1ed67758ef707f2326a3d7c01f06ee045c52d89351dc212de5338a230ca62892047c019004600946b184b7245210ac04747318c3a1cc2047c297014e02c404787b6840b189408b8fb48337017c0cd8d6300b200942e582050f5e0ddc3458eaa8447088c8aa8bae8f5f016402f819b1ac6009450685cb842e455a102c05f2716406c0cd80591ac6007c102829c8adf045c592429d82122f32102c5a30f5e17841c6961f08a5066e2b7820507320e340cd8d3900b2045c2f0802500be172c42787b506ee0a7449989bb14ae29624ddc4a90c22181c5be94e11802124c76d49339dbe3be47358b7707562ebc111484f8212287a2e5c205073201642f0805f0c7515be1028059022e0f7c90a8b248337016402f82050bc20e3408b856f06ee0e5c01285cb041226ec0848a1f1442178408482172a2a39c425481172ba6064c29d819b109e290c560851312652b065ba8c0b1822303482b8bf694872e745d2864b1741288602c8205071a045c02f85e10ade172c4dd8109042e545450f84a906ee066cb1c8b3b0446192459e4a1f95f6144c48b49bb80b2017c10285e1071a172c012829d00b2017c1048e71022e26ec1bb81170952042451095c91dc23b6c76c8e65126214643158513172926ee57d850b143d1a2e5138a250c8e288a2e5c3990c7515be1ef861f16490e8e2e685cb1c75081602c83a3022e39c410243a380b2588c4dd856f0d16017c02c8117130e0c4410f83a314861bbc1cfc6af0d5a0e7a1d1c5a3074617d2521c01f183e2c1c1bb89871dc2384c1888b7f14ca296c10093bd14cd26ee02c82091ce2588c254856f130e0c4413286aa930f1adc5c64209822e08160848b98800b081400282088f6b085c0849515059115be2b78059022e0e6c3da456f80b20e3c1ce868b00be007c5838377095215bc60f8eeb1dee0fb4770468b80be169c345863a8f6f063498f81968d171edc3458059022e1bbc369810912751fce3f9960d1dae100c77247f39dd2585477a47b780be169c34587af071e009402c8bc904ca04243f5951529351ed60848de48f5f187c8ae468b871e1c9c02f80590d1612a4313818a8d170e3c2d3856f8ade17d469c83a28adf12a430d83a30bfe096435543a38d6215bc188405f80b2017c2f083a316720e3434587af0d26114a3d7c38d26aa114a1d1c0591672016402f85e1004a0e6408b83a30f5e1c64012940b28ea007c583838d00320ddc0568b671db22c941ef92d507aa023c76d8cff087628c23d7d41125c21cc610b81092bed0e8e02f805909060e8c39886710cee177c16681092b611cc61cc85e10906485486b4727843e3e622f0c3951671017e02c85e100be1c9c347869308ae04243ae87d28e4f01642f0805f0e3e1c9c90a86708e4f39c43458045022e0f0c37dc02500460e4c5bc82172bf60d9c960468ba71a18d659c85a72982456a2f0c3a30e32016408483a31ce2017c02c86352c462ce40118019242a1bbc2f095be8c6b0e8c73880592c460e8c30f85e50fd62f222f2c0a7015219e22f0c2bf0ce10e8e02c8109074515be254962301e112de2d392e087cf0b3417843a380b209e608b8b9883b3508433c91e30ce5017e02c810900b2045c02f893a81572bf45a2405f80b22ce402f909706220e3c36e80ab0d2603c63558265031502ae23f86790ce202c42158771202213ca02fc0590d622ea408b893a80b3017c08680592a424dfc05581d901e20e34a494223976e44e45d941d183a20fd42078cae83a332f41fe8f1281e3017c02c82f926fe008c0ec80f104460444a90871b03a1088e06382232c7d03c60ec80ab00b2017c9bf81112a4203c413c80b101660b9c6b18b250e32485433c427980460be4b1f84cd0a6a15d405a84851ac60b9a078c05900be04349bf80ab0222548407886d31471088e993863483b302ac02c805f26fe008ca9082f9021a582420f82e7016258fa078c2f9212e2044a4940ab81e21c7402f8059022203c4055871b05f24dfc1ca80232a4207640e84203994a4fc413b41d9818e58fc9f794fa815703c438e80aa83a32cd44ca40ab80be01643b08111077a02ac9bf802305f2) (ReplayFast.packedGroup 6 0x2d12154cd5706a6554c14c95c7230d04a63ae82b10251051e15489cc825300dc18589830b4253b48bb850914990256094809500b20d041a1830b022e044c08095cf2aae23ea094c147042e025408b805906820d0c1858113061a007c09485dd06ee2c1ca6c8a5911f6328423a9177047207fc88492a48bbb04a404a8059028e0c34185821724ee53649a592dd1942206c23a8f890e6a4e342f993ef0f5904a604a8059028e0c3400f8217022e17241a1826904ae4b040948377160e2d9c6478e111c723a2440181e7056e5742094c059012a051c10b834302260c2c08b834129b24d2c094430d8616085c2d0830d1036141c96e8735072a17b431d45078b4208e4a27430d8b420404089830b042e09a415892c1287a01f4146962d195a1aaca1993ef2a9618ea0e8c0e112524a1c1784147812a01641a181170682250a094d17711f5025602c80950bba248c7348b211fe6085c4b581050c860c2c08c84d50252051cac48e4a828f0b3cb0e95d2825325ac49184d5023201641858b21042e04142ee8643074212241a18341028e02541eb95c71c9e393472586bb26962d6459d93ef06aa0d4cb1f82872a6a45f429e869720de0744543830d2c8604a461e41d191f21cc40e88b6b0c22141c5ed4b6b8252356a590c14712d62c8402c8343068241da590c0590616571a543cb2106c230723d6d54104e5177602c896b012a2a1c3d685dc96ab093ca1e47ad842e0414185811909aa1f4c1c683c12b8e393497f935f15721eb41394b459cd627aa543c64312d6025454385dc965302d410291fe950f0164187830b0232041426a87d3071a2a1cae38e4d25fe4d7cb10816e950f0e3490092ff26be39347c081ff0522478c139464392d6025402c8923165239a43218217055e0ac4144828d049e03845ac93b48c87248c594896b012a01645a285a1061e0c2c08c810509aa32ec54386430d712d1602c834112d60be465d8343028e293652688e4966b08e41394b29924625ac04a8059061632ec26a8a870fa5248e4b5809500b21d541858922958308e4a7649cd93ca18444f6496d8562093ca3e496b80b20d0c1a089cc8bbb0254650430d8c222c9c1b08c2a855325ac30a86130bb9051e00f85a100b20d0c04a8af906820c3c18582a90232041465d814712da135435c8a870fa639a456083770c860abc15885850b160a3412780e1004e2d6418646438c862ca413946438b4208e479f85ef2616190a560c96d012a0164154801f061632ec26a8a870fa639a41878d371582093c594ce810bf12b0602c830f003e25b404a82a90616046426a81050b421ae413982390bde4c2c31d4a8781420a0c326496d80b20c2c00f82a919760254491cca11036135c23a86af29bd0aa602c83411246007c02c83412216025452b830f0552093c59a42a986160c3c13982a9059a206c65087dd1d020a3ca3542a98b4249543fd911e83a3305460c409580b2095c131826915f20d041a1830b139a25b41bb8ac12b662a1c00f8b07012a009470d884f0e9a05bc24095a8812b25b41bb805906860d041318257061609a44e68ac1150e007c58381052b660464656884f09aa175c0e891d320ee0aa404a829e950f4f545438b4495830ddc08c81051582007c58395c71c9a2d640128b290e9a213c22882b120ed2ca659484d50bae1ae42f181d0965322dc9a9884e958316845ac8a8783fe0a344c1496d80b20d0c1a08af904c6095c4e68119020a0c2c726896d150e386ca768ac0950f2d5408c81051c9a5514b0d92ff137632b42eb838f0c7607449f7963f0b0a543a094ca8716d62f7c0948b2896d73e5432489ea92db01641a1834115f2098c12b830b139a2d5408c81051c9a55143008b59004a07fca7682911582135490085d70bc60e840e884890896407c8a5896d0a0e2f6c5ef8bd321be2f624b6c97712f225b44be89212c2640120e8c1d116d6141c5ed8bdf0c922f625b5c97712f219244be4b59ac363e8497f4b5582320414726801f29da2d16b0d92ff1376175c59ec38f0c752cee922820509592cd600f8d41255d2bf6158898295f301641a1871e8d0b39ac3424ac182320be40829545137608e426b88b70d5e58fc0599381229d2966aeb8a59191e0ffc76b4a5988160fc46484a57a216573a521c51d122d28963aa961094434c443b88df71d2a0afc059962a943f4c6417849bb823246a2427c84f1375080e338801f06ee080a4ddced707fa323a4dbc3771f6a3b7c1f78ee891f325dc4b58bf0909f10241f78c908f5f087c9e242e786c22be2165d3211a150a76abf908c8527465422c4203960e391202fc6270591016602f871d00b1023e6ea81511aa1016614e884f05f23ddc02c810907ae017c947821f1c26023c00f82e7014e1fac38d862720fe2f5c47c408f852601644278f7705f2042402f821f1c262ce408b829d0e36189c83f808f1ac6080c3f592451d51080e7bb82f9041a541410e82770596080a149c05f05261c6c3d780588527213c17c835d06a60a4c02c8f77043a2ce414e820d2a0a042402f928f043e384c08b871b0c4e41fc0478d63077a080c88089352a75080e709867305e202a410149359ed21632427c05f0e360a744278671003e0ddc723484f80be1c6c02c8117021223ec02c884f062208740808117043e0ddc14e8b9f20fe3ed475449338aa6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xac10f81130202324c17c85c509ce1aec44c92dd27f60e3440881930dc617766ab8a5d06a9139e02c83430056087c05785c30226040464982e70b8a007c60f84e70bba087c089810119260be400f83430c8634a439846438d8a1bdc40987df043e0d0c30082570c86298c1d891df2a664b722eec3611431170e057801f00b20d0c4f8802b05f202bc00f805906820d0c1738c1f0b86011434b83b3076a4bfc35d85dd0d0a1cc630586428d770a2c2f64697803e554c1aa835906ba09ec2ee912510261f7c8ef89ea8bbb007c4f345c3815e007c02c834305ce307c015821f0bba57ac2e1959714be190c342c3611301190e362876d092a28c22eec0af003e01641a186430bba0d844da46439ea200aa2eec02b043e01641a0910b29ba02bc1a182e705f210fc30082690bba17149fd86b30d5a00f4aa993d111f5177600f8c1f1f16554c01e84e70d8a1db4244849508b628c2273c01f14bd0b9eae0802a815f01641a184e7015e2d6c05784e716ba0164015821f0f52180405784e70e4e09a42ee83790c8a35ac4e181171bea0ac451340af80b20d0c27380af00561ebc393859b043e1ea4134834105ce045c32142e78b36051c1738a2927f604049608df501060efc6b590d7072202cc242814324d213cc37142e78b3628a49fd8df521ae02cc0ed91c90ee21c7c8de86e2815f139c01587af0e4e166c02c821f0f5209a43008341015e1b9c3ff87b105ce1a1408b8a2b27f64b046fa8083077e35ac86b8b410722121429a917913e51a1602c834300561ebc273859b0e4e0d0432182e700b200ac3d780af043e1ea430086e70ffe1ec427382690b361c9c4c193fb1bea35ac86b8b4101661214008917916990b9e02c834300561ebc057821f0f52180437387fd1e62201439684e704d21c9c1a08685022e1a5c9fd92c11bea35ac3228379204a0b9a34bca0d224a288a342c59b0d0a190e1dd8ca907660ed40a381050c851a163d486011f6a0de43228d6b1bea2bf2321c4d514421ae4371871f09e644742ac962a89cf01641a185090c86299432180590682139c4bd89ef022e14545db44e780561c9c10f859b05f2139c32187af015e1ea430086e70ffa3cc42848045142e410432289931ad60404985464380561c9c10f859b05f2139c28487a90c021ebc02c83430c86299c02c834300561ebc3938509043e166c17c84e706821ea430086430d0a297c50c8743102e1cb48128a312b2e250a342c64b14bd190e02280af0dce201439686430d0a4c2c9bd8d6b076219148128a328d0b04044cb4643815e1b9c3fe8f31100a1cb402282f90c860de4820835d06aa40940758a0f07624dea321c0450c8a192c6b5930b0202263a2f9c01f145117b610b82f921e60b8c15545dd86c22c12284c2f9042e0a3c6a082e321e5139ea768295046a43ca268c6e70ffe264c4c68c41131d10fe9888d57037a0d52186c64520b508f62d2934a845b007c4f242038f2643ca094c01f16bd025604a815502a230e204acc5902a63492048c23d1c3a43ca02ed2dd0b422b02015c09500b20d0c02e820305f2024400f8c1f0ce241fc3138af90af20d041878113251e0f5c70f8dff1ae600ac660826720c63a7492283831c89017657c809100b20d0c04a83410252098412a875d0c4e0c2c08b81131efe2164831805d0152491418695550fe608b41f2430d8226040415f811700ba189ca7692dd031608b649a827e8253024402c8343012a189c18781170226040409495cf220e0ef41c984211ac6190486b85e500ea11e413995fb07cd04a60488101022601641a180950c4e0afc65081291035024602c8343012a41fc31383410122007c3388203183e0be41868cc10eba098412a8d191c3e396c1eb803703ce1dcc6b99063045a4914722430d812a01641a18091003e307c338907f0c4e1024785840f07fa3c947a58f18828f223c7e9863a8253223c23a90d6812301641a1809520fe189c57c8341061602443ae80371efe216483180a5015249140948a5709aa041415f858d0d721b8c27385532c7e555477483f51de904a6313818b111e0f9413f84552ad2442a048c05906160d0c04a86270682051c1278075025200f4a1e808b0122523c2f296270f3a18fa094c0750c4e0ab40948a57008a041418687d3087e386c59d9505141a326221fc44b057e1902186c88f1fa618fa094c07502520c343e98b3b06a6283452c430d80ea0c343aa864f25e90c3688594dd07ca0aa605a8244828f0164185830f0686025483f8627068209cc0a38fe5007a0a8c171944121e640f42d385a925fe295c9bc89b6828f01641a180950c4e0c3c139830b06820aa4157828d028e295c022810525fe0afc985838d0c76435c23c87d2828f189c0a342a98c4e051c52b8045020a0aa470d83c1071a1f4c0e880e1087d0aa662b82bf28a6445c50f41478252206c650847527e104a622c888f1035025657c805906820d0c04a826d04c209540948147006e045c831938329b24a9447d41478eba00dc7bf830b10b2045c0809063032e16340a39623220e425422b41479f5e062c848864d05060e5c57784e309a104a602c834306822be404a826d04ce098412a81290eba00dc1859063014e0294054924527060ac42fc801f0b920aa458381250536051c05089cd0d09051e00f8b072b8e4a9499b91b5028e) (ReplayFast.packedGroup 6 0x3d410f959700561b944c18109052f1c5c5cc40f5818e087c00f94070b361ea4393802b01ea0be47bb876104d2095c136804529da08b47c993890b5e4c2c38b8d6b095219ac0cdc70b033508b61d992fe81eb031c10f801f0e4e00ac4c1811724fa3e4c08994e326160a5c3368d6a818f123407a80c70c3a13f438a80590dbe08fc9e540c78d2e08b4370848d06523ddc17b82dd1f1e03ac10e820d26f6426407a91b705ce031c74886e50ed60444512476b85ba08b4194848d0d2e1b847bb82f71f1e03ac10e820d26f61cd4423935b2aa50b2e16585348d2f123411680f506521c545728f77041a087410082410ed6044479689c109ae0e847b54685a5d20cb2194c9690651190e2c78ca6865303d438e951c85bb1a5c32180f5045a123416e83290e3a3772194c21d041a0bdc3708a2d0662169c09f8a4e85bb1a5c321821d041a0b7407a822d04820bdc246824d04961a1408b8f2d0f5a1c7497f810503ba169c83e86b906522f5cb078663004e10ac8a5865d0ae91eb64b486848d2f044434b476bab7203d23afc76f0c791cc6ab283548ccf08ec33346bb857e28b2333cfa326ae14da331c2bf294a4dea16ec71501e906f606d826e81eb08b407a82f7037a1b84a0a820d05b906f60de95e101e90b76082811926f620444dd41bd822203d611682f7091a0b7436f823f09fa168407a81bd2ab229148bd41bd89fa08fc36f85a101ea0bdc196835d23ea06f412086e50212043496587310cc6293ca738735164a567c35d85ff0d7a1914333954b2262558ca5c876c8cc70bdc1968f772052198a398c71716490b76116824105ee1234372868505ba19c43988a350dc21d7c7bb88f32afa45ec7c690990c4e3b1c49f475f845a123416e8731146a1b8417b8311040224f45d68a2714464ef49e48d348e631a1411682f7091a0424086957b1eee4dfc10682e70dea4aa4370870d8e6a4d6a35dc5111f350b76342822d091a3b1411682f7091a1d7c16e8983146a08b417b848d0622083436d8b39145a1cd48c7855b2a390b76116848d0212043407e82dd2af51a1611682f7091a1a147bb820d043a1a5c51a8a2d108e169cb1b4697845a0bdc342848d1eee0874106937f0b4e28b49544685845a0bdc246957b124a190c106821d145a169c59c89828cc70cc4799826e8cc307244c54643a82a08b22fac6db1d8a484c1b695232b5517ce2c885d48bdf121486b42dd9eee0bdc16e45ed8d0e17a6244881e845b00ac38b86e5045a17a4a8e45eb8cc613ec2868b428bd3045c37285e889a312fc1858105023213422f4c22d1305134615f919a891b0cdc268802b0dca1232268c96909a1170e19b85098e2e00aa268c33700561c5c19b86e52a3a00ac246c717045b00ac38a822c887f1c5401543818b4e1b5c3328735233a09342fa422d845a045c0848a1484f31c340be80490d71092608c8c5725fd08b617c8993131a260430786c3045a3ddc100820d043a262c79e84d10b1e45dc2808988845b0d04467851b1315047613182491f7d02460e489dc805700ac38e80590686024408e8b4f023a024402c83410a3a249a08ec059068602441a08517125627142878117167d02be57f8b50812300ac04885c32bea01641a180af00561c741a08278815f00ac38e85c3042e00ac17582b1007a01bc284801f00b20d0c35d809106820be421f81dd023a041497f8381011a474c24689e1014a4914300963f05de08b40578c7b0a7a27ac2f48973164630941b080948bd317a46048b83092647522f4d1030ca64e4c40940af83ba10541c780ae8703170c35d8217023a4bfc1d7805906820774284802b05d60ac404889e10eba1a6422992d1082a3e24057c0af11ce126c46f83811f8904762e1821700560bac158803d0d76142404882f900b20d041a1910b2aa604742d5835525724b5c37145c38b86045c015871d00b20d041a18b988b8701641a085c30a3a233a2e1c05909cf0d0c4ca41fd9a9607f417342ef911e31ec97d8f691cdd0b9e7c58129298d02be4258821080a4e9a048c05906820be40158343012202bc3e8871d0d76045ca6c917718f902be048802b015e46da048c02b0c3a0be402c834101220b9c10b82eb05621d7401e82730bde404c2f492e72b350b9e05780590686007c4ca40918056187402c834105f210fc1a18091042e0baca3a86bb05621a84143871d0eba00f48e982730be24c9c2f59610812300ac38e8090825302c414c946a812304a4048805906820d0cb0840918056187417c80af01223d3c46b92a4825301641a0802b0c3a0be405780910bf210fc09482f929ba442c594816e8253187417c86dd0cc23d3c95293b70d6616949938fe305de15cc0c18a4f26f600dc13940af80b20d0c1a0802b28221c7499982951732041408c961b2616135a015c059068602bc00f802b16b60b9c02c8343015e007c0158c2b164e309c60f8c212082165c40987df14ca49fc2f6402b80b20d0c05784e70252139c1bb802b043e01641a180af003e2c1c3218c1f0ce2385c2e181170b5a17cc9be8101000a1804134825704da1dac9fd92c11d1a390c64d8fdf01060adc41b94c90d920efc3b6838d07f23baa321c02b00b20d0c057801f09ce522c51445c389ce02bc02c83432bc9139e2e18117015e007c02c83410686139c9538bb889cf01641a185c305ce)) (q (ReplayFast.packedGroup 6 0x148c02c871b0ada1b5438c821f03c610fc0ee824b049a2fbc5de8dd3119d157e38984fc8a470be40828f2d057e1ae48d386cf005513f60e1809105f2384c22a41c38122070c02c84d1a976260a21fc05905ee078c19844278daa0bdc0f18331049a435216ed40d016a58aa0edd5a7071e0a020e1c71304ad031e17b82fb0c4e1ed2048c337068200ac0e186d905ba085c26882f907ae024408980c725ba211cb1e40c785160d640c982ae81230cdc268834105f20f5c01581c30db202442b18b1281230d041a185c317320d0c02f85c30682031c16e821709a20be419b92c32a0a076c6a58287087e109c1eb802b03861b6497f87352af212a42b486750abe024447244e7a39a1592268c34109ce0d0c02f833700561c5c08b9477125510fe16e8217087e0be427e8328887f0b740e1833700560c2ca9184e70616085c089810125ba0afc1468b5503fd0b7616e82f903860cdc2688aed087d134616e82f903860cdc015834109a240740fec1fd248e537417344d1866e0d0c1a0802b0386134438b8a14896f25e449b897312a225644b28977097614fc2914427818e0cdc85a41db9a96076c5fd83551f9a40c4139419b875a21a2063c33700560c2c0cd80c70686045c08981010e2a109c36c86270b5e5322213c0c706860d0425b40c78336031c1348263066e00ac1a081c30db2109c2b386212ace3e722b3c3430c4e070c2138263066e0d049c495310b89109e19b802b0e2a041408c830b066e00ac25f919b1926109a2afc9eb13ce27244f689dd0c8e125c6fe41c3866e00ac1a083430e2e58420cdc0c7066e00ac1a1805f087e1c5c0cd41618ee205840748df7016202cca94419b802628a2063c26904c60cdc0158343033650f4158828d0512157c03e808306163bf40c9811702024b7438a82bf2a464f6c0e180c70c4d157e131819b04d23504273c34304af017c4e2419b84ae098c19b802b05ba0be421f8113022e040415f94ed25ba066c0639097084e196c31d44278686189a0cdc33700561c541a1826305ba0be421f8337005609a413682570226040415f94ed25ba189c0898101057e1c9ca03838f0e2e109c6b584a90335115602f8994887f017c2734311a61e3f5438842dd8686093e02f8a28845b18f431f85a70859031e2d7872680bf031ca5d82170056007c02f86650e2a08b4188824f2bba1c5c6b192db010e0114a7c841d1885093e0638217045a0c4435b94bb003e00ac02f94f90dae541c1278fbf284a428c78185e123ca0ba482385672a7a400429b424f818e08b4a5d801f0056017ca7c85a10dae1994a83824f04a6467448d8f550bc22762127c0c7042e52ec00f805f225600ac38a822d06221994a7c85a10dae0ac4a19879d007a4b6c1ca85ff04b21942116c0c72976007c015805f0cca06942d086d7042e0b746b1822d1f7e093c158808725724dea116c2dd018e52ec00f802b00be19940d285a10dae085c134825712360ac404395bb2c5903d612782b080bf031ca5d801f0056085c372805f2bba1c5c21f855f06221adc35886b5045a043408894e92c1254bc2138289016e03d415195f108aa58c45d140f58abe10fc07a86e50c4e15aa116c0c7042e157c18882fb0d6a1ac402f94bb003e1bec37e822d059200dc029952f0fb610841d782a308b108b621f822c8dfb031c10b855f29764f7a2afc55f087f031ca5d843e8df7031ca5d801f00561c5c10b8089272234dc34bc28d02264b746b184210df64e322afc0c72976007c01587170682157c26894788bd74dec42380e909dd157e06394bb00561c5c1a0822d0dca31f406394bb003e017c10b81050616046415f855f049e513c5ac455f818e52ec1a08217056250f403a88a080bf031ca5d821705ba017c08495f70abd15ae06394bb042e09c403a943c8abf031ca5d805f042e0b74188811302120bec11687b480bf031c2af82eb0abe031c10b82dd06221ad4a5d801f005617ac02f810d29d2109caa0856b027223d202fc6e5018e52ec10b80f505ba157c171831105f6091434b87db006e017a34bc0c7042e03d437281192a5917ae063821705ba3ddc34b86fd022217aa37ec0c72976085c16e855f05d20c4417d86fd0fd60b2237ec55f04d61a5c0ee80c705ba52ec9ec82171eee235234bc0c7297614222afc2dd018e52ec10b82b123de50f227ecd6f032634da16ec2dd018e52ec00f802b042e13f418581130202548c15f92dd23360a345aa90b089fb1b9406394bb00560b7438b8341022e31f2246c56725e108b607a822c884f109c335863a85bb031ca5d801f042e0b74194d445007a34da16ec34105ba578c4dc42dd8682031ca5d801f0056134469f41c38dfa1bfc380863b038650c2116c6e50c4d03d606394bb003e00ac10b87270f52166c116959707620ee4a7492db1c2609a49fd92c1089e03d4acd422d818e085ca5d801f0b361c9c0a394070056011411683111c7e1adc35882fb05fa46349858d6b0cd60b7408491e906525504246856b09d512363728b250abe51a2194c217235e4fea16ec0c72976007c0158727045a38fc3728296845b031ca5d801f0b36085c3d48727005609a418593fb287a5734146822d1bea03d637e8d6a818f031c99580c7043e00ac00f87270f52166c07a83b107724b6c16e8f7704ae53b49bd80eb25721c041aa42dd818e) (q (ReplayFast.packedGroup 6 0x1a4211ed54b0cc5087e33d8c710d410876aa38354842f58ac9fb80b324b5083630087a9027907f6052927883d301f48d54161a12e4e3209bc28d214104a64088100823b1764430411981fa0aac06982ae8227256420b8936821b223c852863e820b003c1f5863e82033dcc2a540fd8cda19ac05b40f1804e1c0c33140c78db24ee42b184e680bf105c8b7405d882e111a015c42327ba14e435987032185006e02f801b018e0be401594bb066e1b7c11f91f5282a03a4ada9301021248544ca402b80561c4c01580fd018e0be400d80f124c60414080805d042e08f496e405d8036031c17c802b01fa03c493181050202043402e901c821b031c59c82f90036293c08e8d14820b00ac07e80f1219a00ac07e80f1018e0be4263919b0ac64c447b341018036031c17c802b01fa03c49318101042e08f497f82968203031c17c801b01fa07f465d829681fb006c36b80c705f20d04a90937f021204347bb80250b460e0486982e681e300ac07e80f10a1231f2078c05f0036031c17c802b02320414abb820d047a2652063c01b01e2031c0808f630035031e0638113003604041278e130d6e095c8768b38822714241858b990056040400d84bf020a046485795768203006c09b80f186864852063c10904ad016602095d28037006c1a180f10e36040459c805905f20764a6581e280b3006c1a180f10da61c640808059018e52ec31a81611ce20ce459c810905ee006408b82fd29ae1cd4338868b2065040600d80f10da60d0c09482f91eee083410e8847018e0404386937e8203006c094871301e21b4c17c83431eee04042b0843e8203006c1a180f100b212fc0828fa122f503c600d834302260be47bb80c701e2042408081e88227006c1a18e7100b203c406394bb05ee1c6436a81090672044c080820d0e364c0431a824d16721c4c338821f0d1615b476a8bbd1da503c606382cb01e2006c36a810d05ee52ec1a18e7100b2150410694ff29ae425ca4940f1818e0b2c0b080f100350b2e00d86d505ee0d0c08281112602158419c41618e26006a094c4d1018d03c636a8343087e43541269414818f006c389802a8037016402f80f105f2031ca5d932b282a083410e8129145a058400d82bf084d09262f886a08387407c22b412981e2031c19b94bb05f201640e1871d02522ce40098d63084219743498457032601fc3984129818e0cdc07894bb03861c5402c871d282a087410682f904920b9c7c781290dea03ac8bd841f0595092606381c300b21c74a5d9415041a092459241c381e2031ca0a821d066e4caca5d82f900b2017c0b0810900362ce42fa8427057e358c210871f21ae121423c9049032a16320b0c05f018e52ec4ca40c780561c5401580f105f201640e186d9018e042487a83d7042e044caee808925824e447098d3702020b8caa0828b297a05846798a3b1ee90f5e06381c3005603c480e82f90e2e548c089810125ba1e5414a87052451031e01581c30db2031c07882f900b2115410b95212bba0f5c21c84b729ba442c7ce85ab2336131c90344b788721b6425f906123364b0c6a585ab050e1cd46799578887353941478d4a838700ac07e81c2884f1ecc52d41c380be03c422a952100561c5c47289dd0a06274207ec7170add031e078805900561c5c3b080c7173103c602f81c3026e03c402c82570db203f412782170b96042496089b3002e0094aea8269098e4b7cae79472826f017c09b81c3838600aa10fc6f5083e14ec29a92bb03264c8422b413781e2095c084871718f903f612b80590e2e093c10b8697272103c608b8256818f087cacb40919d7e3ad4afc953a80b3024407e80c705f23ddc59c8e130212083410e810101e204dc02c81e90e364cd20f1c5a7002504de38980f181fa02440638f77043a087c10682f91c262ce408b805f026e01640788a2d0b4e46dc0f1413781fa024406381011eee087410682f90212384c59c90f50bea050c07886d9108e548c39a80130ab613d2078c0fd018e0be408480911c26045c3e140c781fa0244063805905ee4cac08494150226040410681370e3207a438d9623095228b459c839901e10bf6125868520c507a636a8561260104de04880c700b252ec12740c78e2603f404881e90226384c17e82fb0d621adc10b8715021252ec09b805f2a2a031c6ec963126161c5cae9929d1dfa064c9ec8d230a7612da09bc0fd012204dc213805905ee50540898101041a1aea213c715026e1b6407e809103d252ec10b8e130212044c3898091026e031c17e86b70e4e58c494e41e98e26093a0e1d4bb145104de07e809100be04dc0e181e900b252ec99594150226040410682bf084e1c645144427877a12a498380f083d3070c09b87131649070e048805f0e2e0164a5d871b145104de08b80fd8122070c17c8e1300be04dc0e180911eee0be470980fd0abe016410f820100be265436a857711e5078e1de8b6703d104de38c899481fb078c048855f00b2070c7bb821d026e0be427e86d529ce03f421341e38122070c7bb821d041a0be402f8e130a46265209bc09103860be47098f77043a087c106820105ce04dc2af8059145a0afc09f8db906ba13f438c8438826f070c0488f7705f2384c10f820109fa157c02c87190daa078c09b94c70aee0d520f1c55f0122070c7bb84fd041a087417c8e1305ce) (ReplayFast.packedGroup 6 0x32ea2abc4530c86155a3b0c07902161cd600d87318a2227e2393c569022a040c9a68dc70e230a349c8470d845207bc7ff470ba4de1c2c0bc8d568aaf115c31d864100fe43922aac4230aaa155c22b807f016e197c35982bf02f64f72385c2bf0d9a400c33a45ef8bde18ea34bc01b0c261a5a382c42126f51a5e34b80790e0a022421b801f0a3a097c47f47058e0a01e408cc51d02311a2e6b18381269a0084914402b80561a2a382c69711d5097e9e08d3704b6097c12e87048d2f211403c468b8d2e1acc345470981f6041c9bd470599160ce467d402b82fa00aa380d31b004d1bfe0f7826e8bd319247038aeb0bd2204a37ec0b5083a4ebc0d5c41d08f2114a0d3c1a7035634720d3c1a3034e353a37dcff71e7645921ecd38107b2460496446d781b63eba366cd630c7a0a549bd46bb8eba116234bc423252d146eb0385150a362a8a345c4232186508c0be818127f119ee70d93e7290d19d631693408cdb3ba42e88e4081a70a3c06985f50ad60c1c6e3436f851e34dc04380810ad649bc92b946b06de03f4335c41d0c7d034e1478d411a6e15ac043926f24ae0814069466992fe191432593a51351196e21184c72116420c6af81bb0cb6115c04080b70ede4ca232dc693265217c231ac28f21e518b614a92568bff1304a4c8f9680f7108ca4e91fb0d6601ea2fac28f274a19a48794079803601e400f45e18ffe1f3c1d485b68b5f0c142d741878036061c02489a6830f061c00d899c830f006c4d0818722b1172e2a48c0e830f266c4bf85cb0482061c38b89ab13621af476e83a1075a1d544cf44d3875a134a0c3c2ff1a6e51146b787a31a82034c00a81b9030e30ec2aa84292ae917662d092ec8b97006c00f897f0652266a2e1c51125651656a0c859509ad16be2d494ec8b4b0ed48d443d18b4a0f422d1c0232b4515de00b916085bf169416f456f89b21b322b5c5a722b515a62618fa08acf006c5034565859a54fa2b0c01b1fc1157e0d3929e87a30c149a5407b80f60f449e144fdaa4a529a069c0d3289910e6a4e8c3b0859095e3e7825687970a3c3fd946b066f552c81e430b8c9218b212bc3ad0795085e26088b715a655b2024d12b0091083698595a4809301241858217041a34ac1dd83b325a61b6c9a6859f2b990836372820d04f1093e00d8970842f083410b830a841b1c5c024830b049e095c19b810b003610e427e8d2b091a2a34106801b15ca1b9c4028a890e5a04dcb01807689fb0bfc69583bb07664d342cf828b26c110e60788049049e10e4106801b09f910e6024830b066e1d547458103087113f657286e705fe13f4505433780362a7c19b8049049e0c2c00d89f50abe1714359859f0b3a574c04195908abf49f47c98f3b03aa04ec8de85712ba6020c6a2433780921b8412b824f0616083417f855f09ce4d442e286b30b3a0cdc9bb95bd2b96324c04191052445157e185804905fe1b8495783370d721c9411b8107108d13f63fe8f310ffe1f7c502922f1405095eaf4830a849f1c5c7cc859b0616095c27e824f041113f6024830b04ae03c47cc83b307764b4c2cd855f2485095e00d8f9904ae3e4c79d42578e2e1b94185859b015a01247cc81d504ae042c220c01b153d109e81284410c8a4e7a12bc6e10276554412b430b8036109c2b0924f0036266c024830b0db61424a8c82ff01fe55c427e8c928ac31c5c18544fd877622da213c5090092006c21383d68617158400d80490616083427e4563904e0f5a2b0c01b1361157e11b94ec8a97141428e89528a83166c3208b932751148e00d899e8a13006caf344fda0421ffc3fe87df1e6226ac4d8899b2b4226a2273c5110445134605a8fb2896f06dc5f344558a2e1152246c4bf07664ddc21f44558a3a259a21fc3bb08730ecc4e94427897e506c9b592fb0766135a1f5d2b90c6d0b7e18082de87af3a2c25f94b726ee046a19bc13b1b3906fe0df8e94826f1474497411982165812078c01b13e9012600f80f100223e642cd8337009204dc104404981e2004419b86e5009213047cc94ab0e3e12341eb811927510f5e2cd828d04110b7600d925c81e3007c008801b1f320b7407881db066e0eec1d989f507030a549a643378dca012413cc01b24bd03c616e8f990b36004400d80f1022a0ecc4fa926f04f103c616e8f9924fa3e4c02280f085bb012400882178dca2362024c049003d082688989e2809301240088717049e28447cc801b24864bca024c01f0e2e00442cd8f9900920e0400d86e5041244ac19b962b05ba02d4054927d05e2042c1a49508841300441c0859b1f32012400d820922563e4cb1580b501520bc454f8f990b3644ac0a3962b066e156410b84f302b2056c13740498092007a104cf9907760ecc937934d0b3653b48958336809300447cc801b13ea05f41048717008a492402494c303090e06af480108683144455543378b3601d48c682352079085e2cd962b0166050c10b84f3090a35aa008c01f2256501c19b82970b360d041c084232186527486b8485016600421c0c01f0b363e641c082968683007c2cd8f99066e0ec414b912906820e061738343851e42821a0c4232186525c146937b0dea14ec6af80f70e110ce63ec8e5c866f007c185cf99052e0b9c17ed445008234da173c01b13350b2e0f3877318e50a5e00d897e84af46f4b15424f851a)))) (q (q (ReplayFast.packedGroup 6 0x4a444fa45c7844a084c9bd459f8b3e083c8cc859f0d2a010c38e87151ace4a849bd459fa33217042e380490f52167c21787190152261c1dd94ab28921cccae98a28930f46649c385c68d2b261c34a85c0930f166c52946958d2a46644c3847d0a6e133cace4987885e166c1c4863d008e49247e041f18e3a261a079c1f101e5261e4c487a9041e26242cd83890f5211cc84f9461130e3a549dd8183037e1ea49208fb70d264ea24c4d1d7246e48224c3c71d08e60e2484f838f0a6206fc1c487a9008e166c89192490d263edc31e446f8ba211bc859405180a201b4233874693070adc41b4981832e03ac9f0497589e213cc26395728cb3196400f86df12e90166023805892eb25d426b861d0cb22f0c00f429b80260a6a4bac659003e08fc30e89750a9a17dc30e8659003e08fc2a6934f0b5a3dec34a927a92eb196400f854d12e925ee5e192ec92eb18745e181151f424bb232cc61d0b421964a089333022a45fc0fa931c92e732144b5cc890a42312a4b2c15102a631924b0c7192955206e38c94ab07e11546650855110350fc60218228864f0c9c1f8840b18b908a60f7801b0451251e6b786b5293924960449503287e550a48ec07b0b3652b414791290ad6495c93782d91ade51ac31a8f2f1e81212e36986ee869b0d34623481f92ce0d8448e46679aaa346a27ec289055d0cbe64883f519290c9e6f083ff18b508ee99c8354841b425c21641e3a56e42320dfc0a71ca9069e4ba83cf12a503164a380c5242a5842062d611018a212c0d341bb8eba4f847bf8d94834f1c6436a825f12761b5440f84d7034e2084081930105fe06fc0dd875d1efe1fac0cb80a5188d06fe0df820d1f560caa0ddc4a912c9069ea5b811b25a65572062c0c50e325842062d611034e1c4cb0890d5127608fc062825904a609340dd84a9046e04540818f2d26f6078c49284fd0cce0ac42f78193137e19420f1c2372c22031412c8253049a06ec081811526f6078c11d91a90daa20441938d2284773bf415841bb84b212a411f94b707c6423c32840c5ac22435411f96110daa08ec11b8253049a4b0408f94b7018a480ca3282b1007a3cb408d92d312c2356419740c5846e08fc12c8253049a4b0406294b707c61942062c11f03ba584436a83b72b02046c4b081bb0189251e3899610834f584486a893b046e069c796811512fd069e11f8627046e27d40d391a68573169caa141e38ada12a449889471d95069e4bf81e32a8503162b68313076e0ae407280e901d6348c0d3894719123a1470780c51a9d25a623c867892cb48c4603496186063e7a423c6af108d2566120837892a3188c86a4943848e0ab233fc67f1bf637fc3418dc4927f524425442df85160b7a49ec47d0ae524d67cc95d2925f4d1c9bd82251a5124b62cf82130b8921a6370886892531b149e3492784ca1712492ce6f001e0f8c1cb85349247166c81e491b8be2115a246c8b7042e123247cc8d7104d23d62b494032b1a44ca479c64f246216fa475c38d2b3923962df85c1008e28b2333c6b3037e4d8c333939687730ec41dc92d291bf192c60b45ef885617bc38048d9a1be52848b748d7897e2b4c9d64293852612a246ac2f512c10f2e17f82eb27821e8c6b7828f00fa0dac450875e86d30bfc3d187c31ade0da445083cb05d252fa450c5a702f20afc6e380831a6d226624a951090d30c0c9b94861a12e10ca0c8c19105591ebe18087ae90b34c5c5fe484b8daa211e35986b72ab106fe98b81bf0f5917fe1d58a8e837713040dd8d5f27ba1ad487393171ebe0cbc2ff8faa908b44b48f9442188424e32410c5692a851e5618180e90f29207e00a94190d6e4c02401c2ff0f451fce0508ab908b11f6e2d390f8875b2e0c1d68bb887cf17941f347d996e62e0460247c385fe0db43d1417faaca05fa3dac92d26f51ebe10594628377357c861949727ba439c0dd90e48f5b13045fe4795847e47d23b5c04304511d8608193448e4f0c04a66470b85fe26f234bd2290c8211fc7e5468b8d3e115a321d5fb0d26358a2f6c4850d41156e14687008aaf0a2c00e45558dc204ec79c84ef0ab63ec21c0c26b04ca4b02164c6490bd90ae6796937b2a260ebc6b184211f86261a12fc021060208dc980415f85d64f02038c07902be022412f867d003e1b9400d82eb0fa24f0438a83770592128c25386130d320e041a4906319163a1c67d8ea9057201c21c0c10b24bd01c601480708593057c12f8079003e0bac960903b2592107421086390d4243dc1318265180d057e00d825f02be128c00f80790dca16b492e869902160d24512844b076e3d14a0882c882bf097c38e8079003e0b742ab91e10036097c2aa871502be0e044fa4557875e10842294555803e097c03c82dd23c203c4347868a870349bc1c090f289db00ec1e142c980361c3413a82c900ea16a4320425f803e01e427687270036097c2e1450781124dbc0cb425f8d2e007c03c84ed0112006c21b85ad029a0754083819701f6184c12f8a9f1b9e42240db81bb11ea13cc7a4938d0842223c6e3850726f513b63b0873509da1a5c03c858b0b0a4ab43aa8dc31ee258ba276c73500361d8430985690d2e007c03c871714ee1b9c3ff87cf255a12fc2aa8fd7032a162427684568aab1d5438b91e10ad216349a68555004215642ae8557089e065c0c6870b24de) (q (ReplayFast.packedGroup 6 0xe3495c85c10bc61d041f181471c6e466c36980ad09ce307a1dfc463008a3d241c683bf02d24dec47591070c4628e2341c40f1c6118de231849d808a3d240758c93071a0efc24e81931206514a24ec0451e92006c31b446388c638c43ee8e2d101e11960268d32889f136426e816f090238ca026c04d005a1004206840f1c5638d4635826b0e821fac7bf8e231c6e042c6dd80cd08ca0aec3418581033a1e3c6718733086e113c24e806d1c5d203e2318e31005a103c63581590fd51f7623184ab87ea38c2231c02d08c612ac71583d508e112ae231802d07aa011494a81bf095212ac7f7847927e61a6471a87190bf2542c09e89b68ec705647a244e590b63602231c56908c638ac3aa874d08e30fbc71644638ad2118c07f810f08a21354238816302b236ec27284750e8a3d2c7c086990d2656b2272cd33005a38b426f83fb1c6a0994135869905623d7c7198f4d0afa291a238c02d08e1118e01684631e8a11c663583fd1c5a11d445e446389ae1abc35b84bf220251ec2fe41b1805a05342388dbb08c631aca9381b103c211c46dd84e50b1638c23a4c717040913962728e2b029a00b463c8729881e31aa272c463080a31aa238c15518d6118e0a6802d0fd510ee00d812086eb147c84f40b9814238ba016c4711c6202a4207840107ea10346358e2b1c5a38d406c80cf01ae0e343a08e2319c636ec0b78e370d06160426c82bb005a38cc1ba81a10fea10ec272804d1a6500b62388e31081e31ac06c8e2307ea38b42068e35080238ac3a08e370576119406b8dbb0b02033c6718067017200b4699804d02a206743b1437588e238c42008e2b081e31ac01d83f51c5a0e34969926f01ae36ec2c080a902de103471a87410b1a0dd4714874b015d10ee2388e3108c6019c05c849d0e9210dc21d851f1eaa38ba1bac0a5014e49bc969837488e311c471b80db18d6102420983fd1c5638d43a08e2c88e311c471580db0d231024635447181b631ac23885c587fa38b2238ce4b01520e347c08f4b01c2388c15d864501b631ac06a8ce30052019c06f8dbb02aa11c40168d330b8a11ac717844b1e8648dc2a985a1095217dc30b908e8b8b067405c8fba88e3036c63580df1b7605540708e230576012c06a8ce300ce02e4719857d08e206843b143d98b260224821848911b1075e044905507b2108c86181a50c7e1acc35a86ad05124f740eb8e910561156e8298b9889ef05f414789c28893086c02444218482203a1ecc17b099e4f72015c02b00250ec60b490c125920e3cae742cd8bee17ec2419108850b0ac415580830ab5074e0e982cd07b1074e96084492075073ea6d959d1a5107364ed88e28387006c4d74169a2a6073c0e6854701d6074c04481690b8e0ec4a81938d212e0d447fd8c4682d307342a380eb03a64b04afe8d290386499c64985c5076209ac9bd828b02d1070e96082c7039a151c0758d292bfa073c0e9808902fa05dca3f84c70a66070c3118b24839f07342a386af22a6086c96082c7039e05dc0eb841b2a81075e964906f0a69073e8a981cd0a8e03ac3569129043617141d8937b05164b04694826b2bfa074c0b4c1b7003609a40b4892c839b07340e781d301f6040c9408b9883a7074c2cd91290b8e1c449bd41d3876210820e7c1cd01121c5c2c5869120920a2463441cd839e055c0e9808903ae115c86083b101f6171c9c888892bf60a147e481cd2582412c23d83b503aa274497c41d7839e13dc0eb86230fb9075e0e7872902c6075a394c165039d075e0e781d5295613dc0e9808911f61ca40eb92c12bfa094c14983b925962c9247dc1cf0fbb03ec49741d7803e073c27b81cd029a022421b872927224b0416387dd04a6522c4db938503ae323419c8cfc83af4e5419c81d68e5303ec2e344f78762167489041d799ea174467141cf924a073c01280230032162cafd41cf803624942c5821b039e00840448925111243041da87172ba6522c38d926f02f208ec2d188fa839f022422b89251112073c20d90c1076a1bea0e7c1d7039e1ca42c4931b0256171c27b492592c24adc4e489cd0e26276421a8925173127660448025004600641d895fb24660a4a4e6c9610e3e258495b89c90c46536c4e649c9a592037c4e449cd93a24adc4e6843493a3188c49749cda56e133c98d92b11df606d407686d3218253d435c85bb258124d62be82f4925b151c07580890a0e1bec496817d1269272625892c8868728441a149c5a63232724e1d07121d526ee20a949d1142251a4dcc287055926de00d8ae88f4718d43d182d929f91d8674587609327112c3cd8e1b27ce425216bc67105ae01d481e432f93260cba4dac2f921e5268600d8076933f01047a284511cd23dc407d810b077a324c8914235921624545c2891083ef08d40fb90f2932b005ca004993881e0ff4772498f8a3e15b24c6c13d06f1262e372811924bd2626915801e8beb19144ac43438b3644a403d828f0ff65274b1d925724de40bc6b7946b0bea3cbc2ec42fd8b3628441478f990686525c17e4987897e1b4c3aa83b32c5253c240dc5990c321b44747469d803e484405146958f8624722cfc33d0d390c7618e83488a830a3c6a141f183e246642cf8433085a0e243d480b308fe011c2a086a11f820a8440d94c72491167e8cc81f10b3e1a84843939d0b7e170402392570036) (ReplayFast.packedGroup 6 0xd6ea858b0a849755941ad41818ad255ba080c01b0762040421d8181049601ec38c8089010202dc8e3801f135d0f66aad94b684970bac080843b010e092c04483d907620aac92c801b0306371c1d791408763040421d80870496060c044818105160a1c9bd85f125a20ebc00d9118849714ec35b94270de904061758101083e371c15882ab010e0a2c9bd41018762108c1ec942b083e106c2988021002a0c1ca24932706b23a6c63882870102129c15893590e2a1c740c2843d293e4c94370813f01c616ec0808261049647da21ec71d060e4c9c00a802128921c540c281dd256203fc99286e10b76535a1d8c3d9083e106c2988547036a31c4960903b1f22010c143937b0be2040c1d843d987b2476429a84cd0876021c3da443b8302115c34589b90be10f6603d801b10ad0efe0be864929a6488413d841506c7545c1ac43418c920f6219cc01b14e50b0e0b484488567086c17e42258b3652741098225288e10ac9bd42798682075690c81d504f2042c46b807884f314744884275827a3b720eac1d504ea012490c87550766147448890e30426281a13acae715be31dc1d08279135907ee07591c083ab09d456f81d5135a01c42b48761243107564d681d503f62bd213cc10b0eaa4b8a13ad4a9135a042c971422fa2ca022c8c2949283f704f481087ff0fbe1f3c35e807703f62b7c0e3856683f704f481088050f8a1af403b94a9157647f48a68ae683ab1c5c56a87130a2e2bca0e5c715122106c601e80eb0326046a0b8c35d06c205c20d1c91306f24ad41ae817191fa200c47f400591d204f481087fd1e621ffc3ef87cf003e01dc47f82ff02e20014805890b291648bc48641718b26165c0b6c90b29162432002c20111fe007c17f813d204220143e287ff0fbe0c4c03b816d06ba0d8c1a9827b282e244446d890d0ca60b0c0fd88371a5e00120b6c13d20421ff479886bd00ee381c4c689110ca6236c48640efab2a18bc1ae8e5311fd039e35f87850ba9030600d8aa2817326dc58380b881770084ab040b9a81e3aa2039cb071b9101361a793048063515c2b6402f8a3e10d2016c015060e35bc04540298a3e3d0a001c00301de03b4011802f1c5a00b47158401080e00a2001c02f1c5a00b47158003080210247188c6b006e006c091875509ae130c3a6402f805a0fbc715402d805a38b400180311c6239a467181470af206c41fe83fb18d638d43b18f7f04ca34cc6dd8e01033a00bc117403182da00b60228003005a00c40398c6b20c609d40ac8d330172013471840b980e631ac1c68045005a418c0ac8031000609d40a3874d0b0a370a039c07319c606c42078e31087610dc19c4073800639a47188729000639a47188045006200b4831827502b21192018c38d008a000c0a3802d004200c46718fb921f639a40398c6b20c63dfcaaf858d0786522c97d4073800639a43414031871a03a469980eb1b02068c07780ed01ca051c2bc81b1089e04b47f68767039636ec7bf8c6b081e104c014ce311c6a11d43fa4003805238ac0b880291c561a440018ce30326360401e8147005a00c423a906302b234cc45280e70af2113471785851c66148426e84690a9d00c601484711c5500a60018ce3032a36ec0c98d81007a051c016802908a201cc38e85c518d6267c13587631c4612b469980c908ee039c3c58e32805338c40b6800319c6065401e8147005a0e343418c6b0b1a418c97d810b01f6240c7a44003800631ac34180b91b76000c63580311c5601140a3802d00521714039c4750e363deca5584ac805300a405d843700e6161439f8e330ed21e2205cc00318d600c47158147031e36040608d332126136499b80b90176012c2bc85871e8638cc71783fd0abe38b4159847518d103060d881a30172161c71992ef0ea23f749fe851f0a423d0c71740b98e5238c2001c0b9000638c40188e2b005a01bc0e28197018205b61fa8e2c8183011424e810b20c5000e0a380311c5603042bc81b10ec63d147bf8d33021636ec97587671fda000c716838d093a113c2724003806238ac3b18d330362051c2bc80c11efe36ec97587671fda067426f812d000608ba060c0c1017a38c46dd81d51e8900c601880bb017a31ac05ccf7f1b7500c61d080311a661024635827902b21d549ec884709ad00c601881470af206c41df84d909be13747168e330172063c6dd92eb0eca1cec0398437087a424471740b99b0200c405c80730e7241cc0b640b9887a02e21dfc031077e1cfc1f7875b00e638b47188437087711d40a3802d11490efe0a3857903623df43b4885b25d636040c78dba84f303a401b81590875051e0a3846304f1051e38c81471c560fbc7168691028e38ac3a28171880238c20a3c4630742051c71683bf164a1c4c0b88e3309b60ff41fa83fb18d638d47bf8dbb242a188c38c857d178a2e5c5e38b85179d0efe0a38e2d077e0ff463543bf828e0114016906302b213cc0b8c1471c5a12ac231801b005a3d7c38c925e828f01142318f490c6e36040a3827501ca03b40748d3302e216643f194a3257105c60d1838d0362223c1f192fb1c5e1364719885b0a421d447ee817084eb006ca36414788c601147a4838d005a0efc07d87eb18d6051c7b085bb1c6a4ae47c08475082238c20a3c02d01f61fac23180451e92051c2dc8274828f03bc07680451e92))) (q (ReplayFast.packedGroup 6 0x1c5c6ee405f8036147402f47278e3a1a6e00d85668d2b408440287fd0e5a3cc446941a98e3a06a2348c01b00ad1a1e7cc826307111a0e25f94f08cc31984467467b808e1582332c59b0c7a248c2f289c486c705f41b1464d80ee04f4805463780362a9a317c2f517fd1826010955f20d9181600d89808bc705e42b582bf24ae203431e45d5a1aa0cf431180c48693006c1a445c5803623fa2afc2410dcd153e308855f22490d0e2a78342864f500c0244235864e08d22e1c4850061119638d846482e305c4ac540bb802a02ea2cfc5a10fb503e635780f88af30cec39343d184160f422bbc0210aed159e13c8af2869b06e41a64311899258f207cc0f9062114c617f822520d11396310910d04362d4c8f382eb2ba6502cac3444984824082221cb1906c2300a1d3c59b293a28449dd891d288d04662cb900880af015c568811900ee112456a853113fe13942b34119934a0464060805715a2112456a8531152a125425483a70af2110c56783bd0c2250a22bcd25f023327fc02b8ad10ace27fc2248ad50a622a5424a8611075204642bc928d040234dc238457993fe0b6c9e08a80823315e408c8ad68af327fc03e8531152a0ea42248ad50c2216b402b8ad10b421c4c2bc8a811876161eab288028af32b64298844909522b5454a849513fe015c5688a6d0d920d843b68645274a19341bb867b1db514c62248ad500ae2b444ff85312916184456745318a6215e456c844915aa015c56889ff134a2a040b48acf0682034c03b457995b2112456a89ff0af201dc4d2816906822b3a2bcc44913fe26941b48a808acf522c56744498e32497c38c8449159e1c5405689a488931c6456b805715a219644d2444380ae2b44a4589fe80af015c540844315ae1c643058ad4888727fc304813d0c0a2b5414791e7159d015e2e4844315b2015c56b90e90ffa3cc42248a6d208243f4322853d08e227fc00f828f295a4e3c3fd8acf040a1acc03c80711a6208b2224c5c900ae110c56b90e90ffe1f7c56c856700ee11244ac864508e227fc17f828f295a1fec6b78acf0d661ab46d18201055e26940bc80832a25159e2cb86530c5e0de413d8e3d08e1015e2218ad90b921c6456a85670e864494536847108920bfc03b922f0fbe1fbc1bf80568acf110c56c871915aa159c2af8ace8acf205c39688130fbe110c56c871915aa192c2e489ff0ace01dc2cb862f2386015a2b3d28113fd157e2c8864b1026205440b87cf0f961cb48f9882507da1a1a224c9ff06ba200c540444388861c5456a4443950227fc2248acf08862a542b389ff06de080487f8797100a44ec2af44438b2212541d4946f279e1f543e786450c8e1eac3f780770d1a0a3c16d863f278210540378442889315e454a84490abd15e64ff854f0acf01dc389869d15ad157e3898ad68a9f05a434a444993fe10dc22444e5952a13943248ad90a631c4c273cad713162692272c593279d0b9617289b88957011401e869b0561129ea289522893b089417e447180362a02234cfe7055d119638980ae8843192c304922280af015c34442359bde379c1f98c6483972b2c0e58abc81fb03f4a8f41cb88d22a6a0d1cd7b009105c60158f6e82db006c077412793ae423a077c12701de08d2093c16d1216017e02f800481df1c4c002c005034600140b8890d0c3e072c4888421121212640778915024e242cb00936901da240a0b8c1cb122210844848499000a03bc48a85c902e2049c485844f8c4643544c3417182e2108638d800592260014485844f08c903be9f280ef084205b648081cb122211c40b688e888e3522c4744421846a1c6c9f2423592260014227890a8397072c28b871d1211072e38c891281df03bc48541a38e3605c67b68908824f05c4483871b1212150ca09890d0b5a1b4c0938d61242905c636985ad0de219f445b83a1046a243430890df00ee168495c88ed024e54e447f41278b5a12fc378867d0ad2135ca0c83a10c2208d486f890d00ee32ec93788fe81df001438d891280bf00143898912800b1b9400288e900be2444af786e501dd017e093891500be23a43e188fe80bf1b9400f807100be2402093c6e5024d017e02f8915024f23a4077c17111fd017e489805f1426243202fc91300be241c47f88d111d205f490984f7003d017e38b8909092e244c307805f024e23fc9d288e880bf191433280770b26017a002c91301de24340028915024f1c5c00f89090a36493447f899111a10016002891281df01dc2c98913003e44ec3ff87fd0fbe3cc409389150ca603ba093c0770b2604f435f8f3d040223a40e5812721c2028a0b8c91302e2108448081a308e224320d1c28f12262c5c9ae89110c8a183c0d144719426244a210c07100f609044ac8421120e408432285430ffa4e944848f31121a1c74892891082db2434238816d0e262452238c4371226284c224890a82db05b4238835d02e20d8403b88ff11fa580c2cf82ff0fde1fb4395890c82db182c308816c88e3125421b867d2a22243430f948b12160ea486f80770b42234438d84a91e0e386c9f388ff051e527427b93bb214111a6803807688cb012410d88e8889f14142e194a9120911360c188dc887b29ec27c8a7c861f0c3c8654113822625da21dc01b2b250ec698a85c0843b0bfc10e41019d420ff463f402b8036040438e802b12fd) (q (ReplayFast.packedGroup 6 0x4dec487871104910a0e08a810303620f749bd41db82860b9a0e1c01b094d050e089828f2a0e1c4c38b86d9007a12fc0e1828306de15ac7b9804324ae0434aad934d0e0e050cabc41c382260a3c0e18d6f06ae1ad4a8d41c38226070c93987170e2a12a43899507142241fc313803d02160d240ed86b5087252741c78f552a75076e0e18113097e22848cd4143851e462c6b78357060e0dc40a141c38db212fc08983291ee6070c866909d2771070e089828f097e135c6a581db211e1ad40b0c38f2939044e38980c7807a007c36c803d097e070c0858113018e49cc08a89b31ee62662089c1c30e2a042c38b86d9007a12fc1a48161256e078c1f087d90f0e044c7eb8f7f1a9a054c64343e18112115c86083af086905860e183e1087e1c5438b86d9097e480c254854720764b04081890f031a0ebc1a88160887f1c5438b86d9097e0f8485e90cf09d50f860e1871502161c5c36c803d097e0f843ec86d90f0e006c1a48dd10226072456b43e1821600f425f80891c92115a1eed035056101ce1bb807287af01e44d7432180362b82125c025049316a414683d681234dec937942680b3189c048403d807a06fc25f80430dc201647b9824b049204a48d44249807a086402c82490ea90bde12d82ac827f0164413936b097e4d7c392403d8eaa04fc01e81bf1c364eb209fc03d02761d541db82f6807b06fc02c824b0dc212fc09f8321002e006401e82b12ba6482c2d583dd26be0f8419a82e92ac90f7619080170032092c0df803d2ba6482c2d582b1055e0a1c01b8045027e1b84abc954920b21c842ed8269272d0aeea0e8fbd056e0aec69d4321827e1d5417bc0590dc212fc2789471071a4bec124c4bf20fa26f42a68248827f06fc02c86e1097e04fc3aa804510220f049bd8fe72722006c0a042a1a956046c02184aa837f3a2c02c84bf29ee41f42ce85a313a5044e9dc81131d850506124811a812341fc04840598eaa06fc02c8301060605049bd838d26d61d741d7843f05ee092c37084bf054206c44df84eb09e2358438a83dc854306fc02c8301060605049bd83af071a4dac3ae843f0dc235842c441bf80b20c04181814126f60e349b5875d075e10fc17b86e1097e13ac2ca8d610ab21c7403e84ad180d050602c814106060bfc17b824b097e06fc99e86a72112046c2aa8562837f1b8425f805906020c0c9bd838d09e20c840df824b05fe0a849b584550b1216ec83145898952301a22ac6e1097e0164180830326f60e342788321037e0a84254936b05d2418c60341bf8602092c17f933b06060a8437084bf1b8e0bac1c682ad09e2395ca3f832104ca06fc60342a1897e060202cc30105fe092c02c41419d1612fc0a087550b1241341c692d282830c049d682a105fe092c0ee8455032a19fc0588141036646244a1832a8cff0784a7a85bb814e1caa22ac301275a077417f824b0dc212fc22a42a186060c04150937a88ab574c4d98efc85430c0c3708755075e10fc6b0424b9d16092c181830105424c2c3aa42a18036092c35a830106063a2c24682ff0dc212fc31d864105124dec33f843f071a4d6c6b0904d09e2046c242814121ca01f42a9910f0d6a18ec32090e5054211522a9c5532545115624287030a7a191417f85bb210a016c07182650dde0bfc5458241218a115233fc24b06024eb4745824b0606006c25f90a88b771a4c254448d8e0a4decaad94b7075e4e321ebc63d268619021dcc75d299e418a141d4e50cb61c7a125c6e1003641f42d485a70506092c9bd811513350a0e83e813f0b3d092e25f8d6f051e438c07581b1121e0aba124c3d7027e1b849df85a30492096c2dd42498dc2008c00a80210bd60f5c12583b9049216240ee424b827e0c0c370937084930ee41eb813f0dc24efc2d180150036008c26585d9004217ac24080eb06060924734875d0b76098c86a94f70ac20a0c9f3879d01020a94350824b11fe18246768a890cfe104c0a88c3484931b840118015004217ac0e0813f277e12042d183d707720c0c08f870f0492123438e871526cd092630e84cb00424f4c9f382ad05060b44124470f802a008c265813f0dc24efc2d185d9004217ac181870f0e763de439c473b802a008c2d1922b07811ce63708023002a00842f581c1027e4efc24083b527a61e5486a82ad04c21c1c74d80e30b0a1c7a1ebc3b90036047c1eb87950e72099c3ae958e8e730c0c00d811f07ae04fc37093bf0996008c00a80210bd6120411f833503823de4139954112fd18264b286088b77132c181935f10d10ee6010802321c63e4c83683b92256168a1dcc01500420ee42dd8a2c8e6739fc75083831b991cae8c482ac8e53155c00946958dba45b22b7d1350ade2f7a15ac2b528324542304cc4502aa34b2269c95b0d52134a2d2c4c71e5d022e155808a864f1f4c9188ca0855352bc27942758c124f9a117c3e304fe009415441a984c6096c350405f83521c5c282805e8223042c4d8405f80be110408883270d7a01dc1178ab504ea0e8445b84d7021627ec261956b133508be02f8441003e044403b8449100a1cb40d4813d0e3a08bc55d86950c9240944ce43278882017c0888abe845f54040858569076a043c45b822e8353006c559405f9bba1ca44a68939027a017c1938043255a084c2d2854b035204dc8108eed2c05017e02f89c08e53) (ReplayFast.packedGroup 6 0x84629a842b0e32041c38083dd051a06947ab8469055d053e095817700da019c03586af0d6e14cc6748d0f051a1bd4439814f020e51920a7c06d00ce331c27094df1a0d009e09581770e3201b4033806b004e1acc297853319d2343c54b863b0512341caa589691a1a053c98b81e1198e337c2708ff4829f019c036834719ed009e0958719029e041c013414f82f605dc15f814f26f60f7414681a526320cda0a7c17b057e05dc012823d0bdd009e0bd8177050604ac42c81e10c0a053c764804306e2084401386630856170a0a7c06d00ce13f405b8429198e337c617814f10390dc6aff8ec885071c6409580b90982042c389843902ee05ec1b884630a6a10ac214846b022e0a0a235c0b908c610e40bd80a7098214d42158719022a009c15f828d055e40f4234c6d1121d0a0e05b811505060afc98c4463887205ec2608a71006212140d281150cc50dc60bb84c100da019c035837119d231ec16790e721ca00c42408ce50bce02d441186d128fd10e60cb8e95036a1eb21b8c3b906dd0a1600d884082571c4c09541fd9ade0a3c183835706e203f2095c7190326022409581fd05ce0a14238806d00ce11a43d2846a85cf01a403688bf116a221c1f0878301721e944178896850b064c09581fd00fa020c044806900da01ac14288ab05ce22e421f8d6d0a9210e43f242e79ade0be402b428580d201ac1258d6f128e0a3c35a83071c0648a46c783570d2e1fdc6ba857f1b21092e036846310fe415c44141fd80d201b445d88cd116221ec67085430f7e1f043e3881921fa21bc17f90ad06b235bc1ae82a528964fa49f188228257064c044848d03fa092c44288cd092604ac1ae836110de42b443d412b811207f403e808300d201b40358db11b1e369415282a305a20a14095847d038202da142c2e726ae0a12125c0830112092c04484a7092e21c2253c06900da01ac6d88d8f05463cac6cb8db70d02367c3768db483fb380c0fe9322849713dc0958af114a614f404884cd234e49dc432806d00d6092c44188670d920d84897424b8f06092c3d2911510d912360c98083011201b403588bb117e123423884f70256294c45c852d0c9235b48d387c710d6205c820448d8a76133c266809108e111ae3bc887088d321d43dc806900da338443e446380d201b4033877904961e9498688ae88ab01a40368067119a22d444b87790f423e1a21fc069110222e445d88bf1ca222aa21cc7c111361d5c05c80c087c301a40368067119a22d445487790f4240aa1ebc3d700da019c3bc824b0f4a1ee444f43d780d222c4437901711450ee6150817d05cd0dbe036806b117222ec45f8d6d0f8e205c945847110d605f436a82ff10c10bbe15082e790f60aee43c824b10f90a860368885110e220c82b887f02fa21c2125c06d00ce01ac6d987788427006c43142098a2e16b400f820905ba01e4038821309ae386c9f3824b08e1082628b8208849709243ce93bb1a6d092614791fb128e203431f4213898a1304261824b022a4dea104c01b13fd076e00d8a7a83930a14021870082870be43d14113871a423a039c03d0072006c1eb4039817200e408a810b022600f408b8143039201cc5218377069231fc47f91f102aa3f5c6e44073869224ac1bb8b0718fe47c40aa8fd700e5072625f84d7020600e408a810b022600f4048838d253a1ac42ee4161857e058404841c381120a4c86041439efe418c067819681731d54085803d097e1b4ca78838d0206045c01c811526f602444878fe72722049c9f1844e8073042c01e84bf26220454081819300721b4c3aa84f1071a4dec48784688073045c0818115007a02e401c8e4d28b6050c00f8a8a8287045436e810b22da49ba01cc0390ea902f60708292807300e408a810b007a4c440a180bd0c4e1fa40e1888f071a3d2c96483c0838713cc3e98585217902f605e8039031e064c0818115021600f49888113295236741d982090b8e0ee415795850092348c14589b712f225f449b89171131050e05e80b90072064c085803d2622044c0a18d9d0562084c10441438ce2189c83f801f2c6902f6085803d069102e601c81130e3e040c08a82bf0072045c0c7810b007a4c440898755237a02e4147828d06124dec2468933149258aa05cc10b007a4c440c791bd0206045415f8193097e0ab43209229263245fcaa7880d003a15742a9403985d6040c08b8193022a042c089803d07ba0ab4158937b1cda1c7438c834900724eec6b380b910ae050a05cd37b072a0a3c382842b031a029494a87eb0ca100e608b81930562045408183dd26f60ab401e8e6d0e32042c1508349031e4c4408980bd051e0afc14494110c76514412286930d1e00e4052818d05de02e49f689171602184c04740bd82161c641a4871d1cda0454081937b022e063c0c9931102860d44524950508c602f496a868f007102f600f83490cfa02f40e48d531bae0c540e141c9803e26dc1a485cd0ba207246ea8dcd04ca1a641c68a988393013c1a4867d033e070c8138f351ae20c54132869900da11ac15d41c39242072458e40bd809e351c6788ea31cf63724755819d00ce02f415b846b1f79050e00f945128162c1c52487b71d55044e12481db0216044c01e814303861b6400d84bf022a040c0d8937b121e3c5a124c1db022600f40a181c30db212fc08a90cd0206))))) (q (q (q (ReplayFast.packedGroup 6 0x47638a806d00d6232407cc5970c6502ee0058823004e01ac46080a30e2a230a005c0010ffe006c42a8027003e002c9098027003e0bfc73b84b50f76006c034806d017614f4297852b10a102ee013801f0fbe006c8d0864518ea2172005c027027a007c036806b001639dc915912b0c360884107940b1cea2b1c6c9400b8016186c8a2400b804e007c181813d00da01ac005831f2256186cace8c3f072a39d2005c027027a01ac30d8e628003009c00f855f0d7e017c41187170016000417f8fad004e51e4b00916280171b94829855b042e458a000c027003e157c35f8823000208fc013801f00be157c35f86c1062601b4035800b036e02ec7c48d3d02623882005c06900da019c0358cc91b1a52247c494b51b12362c1f68d8e8003009c00f86db059e000400580b106e612da005c1b7059e0a7c8c48021261e0cd2000c2cf01f2009c00f855f0d7e208c02f831300164a640008f89233e45a2000c00900020274034806d1afe360c10382328017009c00f855f0d7e208c02f86c10626024c04f809b013a01a403680b506e619bc3a5811d1b0604c4690800b09d236b207cc027003e157c35f882300be1b6c07c81ef059e4c4c7ed940b260a0a9405880b5096e334c08ecf89236a45a207cc027003e157c35f8823027a017c036806b038a06dc05d83df1f1239d468f811d0bbe00fc07c92ec817706dc05d82a8838b009c09e806900d6361c1318d9282f7006c42a417780da019c6e0412b80d201b409541658dee4494322935d1045053e14783430cc904ae424875710a102f6013806d00d61dec22440b9803620d2013c027003620b2026c01b1091009e109871b003620d41428027025602e43898719009a053c49e80bc829f1c4c38c804d00d2019c03580a5016605d4664828f086a0e3c0e140bd8256009c05c87130e320134034806700d602f46648cd70a8e0a3c1438f2b1f12576c66c8cd1297a053c1be8d571fae33343978cc30de61384454414f80d2019c8d38ccb236a059495b40bd81721c4c0958093000e019c03580bd069e40ec67591bb03a6339ca7a832319b61e2c66240bd8aae05e4095802701721c4c38c804d017a029c9d993912776070a05ec1790256009c05c80bd21820114afd40bd8e261c64026844b08e63fbc36b80bd258240ec9e0804306a251cc8da8ac7212e469c36886e90dd619ca026c16900da019c035938d08ae33a466983a129620a2c143804d22fa34046898f531a1e1bcc46688cb118a1df42c98611106102e6095806d00ce053c0bb80b9067e33da05cc12b00ce01b40bb806b19d20a2c1478cd3009a34040ba802702f614f438c87130ae615b421f847701720a846868455092e0d84437417b82ee01b4033812b1a1e01ac674828b051e334c02687131a020d440ba814f004e1c640e2817b0e1207641ed918e82f7009c5df82e704960d844354177804e04ac03480671eaa05dc1479251042a2fa48d684330736469c5f5817b19a2333c1f68cd482f71c4c0e44177829e009c0958eef02ea074c0bd81770e2649442198beb039105ee1a6817b0e2608120e9c06700d60cfc673417b886208349e086d50d9e46ea0bbd3c1051e4e3c777847f02ed053e0a7817a838b019c036806b19d244242b98d131a1e1bcc17388cc82f704ac669871900da019c013806b19d20d3c0bc817505160a3c1a8871302f64d0401b8045185e341467b86ed081634420bdc06700da01ac674801902f639341cc88230ce2179c6728075067a33da0bdc06d00ce334c5fd8cdf0126001c0ec81450ada331c3c58d0e829f009c095814f02f61c4c23e81c517d210cc1cd8beb234e065c0e4c0270e320dbc15083d707c107161478c3b11423bba0bdc43127820a3c777817782ea55020a7c06900ce01ac5fd92b719920a3c2184027825601a4033806b004e05f427b8cd3032e3324145828702f62bc40e292b702ee1c4c0a7417782fa334c034806b00ce3324145828702f6006c0be8cd3032e01a4035806719920a2c1438af1038a3fdc9418176838b464408384251ee905ee0be81970e2605a420d841f23224b740a78177036a195405b95cf1f5d05de0be8197263614dc76486b705623f341aa414f817210e2013c027022e2102013c01b0e32009c389812b038a05dc0bd814f151905ee389871900da019c035842320aa075c22b8ce905a625a49c290230a0d053e013871302561c64036806703a621e40bd814f1a2505ee38c80270e2621e402b812b038a359c299841f0e261c640e981c502f6019c43d86491a2e151443986d31b8e26ca0e2c06900ce01ac6698cc908463cac66c8a8d10f2053e324887a804f1c4c38c812b08e2009c0cb887b10e2334c03480670576125c21484af19a9009e0368471029e04ac033817700d633a46598d01004e016c66f402788e21c641c181c502f60a0c095806d00ce053c67b86eb0392009c177414f8e32359c0a783b88393131c036806700d633a467b8cef1fce099c1638c2f053e01b4033806b19d20a2466e828d039208449bd92dd020e0ba439e42118032169c51f85ee839301b4033804526f60e341fe8d06829f009c26386d302f604ac1e9842b029e4b6448784fc829f009c1e9842b0916131c095817b05060722013c02721ce02a40bd82830256053c29a842b0393084411e828d05d2072211ec371055d) (ReplayFast.packedGroup 6 0x24181801b0c1e2b0a18bc2e106d229fa181c00905c20b0c04f42fda74a2b12177c25717210ba6a3980890e3a0f0c93782e9022e084434583dc85d351cc9a683c2858f184416340f98c8a192c07c42e78e3a2d2a170c01b1345090e2d48021052a0c14121949723710b3e00d8ae2858f0d043d942a98552194c3238c1a8577302c4b78c0c8553237c609428985124c641564007800e3faa152c5430549053e508814e854b12e452042a180fa020c40182ff2aca35bc61d8179057d047608e8056850f1924143428d81422a5c2d0864e850f1f8440a9196850b18849a3801b00aa0bf41d38388850726fc26b42818e3a0822131c01b1356266c34e89a8849701fc919819684870c1487840fd851e07f415793c105d2086407e41fd80fa020c07ec1fd02f205d407e423380362a0a113c01b14f1089638b82dc843f006c5614217924e0e22099c66703b204cc9814215836646ea109c01b0081015602094ab09c9010631080550c421c54020932729162d4c8f382eb04360a1c15882130bda087a109c477285e39a202ac6b52245010610980550c424d1c17f88e50b3216745a982eb04360ac402087b525ee36f202ac2130e2a18849a3948b16a60bac948821b0d661ab42ce82ab05624bdc143804109ea357402a42138e3252ac02f89ae842300ac0b88857212e106499390191c4d08363fe8f310ffe1f7c4d489b1245e26aa103cf5d2afe44440ef823b06d60d520f8c59b051e378c14041d980362ada09fce0b034504ce1d1866c82230cfc09940e78c3e4352066c64b0de2180c2c883130222039c8c984211b46256440289830f8a1cb48078825243e1184066813e83a7150ca0941c9847e413c98b942c838b282cb0189f6836f006c22085992916186c5e1936d239e27d20d6c55f022206b402f86c1003627ec3e18a7c8223090481081ad2b3e006c0d68241204204442a541ad8482157c35f9021035a00f40db871714c206b40db87170482408400d803d151a26444cb41b7835a00f41209021036e145c52a41b78abe1afc0db85170a3a23c44af41b791f206b616e8717036e090481081ad0aaa572a0dbc241003643a20d6c24120422e6a0bdcf730ed504c60988c6c8003000423741778002201a0b2c001146d04fe00081ac82630004391412d80021d1a095c5e50ce225a423c879b0cbd047624c929281f34d744db40bd8da6132427840bb840a527a05cc3a90bfd028e00d8ac4813f006c4fe409d8e36015a04dc7292681024e74383671d9901b600d8acc80d70e54225923700d601140898add1f061ea2035c44b270d01a606e904a804f3b442e78ebc80171b54938400980362b2a003d0811ff90006013800b0ffe00042248007107a1c5c28b8838800f002438b80068013009c00587ff0002157c3608449115200f40514007804e000400587ff0a2e14442af86bf10461b0447880c1027e226a000c00b0ffe009c00080070d86185437340018002001e00d883e80030a140058813000201a41b0904121fa1914003806b295a02e2003c00b0f321e44000862901260024003809f0136027432b87e70efe3fb4807878d20ca0c5c26e812d02a20b841c3406b804e002c3ff913b02f501a6013800b0ffe1b0c37380690c1a208a034c285000201a4466801b2a0e281a034c001050a2c5c38a883c8017006c420806b00162124013807901721eec034400b8172002c00080270f861124432406b8a22009a005c01b106a0a1400587fd1e62009c00d806b00ae20b401c8501109901ae000828f004e1b94039871d0e2e21342b388650d8205941ae8361100620fa034c00100d201b401c84f7109a449c4284067883a06ac31d404d893a41a2005c00b01721eec0268067003604aa033c00100f60a12026c01b1085002e00580b900da01a43dd804d0eae10dc0338001004e01240c388ad09ee21da033c43700361eec000885502560894420400b8f3e05dc02640018002009c00f813d00d201b44d0877d0fc21f9440087a70f8211242af906700be0e843aa800b0e2e225c3ab8515116627a4414400b804e0134286869080030004460800b1076006c0b489aa8017009c00088c10092086c41d40018002009c00f806900da019c00587e10fca20043d587c10892157c46286a50d7e017c41180bb110e01ac79b88cd116a1de42e988be8177009ca5480a38a22225a005c001004e007c0058823014602f463a84911189028e000800b1046028c05d817b00d7009c00f86df027a01b4033806b0b32476c30b8243023a0bfc07c88611cea34441528792823b009c09e806d00d63f6c73a8d931f4607c207cc5990c2e0ec48d991db004e007c36f813d00da01ac17f8e771022202c113958b03de39d205dc0a3004e007c000800b104601a4036806b118622144668049089218cc3ff86a90f763cdc43d88b105fe39dc113885e8147009c00f80010016208c36f806900da028c46188cd0b3211243ff87bb10f60bfc73b80bb11621d5c6df88912c02228a05dc027098e55c445184fb1121028e013801f0002002c411806d00d602ec2c786a30abe1ffc3dd80f90146191431840f980d201b44628877005622b43ab8dbf111a482c44e40bb80da01ac31940a39312009a005c06d00d603e2000c0bb0016208c00087ff0fbe1e7c013806b023a028c41d871711721e0c41981691105)) (q (ReplayFast.packedGroup 6 0x6b43ff87cf0036005403b824120ce0e8403d88b7044901ee03881ad0ffe1f3c00d80150c9a08043ef807702f2164c1209067074249b4402872d00f600ac13c82c9136101ee00d8071035a1ffc3e780150c9a08043ef807702f2164c1209067074249b44cd4015803605e400a807b0e3a196c559407b80e200540bc82eb01f61c5403d828f238e46fc9e08d43010205fc3b7866a80f7006c07d899a802b006c07d8071133609e40d688050e5a1ffc3e7824102f20a3c17f91c7237e0d6403d87c30ad6150479780150bb240f42c785b304020aac16d91830cd226c207dc07102f203ec4ab836881f705e403887af00361b940b9869b0e3a0c7c0eb80fb0a35075e17592c10fa2190c6e3417382f201c43d781ad100a1cb43ff87cf048205cc410822482e719f40bc80890dca1c7c0b9820125820c6427e82db23061a34322848903ae358c8248c69032e01140fd4173811216cc2db858f07420a24860831908b2019c634901f04321c140b9819685df14d400442b99d2a00220bcc01b0e62006c4bf89f50b5a028c0bc897105de482c2d482b882f3006c0bc850513f505e600d897f13ea1c5c8b5817900110bbe00d89fb003614044ff4179941605e4181902112fe05e418189f50b5a1ffc3e782ef074242dc50184d50206045438580a28607183c38e8a0682f325fc4fa820913fe004c12081ad05fe451c2a188f706ba14944fd8355096a1b840bc81152a250bbe4fa85ad0eaa27ec47b82ff01450ba6450949c85cf41c44a38d6f1eaa51520fec1fd1a6d0b8e1db934c85c3006c55542dd89aa573a140ceb31d5e14846cc422d82ce4f82115cc4f0a42327a10fc811211d084e044828f1a6e4f041b4856b04320b8c937863483471f7c3e785930616419a09ec377026602ac0578b030a7e3962024c803051e161c3fb8f588023004400d80a30092086c4bf413784360042083c7f308ea48ea024c10b0091039e08193ea8093028c00f804907660eec9a680a3002216f4a2f404981461d5400f838900921b941a4801104ca17f2024d2752c2d004600f80a30092166c0d1801102d21cd2008c0110145034e38e82dc81731c5421d40a3803614440518a690dca024c07380d3014601c41de8349044a08241b080b9151e3a7c10292450e3a09e425684951d61039e05187310146007c0498079020e03ec15f861300e2034c81087fd1e62238482080b90c8a31dc0d287fb150a10f4184962c81a7028c1129260814701e4085809300e2028c4fb80a3012601c403c8039026d028e04986130146034c81087ff0f9e2014396879f04120ea4a02858f003e1c7421381d48147028c04940d38a9601e401c8a0a81471c5c104409d80861582049c01b1402006c4d380930072042c4e04093803656da036c2a12781002600d806d1562002427f809c80db00240368ac306ca0024077871b0a32015a036c01b014629ac004806d01ce2b12036c0090e322b24049871300da164430180d304560dfc49440d3814629ac004871915920cf4389806d0a9e002436a80d28127028c53580090e322b2419e86d50e2601b40498ac50d8a180c32586890fe21fb43e58f310be63f3c11580d386ba436c53f409380121c64564871300da08fc30f80930c8a19249e680768127002438c8ac90e36015c30f833d0c2212640498ed48147006c4fe801b14fe028c00d8ac900121c4c03683610d920c4c0698a93027a1c6c1478057092e084c35a87fb293a191420a90410966204c16d879f055a01bc2224213851e0d4c879820505b208b209ec01b01a62a4c0518ac900121c4c03680770b2619249e740d380360b84051831300121c4c044871b00ae084c35a8307043e001409e80390df6034c61d87fb051219e210fc213060a0c1c17080a300362b24004871300da0c4c0838611068201dc382824884270b8404480a300362b2418980090e2601b4308834100ee18d417193c0827b140c55840ad8c9201da051c7190011027e1508d368013002403687150279002605680a30012027c00f86f105c2084c00d8a1114fd084e1708ac302862d1a056c0a30de204f417080ad14a1028e004809f050204f204fc01b14fe04f4173809f0c52084c05141c781120b9417f868b123640ec1ee817506d65202051c2ff001206b43fe8f310ffe1f7c04f922f0146087c04f8009035a1ffc3ef87cf04821af409e82e10cb2071c174943b00362a4a174c01b15410b9e04f8629027a0b848db8a1c813f027c004813d05c20c0c177803905ce2eec38e850117c10b9e17082ef060604f417382e916920c7e3d7882085d3006c38e895705fe08449c6948d075e0ba2173c2e105de00e4173831f00be0022173c13d0cfa0b9c1778009035a1ffc3e78517001204f4170865916de51bc5f142ef85c204f4177801b0646255c03b4323803629fa18bc35d0be90bbe1818009035a1ffc120831706460c7c1778b7086472cbc12b8b36863f04f41e582e0862f04f41708bed07962d1a181c00905860b8217eca11008104f600482e1013e0b0c04f800905fa007c0d687ff0fbe1f3c09e82e1003601dc1818ac30402164c83391b1074249b454943038c9a2b0a17ec01b15920c7c004832320421ff479883030036027c18b8a6b256a1d0c32282fd14fd0c5e04f801b062d0c8e00d806d13fa006c17080fd14fd0c0e181821e863f) (q (ReplayFast.packedGroup 6 0x5fc0d9871d0e2a4cba0bfc71d0212006c0bf836d03524f0402a806d02da139c287808080db01b419d817e835305fc38e836d0212006c150805524bd05fe03681090e3a06cc38a837d040a0b64168903b055620240d4406d80da050e00d80cc80db01b4084c01b003d01b603682d105ca40ec77e406d82fe1c740d981b700da0784068871527820ab41a5801b05fa01540df814280db464438a820500da1c740bf81090e2a0bf48c8820505fe06fc0db80550287050c1de8eb1038b103c64041bf92ae084496441b783661c740d1c1630ff105fe38e81b301be07840b1817f05aa1a6413b417f83661c7406f81df02fe1c540f0810905fa42fc2f88fef03460154147863e8347037c1ea83bd0bf905fe0d9871d01be077c38a8cb309a240ec404408980aa007a03dc02507b1015601c805501120334015856d10ae4e3434583dd00f5015606680d3007205fc0d289a100aa00442c981b701ce2684004813f0976105c1e482f3034506de260817d050505fe0668055134200442c981b700720bfc0bf813f034700244d081a300be034c3df87c10d8e105c3e388190df2397c31941b78072039a0d6d0dd00110046008832081f3004407c41a5802215ba0d1c0110395061e00889b682f300441d64173802250e20a1c01116cd04fe0088bc0826f0044583410d802241d207dc0111411039e0088abc81a7004454d40cd80222a2a056c01114e902060088aac80f300445c1405f80222bda00fc011135d00560088af7015a159a008c01100f2006c00a89a712fe266c09b81bf0566017a008c07900360054008801f14022a0c040820b04323cb403d84d6813f4c6c004409385520aea03bc4c10011007e03c88f5002301e400d801f0022016601c89f48023016403c8011003601dc161813f0b3606dc10780e72c2e1a1c10b85fc80ef024c00fc05900f200440518077098a130c00f959d027d01de02c80790022028c00d801509ae280403c801100b2028c00d813f013e039a02cc07900220334260805901a601dc17f894524161c7491640778036005403b8a8281a7033403b80790022006c00a95251505016603b8079019a004400d80150dca2a0c17f888b1ff204340858325239a477436f805880ef1b9416194ab01a601e400881ad100a1cb4120801b03aa071403b40d3819a01e4161801b002254944fa40cd80f2004400d80cd058604fc10782211e5a034c07d89f505fe1ae207dc0cd058601e400881ad0ffa3cc43ff87df00361ac436d86df140627d4505922f1409034e7058078819b002400a8079002206b400d8a01150600e417f8ab511ee03340b59213059d033603c8011035a1ffc00a801b15060bfc5008039156a23dc25d87bb0a0214a4567871716f6105c60b40a387960da203cc0790a11027e14a936480f3006c03c82c30e61024e00a823280f30054049401f8036280400ac0d302f201e400a81870146027c0d688050e5a1ffc3cf87cf0482006c00f80cd0752417ca37858f150a109c32c8a88814706b43ff87cf0036007c8d8807680f3034c00f8201048217840d6401f8346005406686e502f201cc07d860f00f2007c0d682ff0ffe201440087cf0f76028c80581730402061c08b8a9d242654940b580091e1219148d0853d1f4a2a42086c9452ae1028e06680792bda00544e340798dca05e407d867d021a005406686e502f201cc07d80a30e2e2db435e81a500f2050c54840a38b5a1b0405181a58cfa05e414782ff237e35bc1b480cd002a061c82282011f0a0e8426b410d84121f0c38f40fb81f6006c38a827881f7043400a80fa82ff1304916410d821a0054598871d021a11c400a80cd0dca05e403985011659043606686e502f201cc02f8613019a05e4147810d05fe200c6b7835d06f219140d287fb0c7e1acc84e410d82f21bc4104807902861c7413c40cd819a034e2d680a2819b09040d687ff0f9e1ec406684d301a60334086817f03470054113417f82f206b43fe8f310ffe1eec3e78241002a0bfc401828f1ade0d740b58959201a191431f84150eae002427b82c1030d0436069822502f203340d687ff0f76005459982ff1ade05ac4e584f705d228bc00440d3802a034c0d68225019a0434400801b14f20bfc03b8279153a05ce35e828681f7006c54e40cd81f600540698b65165608945b480cd16c21af40d6880102f20bfc1438b6310060c5c9d240fb81a60b8429181db02e603ec004801b00ee006c11281ad0ffe1f7c1df8aae81f7148c0ed817305fe08940d687ff0fbe1eec3e7824101f605fc44a8bb30b26419c20b8ffd00660e9413d827d06b212f4912417f84020bfc0bc81ad100a1cb43ff8241019a068c47b8ba717120b7c52492dd155103ee29181db01f605ce17f8179035a1ffc3dd87cf048235bc04f84f702d60ba41008009082a43bc2d9410d835a1ffc120825681f706b43ff8241002a50d41d587cf20165764a1a4081a7220a2c410407b875e0b8a038cb17051e161c024856b021a107432e84a1090d005603881ad0ffe1f3c00d80150c9a08043ef807702f2164c1209067074249b4372807b001202044cd82ff13620834aa686df047e1a6c10e871d06ba451c02b4081835a1ffc3e7801b0c9a08043ef807702f2164c1209067074249b44cd8179044a1b94063801b05fe1c54909836d04f20724131407b80e2) (ReplayFast.packedGroup 6 0x21c1ff8de90a4235e2043cc490a42317a040c0110e3601ac901808101d64fd2041cc6307fe37b2040c0110e3601ac901904513260bbc389932080bb0174900407d93aa18440e6406b8e320042026c0110e360edc38c84a88023011400880410b320ecc300897b002201041d98601009a038406d807d21c601aa03ec20f166901ae0408601069201aa026c04d00220ed4020948b0b320ecc04086010f3612b438b847508f217e4a2c91d11ad608e470e90e300fa3d14041835302da04dc1a491f081071d24040401180221844026869a810301345f980110c221a6a026c109009a1f4400c404d803601040408239269a0e3ca08804d01f50206020860101021abc35984bf1f4d02064b080410c02020423a838d1c963e047bd80390216128c7a2809d04e60d9c2a692548103010430086930bf1010604380830102006c5f9804101720202043c7190106480c5f9808d0626021c7a58601015a1c4c047808926421d4c33380a2815b021c0418bf3011a0d8438988c6814707643038bd0811f491410284b0811b021c0418719011a2fcc58f8607011a006c537408d8c024352044d4ef0da61a0a043c67d010612a41da86110c16006c56d40838e36061c30587268103061c303801080fb1c741da956d029101ae7a2807d02da104c1fd8c8308ea0e3472585711f023a2c25f858b1a4613a407485eb00d62b4c1778c85262225aa03ec16d00fa3d14645858b1b4101f6766807d081e322a03ececd02da31e406b807d0b1a023c1fa84e91d7d01f6766807d07ea3afa03ed2310e6e40fc768871701521724241838d1d9a16342078c8b18f23ca40ae814d000652148fa8d51040a13741188ea880f3147c2b940738a3e0632004c537001101c629c800880df14ec004406d8846002202fc533001101760c1800880ab05f40044049899a002201fc4c7001100b60228140801f07d4007401f87220b7200ac6d50221003e11b81f6800f00fc003801500ae003c06380e70a0605b4085801e802b1c5c003c0150ace0334003803f01990056066801500be00b400880cd007e2684163801e802b034c33e802d002200fc00a8048805b01042b3948b0059010606680410c42001c14285310f5100b6066804100be19f40a781871342165c32580d300aa039c2e5800900ba205c8b3853d005a13e4040402d843600b463d9585082a12548b7405d8f8a1b2a02ac9a1030e192c069805d00120154039808080bb061c263805d082a4a5c00f405da29214f4698801e80ab165c3628119082e12e43f0920d22e23f12026c7150e3a0152020c169003d003e2858080800f007c38a805f001e1c7402b8089010201348e58009000e0d5c1a9816b05fe49940564007801e01348e580090e2a1c7404480810e52015c4d080410022164c02f827b2766001c05686c906c20a9451e82f302d65202003c00f009a472c00487150e3a0224040805713420104008859300be42b40e3816b000e034a026c00f0e3a268402080110b261c5402f841502e2215c1ce83950a7a359c8a48355215a061c35880ad226e1b24186403f851e00fc2b3800f003e47ec9c7835708fe05d463890150edd00fe00f804d137600fa026c04d01fa017a026c813051e03e482080a3015900fe01f80090cfa1f3c3dd804d00be45cc073803901021d5c0b5821305cd013650880112a0e07f49cc81868093184424a805f204a1fb479883a921be2684024835d2082033440180ac8093184424a93cf0d461db201fc4f7021100b6011844c8057136c26e831a804f02ac27c8afa8033006c07d400f8e2a00ac007871d00360222007c02b00e61c7403e8715005a4ccc0c3800f06d60bfc1ac804d02d600442c88019278234dc1768c71048e0804024875f0ede169c31f8105082a10a4004813f0a4e39643de860121b1006638e807d00561c54016800f05fe0d641508329003200fc873802718f6060c21587b4804f01f400782ff06b20dac9d8400f8e3a01f40158715005a0814922815f003213dc124800f085900668f68328801f4ccc00780bb0dc649140c3802500460064215909729d60234914810b027e0be4347831d004e051a016c7150ad601740388957005a0b944da801e805b090c043937b01d600b202ec2ed1ce500ae03e91eb0e2a006c015807d0e3a0d7402e806d0c4207c2036c05f2666061c00882010b2205cc02b85b5003e1f3427b8f3127d2002202ec201003600ac03e806d06ba26840208011003e01740c3806f02d605f4041800880df2684037800900be3f1420b80d280df164c1b18415032e3f14037807902f2111a02ec02b0036007c03e805d02fa0d8c8758359239a070417f861d14950176015801b040226840208011001201740b580838102034c25c819a80bb01f41ac80430012268400d80410022164c38e8201005601f41ae82f305fe49bc175861d055a01bc02e808307be4bf45254083801204fc08681a5148101762c9807902f20172015c01b005601f438e806d003e151c81d834d0d3e06fa03ec01b003e05fc004801b01060d3c036807d032d05fe13d828f0106006c00f834f00da010400889a1032e01bc0bf80d281070d3c0368547021101f6147804106960a2c1a782d10e3a251438a8af100fa020c02a8b570122202c1de81c1016e11f4240839e82ff164c20b8ffd07520f1a036c2eb00da)))) (q (q (ReplayFast.packedGroup 6 0x3b34311825904ca38341f78eb10f3a3b0c07d80b50162000c0f38275019e09ac741803b0e26006c18981631ba21c6c000814b001a1b4c24783c30d6e51442758079210a01541a8808a800303240018d4d2c66067416c80011d9d03ee00383fd190e1c4c08f8137062604fc0ae80fb2c6504fe00381370626119c1fd8ecd07fa321c1358e8300060adc389811f007a374406481591a9a58cc26f8e9706fa06e46cf413787f63b341fe8c8704d63a0c001811f13061ddc7be81631ba242ac0ac8d4c80a30adc02880c902c63742028cfc7201e119c0288177033e35340ae8dd0817f001c1fd8ecd07fa321c38986251d9a09ac05f8cf91d06047c1328e0d04b2000c15b81e717ca1dcc41b8c73079a3b3c3388629026e0b4c16c8e611d4a0d7c3a74137862619e41028ea52c6605741c18dd0823f001c3898129023e3aec1fe83fb07de321c7668eb10eba31e467c871904b209942f280031c1a0b2c767411f8252047c00d8117026e06ec6434137800e04a444781170e2600f420484131d623b342b8838d0e8202a405984810e361c6476781e11d963744ae7857d114e2352094d215000d047e0039215003604a475d8117023d04a60748dd100320ff41fd8c871d9a1d74135826505621982074c01903b900f601e800701d2003438d81258a26146406040e981d2424c6e840e981d2055464340e9800e006c0928dd1029a05446a680e927c200349ec871b0ba90496003871b1f5200f208dd26f05160d4a07fc0b3015202d423b80fe8233006c56c4117801a48c4acc4111867a001a038c719000d011e0238070821f16e41f5410d8c46001a084d1070aed041e7a280db05250416389800681ff3fbc04640b9a47a12a201cc03901fa03fc082840b0172314a082cf010a4236a207fc411080608aa07ec0fd0822100c65140fd9972102c782403980ba36ac2028038808f011c140406f80aa01ba07dc1b306f9033606692bf12cd03362a480cc81f3063c0ee404792e60fcc02340e78b4a355a069c3111ef24dd2066c5431291031e1f787328187187c00340a38c4a001a04ecf0f07fa32e204cc609122e261200cc71b000f006400381428063003403b806d006201b40464091864e16f4355408d80ee0bba041c02d00ee3dca03dc0a10096114a02cc02912e60fe4023cebd1b36148475c4015a1aa187c86a85bd049a005402386d500b21acc35a82bf0251016619f90d50b7a093400a805900f6011c00d86d5045219ec3869229258a1c4c817407b80b2435412680150416371c9dd8d6308ae1c4c095405980b243542de824d002a0c049dd86d50d6e19ec17f82ad0e360a7c05380b51fe1016686a85bd0daa007c35c404b820e12a201ccdb51e42148478e400d801a042401c811700b100f66a6815302a2321c7bf8dd080730034041402d80420c147c881ef28d64fd2006c08d0da600b400686830eaa044c38984bf283215a426b802d0da60034341801b0e32023401e84ef01d21dc408d80b1014a02cc01c934d05e2418c2b8809d0472187c139403d8ad21c6c25f941909ae00b4369800d0d061c64046848125f6187c01e8039269a153404e82391fce49542b287750cee359c3ce806d032e06d403c403d8ad200b400684bf2832006c15a803d0382061201ed2491335003638d87192046024438980ff021e12fc085801b0da600b4051807b0eaa4dd474c813902ae05640c0884b03ca082c7f395dd055e0aac0fc94371cd255048dd845d24ae04940378c0706661d04006803d189a314c624858108c900f6025840f007a36146c78db11b6e369c06182bd1fb10036063804b081e00f4061800d0a423c8c7798e790c560262006c00d1e3624d478f40c7817225ac0068df305ea32da05cccb10a4232e2056c40f1905028e2548091021e12fc085814d011a1b4c01683470eaa044c2788159015a080483580a31a4e02e40638c2d081e3422063c3f507fa30c205cc0b907ea0ff464340b98eb2320a056c08d097e042c38986d311de18043aa83a10036044c275853d134e16dc3e68f31135a26a48b389b0814757cc835409182160a5a046c08d06ca113a046c3650da600b430c85990d2a16fc7c185c0807b37e46f885211af900b600d808d0eaa011401e84bf01220cf490a88270b4600b405180570a321712051d1a7057e004a04fc9f512e20bfca8940918e36023601e80fa8113138c3554087804200942d4937b052a48a4320847f2735020e00380188093027c0048049012100a60148ec2800f006c0034081986e0ff46a4406b807e0bba02eccbf196a3152026c04d1bd637ec1ff8c60809b01341fc83f718c9013662e84111bdd00a676585211b3d0046008871b00521c645f9402980d60044014804d00ba180402086d1010e1c6c7258f7b0e32045c01c8821219e05ec59a406b805201042a680110052013402e860100821b4438d85fb03f21c649a683af0951017602080110da2180425f8f2d1c961e02014c02908ee013400880410da21c6c3898719240612a44c9857500f20ebc84284bf00ba0492014c04d0c02004402086d10e3600a41c68e4b109612fc38c85eb1e9a480c569815b0ee100a6008871b00521c6414e4029805201ac300801100821b44477406b80221c6c035807c805300448d180810c02004402086d1010e0ae40148082810f23bc7a240838106) (q (ReplayFast.packedGroup 6 0x1cc067819700bf018c4ca400f8152002c06d8019001a00940b780cf0036062c136800108b60472005c05f0016003c14a801700420afc03680a7020a40f2007c00f0016009400b811b003625fc012801702360552007c00f020a4912007c00f001a021c0128017001649bc010811f022208dc980826f0216020a02fc0a300fd003e03f80a3001d00b60108017057e0a5431e400f810e002c054802500da0f94010809928ba1aac05f8105248a003c08f8111003209bc2548067005a3dcc7c8805f017102fe0058025002e046c05f801b02aa25fa05fc025002e18b204cc10d00fd021e07080a9004a01b41f2815100ff01b403880250aa201fc93e800d02e20c9a03fc07f004205a203fc06d004a1544082800b01520294a2e8e1b001a0c9c00c80e101aa112c2ba808d07ba0504012801724de029405380211aae43cc9fa82950535002e03f8087000e029404c800b029d0266036807f020a02a40438327003600942a892e907ca001c0528021028a02fca2e8e1b008212940a98098817f0c9c0128551020a02fc0848041013102fe0128017023e4b4c0f68334810f009403f806d0aa20034883820f28b901fe03f8017004a4b4c08f8111046e0414342407f8152009403683e5002e0434051807f078205c4355407f814a001c08680a3010e00340a7801b00322654082807f000e043405180870042006c054802500da0f9409180bf01c605461348c06817f028c0868993017d048e03f812308ad053e05b8852824702940069321011a01cc0f489f4817f043405180a902bd021e054802500da0f94010945d0d56021c00c80670951021e00d8021002e048a036c0c30042005c726807101ee02a405280a7004a041409b8019010e2b4c0fc86b91fce3dcc90e85fb2b5a0bec93787750b8202fc0068677029e553c03c806d095204740ad414f814a0622043c071020a03dc04381510d6e006401080171c9a02a4052814f007e01e40ba81f503de17ecad682cd017e4ffc31c817282eb053c00686b7010e04dc01080171c9a08e418781fe82e724fc01c414f815200940a741518152029401285a5029d021e0548025010e053e0b7816c810f009400380f70042005c726814f003201c4052800d007e01cc00d80870952038406a83dd0026048414a800b0bc5021e052802100e6006400b8151052a021c2f18faf001656020a8c3d10025053e35b80a9032e035403f95cd0d5605bc2718e2501bf00e401f40d1829e142c57d409d813a103c1fa8caa80b714fc2a48118800f041406f80d7004a02a40a8800d02de1aac00b816d064e04341e080a301ba03442f28019026a04bc22b92b100b608dc12f800704dd016e06b80dd0152491402d80750dfd016e0128021002e48a492b802f00ee016c004415181a2037c06b80dd0152029c0128021002e0424a2e86ab07ca3e040b780c300e208e4ad6810504e619dc22d8dc703de1584a0f928880cf0544084806728ba057e25880d5240630a40618105026a04bc05c83dd049617940b9815f03f2003c70c4173804a005c0f981ef0ac218f4017805e82a30424033945d004a00642588c2901b6154411c80f7025209cc0a894d482130434107810880cf019c0b8c0190951019e239849f28ba005c033938d049d05b607b80c30f0105ae0638e9e82d304340e74067857e019a0afc4b1185206f20aec6ab09ae022624086b70112537a087d141021e573a0adc37702b63b6c57d850b015d056e1bb80150812325200acafb07562c02003c015000d055e4a8800682ab35a4003400b8016001a05ec0bd000d054e2ea800682a323bc003414f88ca001a0a4d24b000d051e40d80068287212c0034141a1aa001a09fcf27000d04e61a28006826f3d9400341358dda001a098c6eb000d04be3748006823f1b5400340fb8da6001a07bc6d1000d0396377800681a752cc5ee40c997aa150c5e240bf871a3f4c90d800d1aed02de1a38006816319d4394403d807a1464003801b00020d1c077409b8cea026a045c0dd012d00f600d801900ad00d603b907880530eac4224023929e0764a0989528003001c90a8007023e000408b888f0046321c20484131d623b342b8923101661204369806b005200cc265813501ee034a019c00727ea064c22b83650779008e00380010e26047c01a8003007a38340198313011609fc1f180b3040a008c0a596328117001c000888f022e1c4c08f871900c601841b2808b1e9202c47588ecf00a218ec15f81350b3d00f60038001007a0994425403da4623ac413284071d9900d600382591096002c1174033800e000408b8713023e1c640318061011602c476782c5106e1ddc7be803d016600cc1f1923100463ac42038ecd0c46014401a877319f100ce003808b01623b3c16288370eee3df401e80b303ce013c4478ec3023e0d947a48eb1071600cc0288131152e039415f403d823e00f413f948309b204e40cc812f1a9902c62418678806b047c031888f051a018c05b848100c20f6c7ba845300d615e401a802906fa046c039408b800e223c08f80b1016a09fc1f2857106ca0e647588a970ce23b3c028c0930756088a000c007023e3aec1fe83fb07de321c7668eb104d63a0c05f862304b209943ce80031c1a3b0c07d80011306014475282d905a23b3c7308c230ba21f5a000c0071d760ff4643811f07f6) (ReplayFast.packedGroup 6 0x3b02009c0090912001c094810508020fd4756827f1cde08142c6806a801304a4082811f00320024009840107ea3ab413f92c7016a02cc85c806a802705040948009002a0964001801304ca09ac01a8007246200941fa80cb009e0c4c73f8e09056e260c807877319ea1e7475c845f025a06740ac8d48802b00541fa92310159004e00480190036054a004c1290b46003400d80091e764f8400a40098032003409485a3006a01c4244800700364f5c2bc813b006e351485383951e92114c08e4007806a04a4038810500ce001c05a801d0012006495b80130086011c836805109120fd4207803280a300d4033801d00e2001c0048019020a02d40098043008e047c02882ff29ad0146033800900e2001c00c8105016a004c021804700020fa423c847300a2114495b92ab25ca424c9d1936304a620aa028c007016a01c40828067001200640098035003a010c023801b20da047c022801f013d011eabf80a9002a070c00083e908e611d414980852136011a021c10500ce001c05a80090032004c00e803500e212a41de8001002b10040e24013823e09647d480428013001c05a812900e2041400483a1002619c44b481ab00e60002009c0090742001c00c957f020a081400e8035025201c403a847308ea12a49c6808100a2004c00a83ef1dd502062548473271a02a431d8d630dfa0a4c2d48fd080eb0024200800080e70064038801b0239002600c8105000e081400e8071005e0024035800107d211e423a932d1d5a0464236850b1f5213cc5c7406b87ea3ab424184811d664cb42bd81188013007400c802f000e4adc0828205006a04a4836800900d6000401883f5081e3d24030803280d7001c05a8129006a0074a2e824500060064082820508f211d49d0810103b23ea405e84ec8013007400c802f00d63f5c082803500ce001c00e820500324adcabf807100020fa423c847500e602d4094945d048a000c0a6808109e6063c00f831504622c445868009161e074c58a4073877a51747d4806109da0e04279839300fe02aa035c007006a007483692b7025212241fa840f1efe00ce0598c83246211ec240806b006625ca00ec00700324adc085957e8017015c24c8ae6800f01c40398007025200040b18074800f019c0948071000e003407d8019211a000400e85a30016096403ac401081e0fd464085711905002e89f810500863ea404b800b1f52022c137809703ba01c409294951261010e198832b05fe4aaa00ec071000e00648468001020a04a400680350802049400e811912c6207c4af884512b9007624c850b1281001e00380191275001e07480190036054c00e810526624ac489f8075025209fc01a8071010e001c06e80d7048a09bc355808300861354177882127ce4c2a043d331256244fc88882b90fd6020e197809d00b602aa00ec075025209fc01a8105003603a400c80c52562007402cd24503d500760d6801d1042063c1aa86b709ae0dd47bf8058803b005c00e829118d101d6038807380324232033c0710032019c95b908d0032019c95b814302520c9c13f80d718f2062a033c0e500ce04e2034d203264212c423982ee80cf041400c814101ca1ac4033806902520d541a981af00ea068c8af406d803205040a18129020a04cc1ad81d909fe110a034c377248a081482e821504760644103406781ca1ab40a08019020a019c0348377248a081482e920f161101a607286b1028200d4094807101e20d4c1aa8075035e0fc4138911f00d1019e03380e50d5a05040948071020a0f9c16b816304ed019e00c92b7025244fc0a080711eb6006c07286b10ce6035c0f5911106aa27d201ac10d025203943588035003201c40338355010601cc90181af00d9020e086814301ca019c09488f30d5a16fc0a485c100e2041409583e701223dfc39983f5000101ce033810d0252050c47980e5006a1ab41d885bf02921704886801900e201cc03f829d03be035c048407f80262cf49a04073821a055c07286b1006a019c1aa910d0d5a16fc0a485c1020a01cc05a82030c7603ac9dd4073821a055c07286b1006a019c88681292a0a1ab40a4801900e201b40e89349096101b60a188f301ca1ab42e08001012209741fa873280cf04340a1812911e60064038810502ae023c00083f5081a3afa031ca1b07f639aa02fcee31dd6399c3158a1a806b043407286ad029203c2018c3f51d4100ae1bb802a804301c4010402587ea373200bc025002e02c2017c4f909fe0302010c00b000e006c010806327c1003e003800b0036008411680070016036c0548025028605bc0c5810909d9001e005801b020a017c007810b001a002c06d80070032006c0a98025015205bc0528021028a01dc26b80d90aea49140d6808d005e00d40188919141a199c6ed8a46805704cc58180ab00563962017c02500420434ace87a92471003e007810d2219003e0078e1b0152002c06d8019014a0034633802502de033c053802108ae00bc033826d02ce0414130814502da050412a85af0cf204f2033c0a9004a002c06d800f1c36033c22b802f003200340b78067020a005c01082bf0152029463380a7026e039433c903d023e1b340fa814b0279019e00784d5020a005c01080a9004a002c06d8e1b019e115c01782bf014e019c9378295005a175c81e40678016001c00d80a50042))) (q (ReplayFast.packedGroup 6 0x2c0118001001a00549ec8003004e041400c802500e2023c90184a900961e04410800709ae08d442786b7208a01f46ab8609122d001e0388019095215a4082800d24064c840258027076e0044225937b011a03ac0034023801a002c00a93d90006009c082801900e2045c1938489011e480c25493211c0a15a42a88041089618240468985019a247c40f84ff0045000e013801900e20034001801503c63dfc1934001804e00344499369028e0002014c2550001009e09a8000804b04c4000402184ce000200ec2610001005e00c805b0139001e02e83fd000d000e0618002802703dc1534003800202dc001801903ba004c0ca81150206005c00e937b1b8e3c5a00ec017000603dc00c81dd0206045407c8105256e003495880132916006c0058569003a0584a9b401781ee00640ee8003022a03e40ca8105256e0034958854d003644fc00980710cee45d4013838d0039000e00080132916006c001801903ba04140058059256e44fc0388017032a03e49298ff7078a00840128677004e1ad411d948105ee574a013c00101ee4ae42fb8dc701e900960c58ff724a603dc2d091fb2572014c18486b929be022406f40218002006c7fb80f7085e168495c8dc712da08f200ec00301ee00640ee800b0026062ca7983951efe00e40244017803244fc0ee90c125920e3c00d8019008a00749c88ff7003203dc00b8120803b000407b825b0432371c81d801781364a6495c4015816e0002009c001003201c400980b703c5004e00d803d0032004c24c89fe802701c4503400b82220002004c9df139d001e7868f150a4236ba001c01900e2078a000c009000204a403881050036002c00c92030952001ca04932102a6004c00183cf005e13fc75e955f02321524010807700d1000e00a8013002e002c00c80710252002400084a90036001c0a9810524064c84a048b8b2abe008411b84b1000611e407f80d32175005e00a800b003201c40948009000212a400d800702a60414901932128120504300811f0026005caaf8021046e0c042588003065a11e407f90bb06ba016ca888abe802f001c00c801b259a0302009c019000e04a40ec802f000e04a40ec800b003201c400480010952006c0a9810524064c8408f955f004208dc18084b1065a02d423c80ff06f6016c0168ed309fe18ba003c0190036015c003800d0252142c31b4007801a006403881050026046400b80070a162eda003c0130036002c00c8009028218040828007003a04648f987d50f9e1f243f783850b05001e00c81050026046401a801b001a04a403880090002001c29e801d205a191401289931e96463c285863b044500962be8dca803b00341d58aae802701c4004800100160064094801b0026015c00b8b852826074c1d0853d007e009482640178032003401a801b00ae142c552401380320034038801b00262aaa005c071020a002c00480010032023a005c009000200d40948071020a006c005800d01f600640a19203002e264c7a5945d003a009c2758f5f08ee42f403c9085014e036c122826f021e535c02a80f2804f00d400f4017801601c40048001003212a4901814301f600340038129020a009401380a908e611dc149918f09d64cfc00b80d1109e09ac0b540178d6e039c00b8fd0804f0024000800700e230a40638026804b11d444780b8803b03ec4ba8f5f09e5002e0048001000e04a4a04801d018e00940058f45004d002e0048001004a036c0388061001600647af40279d3e39f41c18dca80170024000802501b604a4a048007003a1ccc1fd80c7001600d40388105003600642588029004e096494d402783b2000423984792812009c001835b01fe0bbc2e8812f0d6e123c75b402989fe015a013c1d90006174485d902d019100960048001000e01c4012814f0032480a012c01d00164f640038009000204a4a04873307fa031c01a81051a46069c01284df12aa30ca012c1d9170a252a00ec009000201c40b8800900020384094940900e2041400e826b04a2039400c813f0d5e1ab41b390bd08e6447c31d802500c200a422882a309ae48fc013806300bd00a603880190012000409f8473240604a4a04803508b209d40a5806c804b3d1435d401d8032006c0038009000201c490188530ea6348c077400b80e2002c00d8aab002b006400d80138a16015a005c009000201c400c9203020a023c094800d022e1d4c0058b1109fe2c6a005c1050012000403892032642002c1b0811909fe2f72005c00700e237243338ea70afa2f2a004c01b0032015c08280710036126457a849900e2002400583610671002e00c801b025201c4005801301f6002401a812900e2041400a801d06ee08148018025111e15c41f28399072e519c04984011d6d009608280710252002410290030032001c01a802507ea04646378bf8803b005401a812900e2041400e8031111e15c41f2839921ae19c404984011dc1007600a80190912001c01a8071020a00c424184811bb6046481c8bf8802b004c00e8493020a003400c801500121224003812900e249ac1028025111e15c4229850b16c900962c08024803b0414009800d00320054038801b15a9005624c811900520302009c009000e04a40388105002600649188025081a0fd42078ebf190609ac12c8e7f0006013c39980bb1d7a06840b282052006) (q (ReplayFast.packedGroup 4 0x54001875d0002041c0024001802a000c3ae800d004e01c408b87f3000200dc08987eb001e46a2002c003003a008400a875d056200a4006800b27b2009c0828019004a01c40c58c790076029c054924521ce003c7968065002600ac003800526d21ea414c9256800f15a422b909d249100160388027002a000c63c800f00763cb40058105248a0074010875d0562006c00c83c10b2a0e4c03f4003801a002c00a93d90006006c01381050032009403880230002001c0028011009a1aac0168609024e477400f821f00fa51642e18105003201c4006809d035a005c004402d80221aac00c8071126200bc8ee802c805f0044355800d0036002c08280190176263c1978077122e16548ee806e8023003400593d90032009403880a1002224c4016903f02b900b601381050032003404680cd1e42104c65c40118006009c0828019004a01c400686090226135c0ae807701fa016c004c0c90c22034a002c0070016003400a93d90006006c08280190ad200441db80090e6e1fcc1028005012a06c49248519015d001600d8004801300340038011076e0e8403880190ad2002c0118001002a4f640018027020a0094026878110424dec473800913aa073403e80ed25721b1c304858f0b4216c424d87a70bd20a1c48b4011803201c403d86aa800f) (ReplayFast.packedGroup 0 0xa801b01de0064092801900e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38349 : (runProg 6 (evenMask 217) (s38349,get4 s38349 0) p38349).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h44 h64 h69 h74 h84 h96 h100 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have good : Claims4 f s38349 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3860,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z864,(R (R Z5202 u22 22) u26 26),Z864,Z864⟩,⟨(R u44 (R u36 Z1829 36) 44),Z5844,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨Z2666,(R Z7491 u28 28),Z2666,Z2666⟩⟩,⟨⟨Z289,Z4527,Z289,Z289⟩,⟨(R (R Z1047 u22 22) u29 29),(R (R Z5333 u26 26) u29 29),(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨(R u71 Z2021 71),(R Z6840 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2885,(R Z7691 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u74 Z472 74),(R Z4788 u26 26),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R u121 Z1276 121),(R Z5425 u29 29),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u44 Z2248 44),Z7003,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u128 Z3244 128),Z7803,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z641,(R (R Z4922 u14 14) u22 22),Z641,Z641⟩,⟨(R u32 (R u30 Z1609 30) 32),Z5750,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨(R u44 Z2472 44),(R Z7322 u28 28),(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4022,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z906 84),(R (R Z5229 u22 22) u29 29),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1903,Z5866,Z1903,Z1903⟩,⟨(R u84 Z2705 84),Z7572,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u7 Z317 7),Z4610,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1103,(R Z5374 u26 26),Z1103,Z1103⟩,⟨Z2059,Z6858,Z2059,Z2059⟩,⟨(R Z2927 u118 118),(R Z7734 u28 28),(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R u74 Z490 74),Z4811,(R u74 Z490 74),(R u74 Z490 74)⟩,⟨Z1370,Z5497,Z1370,Z1370⟩,⟨Z2310,Z7182,Z2310,Z2310⟩,⟨Z3317,Z7846,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4943 u14 14) u26 26),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1712,Z5776,Z1712,Z1712⟩,⟨(R u121 Z2544 121),(R Z7359 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4259 u26 26) u29 29),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z958,(R Z5275 u22 22),Z958,Z958⟩,⟨(R (R Z1945 u46 46) u54 54),Z6759,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7603,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),Z4679,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1145 7),(R Z5390 u26 26),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),Z6883,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3021 57),(R Z7753 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z538,Z4865,Z538,Z538⟩,⟨(R u84 Z1434 84),(R Z5550 u29 29),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2403,Z7241,Z2403,Z2403⟩,Z3378⟩,⟨⟨(R u71 Z751 71),(R (R Z4975 u14 14) u29 29),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1761 u100 100),Z5794,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7438,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3739⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4306 u26 26),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1010 84),(R Z5306 u22 22),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1984 7),Z6788,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2857,(R Z7647 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z370 71),(R Z4747 u14 14),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1205 u20 20) u22 22),(R Z5406 u26 26),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2207,Z6953,Z2207,Z2207⟩,⟨(R u121 Z3060 121),Z7775,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z580,Z4885,Z580,Z580⟩,⟨(R u32 Z1560 32),Z5712,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2438,Z7272,Z2438,Z2438⟩,Z3447⟩,⟨⟨(R Z809 u96 96),(R Z5042 u14 14),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1808,Z5817,Z1808,Z1808⟩,⟨Z2646,Z7461,Z2646,Z2646⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3866,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z890 u20 20) u22 22) u26 26),(R (R Z5206 u22 22) u26 26),(R (R (R Z890 u20 20) u22 22) u26 26),(R (R (R Z890 u20 20) u22 22) u26 26)⟩,⟨(R u44 (R u36 Z1833 36) 44),Z5852,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨Z2671,(R Z7524 u28 28),Z2671,Z2671⟩⟩,⟨⟨Z293,Z4554,Z293,Z293⟩,⟨Z1053,(R (R Z5337 u26 26) u29 29),Z1053,Z1053⟩,⟨Z2030,(R Z6845 u28 28),Z2030,Z2030⟩,⟨(R (R Z2900 u54 54) u64 64),Z7697,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u74 Z478 74),(R Z4792 u26 26),(R u74 Z478 74),(R u74 Z478 74)⟩,⟨Z1282,Z5464,Z1282,Z1282⟩,⟨(R u44 Z2252 44),Z7017,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3254,Z7815,Z3254,Z3254⟩⟩,⟨⟨(R Z649 u69 69),(R (R Z4928 u14 14) u22 22),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1659,Z5757,Z1659,Z1659⟩,⟨(R u128 Z2490 128),Z7335,(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4047,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z915,(R (R Z5233 u22 22) u29 29),Z915,Z915⟩,⟨Z1911,Z5871,Z1911,Z1911⟩,⟨Z2719,(R Z7588 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z322 71),Z4619,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1123 u94 94),(R Z5378 u26 26),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2077 u100 100),Z6864,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z2945 57),(R Z7739 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z503,(R Z4823 u29 29),Z503,Z503⟩,⟨Z1387,Z5508,Z1387,Z1387⟩,⟨(R (R Z2320 u46 46) u61 61),Z7196,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3326⟩,⟨⟨(R u7 Z722 7),(R (R Z4947 u14 14) u26 26),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1724 36),Z5780,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u121 Z2551 121),Z7372,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3675⟩⟩,⟨⟨⟨Z88,(R Z4275 u26 26),Z88,Z88⟩,⟨(R u84 Z998 84),(R Z5281 u22 22),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6764,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2827,Z7612,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z342 7),Z4711,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1161 71),(R Z5394 u26 26),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2123 121),Z6920,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3031 57),(R Z7758 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z544,Z4869,Z544,Z544⟩,⟨(R Z1443 u96 96),(R Z5562 u29 29),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2413,(R Z7250 u28 28),Z2413,Z2413⟩,Z3386⟩,⟨⟨(R u32 Z777 32),(R Z5010 u14 14),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u36 Z1766 36),Z5798,(R u36 Z1766 36),(R u36 Z1766 36)⟩,⟨Z2613,(R Z7444 u28 28),Z2613,Z2613⟩,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4334,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1014 84),(R Z5317 u26 26),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u7 Z1992 7),Z6800,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2864,Z7654,Z2864,Z2864⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z4768 u22 22) u26 26),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u84 Z1220 84),(R Z5410 u26 26),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2233,Z6976,Z2233,Z2233⟩,⟨(R u128 Z3102 128),Z7780,(R u128 Z3102 128),(R u128 Z3102 128)⟩⟩,⟨⟨(R Z597 u108 108),Z4890,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1590,Z5716,Z1590,Z1590⟩,⟨Z2444,Z7277,Z2444,Z2444⟩,Z3472⟩,⟨⟨(R u1 Z817 1),(R Z5050 u14 14),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1816 u100 100),Z5822,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2652,Z7468,Z2652,Z2652⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z895,(R Z5212 u22 22),Z895,Z895⟩,⟨(R u36 Z1837 36),Z5856,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u36 Z2678 36),Z7531,(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨(R Z298 u69 69),Z4579,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1060,(R Z5364 u26 26),Z1060,Z1060⟩,⟨(R u36 Z2036 36),Z6849,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2911,Z7712,Z2911,Z2911⟩⟩,⟨⟨(R u74 Z482 74),(R Z4796 u26 26),(R u74 Z482 74),(R u74 Z482 74)⟩,⟨(R (R Z1336 u94 94) u122 122),Z5478,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u44 (R u36 Z2256 36) 44),Z7025,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨(R Z3263 u125 125),Z7825,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z680,(R (R Z4933 u14 14) u22 22),Z680,Z680⟩,⟨(R u65 Z1694 65),Z5764,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2509 57),Z7340,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4103 u14 14),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z942 u20 20),(R Z5266 u22 22),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1921 u69 69),Z6726,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7592 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z330 71),Z4639,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5382 u26 26),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R Z2081 u100 100),Z6869,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2957 121),(R Z7743 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z519,Z4852,Z519,Z519⟩,⟨Z1391,(R Z5539 u29 29),Z1391,Z1391⟩,⟨Z2336,Z7209,Z2336,Z2336⟩,Z3352⟩,⟨⟨(R u71 Z736 71),(R (R Z4951 u14 14) u26 26),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1744,Z5784,Z1744,Z1744⟩,⟨(R (R Z2581 u54 54) u58 58),Z7383,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4283 u26 26),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1002 84),(R Z5286 u22 22),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1963,Z6773,Z1963,Z1963⟩,⟨Z2834,Z7618,Z2834,Z2834⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4735 u14 14) u26 26),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1169 71),(R Z5398 u26 26),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2131,Z6925,Z2131,Z2131⟩,⟨(R u121 Z3046 121),(R Z7766 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u44 Z553 44),Z4874,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1490,(R Z5571 u29 29),Z1490,Z1490⟩,⟨Z2426,(R Z7255 u28 28),Z2426,Z2426⟩,Z3424⟩,⟨⟨Z791,(R Z5027 u14 14),Z791,Z791⟩,⟨Z1776,Z5804,Z1776,Z1776⟩,⟨Z2632,(R Z7448 u28 28),Z2632,Z2632⟩,Z3778⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),(R Z4379 u29 29),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u84 Z1018 84),(R Z5323 u26 26),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u7 Z1997 7),Z6812,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2872,Z7673,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z424 65),(R Z4777 u22 22),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1232 u96 96),(R Z5414 u26 26),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2239 u108 108),(R Z6992 u28 28),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3211,Z7785,Z3211,Z3211⟩⟩,⟨⟨(R Z625 u29 29),Z4895,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1595,Z5728,Z1595,Z1595⟩,⟨Z2450,Z7282,Z2450,Z2450⟩,Z3498⟩,⟨⟨(R u65 Z845 65),(R Z5056 u14 14),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1821 36),Z5831,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2658,Z7474,Z2658,Z2658⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3885,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z902 84),(R Z5220 u22 22),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1898,Z5860,Z1898,Z1898⟩,⟨Z2694,Z7550,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z306 7),Z4594,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1072 u69 69),(R Z5370 u26 26),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u36 Z2047 36),Z6854,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u128 Z2921 128),Z7720,(R u128 Z2921 128),(R u128 Z2921 128)⟩⟩,⟨⟨(R u74 Z486 74),Z4803,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R Z1364 u28 28),Z5489,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 (R u36 Z2260 36) 44),Z7036,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨(R u128 (R u126 Z3301 126) 128),Z7832,(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨Z705,(R (R Z4937 u14 14) u26 26),Z705,Z705⟩,⟨(R u65 Z1701 65),Z5772,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2535 121),(R Z7354 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4227 u22 22),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z947 84),(R Z5270 u22 22),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1925,Z6755,Z1925,Z1925⟩,⟨Z2761,Z7597,Z2761,Z2761⟩⟩,⟨⟨Z334,Z4659,Z334,Z334⟩,⟨(R u7 Z1137 7),(R Z5386 u26 26),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2089 57),Z6875,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7748 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z526,Z4859,Z526,Z526⟩,⟨Z1424,(R Z5544 u29 29),Z1424,Z1424⟩,⟨(R (R Z2345 u110 110) u125 125),Z7224,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3372⟩,⟨⟨(R u71 Z745 71),(R (R Z4969 u14 14) u29 29),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1757,Z5788,Z1757,Z1757⟩,⟨Z2589,Z7405,Z2589,Z2589⟩,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4297 u26 26),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1006 84),(R Z5300 u22 22),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6784,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2852,Z7631,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z366 71),(R Z4742 u14 14),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1175 71),(R Z5402 u26 26),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2189,Z6931,Z2189,Z2189⟩,⟨(R u121 Z3056 121),Z7770,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u74 Z574 74),Z4881,(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5582 u29 29),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2432,Z7262,Z2432,Z2432⟩,Z3441⟩,⟨⟨Z802,(R Z5038 u14 14),Z802,Z802⟩,⟨Z1791,Z5812,Z1791,Z1791⟩,⟨Z2642,Z7455,Z2642,Z2642⟩,Z3787⟩⟩,⟨⟨⟨Z285,(R Z4407 u29 29),Z285,Z285⟩,⟨(R u84 Z1022 84),(R (R Z5329 u26 26) u29 29),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u71 Z2013 71),Z6832,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2876,Z7679,Z2876,Z2876⟩⟩,⟨⟨(R u65 Z431 65),(R Z4782 u22 22),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1268 121),(R Z5420 u29 29),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z6996 u28 28),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7796,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z631,Z4901,Z631,Z631⟩,⟨(R Z1602 u96 96),Z5741,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2454,Z7300,Z2454,Z2454⟩,Z3505⟩,⟨⟨(R u65 Z853 65),(R (R Z5198 u22 22) u26 26),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1825 36),Z5840,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2662,Z7480,Z2662,Z2662⟩,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z5203 u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u36 Z1830 36),Z5846,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2667,Z7495,Z2667,Z2667⟩⟩,⟨⟨Z290,Z4539,Z290,Z290⟩,⟨(R Z1049 u29 29),(R (R Z5334 u26 26) u29 29),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2022 71),(R Z6841 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2888,(R Z7692 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u74 Z473 74),(R Z4789 u26 26),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u121 Z1277 121),(R Z5426 u29 29),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 Z2249 44),Z7007,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u128 Z3245 128),Z7806,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z644,(R (R (R Z4923 u14 14) u22 22) u29 29),Z644,Z644⟩,⟨(R u32 Z1614 32),Z5752,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7326,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4031,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z908,(R (R Z5230 u22 22) u29 29),Z908,Z908⟩,⟨Z1905,Z5867,Z1905,Z1905⟩,⟨(R u84 Z2707 84),(R Z7578 u28 28),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u71 Z319 71),Z4611,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1105,(R Z5375 u26 26),Z1105,Z1105⟩,⟨Z2070,Z6860,Z2070,Z2070⟩,⟨(R u57 Z2939 57),(R Z7735 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u74 Z491 74),(R Z4816 u29 29),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1373,Z5501,Z1373,Z1373⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7192 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3319,Z7847,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4944 u14 14) u26 26),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1713 36),Z5777,(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨(R u121 Z2547 121),Z7364,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3649⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4271 u26 26),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z961,(R Z5276 u22 22),Z961,Z961⟩,⟨(R Z1947 u54 54),Z6761,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R Z2771 u125 125),Z7604,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z339 7),Z4683,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),(R Z5391 u26 26),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),Z6901,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3022 57),(R Z7754 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z540,Z4866,Z540,Z540⟩,⟨(R u84 Z1435 84),(R Z5552 u29 29),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2404,Z7242,Z2404,Z2404⟩,Z3382⟩,⟨⟨Z754,(R (R Z4976 u14 14) u29 29),Z754,Z754⟩,⟨(R Z1762 u100 100),Z5795,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2610 u122 122),Z7439,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3752⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4307 u26 26),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1011 84),(R Z5308 u22 22),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u7 Z1986 7),Z6790,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2858,(R Z7650 u28 28),Z2858,Z2858⟩⟩,⟨⟨Z386,(R Z4748 u14 14),Z386,Z386⟩,⟨(R u84 Z1209 84),(R Z5407 u26 26),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2226,(R Z6961 u28 28),Z2226,Z2226⟩,⟨Z3069,Z7776,Z3069,Z3069⟩⟩,⟨⟨(R u74 Z583 74),Z4886,(R u74 Z583 74),(R u74 Z583 74)⟩,⟨(R u32 Z1562 32),Z5713,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2439,Z7273,Z2439,Z2439⟩,Z3469⟩,⟨⟨(R Z810 u96 96),(R Z5044 u14 14),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R Z1813 u100 100),Z5818,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2647,Z7462,Z2647,Z2647⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3868,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z891 84),(R (R Z5207 u22 22) u26 26),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u36 Z1834 36),Z5853,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u36 Z2672 36),(R Z7525 u28 28),(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R Z294 u69 69),Z4562,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1054,(R (R Z5338 u26 26) u29 29),Z1054,Z1054⟩,⟨(R u36 Z2031 36),(R Z6846 u28 28),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7699,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u74 Z479 74),(R Z4793 u26 26),(R u74 Z479 74),(R u74 Z479 74)⟩,⟨(R u74 Z1317 74),Z5471,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R u44 (R u36 Z2253 36) 44),Z7020,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨Z3255,Z7817,Z3255,Z3255⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z4930 u14 14) u22 22),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u1 Z1666 1),Z5758,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u128 Z2500 128),Z7336,(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4058 u14 14) u26 26),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,(R (R Z5234 u22 22) u29 29),Z917,Z917⟩,⟨Z1914,Z5872,Z1914,Z1914⟩,⟨Z2735,(R Z7589 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z327 71),Z4623,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5379 u26 26),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z2078 u100 100),Z6866,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7740 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z514,(R Z4824 u29 29),Z514,Z514⟩,⟨Z1388,(R Z5532 u29 29),Z1388,Z1388⟩,⟨(R Z2321 u61 61),Z7199,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3328⟩,⟨⟨(R u7 Z723 7),(R (R Z4948 u14 14) u26 26),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1726 36),Z5781,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2556,Z7375,Z2556,Z2556⟩,Z3677⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4278 u26 26),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z999 84),(R Z5282 u22 22),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1951,(R Z6769 u28 28),Z1951,Z1951⟩,⟨Z2830,Z7613,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z343 7),Z4719,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1163 71),(R Z5395 u26 26),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2125 121),(R Z6922 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3032 57),(R Z7760 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z545,Z4870,Z545,Z545⟩,⟨Z1484,(R Z5563 u29 29),Z1484,Z1484⟩,⟨Z2415,(R Z7251 u28 28),Z2415,Z2415⟩,Z3388⟩,⟨⟨(R Z780 u14 14),(R Z5011 u14 14),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u36 Z1770 36),Z5799,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2619,(R Z7445 u28 28),Z2619,Z2619⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4343,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1015 84),(R Z5319 u26 26),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u7 Z1993 7),(R Z6808 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2865,Z7658,Z2865,Z2865⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4774 u22 22),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u84 Z1221 84),(R Z5411 u26 26),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2236 u108 108),Z6979,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u128 Z3104 128),Z7781,(R u128 Z3104 128),(R u128 Z3104 128)⟩⟩,⟨⟨Z599,Z4891,Z599,Z599⟩,⟨Z1591,Z5718,Z1591,Z1591⟩,⟨Z2446,Z7278,Z2446,Z2446⟩,Z3488⟩,⟨⟨(R u1 Z823 1),(R Z5052 u14 14),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1817,Z5823,Z1817,Z1817⟩,⟨Z2655,Z7469,Z2655,Z2655⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z897,(R Z5213 u22 22),Z897,Z897⟩,⟨(R u44 (R u36 Z1838 36) 44),Z5857,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u36 Z2680 36),Z7533,(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨(R u7 Z302 7),Z4582,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1064,(R Z5365 u26 26),Z1064,Z1064⟩,⟨(R u36 Z2041 36),Z6850,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u128 Z2912 128),Z7713,(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨(R u74 Z483 74),(R Z4797 u26 26),(R u74 Z483 74),(R u74 Z483 74)⟩,⟨Z1341,Z5479,Z1341,Z1341⟩,⟨(R u44 (R u36 Z2257 36) 44),Z7026,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R u128 (R u126 Z3291 126) 128),Z7826,(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩⟩,⟨⟨(R u74 Z683 74),(R (R Z4934 u14 14) u22 22),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u65 Z1695 65),Z5769,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2512 57),Z7341,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4107 u14 14),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z943,(R Z5267 u22 22),Z943,Z943⟩,⟨(R Z1922 u69 69),Z6749,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7594 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z331 71),Z4646,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1129,(R Z5383 u26 26),Z1129,Z1129⟩,⟨(R Z2082 u100 100),Z6871,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u121 Z2961 121),(R Z7745 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z522,Z4853,Z522,Z522⟩,⟨Z1392,(R Z5541 u29 29),Z1392,Z1392⟩,⟨Z2339,(R Z7217 u28 28),Z2339,Z2339⟩,Z3353⟩,⟨⟨(R u71 Z739 71),(R (R Z4952 u14 14) u29 29),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1746,Z5785,Z1746,Z1746⟩,⟨(R (R Z2582 u54 54) u58 58),Z7386,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4286 u26 26),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1003 84),(R Z5296 u22 22),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6774,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2836,Z7620,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z363 71),(R Z4736 u14 14),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),(R Z5399 u26 26),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),Z6926,(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,⟨(R u121 Z3047 121),(R Z7767 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u44 Z555 44),Z4875,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5576 u29 29),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2428,(R Z7256 u28 28),Z2428,Z2428⟩,Z3425⟩,⟨⟨Z795,(R Z5035 u14 14),Z795,Z795⟩,⟨Z1777,Z5805,Z1777,Z1777⟩,⟨Z2634,(R Z7450 u28 28),Z2634,Z2634⟩,Z3780⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z4387 u29 29),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u84 Z1019 84),(R Z5324 u26 26),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u71 Z2007 71),Z6815,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2873,Z7675,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z427 65),(R Z4778 u22 22),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,(R Z5415 u26 26),Z1235,Z1235⟩,⟨(R Z2240 u108 108),(R Z6993 u28 28),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3231,Z7788,Z3231,Z3231⟩⟩,⟨⟨Z626,Z4896,Z626,Z626⟩,⟨Z1597,Z5736,Z1597,Z1597⟩,⟨Z2451,Z7292,Z2451,Z2451⟩,Z3500⟩,⟨⟨(R u65 Z847 65),(R (R Z5193 u22 22) u26 26),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1822 36),Z5836,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2659,Z7476,Z2659,Z2659⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3939,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z903 84),(R (R Z5225 u22 22) u29 29),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1899,Z5861,Z1899,Z1899⟩,⟨(R u84 Z2696 84),Z7552,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u7 Z308 7),Z4595,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1073 u69 69),(R Z5371 u26 26),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u36 Z2049 36),Z6855,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u128 Z2922 128),Z7721,(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨(R u74 Z487 74),Z4804,(R u74 Z487 74),(R u74 Z487 74)⟩,⟨(R Z1366 u28 28),Z5491,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u44 Z2261 44),Z7173,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u128 (R u126 Z3302 126) 128),Z7834,(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4938 u14 14) u26 26) u29 29),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1703 65),Z5773,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2538 121),(R Z7355 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4239 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z948 84),(R Z5271 u22 22),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1928,Z6756,Z1928,Z1928⟩,⟨(R (R Z2766 u118 118) u125 125),Z7598,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),Z4663,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),(R Z5387 u26 26),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2095 57),Z6876,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3018,(R Z7749 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z529,Z4861,Z529,Z529⟩,⟨(R u84 Z1428 84),(R Z5547 u29 29),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7226,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3373⟩,⟨⟨(R u71 Z746 71),(R (R Z4970 u14 14) u29 29),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1758,Z5790,Z1758,Z1758⟩,⟨Z2596,(R Z7413 u28 28),Z2596,Z2596⟩,Z3735⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4298 u26 26),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u84 Z1007 84),(R Z5301 u22 22),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1976 u110 110) u118 118),Z6785,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2853,Z7632,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z367 71),(R Z4744 u14 14),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1182,(R Z5403 u26 26),Z1182,Z1182⟩,⟨(R u44 Z2194 44),Z6934,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u121 Z3057 121),Z7771,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u74 Z575 74),Z4882,(R u74 Z575 74),(R u74 Z575 74)⟩,⟨(R Z1499 u125 125),(R Z5584 u29 29),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2433,Z7263,Z2433,Z2433⟩,Z3443⟩,⟨⟨(R Z805 u96 96),(R Z5039 u14 14),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1802,Z5814,Z1802,Z1802⟩,⟨Z2643,Z7456,Z2643,Z2643⟩,Z3789⟩⟩,⟨⟨⟨Z286,(R Z4411 u29 29),Z286,Z286⟩,⟨Z1023,(R (R Z5330 u26 26) u29 29),Z1023,Z1023⟩,⟨(R u71 Z2016 71),Z6833,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2877,(R Z7688 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R u74 Z467 74),(R Z4783 u22 22),(R u74 Z467 74),(R u74 Z467 74)⟩,⟨(R u121 Z1270 121),(R Z5421 u29 29),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u44 Z2245 44),(R Z6999 u28 28),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7797,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z632,Z4902,Z632,Z632⟩,⟨(R Z1603 u96 96),Z5742,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u44 Z2459 44),Z7301,(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3506⟩,⟨⟨(R u65 Z854 65),(R (R Z5199 u22 22) u26 26),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5841,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2663,Z7481,Z2663,Z2663⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3862,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R Z5204 u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u36 Z1831 36),Z5850,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2668,Z7506,Z2668,Z2668⟩⟩,⟨⟨Z291,Z4543,Z291,Z291⟩,⟨Z1050,(R (R Z5335 u26 26) u29 29),Z1050,Z1050⟩,⟨(R u71 Z2023 71),(R Z6842 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2897,(R Z7694 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R u74 Z476 74),(R Z4790 u26 26),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R u121 Z1279 121),(R Z5428 u29 29),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 (R u36 Z2250 36) 44),Z7010,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u128 Z3246 128),Z7809,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R Z646 u69 69),(R (R Z4926 u14 14) u22 22),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u32 (R u30 Z1620 30) 32),Z5754,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨(R u128 Z2488 128),Z7327,(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4042,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z909,(R (R Z5231 u22 22) u29 29),Z909,Z909⟩,⟨Z1908,Z5868,Z1908,Z1908⟩,⟨(R u84 Z2710 84),Z7582,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u71 Z320 71),Z4614,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1108,(R Z5376 u26 26),Z1108,Z1108⟩,⟨Z2071,Z6861,Z2071,Z2071⟩,⟨(R u57 Z2940 57),(R Z7736 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u74 Z492 74),(R Z4817 u29 29),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1374,Z5502,Z1374,Z1374⟩,⟨(R (R Z2318 u46 46) u61 61),Z7193,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3321,Z7848,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4945 u14 14) u26 26),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1718,Z5778,Z1718,Z1718⟩,⟨(R u121 Z2548 121),Z7365,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3671⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4273 u26 26),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z969,(R Z5277 u22 22),Z969,Z969⟩,⟨(R (R Z1948 u46 46) u54 54),Z6762,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2825,Z7605,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z340 7),Z4691,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),(R Z5392 u26 26),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),Z6905,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3029 57),(R Z7756 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z541,Z4867,Z541,Z541⟩,⟨Z1436,(R Z5558 u29 29),Z1436,Z1436⟩,⟨Z2407,Z7246,Z2407,Z2407⟩,Z3384⟩,⟨⟨Z758,(R (R Z4977 u14 14) u29 29),Z758,Z758⟩,⟨Z1763,Z5796,Z1763,Z1763⟩,⟨(R (R Z2611 u118 118) u122 122),Z7442,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3754⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4311 u26 26),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z1012 84),(R Z5310 u22 22),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u7 Z1987 7),Z6791,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2862,Z7652,Z2862,Z2862⟩⟩,⟨⟨Z387,(R Z4749 u14 14),Z387,Z387⟩,⟨Z1212,(R Z5408 u26 26),Z1212,Z1212⟩,⟨Z2230,Z6965,Z2230,Z2230⟩,⟨Z3071,Z7777,Z3071,Z3071⟩⟩,⟨⟨(R u74 Z584 74),Z4887,(R u74 Z584 74),(R u74 Z584 74)⟩,⟨(R u32 Z1563 32),Z5714,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2440,Z7275,Z2440,Z2440⟩,Z3470⟩,⟨⟨Z811,(R Z5045 u14 14),Z811,Z811⟩,⟨(R Z1814 u100 100),Z5820,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2649,Z7463,Z2649,Z2649⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3875,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z892 84),(R (R Z5208 u22 22) u29 29),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u44 (R u36 Z1835 36) 44),Z5854,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u36 Z2674 36),(R Z7526 u28 28),(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R Z295 u69 69),Z4567,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1056,(R (R Z5339 u26 26) u29 29),Z1056,Z1056⟩,⟨Z2032,(R Z6847 u28 28),Z2032,Z2032⟩,⟨(R (R Z2904 u54 54) u64 64),Z7704,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u74 Z480 74),(R Z4794 u26 26),(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R u74 Z1322 74),Z5474,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R u44 Z2254 44),Z7022,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3256,Z7821,Z3256,Z3256⟩⟩,⟨⟨(R Z651 u69 69),(R (R Z4931 u14 14) u22 22),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u65 Z1689 65),Z5759,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2502 u108 108) u110 110),Z7337,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4059 u14 14) u26 26),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z938 u20 20),(R Z5258 u22 22),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1919 u69 69),Z6724,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7590 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),Z4627,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5380 u26 26),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2079 u100 100),Z6867,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u121 Z2955 121),(R Z7741 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z515,(R Z4825 u29 29),Z515,Z515⟩,⟨Z1389,(R Z5533 u29 29),Z1389,Z1389⟩,⟨Z2332,Z7200,Z2332,Z2332⟩,Z3335⟩,⟨⟨(R u7 Z725 7),(R (R Z4949 u14 14) u26 26),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1729,Z5782,Z1729,Z1729⟩,⟨Z2560,Z7377,Z2560,Z2560⟩,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4279 u26 26),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1000 84),(R Z5283 u22 22),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1954,Z6770,Z1954,Z1954⟩,⟨Z2831,Z7615,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z344 7),Z4727,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1165 71),(R Z5396 u26 26),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2126 121),Z6923,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3034 57),(R Z7761 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z546,Z4872,Z546,Z546⟩,⟨Z1485,(R Z5565 u29 29),Z1485,Z1485⟩,⟨Z2417,(R Z7252 u28 28),Z2417,Z2417⟩,Z3390⟩,⟨⟨Z785,(R Z5019 u14 14),Z785,Z785⟩,⟨(R u36 Z1771 36),Z5800,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2620,(R Z7446 u28 28),Z2620,Z2620⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4355,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1016 84),(R Z5320 u26 26),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u7 Z1995 7),Z6810,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2866,Z7661,Z2866,Z2866⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4775 u22 22),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1224,(R Z5412 u26 26),Z1224,Z1224⟩,⟨(R Z2237 u108 108),(R Z6982 u28 28),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u128 Z3115 128),Z7782,(R u128 Z3115 128),(R u128 Z3115 128)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z4892,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1592,Z5724,Z1592,Z1592⟩,⟨Z2448,Z7280,Z2448,Z2448⟩,Z3489⟩,⟨⟨(R u65 Z840 65),(R Z5054 u14 14),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1819 36),Z5824,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2656,Z7471,Z2656,Z2656⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z899,(R Z5218 u22 22),Z899,Z899⟩,⟨Z1871,Z5858,Z1871,Z1871⟩,⟨(R u36 Z2683 36),Z7537,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R u7 Z304 7),Z4585,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1067,(R Z5366 u26 26),Z1067,Z1067⟩,⟨(R u36 Z2042 36),Z6851,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u128 Z2913 128),Z7715,(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨(R u74 Z484 74),(R Z4798 u26 26),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1358,Z5480,Z1358,Z1358⟩,⟨(R u44 Z2258 44),Z7028,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u128 (R u126 Z3292 126) 128),Z7830,(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩⟩,⟨⟨(R u74 Z689 74),(R (R Z4935 u14 14) u22 22),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u65 Z1698 65),Z5770,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2516 57),Z7347,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4191 u22 22) u26 26),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z944 84),(R Z5268 u22 22),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1923 u69 69),Z6752,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R Z2745 u61 61),(R Z7595 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z332 71),Z4647,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1132 7),(R Z5384 u26 26),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,Z6872,Z2083,Z2083⟩,⟨(R u121 Z2962 121),(R Z7746 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z523,Z4856,Z523,Z523⟩,⟨Z1393,(R Z5542 u29 29),Z1393,Z1393⟩,⟨(R (R Z2342 u110 110) u125 125),Z7220,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3355⟩,⟨⟨(R u71 Z740 71),(R Z4964 u14 14),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1755,Z5786,Z1755,Z1755⟩,⟨(R (R Z2585 u54 54) u58 58),Z7390,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4291 u26 26),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1004 84),(R Z5297 u22 22),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1973 u118 118),Z6777,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2842,Z7621,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4737 u14 14) u29 29),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1172 71),(R Z5400 u26 26),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u74 Z2171 74),Z6927,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u121 Z3048 121),(R Z7768 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u44 Z564 44),Z4876,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5579 u29 29),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2429,Z7258,Z2429,Z2429⟩,Z3427⟩,⟨⟨Z797,(R Z5036 u14 14),Z797,Z797⟩,⟨Z1779,Z5806,Z1779,Z1779⟩,⟨Z2635,(R Z7451 u28 28),Z2635,Z2635⟩,Z3782⟩⟩,⟨⟨⟨(R Z270 u22 22),(R Z4391 u29 29),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u84 Z1020 84),(R Z5325 u26 26),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u71 Z2010 71),Z6823,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2874,Z7676,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z428 65),(R Z4780 u22 22),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1251 57),(R Z5416 u26 26),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2241,(R Z6994 u28 28),Z2241,Z2241⟩,⟨(R (R Z3232 u61 61) u64 64),Z7789,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z628,Z4897,Z628,Z628⟩,⟨(R Z1600 u96 96),Z5738,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2452,Z7295,Z2452,Z2452⟩,Z3501⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5194 u22 22) u26 26) u29 29),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z5837,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨Z2660,Z7477,Z2660,Z2660⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3995 u29 29),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z904 84),(R (R Z5227 u22 22) u29 29),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1900,Z5862,Z1900,Z1900⟩,⟨(R u84 Z2699 84),Z7555,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u7 Z309 7),Z4599,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1074 u69 69),(R Z5372 u26 26),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2054,Z6856,Z2054,Z2054⟩,⟨Z2923,Z7732,Z2923,Z2923⟩⟩,⟨⟨(R u74 Z488 74),Z4806,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1368,Z5492,Z1368,Z1368⟩,⟨(R u44 (R u36 Z2262 36) 44),(R Z7178 u28 28),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨(R u128 (R u126 Z3304 126) 128),Z7835,(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4941 u14 14) u26 26),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1704 65),Z5774,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2541 121),(R Z7356 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3619⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4251 u22 22),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u84 Z950 84),(R Z5273 u22 22),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1931,Z6757,Z1931,Z1931⟩,⟨(R (R Z2767 u118 118) u125 125),Z7599,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),Z4666,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),(R Z5388 u26 26),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2102 57),Z6877,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3019 57),(R Z7751 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z532,Z4862,Z532,Z532⟩,⟨(R u84 Z1429 84),(R Z5548 u29 29),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2401,Z7232,Z2401,Z2401⟩,Z3375⟩,⟨⟨(R u71 Z748 71),(R (R Z4972 u14 14) u29 29),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1759 u100 100),Z5791,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2602,Z7417,Z2602,Z2602⟩,Z3737⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4299 u26 26),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1008 84),(R Z5304 u22 22),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1977,Z6786,Z1977,Z1977⟩,⟨Z2854,Z7637,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z368 71),(R Z4745 u14 14),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u32 Z1191 32),(R Z5404 u26 26),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u44 Z2196 44),Z6937,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u121 Z3058 121),Z7773,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z577,Z4883,Z577,Z577⟩,⟨Z1553,(R Z5585 u29 29),Z1553,Z1553⟩,⟨Z2434,Z7265,Z2434,Z2434⟩,Z3445⟩,⟨⟨(R Z807 u96 96),(R Z5040 u14 14),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1803,Z5815,Z1803,Z1803⟩,⟨Z2644,Z7458,Z2644,Z2644⟩,Z3801⟩⟩,⟨⟨⟨Z287,(R Z4419 u29 29),Z287,Z287⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R Z5331 u26 26) u29 29),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R u71 Z2018 71),Z6834,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2878,(R Z7689 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u74 Z469 74),(R Z4784 u26 26),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R u121 Z1271 121),(R Z5422 u29 29),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u44 Z2246 44),(R Z7000 u28 28),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u128 Z3242 128),Z7798,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z635,Z4903,Z635,Z635⟩,⟨(R Z1604 u96 96),Z5744,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u44 Z2461 44),Z7302,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3517⟩,⟨⟨(R u65 Z856 65),(R (R Z5200 u22 22) u26 26),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z5842,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2664,Z7482,Z2664,Z2664⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3864,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z5205 u22 22) u26 26),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u44 (R u36 Z1832 36) 44),Z5851,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u36 Z2669 36),Z7516,(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨Z292,Z4551,Z292,Z292⟩,⟨Z1051,(R (R Z5336 u26 26) u29 29),Z1051,Z1051⟩,⟨Z2024,(R Z6843 u28 28),Z2024,Z2024⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7695 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u74 Z477 74),(R Z4791 u26 26),(R u74 Z477 74),(R u74 Z477 74)⟩,⟨(R u121 Z1280 121),(R Z5429 u29 29),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 (R u36 Z2251 36) 44),Z7016,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u128 Z3247 128),Z7810,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R Z647 u69 69),(R (R Z4927 u14 14) u22 22),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),Z5755,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨Z2489,(R Z7333 u28 28),Z2489,Z2489⟩,Z3545⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4046,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z910,(R (R Z5232 u22 22) u29 29),Z910,Z910⟩,⟨Z1909,Z5869,Z1909,Z1909⟩,⟨(R Z2713 u100 100),Z7585,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R u71 Z321 71),Z4618,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1114,(R Z5377 u26 26),Z1114,Z1114⟩,⟨Z2072,Z6863,Z2072,Z2072⟩,⟨(R u57 Z2941 57),(R Z7738 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z493,(R Z4819 u29 29),Z493,Z493⟩,⟨Z1381,Z5506,Z1381,Z1381⟩,⟨(R (R Z2319 u46 46) u61 61),Z7195,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3325,Z7852,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4946 u14 14) u26 26),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1723 36),Z5779,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u121 Z2550 121),Z7367,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4274 u26 26),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z997 84),(R Z5278 u22 22),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6763,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2826,Z7606,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z341 7),Z4703,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1158 71),(R Z5393 u26 26),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2121 121),Z6911,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3030 57),(R Z7757 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z543,Z4868,Z543,Z543⟩,⟨(R u84 Z1440 84),(R Z5560 u29 29),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2412,(R Z7248 u28 28),Z2412,Z2412⟩,Z3385⟩,⟨⟨(R u32 Z775 32),(R Z5008 u14 14),(R u32 Z775 32),(R u32 Z775 32)⟩,⟨(R Z1764 u100 100),Z5797,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2612 u118 118) u122 122),Z7443,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4327,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1013 84),(R Z5312 u22 22),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1990 7),Z6798,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2863,Z7653,Z2863,Z2863⟩⟩,⟨⟨(R u1 Z398 1),(R Z4750 u14 14),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1215 84),(R Z5409 u26 26),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2232,(R Z6972 u28 28),Z2232,Z2232⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7779,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u74 Z586 74),Z4888,(R u74 Z586 74),(R u74 Z586 74)⟩,⟨(R Z1579 u29 29),Z5715,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2443,Z7276,Z2443,Z2443⟩,Z3471⟩,⟨⟨(R u1 Z814 1),(R Z5049 u14 14),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1815 u100 100),Z5821,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2651,Z7466,Z2651,Z2651⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3880,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z894 84),(R Z5211 u22 22),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u44 (R u36 Z1836 36) 44),Z5855,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨Z2677,(R Z7528 u28 28),Z2677,Z2677⟩⟩,⟨⟨(R Z296 u69 69),Z4571,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1058,(R Z5363 u26 26),Z1058,Z1058⟩,⟨Z2033,Z6848,Z2033,Z2033⟩,⟨(R u128 Z2909 128),Z7706,(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨(R u74 Z481 74),(R Z4795 u26 26),(R u74 Z481 74),(R u74 Z481 74)⟩,⟨(R u74 Z1328 74),Z5475,(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R u44 Z2255 44),Z7024,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3257,Z7824,Z3257,Z3257⟩⟩,⟨⟨(R u74 Z679 74),(R (R Z4932 u14 14) u22 22),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R u65 Z1692 65),Z5760,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,Z7338,Z2507,Z2507⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4094 u14 14),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z940 u20 20),(R Z5261 u22 22),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1920 u69 69),Z6725,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7591 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),Z4635,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5381 u26 26),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2080,Z6868,Z2080,Z2080⟩,⟨(R u121 Z2956 121),(R Z7742 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z518,Z4850,Z518,Z518⟩,⟨Z1390,(R Z5534 u29 29),Z1390,Z1390⟩,⟨Z2334,Z7208,Z2334,Z2334⟩,Z3351⟩,⟨⟨(R u71 Z733 71),(R (R Z4950 u14 14) u26 26),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1743,Z5783,Z1743,Z1743⟩,⟨Z2576,Z7381,Z2576,Z2576⟩,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4282 u26 26),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1001 84),(R Z5284 u22 22),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1957,Z6771,Z1957,Z1957⟩,⟨Z2833,Z7616,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4734 u14 14) u22 22),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),(R Z5397 u26 26),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2128 121),Z6924,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3045 121),(R Z7762 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z551,Z4873,Z551,Z551⟩,⟨Z1487,(R Z5570 u29 29),Z1487,Z1487⟩,⟨Z2423,(R Z7254 u28 28),Z2423,Z2423⟩,Z3422⟩,⟨⟨Z788,(R Z5022 u14 14),Z788,Z788⟩,⟨(R u36 Z1773 36),Z5801,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2623,(R Z7447 u28 28),Z2623,Z2623⟩,Z3776⟩⟩,⟨⟨⟨Z247,Z4359,Z247,Z247⟩,⟨(R u84 Z1017 84),(R Z5322 u26 26),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1996 7),Z6811,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2869,Z7667,Z2869,Z2869⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4776 u22 22),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u84 Z1227 84),(R Z5413 u26 26),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2238 u108 108),Z6986,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3121 u108 108) u122 122),Z7784,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R (R Z623 u14 14) u29 29),Z4893,(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨Z1594,Z5725,Z1594,Z1594⟩,⟨Z2449,Z7281,Z2449,Z2449⟩,Z3491⟩,⟨⟨(R u65 Z843 65),(R Z5055 u14 14),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z5827,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨Z2657,Z7472,Z2657,Z2657⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3884,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z901 84),(R Z5219 u22 22),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1879,Z5859,Z1879,Z1879⟩,⟨Z2693,Z7538,Z2693,Z2693⟩⟩,⟨⟨(R u7 Z305 7),Z4587,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1070 u69 69),(R Z5369 u26 26),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2044,Z6853,Z2044,Z2044⟩,⟨Z2914,Z7718,Z2914,Z2914⟩⟩,⟨⟨(R u74 Z485 74),(R Z4799 u29 29),(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R Z1362 u28 28),Z5487,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u44 (R u36 Z2259 36) 44),Z7035,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨(R u128 (R u126 Z3293 126) 128),Z7831,(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4936 u14 14) u22 22),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u65 Z1700 65),Z5771,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2518 57),Z7348,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3613⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4218 u22 22),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u84 Z945 84),(R Z5269 u22 22),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1924,(R Z6754 u28 28),Z1924,Z1924⟩,⟨Z2757,(R Z7596 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4655,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1135 7),(R Z5385 u26 26),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2086 57),Z6873,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2963 121),(R Z7747 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z525,Z4857,Z525,Z525⟩,⟨(R u84 Z1422 84),(R Z5543 u29 29),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7221,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3357⟩,⟨⟨(R u71 Z742 71),(R (R Z4968 u14 14) u29 29),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1756,Z5787,Z1756,Z1756⟩,⟨(R (R Z2586 u54 54) u58 58),Z7391,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4295 u26 26),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1005 84),(R Z5298 u22 22),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z6783 u28 28),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2848,Z7630,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z365 71),(R Z4741 u14 14),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1174 71),(R Z5401 u26 26),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z6929,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨(R u121 Z3055 121),Z7769,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u74 Z573 74),Z4877,(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5580 u29 29),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2431,Z7259,Z2431,Z2431⟩,Z3428⟩,⟨⟨Z799,(R Z5037 u14 14),Z799,Z799⟩,⟨Z1782,Z5810,Z1782,Z1782⟩,⟨Z2640,(R Z7452 u28 28),Z2640,Z2640⟩,Z3784⟩⟩,⟨⟨⟨(R (R Z271 u14 14) u22 22),(R Z4399 u29 29),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R u84 Z1021 84),(R Z5326 u26 26),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u71 Z2012 71),Z6831,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2875,Z7677,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z430 65),(R Z4781 u22 22),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1265 121),(R Z5417 u26 26),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u44 Z2243 44),(R Z6995 u28 28),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7790,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z629,Z4899,Z629,Z629⟩,⟨(R Z1601 u96 96),Z5739,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2453,Z7298,Z2453,Z2453⟩,Z3503⟩,⟨⟨(R u65 Z851 65),(R (R Z5197 u22 22) u26 26),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1824 36),Z5838,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2661,Z7478,Z2661,Z2661⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4014,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z905 84),(R (R Z5228 u22 22) u29 29),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1902,Z5864,Z1902,Z1902⟩,⟨(R u84 Z2701 84),Z7566,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u7 Z310 7),Z4607,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1075 u69 69),(R Z5373 u26 26),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2058,Z6857,Z2058,Z2058⟩,⟨(R u128 Z2924 128),(R Z7733 u28 28),(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨(R u74 Z489 74),Z4807,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1369,Z5496,Z1369,Z1369⟩,⟨Z2295,Z7179,Z2295,Z2295⟩,⟨(R u128 (R Z3315 u96 96) 128),Z7836,(R u128 (R Z3315 u96 96) 128),(R u128 (R Z3315 u96 96) 128)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4942 u14 14) u26 26),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1706,Z5775,Z1706,Z1706⟩,⟨(R u121 Z2542 121),(R Z7357 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4255 u26 26),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z952 84),(R Z5274 u22 22),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1937,Z6758,Z1937,Z1937⟩,⟨(R (R Z2769 u118 118) u125 125),Z7602,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),Z4671,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),(R Z5389 u26 26),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2112 121),Z6881,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3020 57),(R Z7752 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z535,Z4864,Z535,Z535⟩,⟨Z1430,(R Z5549 u29 29),Z1430,Z1430⟩,⟨Z2402,(R Z7238 u28 28),Z2402,Z2402⟩,Z3376⟩,⟨⟨(R u71 Z749 71),(R (R Z4973 u14 14) u29 29),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1760 u100 100),Z5793,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2607 u118 118) u122 122),Z7428,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3738⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4303 u26 26),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1009 84),(R Z5305 u22 22),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u7 Z1981 7),Z6787,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2855,(R Z7646 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z369 71),(R Z4746 u14 14),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u32 Z1202 32),(R Z5405 u26 26),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u44 Z2198 44),Z6940,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u121 Z3059 121),Z7774,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z578,Z4884,Z578,Z578⟩,⟨(R u32 Z1559 32),(R Z5586 u29 29),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2437,Z7266,Z2437,Z2437⟩,Z3446⟩,⟨⟨(R Z808 u96 96),(R Z5041 u14 14),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1805,Z5816,Z1805,Z1805⟩,⟨Z2645,Z7459,Z2645,Z2645⟩,Z3803⟩⟩,⟨⟨⟨Z288,Z4523,Z288,Z288⟩,⟨(R Z1046 u22 22),(R (R Z5332 u26 26) u29 29),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u71 Z2019 71),(R Z6839 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2884,(R Z7690 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R u74 Z470 74),(R (R Z4785 u26 26) u29 29),(R u74 Z470 74),(R u74 Z470 74)⟩,⟨(R u121 Z1274 121),(R Z5424 u29 29),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u44 (R u36 Z2247 36) 44),Z7001,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u128 Z3243 128),Z7801,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z637,(R (R (R Z4921 u14 14) u22 22) u26 26),Z637,Z637⟩,⟨(R u32 (R u30 Z1608 30) 32),Z5745,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2463,Z7314,Z2463,Z2463⟩,Z3519⟩,⟨⟨Z859,(R (R Z5201 u22 22) u26 26),Z859,Z859⟩,⟨(R u36 Z1828 36),Z5843,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2665,Z7488,Z2665,Z2665⟩,Z3859⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38349 ok38349)
