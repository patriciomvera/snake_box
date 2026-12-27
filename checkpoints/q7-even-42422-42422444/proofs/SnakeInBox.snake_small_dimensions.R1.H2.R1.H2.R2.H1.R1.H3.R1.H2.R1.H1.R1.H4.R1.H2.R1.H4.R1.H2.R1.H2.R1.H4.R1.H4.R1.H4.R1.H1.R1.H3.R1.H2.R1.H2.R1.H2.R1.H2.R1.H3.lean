import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s42987 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326247) (lf 7010483408616565243930) (lf 57349)) (node (lf 123708011454609) (lf 128652189499498) (lf 123708011454609) (lf 123708011454609)) (node (lf 15235375299) (lf 8486421110491804434490) (lf 15235375299) (lf 15235375299)) (node (lf 14832853149) (lf 7674728314962298044424) (lf 14832853149) (lf 14832853149))) (node (node (lf 79174032212100) (lf 3539285) (lf 7453313356075991760928) (lf 79174032212100)) (node (lf 10920724719606218145800) (lf 1053928082228723740) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 58829979639883) (lf 9150611986836148224064) (lf 58829979639883) (lf 58829979639883)) (node (lf 15772442787) (lf 7969714092754625363980) (lf 15772442787) (lf 15772442787))) (node (node (lf 10805715081) (lf 85771235541020) (lf 7010591501604692099110) (lf 10805715081)) (node (lf 12819226795) (lf 1117010363385823272) (lf 12819226795) (lf 12819226795)) (node (lf 16040714439) (lf 9150639020528540401750) (lf 16040714439) (lf 16040714439)) (node (lf 1067481769849749676) (lf 6789122476433113088020) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10330573028833030733832) (lf 1008908580441292858) (lf 7674737348549831868472) (lf 10330573028833030733832)) (node (lf 4362543145) (lf 1008900882047959084) (lf 4362543145) (lf 4362543145)) (node (lf 119311441748167) (lf 7453160220494521352200) (lf 119311441748167) (lf 119311441748167)) (node (lf 991297) (lf 7969714098252183502870) (lf 991297) (lf 991297)))) (node (node (node (lf 1597573) (lf 3244337) (lf 7674593216869081333786) (lf 1597573)) (node (lf 15235080355) (lf 7084324429206577840156) (lf 15235080355) (lf 15235080355)) (node (lf 13758931077) (lf 981886980865081402) (lf 13758931077) (lf 13758931077)) (node (lf 12913153249393756454942) (lf 5903624713299868942348) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 81000833945388945089052676) (lf 3318163) (lf 8781559994178788212768) (lf 81000833945388945089052676)) (node (lf 129204361715875) (lf 105557411676200) (lf 129204361715875) (lf 129204361715875)) (node (lf 8634004080183119200394) (lf 8486511192379956658252) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 61029808136231) (lf 6789194529629104635916) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 12013723795) (lf 9328574504) (lf 7969903258232626429990) (lf 12013723795)) (node (lf 62126769446953) (lf 136347495825448) (lf 62126769446953) (lf 62126769446953)) (node (lf 14027432081) (lf 9150612004428334268512) (lf 14027432081) (lf 14027432081)) (node (lf 1076488969238724782) (lf 7453232284685629177876) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 981870491076804746) (lf 1008918476045942860) (lf 7969903274725300846660) (lf 981870491076804746)) (node (lf 102816351084699) (lf 1116994970222805046) (lf 102816351084699) (lf 102816351084699)) (node (lf 9076798002144061472918) (lf 6272613635771236352008) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3211529) (lf 7305658333195195957270) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 7674755346455666966554) (lf 1409392645)) (node (lf 11611185285) (lf 7896071240443822080028) (lf 11611185285) (lf 11611185285)) (node (lf 14430036163) (lf 8265060184905422045248) (lf 14430036163) (lf 14430036163)) (node (lf 6510338129) (lf 6124994649384040972300) (lf 6510338129) (lf 6510338129))) (node (node (lf 647185) (lf 3441003) (lf 8781415881189735350308) (lf 647185)) (node (lf 1351106279510409228) (lf 102262098051112) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 112713566560397) (lf 963886876006727764) (lf 112713566560397) (lf 112713566560397)) (node (lf 9076870067985174806694) (lf 7674737324360576057356) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1237015) (lf 126453166161960) (lf 7674755355251759988778) (lf 1237015)) (node (lf 1532083) (lf 9150422824656682041388) (lf 1532083) (lf 1532083)) (node (lf 14430134419) (lf 5460866824533992112136) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 7453367392674450538516) (lf 1728691) (lf 1728691))) (node (node (lf 121506572230805) (lf 1035945568885194763) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953575611) (lf 1008922871206674486) (lf 12953575611) (lf 12953575611)) (node (lf 136903762043093) (lf 7674584199774221926408) (lf 136903762043093) (lf 136903762043093)) (node (lf 3358995) (lf 7453277321781414592534) (lf 3358995) (lf 3358995)))) (node (node (node (lf 7231862348606289805445) (lf 3244363) (lf 7305658338692754096160) (lf 7231862348606289805445)) (node (lf 1035923583015338118) (lf 963856089681149980) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1712325) (lf 8412679173491640680512) (lf 1712325) (lf 1712325)) (node (lf 1013430876934635680) (lf 7010456379322219577356) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 927837190414745734) (lf 3252619) (lf 8781541981979301953572) (lf 927837190414745734)) (node (lf 1433647) (lf 1053954470104891432) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 8412697199984778100822) (lf 6376005711) (lf 6376005711)) (node (lf 130307900137643) (lf 8781325800401094754324) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 5972959255) (lf 119856096297014) (lf 7969903263730184568880) (lf 5972959255)) (node (lf 34638307680295) (lf 9150503889449974857772) (lf 34638307680295) (lf 34638307680295)) (node (lf 121510330671253) (lf 6272559592575707807752) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130745) (lf 6789095455934860443670) (lf 16712130745) (lf 16712130745))) (node (node (lf 6375596059) (lf 1035951066443415563) (lf 6375596059) (lf 6375596059)) (node (lf 106115624272032) (lf 1053965465221333046) (lf 106115624272032) (lf 106115624272032)) (node (lf 12765570287405265141786) (lf 6789194527430081380360) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3375389) (lf 7969849206241004863510) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 548869) (lf 3162411) (lf 7674566195271317061658) (lf 548869)) (node (lf 1008911880453062800) (lf 136348502524016) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 55531042086981) (lf 7896161328929044070458) (lf 55531042086981) (lf 55531042086981)) (node (lf 14832804045) (lf 7969885227341442498568) (lf 14832804045) (lf 14832804045))) (node (node (lf 352267) (lf 3490135) (lf 7453340377673756033056) (lf 352267)) (node (lf 58827831894059) (lf 837764092583575592) (lf 58827831894059) (lf 58827831894059)) (node (lf 99740291233317385855918090) (lf 1053947873438023744) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 195719848542276) (lf 7453223273088327909388) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 14027071633) (lf 963856091493089308) (lf 7674674288259443916838) (lf 14027071633)) (node (lf 16040583343) (lf 1117012562409111592) (lf 16040583343) (lf 16040583343)) (node (lf 62127843434573) (lf 8486529214475047567450) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856897103) (lf 7453205263087864905748) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 50031738724379) (lf 1116994971229945914) (lf 8191291218610912624696) (lf 50031738724379)) (node (lf 16644571321) (lf 1035922479812231212) (lf 16644571321) (lf 16644571321)) (node (lf 135804250415303) (lf 8781325793804024987656) (lf 135804250415303) (lf 135804250415303)) (node (lf 3162371) (lf 6493992586751244533782) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204363) (lf 3473719) (lf 7010528444612839030810) (lf 1204363)) (node (lf 1351717) (lf 774704905331245084) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 9150593969139103825978) (lf 117111747289221) (lf 117111747289221)) (node (lf 123710025195727) (lf 6493920523659648335884) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 95118293082253) (lf 3375461) (lf 6272640672762163413028) (lf 95118293082253)) (node (lf 8633859947400709554314) (lf 123151745204264) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679437) (lf 8486529206778466173004) (lf 1679437) (lf 1679437)) (node (lf 13208400242012120989734) (lf 7010591487311040937996) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 7748434236364146507923) (lf 112159514787880) (lf 8781587019075087368230) (lf 7748434236364146507923)) (node (lf 91882494649641645491191824) (lf 981879282806997036) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1728595) (lf 1053965465624068192) (lf 1728595) (lf 1728595)) (node (lf 974947) (lf 7969759133148945661972) (lf 974947) (lf 974947))) (node (node (lf 1286173) (lf 112159515082828) (lf 7674755370644922777670) (lf 1286173)) (node (lf 102816283967642) (lf 1008911876090232886) (lf 102816283967642) (lf 102816283967642)) (node (lf 66526426882133) (lf 7231844327605877866504) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178765) (lf 8191102048734865047574) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630683653) (lf 3178821) (lf 6125057710773940551712) (lf 4630683653)) (node (lf 1368103) (lf 8486367050803601473564) (lf 1368103) (lf 1368103)) (node (lf 15503909063) (lf 918839884616663104) (lf 15503909063) (lf 15503909063)) (node (lf 123710025212121) (lf 7010438364923710062604) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 647199) (lf 3244399) (lf 7305703376888051138596) (lf 647199)) (node (lf 95119232770189) (lf 963875879145439272) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301325) (lf 8486511196778003169364) (lf 121510062301325) (lf 121510062301325)) (node (lf 2040037) (lf 8781559983183671934988) (lf 2040037) (lf 2040037))) (node (node (lf 5838725143) (lf 136348502523944) (lf 7231952435987167510576) (lf 5838725143)) (node (lf 12550824083) (lf 8043645201829859950636) (lf 12550824083) (lf 12550824083)) (node (lf 1744981) (lf 6124949611188743929864) (lf 1744981) (lf 1744981)) (node (lf 8121147479) (lf 7969903248337021779988) (lf 8121147479) (lf 8121147479))) (node (node (lf 121506572181645) (lf 117657073221718) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581121) (lf 981902372551442486) (lf 1581121) (lf 1581121)) (node (lf 15101272277) (lf 6494001586253917896712) (lf 15101272277) (lf 15101272277)) (node (lf 3293463) (lf 8781442895090918227990) (lf 3293463) (lf 3293463)))) (node (node (node (lf 319495) (lf 3490125) (lf 8191102054232423186464) (lf 319495)) (node (lf 26940786663461) (lf 9150566931048665137180) (lf 26940786663461) (lf 26940786663461)) (node (lf 1613961) (lf 8265123235300205346880) (lf 1613961) (lf 1613961)) (node (lf 6778806307) (lf 7674539165976971395084) (lf 6778806307) (lf 6778806307))) (node (node (lf 3288473613) (lf 3449251) (lf 8191327236412815376420) (lf 3288473613)) (node (lf 7449485359) (lf 981901273039798312) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 9150566962934502342742) (lf 7449731147) (lf 7449731147)) (node (lf 129207851638955) (lf 6272586620770541846548) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 2214764553) (lf 126450682740747) (lf 8781623053369664536624) (lf 2214764553)) (node (lf 93696104730989123407855654) (lf 954857686519414828) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 990909030104334484) (lf 7453151213295266594824) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1933532) (lf 7969687076654419230742) (lf 1933532) (lf 1933532))) (node (node (lf 1318945) (lf 1117015861950873696) (lf 1318945) (lf 1318945)) (node (lf 1597507) (lf 1117018059967332406) (lf 1597507) (lf 1597507)) (node (lf 122610245066955) (lf 7453277314084833198088) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522845) (lf 7453376400973216923670) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 548875) (lf 3309867) (lf 6272631660065350516762) (lf 548875)) (node (lf 2885984291) (lf 85765531172892) (lf 2885984291) (lf 2885984291)) (node (lf 11953940565910645915652) (lf 8634031091878768312378) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1826911) (lf 8781559980984648679432) (lf 1826911) (lf 1826911))) (node (node (lf 1400971) (lf 3440987) (lf 7674728328156437577760) (lf 1400971)) (node (lf 90068884532267570048622602) (lf 963864884028997672) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129206509478091) (lf 9150539935839179931724) (lf 129206509478091) (lf 129206509478091)) (node (lf 195719848296484) (lf 6789149493632830849036) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1812111379) (lf 1053928084040663068) (lf 7453340380972290916390) (lf 1812111379)) (node (lf 35737416622121) (lf 123152819290152) (lf 35737416622121) (lf 35737416622121)) (node (lf 12396644407632502292496) (lf 1035947768579670106) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 13503521126143666798638) (lf 6125057704176870785044) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 85232590957989897477251082) (lf 1026926277217255488) (lf 7453376422963449479230) (lf 85232590957989897477251082)) (node (lf 32439015923739) (lf 864793387331960886) (lf 32439015923739) (lf 32439015923739)) (node (lf 135804653068487) (lf 6272586614173472079880) (lf 135804653068487) (lf 135804653068487)) (node (lf 3252619) (lf 7453223278585886048278) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597587) (lf 3440955) (lf 7453277323980437848090) (lf 1597587)) (node (lf 24741763391493) (lf 1053928081825644572) (lf 24741763391493) (lf 24741763391493)) (node (lf 47834057990211) (lf 9150611983537613340730) (lf 47834057990211) (lf 47834057990211)) (node (lf 122610245099727) (lf 7305577262904345001996) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 112711552835717) (lf 3506533) (lf 7305658340891777351716) (lf 112711552835717)) (node (lf 1417261) (lf 864793387331960872) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 9150621000632472748108) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577847527) (lf 7969822179145682452492) (lf 16577847527) (lf 16577847527))) (node (node (lf 5704425477) (lf 117657073008680) (lf 7453277332776530870314) (lf 5704425477)) (node (lf 864788446912544912) (lf 7084387488397454164012) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6107586627) (lf 9150621013826612281444) (lf 6107586627) (lf 6107586627)) (node (lf 811059) (lf 7453313349478921994260) (lf 811059) (lf 811059))) (node (node (lf 18143888187405) (lf 1035944469373550603) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356244511) (lf 105560632983606) (lf 35738356244511) (lf 35738356244511)) (node (lf 8120901719) (lf 8781370829800298774536) (lf 8120901719) (lf 8120901719)) (node (lf 3293453) (lf 7453250300183650320406) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074084997) (lf 3162439) (lf 7231862355198526914592) (lf 11074084997)) (node (lf 56628540153895) (lf 8412634117704157593628) (lf 56628540153895) (lf 56628540153895)) (node (lf 1630405) (lf 8265096213702441074752) (lf 1630405) (lf 1630405)) (node (lf 123710025113761) (lf 7969669056758351577100) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1187975) (lf 3342703) (lf 8191147092427720228900) (lf 1187975)) (node (lf 130304007577765) (lf 1035933474257109032) (lf 130304007577765) (lf 130304007577765)) (node (lf 8117504253868195217548) (lf 9150611997831264501844) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 61030076604459) (lf 6124994653782087483412) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 117657878806662) (lf 94567060602924) (lf 7305766433879904206896) (lf 117657878806662)) (node (lf 12416491669) (lf 8633941012189639344172) (lf 12416491669) (lf 12416491669)) (node (lf 12544182333624451366932) (lf 7453115184498247565320) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7986667575) (lf 8191291198819703324692) (lf 7986667575) (lf 7986667575))) (node (node (lf 990878240020267148) (lf 1035947767908483083) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35737953509409) (lf 1053959967663112246) (lf 35737953509409) (lf 35737953509409)) (node (lf 1117015867454570708) (lf 7453232278088559411208) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3490073) (lf 7453313350578433622038) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1368199) (lf 3260753) (lf 7231916398394055458848) (lf 1368199)) (node (lf 26940786663433) (lf 1008892085954936860) (lf 26940786663433) (lf 26940786663433)) (node (lf 1777801) (lf 8412724209487914467392) (lf 1777801) (lf 1777801)) (node (lf 15504023779) (lf 6272613637970259607564) (lf 15504023779) (lf 15504023779))) (node (node (lf 5435957257) (lf 3219847) (lf 7453250308979743342630) (lf 5435957257)) (node (lf 4228243495) (lf 116555749425192) (lf 4228243495) (lf 4228243495)) (node (lf 14027448523) (lf 1008923971792142422) (lf 14027448523) (lf 14027448523)) (node (lf 1062978719843958954) (lf 7305604288900155785236) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 5972860937) (lf 9329049654) (lf 7674701319752812838968) (lf 5972860937)) (node (lf 93696104730988573316399126) (lf 8486466138791496826924) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 52232775720983) (lf 6051207670890045292552) (lf 52232775720983) (lf 52232775720983)) (node (lf 16040845503) (lf 6272613643467817746454) (lf 16040845503) (lf 16040845503))) (node (node (lf 4362346525) (lf 1117018060974129252) (lf 4362346525) (lf 4362346525)) (node (lf 13356277955) (lf 1117021358502264886) (lf 13356277955) (lf 13356277955)) (node (lf 999920078253867210) (lf 8781442887394336833544) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3195173) (lf 8781559988681230073878) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1106053) (lf 3457325) (lf 6272640667264605274138) (lf 1106053)) (node (lf 12013838499) (lf 1035913683047612444) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289283) (lf 8634040099078023069754) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332690001951) (lf 8191327221019652587528) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 42333143965709) (lf 3162463) (lf 7969885240535582031904) (lf 42333143965709)) (node (lf 102815948431523) (lf 1035922479140667432) (lf 102815948431523) (lf 102815948431523)) (node (lf 120410416439491) (lf 8265123241897275113548) (lf 120410416439491) (lf 120410416439491)) (node (lf 1062975421309026468) (lf 6494019602851450667020) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 10403094675) (lf 1116978478823964700) (lf 7969876236634862157862) (lf 10403094675)) (node (lf 26941055115281) (lf 126451354222632) (lf 26941055115281) (lf 26941055115281)) (node (lf 14027448525) (lf 1117012562409291866) (lf 14027448525) (lf 14027448525)) (node (lf 16040943823) (lf 7453223277486374420500) (lf 16040943823) (lf 16040943823))) (node (node (lf 120407060603027) (lf 105562176880704) (lf 8191264200311683235902) (lf 120407060603027)) (node (lf 11584834533905444192282) (lf 1008908577555300406) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 9076798002144061571270) (lf 7453178234893030866952) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3514795) (lf 6494001593950499291158) (lf 3514795) (lf 3514795)))) (node (node (node (lf 872488965) (lf 3211583) (lf 7674674281662374150170) (lf 872488965)) (node (lf 10773096719422698307588) (lf 837755300114546716) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12027736546106338197510) (lf 1053944574903140410) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1008928926708973774) (lf 8191020978444014092300) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 7527046280383705464964) (lf 3457383) (lf 6494019616045590200356) (lf 7527046280383705464964)) (node (lf 26941055082509) (lf 981886979388424232) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082885) (lf 8265105231896812109908) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577781927) (lf 7969849200743446724620) (lf 16577781927) (lf 16577781927))) (node (node (lf 10537312389) (lf 125353386082344) (lf 7453340383171314171946) (lf 10537312389)) (node (lf 105564995960976) (lf 8043618180232095678508) (lf 105564995960976) (lf 105564995960976)) (node (lf 14295916739) (lf 1053968764158951526) (lf 14295916739) (lf 14295916739)) (node (lf 2023635) (lf 7305766418486741418004) (lf 2023635) (lf 2023635))) (node (node (lf 88521223397525) (lf 1117009264881107028) (lf 88521223397525) (lf 88521223397525)) (node (lf 11732417495893935505438) (lf 1053954470104891446) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 8120967257) (lf 6789140484234552836104) (lf 8120967257) (lf 8120967257)) (node (lf 3244303) (lf 6789194535126662774806) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221601413) (lf 3293511) (lf 6272640670563140157472) (lf 13221601413)) (node (lf 88859811120685952419553286) (lf 954848890426392604) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027382921) (lf 954868681635692608) (lf 14027382921) (lf 14027382921)) (node (lf 1013431976714764496) (lf 6125012663782550487052) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1695883) (lf 3391859) (lf 7969849213937586257956) (lf 1695883)) (node (lf 1062946280693907620) (lf 963882476215304232) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854109071898083468) (lf 1053958868554301524) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1630361895557480490) (lf 7010438369321756573716) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 3825393685) (lf 1116987274916986924) (lf 7969876242132420296752) (lf 3825393685)) (node (lf 12349374612) (lf 7896125292435443646508) (lf 12349374612) (lf 12349374612)) (node (lf 117112149942421) (lf 5682263782215928414216) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023639) (lf 6051225692985136201750) (lf 2023639) (lf 2023639))) (node (node (lf 4228128799) (lf 1117012563415990362) (lf 4228128799) (lf 4228128799)) (node (lf 106115691389089) (lf 119854284357686) (lf 106115691389089) (lf 106115691389089)) (node (lf 1558297154224275530) (lf 6494019600652427411464) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244315) (lf 8781478923887937257494) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2751537157) (lf 3391829) (lf 7969786161343779700768) (lf 2751537157)) (node (lf 31338833158153) (lf 1026906484464451612) (lf 31338833158153) (lf 31338833158153)) (node (lf 58829174317131) (lf 9150593972437638709312) (lf 58829174317131) (lf 58829174317131)) (node (lf 15772475619) (lf 7231844329804901122060) (lf 15772475619) (lf 15772475619))) (node (node (lf 9731940489) (lf 9060024331) (lf 7453277330577507614758) (lf 9731940489)) (node (lf 11879702695) (lf 1026938369496236072) (lf 11879702695) (lf 11879702695)) (node (lf 13893198023) (lf 9150611998930776129622) (lf 13893198023) (lf 13893198023)) (node (lf 15906726061) (lf 6051252713483388846100) (lf 15906726061) (lf 15906726061))) (node (node (lf 5973155873) (lf 954865384912748602) (lf 7674728341350577111096) (lf 5973155873)) (node (lf 66524816023607) (lf 8412697176895033917484) (lf 66524816023607) (lf 66524816023607)) (node (lf 103367511432038939215151174) (lf 6789077433839769534472) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 15973728446) (lf 7231844335302459260950) (lf 15973728446) (lf 15973728446))) (node (node (lf 87046201075363972919820304) (lf 126451354222603) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13624729795) (lf 864793390553235514) (lf 13624729795) (lf 13624729795)) (node (lf 999919527894007962) (lf 7453340364479616499720) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211559) (lf 6125039693076896153626) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 90117) (lf 3408169) (lf 7231844337501482516506) (lf 90117)) (node (lf 105563922071696) (lf 1117021359509012586) (lf 105563922071696) (lf 105563922071696)) (node (lf 8338874188302428700867) (lf 8633995063081749282874) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101305045) (lf 7969876220142187741192) (lf 15101305045) (lf 15101305045))) (node (node (lf 1138699) (lf 3359063) (lf 7674674284960909033504) (lf 1138699)) (node (lf 10920724719606218129416) (lf 9150638988642703196188) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 58829979607107) (lf 8634112159970596012096) (lf 58829979607107) (lf 58829979607107)) (node (lf 8634112179769926238370) (lf 6272631652368769122316) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 11879456905) (lf 837755301926486044) (lf 7231952430489609371686) (lf 11879456905)) (node (lf 16040452267) (lf 1026940568519524392) (lf 16040452267) (lf 16040452267)) (node (lf 16040845519) (lf 1117010363386036310) (lf 16040845519) (lf 16040845519)) (node (lf 1957999) (lf 7010483405318030360596) (lf 1957999) (lf 1957999))) (node (node (lf 1269787) (lf 1035930175722176523) (lf 7969885253729721565240) (lf 1269787)) (node (lf 66524816023593) (lf 9150593961442522431532) (lf 66524816023593) (lf 66524816023593)) (node (lf 119311441748119) (lf 7674521149379438624776) (lf 119311441748119) (lf 119311441748119)) (node (lf 925793) (lf 8781370837496880168982) (lf 925793) (lf 925793)))) (node (node (node (lf 1204359) (lf 3309873) (lf 7969741122048971030554) (lf 1204359)) (node (lf 12013887651) (lf 7527046286976412385308) (lf 12013887651) (lf 12013887651)) (node (lf 15369674949) (lf 9150566947541339553850) (lf 15369674949) (lf 15369674949)) (node (lf 12913153249393488019486) (lf 6051198665889813790732) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 81000834017446539126980612) (lf 3342687) (lf 7969930276531855818784) (lf 81000834017446539126980612)) (node (lf 129205167055019) (lf 112155286749224) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634058124478226456714) (lf 8634085144969901506636) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 13208400242012121219142) (lf 7010555458514021908492) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 14161207443) (lf 102263641554984) (lf 8191264187117543702566) (lf 14161207443)) (node (lf 62126769446929) (lf 864785690750533676) (lf 62126769446929) (lf 62126769446929)) (node (lf 123709085556881) (lf 8634112177562782056544) (lf 123709085556881) (lf 123709085556881)) (node (lf 7584211025) (lf 7969741118750436147220) (lf 7584211025) (lf 7584211025))) (node (node (lf 981886983818403978) (lf 1026932874555457612) (lf 7969930296323065118788) (lf 981886983818403978)) (node (lf 104466155454634) (lf 918839882200645686) (lf 104466155454634) (lf 104466155454634)) (node (lf 9076798001593970114710) (lf 6493974564656153624584) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227913) (lf 7453232285785140805654) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483134469) (lf 3408193) (lf 7969903251635556663322) (lf 2483134469)) (node (lf 15369347237) (lf 8043645193033766928412) (lf 15369347237) (lf 15369347237)) (node (lf 15503777987) (lf 8412634137495366893632) (lf 15503777987) (lf 15503777987)) (node (lf 53332689952801) (lf 6272568601973985820684) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 385035) (lf 3457387) (lf 6789194542823244169252) (lf 385035)) (node (lf 97318390292645) (lf 1116994970222805032) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886871693) (lf 9150548947436481200212) (lf 130305886871693) (lf 130305886871693)) (node (lf 16711999717) (lf 7674755338759085572108) (lf 16711999717) (lf 16711999717))) (node (node (lf 3691175955) (lf 128652189450280) (lf 7969903260431649685546) (lf 3691175955)) (node (lf 1466531) (lf 7527136367765052981292) (lf 1466531) (lf 1466531)) (node (lf 14698569923) (lf 5682227753418909384712) (lf 14698569923) (lf 14698569923)) (node (lf 135255098540210) (lf 7674728321559367811092) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 88521223348365) (lf 1035945571368353878) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953575599) (lf 1053958868151468086) (lf 12953575599) (lf 12953575599)) (node (lf 15101272279) (lf 7969732104954111623176) (lf 15101272279) (lf 15101272279)) (node (lf 3211543) (lf 7674638250666331865110) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1105927) (lf 3260747) (lf 7453232291282698944544) (lf 1105927)) (node (lf 126455045701766) (lf 9150548916650155622428) (lf 126455045701766) (lf 126455045701766)) (node (lf 14027366537) (lf 8634040102376557953088) (lf 14027366537) (lf 14027366537)) (node (lf 1859683) (lf 7231817308207136849932) (lf 1859683) (lf 1859683))) (node (node (lf 1187857) (lf 3375481) (lf 7674755351953225105444) (lf 1187857)) (node (lf 3288719403) (lf 112157702848552) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 8486484176279750525014) (lf 7449747535) (lf 7449747535)) (node (lf 131407411962059) (lf 5903651739295679725588) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 3825393673) (lf 123154362794038) (lf 8191264192615101841456) (lf 3825393673)) (node (lf 34638307581975) (lf 7896161321232462676012) (lf 34638307581975) (lf 34638307581975)) (node (lf 990910679573217476) (lf 6493920521460625080328) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 16711884985) (lf 7010456384819777716246) (lf 16711884985) (lf 16711884985))) (node (node (lf 4228112407) (lf 1053965467436007520) (lf 4228112407) (lf 4228112407)) (node (lf 106115624206496) (lf 123152819290166) (lf 106115624206496) (lf 106115624206496)) (node (lf 122610379350219) (lf 7010555456314998652936) (lf 122610379350219) (lf 122610379350219)) (node (lf 3391773) (lf 7305793441184017317910) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 286727) (lf 3195179) (lf 7969714100451206758426) (lf 286727)) (node (lf 123158188531856) (lf 136347495825419) (lf 123158188531856) (lf 123158188531856)) (node (lf 55531042021381) (lf 8043735281518988918842) (lf 55531042021381) (lf 55531042021381)) (node (lf 14832803997) (lf 7674755336560062316552) (lf 14832803997) (lf 14832803997))) (node (node (lf 614411) (lf 3178841) (lf 7674701306558673305632) (lf 614411)) (node (lf 58827831861283) (lf 864785690750451752) (lf 58827831861283) (lf 58827831861283)) (node (lf 99740291233317385788735498) (lf 9150639008433912496192) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 195719848542244) (lf 7969732107153134878732) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 14027202705) (lf 981870490002604060) (lf 7969822193439333613606) (lf 14027202705)) (node (lf 1450033) (lf 1026943867054456872) (lf 1450033) (lf 1450033)) (node (lf 62128917192783) (lf 8634103167064992415834) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856897071) (lf 7674566191972782178324) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 50031738740763) (lf 1116994971498381370) (lf 8781587028970692018232) (lf 50031738740763)) (node (lf 1531963) (lf 9150620983040286703660) (lf 1531963) (lf 1531963)) (node (lf 119311441649815) (lf 5903651732698609958920) (lf 119311441649815) (lf 119311441649815)) (node (lf 3187075) (lf 6789140491931134230550) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335435) (lf 3522871) (lf 7453250302382673575962) (lf 1335435)) (node (lf 24741763391523) (lf 9150359765465805717532) (lf 24741763391523) (lf 24741763391523)) (node (lf 125908377182341) (lf 8486529196882861523002) (lf 125908377182341) (lf 125908377182341)) (node (lf 15101321435) (lf 6789068428839538032652) (lf 15101321435) (lf 15101321435))) (node (node (lf 112710479126669) (lf 3391845) (lf 6494001601647080685604) (lf 112710479126669)) (node (lf 8633913991695816810634) (lf 125351036895272) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 44535388921925) (lf 1026932872743518284) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911075) (lf 7231952416195958210572) (lf 16040911075) (lf 16040911075))) (node (node (lf 1220629) (lf 116557292929064) (lf 8191327237512327004198) (lf 1220629)) (node (lf 91882494649641645491159056) (lf 1008900880973873196) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 5839167571) (lf 9150639026026098540640) (lf 5839167571) (lf 5839167571)) (node (lf 974931) (lf 7453277320681902964756) (lf 974931) (lf 974931))) (node (node (lf 18143888236565) (lf 1117004865827602439) (lf 7969903275824812474438) (lf 18143888236565)) (node (lf 855786745484361882) (lf 1026926274868150326) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 5973401685) (lf 7453205256490795139080) (lf 5973401685) (lf 5973401685)) (node (lf 3195149) (lf 8781397859094644441110) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630814725) (lf 3195205) (lf 6272631663363885400096) (lf 4630814725)) (node (lf 30239321546787) (lf 8633941003393546321948) (lf 30239321546787) (lf 30239321546787)) (node (lf 8486466157489704943750) (lf 9150503900445091135552) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 123710025212065) (lf 7231799293808627335180) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 647215) (lf 3260783) (lf 7453277329477995986980) (lf 647215)) (node (lf 130303739125925) (lf 981890277923356712) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323533) (lf 1008922872280514644) (lf 130306155323533) (lf 130306155323533)) (node (lf 16644882660) (lf 5682272796012252938260) (lf 16644882660) (lf 16644882660))) (node (node (lf 5838921751) (lf 136348770959400) (lf 7453313364872084783152) (lf 5838921751)) (node (lf 12416606373) (lf 8265006130714777223212) (lf 12416606373) (lf 12416606373)) (node (lf 48933972254741) (lf 6272523563778688778248) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147447) (lf 8191264177221939052564) (lf 8121147447) (lf 8121147447))) (node (node (lf 720662262378037388) (lf 1117010364392734806) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356228129) (lf 1008923970718318646) (lf 35738356228129) (lf 35738356228129)) (node (lf 136904298930389) (lf 6789149491433807593480) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326231) (lf 7010591492808599076886) (lf 3326231) (lf 3326231)))) (node (node (node (lf 581639) (lf 3178833) (lf 7010528447911373914144) (lf 581639)) (node (lf 31338833174565) (lf 8412724189696705167388) (lf 31338833174565) (lf 31338833174565)) (node (lf 1777873) (lf 8634058116775067467840) (lf 1777873) (lf 1777873)) (node (lf 7181492323) (lf 7969687071156861091852) (lf 7181492323) (lf 7181492323))) (node (node (lf 5435957261) (lf 3473785) (lf 6494019617145101828134) (lf 5435957261)) (node (lf 3154468903) (lf 1008922871206674472) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 8412724221582542372950) (lf 6375989319) (lf 6375989319)) (node (lf 1071986469458690250) (lf 6789095454835348815892) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 3825475605) (lf 128651921014838) (lf 7231979461982978293816) (lf 3825475605)) (node (lf 93696104730989123407855638) (lf 9150539918246993887276) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 990910679573102740) (lf 7969660047360073564168) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 16577847519) (lf 8781343815899115896854) (lf 16577847519) (lf 16577847519))) (node (node (lf 2214846493) (lf 1117015862219309152) (lf 2214846493) (lf 2214846493)) (node (lf 4765294659) (lf 126451354222646) (lf 4765294659) (lf 4765294659)) (node (lf 122610245066907) (lf 7674638242969750470664) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178785) (lf 7674755344256643710998) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 286739) (lf 3375405) (lf 6493992588950267789338) (lf 286739)) (node (lf 2886000675) (lf 864776894657396764) (lf 2886000675) (lf 2886000675)) (node (lf 13758931139) (lf 954865383100809274) (lf 13758931139) (lf 13758931139)) (node (lf 53332690034775) (lf 7969930263337716285448) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1663115) (lf 3473755) (lf 7969876233336327274528) (lf 1663115)) (node (lf 90068884532267569981440010) (lf 981879282806915112) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 120410282221763) (lf 8412679180088710447180) (lf 120410282221763) (lf 120410282221763)) (node (lf 15369789605) (lf 7453232280287582666764) (lf 15369789605) (lf 15369789605))) (node (node (lf 1812127763) (lf 85770967580700) (lf 7674701309857208188966) (lf 1812127763)) (node (lf 62125695688745) (lf 1117015860944044072) (lf 62125695688745) (lf 62125695688745)) (node (lf 12396716465226540220432) (lf 9150621008329054142554) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 13503521126143398363182) (lf 6272631656766815633428) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 85232590957988797898440714) (lf 1035933476472012864) (lf 7969885257028256448574) (lf 85232590957988797898440714)) (node (lf 1414164371814629418) (lf 918836583665713206) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122609976533143) (lf 6493947543058389352456) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293443) (lf 7674584207470803320854) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597603) (lf 3473723) (lf 7969786158045244817434) (lf 1597603)) (node (lf 55528357437477) (lf 85769423601692) (lf 55528357437477) (lf 55528357437477)) (node (lf 56630151012419) (lf 8634112156672061128762) (lf 56630151012419) (lf 56630151012419)) (node (lf 14967070935) (lf 7453151215494289850380) (lf 14967070935) (lf 14967070935))) (node (node (lf 112711552966797) (lf 3539301) (lf 7453232293481722200100) (lf 112711552966797)) (node (lf 26941055131685) (lf 918836583665713192) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495239061920104516) (lf 9150639015030982262860) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16040911047) (lf 8191183108030599725068) (lf 16040911047) (lf 16040911047))) (node (node (lf 10537312403) (lf 119856096297000) (lf 7969786166841337839658) (lf 10537312403)) (node (lf 105564995961004) (lf 7527109346167288709164) (lf 105564995961004) (lf 105564995961004)) (node (lf 6107586579) (lf 1053967664647323748) (lf 6107586579) (lf 6107586579)) (node (lf 679987) (lf 7674674278363839266836) (lf 679987) (lf 679987))) (node (node (lf 1279039888305635348) (lf 1053958870366240852) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 34638576148527) (lf 1116998268757737526) (lf 34638576148527) (lf 34638576148527)) (node (lf 66526963769429) (lf 6125057697579801018376) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326221) (lf 7969759134248457289750) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221568645) (lf 3211591) (lf 7453223284083444187168) (lf 13221568645)) (node (lf 88858040197222780681601030) (lf 8486421093999130017820) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13356277897) (lf 8412670166292385923136) (lf 13356277897) (lf 13356277897)) (node (lf 123709890961569) (lf 8191029985643268849676) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1433745) (lf 3408241) (lf 7453313358275015016484) (lf 1433745)) (node (lf 130304007577741) (lf 1053947873035026472) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707800064226900869260) (lf 8634112170965712289876) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1630363545429098570) (lf 6272568606372032331796) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 14362534022) (lf 94567329038380) (lf 7453340386469849055280) (lf 14362534022)) (node (lf 12349489316) (lf 864785693971841068) (lf 12349489316) (lf 12349489316)) (node (lf 1531270608053633044) (lf 7674476113383164837896) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2040055) (lf 8191327227616722354196) (lf 2040055) (lf 2040055))) (node (node (lf 990879889489035404) (lf 1053962168901124186) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4362477601) (lf 117655261069366) (lf 4362477601) (lf 4362477601)) (node (lf 1794139) (lf 7674593206973476683784) (lf 1794139) (lf 1794139)) (node (lf 3522841) (lf 7674674279463350894614) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1630343) (lf 3293521) (lf 7305703374689027883040) (lf 1630343)) (node (lf 31338833174537) (lf 9150593952646429409308) (lf 31338833174537) (lf 31338833174537)) (node (lf 972891882010476680) (lf 8486511185782886891584) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 15772459235) (lf 6493974566855176880140) (lf 15772459235) (lf 15772459235))) (node (node (lf 3288604689) (lf 3416479) (lf 6789194543922755797030) (lf 3288604689)) (node (lf 7449468967) (lf 1117009263874179112) (lf 7449468967) (lf 7449468967)) (node (lf 14027448519) (lf 9150593984532266614870) (lf 14027448519) (lf 14027448519)) (node (lf 1071985919098699946) (lf 7453178241490100633620) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 5973155861) (lf 136348502523958) (lf 7969849224932702535736) (lf 5973155861)) (node (lf 1515577) (lf 963864885774172204) (lf 1515577) (lf 1515577)) (node (lf 48934106488855) (lf 6124994647185017716744) (lf 48934106488855) (lf 48934106488855)) (node (lf 16510730462) (lf 6493974572352735019030) (lf 16510730462) (lf 16510730462))) (node (node (lf 6509830173) (lf 1117018061242564708) (lf 6509830173) (lf 6509830173)) (node (lf 13624713411) (lf 136347495825462) (lf 13624713411) (lf 13624713411)) (node (lf 999920078253867162) (lf 7453313342881852227592) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3227941) (lf 7969930271034297679894) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138821) (lf 3522861) (lf 6789149501329412243482) (lf 1138821)) (node (lf 15235063971) (lf 1053928081825529884) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182403) (lf 963872582355566650) (lf 125908377182403) (lf 125908377182403)) (node (lf 52232909938767) (lf 8781623031379431981064) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 42333143932933) (lf 3211615) (lf 7674755349754201849888) (lf 42333143932933)) (node (lf 129204227498147) (lf 1053936877918584872) (lf 129204227498147) (lf 129204227498147)) (node (lf 129206509461699) (lf 981896876469731404) (lf 129206509461699) (lf 129206509461699)) (node (lf 1892455) (lf 6789167508031340363788) (lf 1892455) (lf 1892455))) (node (node (lf 12013707411) (lf 94567328481320) (lf 7453376409769309945894) (lf 12013707411)) (node (lf 62125695672361) (lf 1117019159478976552) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709085573325) (lf 8486529217773582450784) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040943791) (lf 7969732111551181389844) (lf 16040943791) (lf 16040943791))) (node (node (lf 120409073885339) (lf 105562445316160) (lf 8781560010671462629438) (lf 120409073885339)) (node (lf 105015911276715) (lf 1035930175722176566) (lf 105015911276715) (lf 105015911276715)) (node (lf 8191327264458147414166) (lf 7969687068957837836296) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3547567) (lf 6789149499130388987926) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 3244351) (lf 7453340374375221149722) (lf 1409359877)) (node (lf 88255274378863047984037892) (lf 9150422815860589019164) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736550504854511622) (lf 9150639005135377612858) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1843297) (lf 8781316788803793485836) (lf 1843297) (lf 1843297))) (node (node (lf 7527046286980976582794) (lf 3539303) (lf 7010528450110397169700) (lf 7527046286980976582794)) (node (lf 1351106279510458404) (lf 1008908577555300392) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 121510062301387) (lf 8412679184486756958292) (lf 121510062301387) (lf 121510062301387)) (node (lf 15503777959) (lf 7453367388276404027404) (lf 15503777959) (lf 15503777959))) (node (node (lf 14295474325) (lf 125353654517800) (lf 7453367404769078444074) (lf 14295474325)) (node (lf 105564995944592) (lf 8412553061706957799468) (lf 105564995944592) (lf 105564995944592)) (node (lf 14295916691) (lf 9150639029324633423974) (lf 14295916691) (lf 14295916691)) (node (lf 2023603) (lf 7453340371076686266388) (lf 2023603) (lf 2023603))) (node (node (lf 88521223397517) (lf 1117009265149542484) (lf 88521223397517) (lf 88521223397517)) (node (lf 11732417495893667069982) (lf 112157702848566) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 12691900407449987498068) (lf 7231862342004387381256) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3260687) (lf 7010555464011580047382) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11074183301) (lf 3342663) (lf 6494001599448057430048) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 9150539909450900865052) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1777863) (lf 9150539929242110165056) (lf 1777863) (lf 1777863)) (node (lf 1013431976714764448) (lf 6272586616372495335436) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1433735) (lf 3424627) (lf 7969876235535350530084) (lf 1433735)) (node (lf 1062946280693907596) (lf 1008918473160097832) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1695823) (lf 9150639019429028773972) (lf 1695823) (lf 1695823)) (node (lf 131407546245347) (lf 7453160227091591118868) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 5972877333) (lf 102263909990454) (lf 7453376415266868084784) (lf 5972877333)) (node (lf 34638441930791) (lf 8043699245025388494892) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510599237829) (lf 5903624711100845686792) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577781975) (lf 6125012669280108625942) (lf 16577781975) (lf 16577781975))) (node (node (lf 6375612447) (lf 1117012563684425818) (lf 6375612447) (lf 6375612447)) (node (lf 106115691323553) (lf 1117012562409111606) (lf 106115691323553) (lf 106115691323553)) (node (lf 1558297154224275482) (lf 7010528434717234380808) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277083) (lf 7231979443291280621590) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2751602697) (lf 3424597) (lf 7010591498306157215776) (lf 2751602697)) (node (lf 31339370061833) (lf 9150611967044938924060) (lf 31339370061833) (lf 31339370061833)) (node (lf 50032947060803) (lf 8486529200181396406336) (lf 50032947060803) (lf 50032947060803)) (node (lf 15504007363) (lf 7305631306099873546252) (lf 15504007363) (lf 15504007363))) (node (node (lf 10805715085) (lf 126452897726475) (lf 7674638259462424887334) (lf 10805715085)) (node (lf 12819243183) (lf 1035945568885194792) (lf 12819243183) (lf 12819243183)) (node (lf 14966972619) (lf 1035945569556414550) (lf 14966972619) (lf 14966972619)) (node (lf 15906676941) (lf 6125039689778361270292) (lf 15906676941) (lf 15906676941))) (node (node (lf 5973155849) (lf 963872584167505978) (lf 7969876246530466807864) (lf 5973155849)) (node (lf 3825655849) (lf 981879284283686956) (lf 3825655849) (lf 3825655849)) (node (lf 103367511432038939215151126) (lf 7010438362724686807048) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135255903944894) (lf 7305631311597431685142) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 106113677893777) (lf 126453166243942) (lf 106113677893777) (lf 106113677893777)) (node (lf 14161600707) (lf 9150449853951027707962) (lf 14161600707) (lf 14161600707)) (node (lf 15101305051) (lf 7969849198544423469064) (lf 15101305051) (lf 15101305051)) (node (lf 3227943) (lf 6272613645666841002010) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 155653) (lf 3457321) (lf 7305631313796454940698) (lf 155653)) (node (lf 123156108116112) (lf 1117021359777448042) (lf 123156108116112) (lf 123156108116112)) (node (lf 1613893) (lf 918836586081779770) (lf 1613893) (lf 1613893)) (node (lf 15101305037) (lf 8781532959386884407304) (lf 15101305037) (lf 15101305037))) (node (node (lf 106507) (lf 3408215) (lf 7969822190140798730272) (lf 106507)) (node (lf 1400875) (lf 1116978477548830748) (lf 1400875) (lf 1400875)) (node (lf 99739700883462732043010058) (lf 1035933474928508992) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1876069) (lf 6493992581253686394892) (lf 1876069) (lf 1876069))) (node (node (lf 14026940553) (lf 918820095219302428) (lf 7305739406784581795878) (lf 14026940553)) (node (lf 12819226791) (lf 1053962166686400552) (lf 12819226791) (lf 12819226791)) (node (lf 8781650092566125297862) (lf 1008926170815397978) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856929895) (lf 7231844334202947633172) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 32437673631771) (lf 1053944576715079738) (lf 7674755362948341383224) (lf 32437673631771)) (node (lf 8120639529) (lf 1026915280557473836) (lf 8120639529) (lf 8120639529)) (node (lf 122610110881991) (lf 7969669054559328321544) (lf 122610110881991) (lf 122610110881991)) (node (lf 925761) (lf 6125057705276382412822) (lf 925761) (lf 925761)))) (node (node (node (lf 1335431) (lf 3359031) (lf 6494019610548032061466) (lf 1335431)) (node (lf 15235113123) (lf 7822194192156302082076) (lf 15235113123) (lf 15235113123)) (node (lf 14295801989) (lf 8486511182484352008250) (lf 14295801989) (lf 14295801989)) (node (lf 12913148743045081579550) (lf 6124985642184786214924) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 81000834017453136398098442) (lf 3408225) (lf 8191327234213792120864) (lf 81000834017453136398098442)) (node (lf 129205167022243) (lf 116553870131240) (lf 129205167022243) (lf 129205167022243)) (node (lf 8634058123378647646346) (lf 1008918474234003532) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13208400242012121219110) (lf 7453277316283856453644) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 12013756563) (lf 102263909990440) (lf 7969930279830390702118) (lf 12013756563)) (node (lf 91880723694654925561987088) (lf 954857684640120876) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15101206673) (lf 1035951067114553440) (lf 15101206673) (lf 15101206673)) (node (lf 62129856716849) (lf 6494019607249497178132) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 8043618171440365453450) (lf 1035940071326973963) (lf 8191291225207982391364) (lf 8043618171440365453450)) (node (lf 104466155454618) (lf 954868679756480566) (lf 104466155454618) (lf 104466155454618)) (node (lf 1777753) (lf 6789122469836043321352) (lf 1777753) (lf 1777753)) (node (lf 3293449) (lf 7674593214670058078230) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630618117) (lf 3522881) (lf 8191264180520473935898) (lf 4630618117)) (node (lf 15369281669) (lf 8265006121918684200988) (lf 15369281669) (lf 15369281669)) (node (lf 14430101703) (lf 8486421113790339317824) (lf 14430101703) (lf 14430101703)) (node (lf 53332287299617) (lf 6493929530858903093260) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 385031) (lf 3539307) (lf 7010555471708161441828) (lf 385031)) (node (lf 97318390292621) (lf 918839882200645672) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323589) (lf 981901274516242516) (lf 130306155323589) (lf 130306155323589)) (node (lf 1892581) (lf 7969903243938975268876) (lf 1892581) (lf 1892581))) (node (node (lf 5838659603) (lf 9060614184) (lf 8191264189316566958122) (lf 5838659603)) (node (lf 1466515) (lf 7822284272944942678060) (lf 1466515) (lf 1466515)) (node (lf 14698569875) (lf 5903588682303826657288) (lf 14698569875) (lf 14698569875)) (node (lf 2023543) (lf 7453376399873705295892) (lf 2023543) (lf 2023543))) (node (node (lf 121506840682645) (lf 1053959969877868630) (lf 121506840682645) (lf 121506840682645)) (node (lf 12819325103) (lf 116555749425206) (lf 12819325103) (lf 12819325103)) (node (lf 136904298930391) (lf 8781388844198808289288) (lf 136904298930391) (lf 136904298930391)) (node (lf 3227927) (lf 7969786155846221561878) (lf 3227927) (lf 3227927)))) (node (node (node (lf 73735) (lf 3342667) (lf 7674593220167616217120) (lf 73735)) (node (lf 126455515504774) (lf 8412697168098940895260) (lf 126455515504774) (lf 126455515504774)) (node (lf 1777861) (lf 963875880890449984) (lf 1777861) (lf 1777861)) (node (lf 6913040483) (lf 7305604284502109274124) (lf 6913040483) (lf 6913040483))) (node (node (lf 1140957193) (lf 3408249) (lf 7969903257133114802212) (lf 1140957193)) (node (lf 3288719399) (lf 1117004865827602472) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 8634058128869695373398) (lf 5302214727) (lf 5302214727)) (node (lf 131407411962027) (lf 6051225691885624573972) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5972877321) (lf 123154631229494) (lf 7969930285327948841008) (lf 5972877321)) (node (lf 65425170161703) (lf 8265096202707324796972) (lf 65425170161703) (lf 65425170161703)) (node (lf 990910679573217428) (lf 6789068426640514777096) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 136905708208312) (lf 7453178242589612261398) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 6375596055) (lf 123154362925152) (lf 6375596055) (lf 6375596055)) (node (lf 869299194036617376) (lf 1117015860944044086) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 122610379350171) (lf 7231916385199915925512) (lf 122610379350171) (lf 122610379350171)) (node (lf 3440925) (lf 7453367393773962166294) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 155659) (lf 3244331) (lf 8781370839695903424538) (lf 155659)) (node (lf 1335331) (lf 136348770959472) (lf 1335331) (lf 1335331)) (node (lf 11953868503918561476612) (lf 8265096210403906191418) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 14832738461) (lf 7969903241739952013320) (lf 14832738461) (lf 14832738461))) (node (node (lf 1155211) (lf 3359067) (lf 7969849211738563002400) (lf 1155211)) (node (lf 90067113590792198824411146) (lf 918828887084204072) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 113813212455107) (lf 1116998268758130752) (lf 113813212455107) (lf 113813212455107)) (node (lf 1603336999258325028) (lf 6272640659568023879692) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 7674638256168252833928) (lf 1008892087766876188) (lf 8191183122324250886182) (lf 7674638256168252833928)) (node (lf 26941189365801) (lf 1035951066443415592) (lf 26941189365801) (lf 26941189365801)) (node (lf 62128917192781) (lf 1026940569324912730) (lf 62128917192781) (lf 62128917192781)) (node (lf 61030076833839) (lf 7969714097152671875092) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 85231410240267290920763402) (lf 918839882200645639) (lf 7453367415764194721854) (lf 85231410240267290920763402)) (node (lf 34638576115755) (lf 9150638997438796218412) (lf 34638576115755) (lf 34638576115755)) (node (lf 135804250415255) (lf 6051225685288554807304) (lf 135804250415255) (lf 135804250415255)) (node (lf 3195139) (lf 7010501420816051503126) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597579) (lf 3359035) (lf 8781415875692177211418) (lf 1597579)) (node (lf 55528088969251) (lf 864776894657511452) (lf 55528088969251) (lf 55528088969251)) (node (lf 8412670172895966150788) (lf 8634103149472806371386) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101321431) (lf 7010429357724455305228) (lf 15101321431) (lf 15101321431))) (node (node (lf 112711552868493) (lf 3424613) (lf 6789149506826970382372) (lf 112711552868493)) (node (lf 8633913990596238000266) (lf 7516635176) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535388921869) (lf 9150611993433217990732) (lf 44535388921869) (lf 44535388921869)) (node (lf 15504007367) (lf 7453313345080875483148) (lf 15504007367) (lf 15504007367))) (node (node (lf 5704425491) (lf 116557561364520) (lf 6789194546121779052586) (lf 5704425491)) (node (lf 106114751783085) (lf 94565516623916) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107603027) (lf 1117015860944175200) (lf 6107603027) (lf 6107603027)) (node (lf 974899) (lf 7969786154746709934100) (lf 974899) (lf 974899))) (node (node (lf 18143888236557) (lf 1117004866834595916) (lf 7969930299621600002122) (lf 18143888236557)) (node (lf 1564735) (lf 1035933474257109046) (lf 1564735) (lf 1564735)) (node (lf 66526963769431) (lf 7674566185375712411656) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244301) (lf 6494019608349008805910) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9463472261) (lf 3227973) (lf 6493992592248802672672) (lf 9463472261)) (node (lf 56627600613411) (lf 864776897878818844) (lf 56627600613411) (lf 56627600613411)) (node (lf 14027382981) (lf 7896161332227578953792) (lf 14027382981) (lf 14027382981)) (node (lf 123710025179345) (lf 7453160222693544607756) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 81605370723245044590002182) (lf 3285391) (lf 7674638258362913259556) (lf 81605370723245044590002182)) (node (lf 130303739125901) (lf 1008911876090232872) (lf 130303739125901) (lf 130303739125901)) (node (lf 121509793800333) (lf 9150593983432754987092) (lf 121509793800333) (lf 121509793800333)) (node (lf 1925227) (lf 5903633724897170210836) (lf 1925227) (lf 1925227))) (node (node (lf 84023517546408279781031942) (lf 1008900883591462956) (lf 7674674293757002055728) (lf 84023517546408279781031942)) (node (lf 12416606357) (lf 8412580083304722071596) (lf 12416606357) (lf 12416606357)) (node (lf 1531272257522516036) (lf 6493884492663606050824) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 7986798679) (lf 8781559987581718446100) (lf 7986798679) (lf 7986798679))) (node (node (lf 990879889489084564) (lf 1117010364661170262) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 35738356162593) (lf 1026938369496236086) (lf 35738356162593) (lf 35738356162593)) (node (lf 16711885013) (lf 7231871349203642138632) (lf 16711885013) (lf 16711885013)) (node (lf 3408153) (lf 7231952421693516349462) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1122439) (lf 3211601) (lf 7453250305681208459296) (lf 1122439)) (node (lf 22542605918217) (lf 8486511165991677591580) (lf 22542605918217) (lf 22542605918217)) (node (lf 14564335753) (lf 981890279399964736) (lf 14564335753) (lf 14564335753)) (node (lf 6913024067) (lf 6051252709085342334988) (lf 6913024067) (lf 6913024067))) (node (node (lf 2214731785) (lf 3506553) (lf 6789167522324991524902) (lf 2214731785)) (node (lf 4228243499) (lf 1026937269984591912) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 8486511197877514797142) (lf 7449731143) (lf 7449731143)) (node (lf 1071986469458690218) (lf 7010456383720266088468) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 5972959253) (lf 128652189450294) (lf 7305766438277950718008) (lf 5972959253)) (node (lf 93696104703966975552176150) (lf 8265105209906579554348) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1761367) (lf 5682272789415183171592) (lf 1761367) (lf 1761367)) (node (lf 16577847487) (lf 6051252714582900473878) (lf 16577847487) (lf 16577847487))) (node (node (lf 6509830175) (lf 1035953265466703883) (lf 6509830175) (lf 6509830175)) (node (lf 5033730115) (lf 1117019159478976566) (lf 5033730115) (lf 5033730115)) (node (lf 122610245001371) (lf 7969786148149640167432) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277089) (lf 7969903249436533407766) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548899) (lf 3391789) (lf 7010501423015074758682) (lf 548899)) (node (lf 11208532131) (lf 1008892084880736284) (lf 11208532131) (lf 11208532131)) (node (lf 14295802051) (lf 9150539925943575281722) (lf 14295802051) (lf 14295802051)) (node (lf 53332690034767) (lf 8191291192222633558024) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 1155085) (lf 3490139) (lf 8191237162221244547104) (lf 1155085)) (node (lf 102816082665643) (lf 1008900880973791272) (lf 102816082665643) (lf 102816082665643)) (node (lf 129206375243971) (lf 963882477960216652) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906676901) (lf 7969741114352389636108) (lf 15906676901) (lf 15906676901))) (node (node (lf 82814444134824463330082835) (lf 85771236016156) (lf 7969849215037097885734) (lf 82814444134824463330082835)) (node (lf 62126769446959) (lf 125351842578472) (lf 62126769446959) (lf 62126769446959)) (node (lf 101553901350691461298487312) (lf 1053962167089184858) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 13503516619794991923246) (lf 6493992585651732906004) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 85232590957989897410068490) (lf 1035933474257109003) (lf 7674755366246876266558) (lf 85232590957989897410068490)) (node (lf 1414164371814629402) (lf 954865381221548086) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 135804653068439) (lf 7010456377123196321800) (lf 135804653068439) (lf 135804653068439)) (node (lf 3318163) (lf 7969732112650693017622) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 3506491) (lf 8191147086930162090010) (lf 7158066364012550996100)) (node (lf 55528088969221) (lf 1116978477548355612) (lf 55528088969221) (lf 55528088969221)) (node (lf 56630687883331) (lf 1035930176393625658) (lf 56630687883331) (lf 56630687883331)) (node (lf 14967070927) (lf 7674512144379207122956) (lf 14967070927) (lf 14967070927))) (node (node (lf 6346382602072256233604) (lf 3359079) (lf 7674593222366639472676) (lf 6346382602072256233604)) (node (lf 26941055131661) (lf 954865381221548072) (lf 26941055131661) (lf 26941055131661)) (node (lf 1495237412451287052) (lf 1117004865827897420) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16040911015) (lf 7453340366678639755276) (lf 16040911015) (lf 16040911015))) (node (node (lf 117108525670547) (lf 123154362794024) (lf 7453313361573549899818) (lf 117108525670547)) (node (lf 97318457409680) (lf 7822257251347178405932) (lf 97318457409680) (lf 97318457409680)) (node (lf 14430150867) (lf 9150639028225121796196) (lf 14430150867) (lf 14430150867)) (node (lf 1666396739890462770) (lf 7969822183543728963604) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1279038238836817932) (lf 116557293158484) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 34638576148511) (lf 1008918473160097846) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510288981) (lf 6272631650169745866760) (lf 6510288981) (lf 6510288981)) (node (lf 3162383) (lf 8191120063133374562326) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10000375941) (lf 3227975) (lf 7674584212968361459744) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 918820093407363100) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564335815) (lf 8486457142587358347328) (lf 14564335815) (lf 14564335815)) (node (lf 123709890896033) (lf 8781325796003048243212) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1695889) (lf 3482023) (lf 7674674287159932289060) (lf 1695889)) (node (lf 130303739076749) (lf 105560632983592) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 1035944470044786772) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1630363545429098538) (lf 6493929535256949604372) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 2214780949) (lf 1116987273641295879) (lf 7969849220534656024624) (lf 2214780949)) (node (lf 12349489300) (lf 9150449846254446313516) (lf 12349489300) (lf 12349489300)) (node (lf 1531272257522401300) (lf 7969624018563054534664) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16712130775) (lf 8781623037976501747732) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214846491) (lf 119855828041818) (lf 2214846491) (lf 2214846491)) (node (lf 11806208975238511067168) (lf 1117010363385823286) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 52232909840411) (lf 7969741112153366380552) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162395) (lf 7969822184643240591382) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1122313) (lf 3342673) (lf 7453277327278972731424) (lf 1122313)) (node (lf 31339370061861) (lf 8486529180390187106332) (lf 31339370061861) (lf 31339370061861)) (node (lf 1663051) (lf 8634085138372831739968) (lf 1663051) (lf 1663051)) (node (lf 15369789635) (lf 6789122472035066576908) (lf 15369789635) (lf 15369789635))) (node (node (lf 5436088337) (lf 3383707) (lf 7231916401692590342182) (lf 5436088337)) (node (lf 7449600047) (lf 981902372551442472) (lf 7449600047) (lf 7449600047)) (node (lf 14966989007) (lf 8486529212276024311894) (lf 14966989007) (lf 14966989007)) (node (lf 15906726117) (lf 7674539170375017906196) (lf 15906726117) (lf 15906726117))) (node (node (lf 3825475593) (lf 136348770959414) (lf 7305793459875714990136) (lf 3825475593)) (node (lf 35737953558569) (lf 9150548925446248644652) (lf 35737953558569) (lf 35737953558569)) (node (lf 47834326425623) (lf 6272568599774962565128) (lf 47834326425623) (lf 47834326425623)) (node (lf 16510730430) (lf 6789122477532624715798) (lf 16510730430) (lf 16510730430))) (node (node (lf 53328528777233) (lf 1053968763756265483) (lf 53328528777233) (lf 53328528777233)) (node (lf 14161584323) (lf 8265006138411358617658) (lf 14161584323) (lf 14161584323)) (node (lf 999920078253801626) (lf 7674674271766769500168) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3309861) (lf 8781623039076013375510) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204357) (lf 3178801) (lf 7231871359099246788634) (lf 1204357)) (node (lf 11476983971) (lf 85769423487004) (lf 11476983971) (lf 11476983971)) (node (lf 14295867589) (lf 9150548933142830039098) (lf 14295867589) (lf 14295867589)) (node (lf 52232909938719) (lf 5534689831825006821388) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 42334217805837) (lf 3244383) (lf 7969903254934091546656) (lf 42334217805837)) (node (lf 129205167038635) (lf 94565516541992) (lf 129205167038635) (lf 129205167038635)) (node (lf 129207314768067) (lf 9150566957436944203852) (lf 129207314768067) (lf 129207314768067)) (node (lf 61029808365607) (lf 7453250294686092181516) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 14161191059) (lf 9060139048) (lf 7969885243834116915238) (lf 14161191059)) (node (lf 62126769446957) (lf 128650377510952) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101206735) (lf 8634103170363527299168) (lf 15101206735) (lf 15101206735)) (node (lf 16040911055) (lf 6494001592850987663380) (lf 16040911055) (lf 16040911055))) (node (node (lf 120409073868947) (lf 1116998269764829248) (lf 7969930293024530235454) (lf 120409073868947)) (node (lf 105015911276699) (lf 1053944574500094006) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076798002144061571222) (lf 6051252706886319079432) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3383707) (lf 7010510428015306260502) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483101701) (lf 3277119) (lf 7674701303260138422298) (lf 2483101701)) (node (lf 11611185315) (lf 7527136358968959959068) (lf 11611185315) (lf 11611185315)) (node (lf 98531217821735768159698950) (lf 1116994970223247418) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 53332690018385) (lf 5682272791614206427148) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 7527046286980775231620) (lf 3359083) (lf 7453250307880231714852) (lf 7527046286980775231620)) (node (lf 11068262641749675245580) (lf 1026922976333217832) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 130306155323595) (lf 8486466160781729382484) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407143526599) (lf 7969876222341210996748) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14295408773) (lf 126452897726504) (lf 7969876238833885413418) (lf 14295408773)) (node (lf 1466419) (lf 8633913990591875072044) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 1117019159479058534) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 7674701299961603538964) (lf 1859795) (lf 1859795))) (node (node (lf 121506840682651) (lf 1008923973604081750) (lf 121506840682651) (lf 121506840682651)) (node (lf 11732412989545260630046) (lf 1117004865827602486) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123709622509781) (lf 7305649318299359805448) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293455) (lf 7231916392896497319958) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221666949) (lf 3162443) (lf 6789149504627947126816) (lf 13221666949)) (node (lf 127005338427555) (lf 8043744272225569259548) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564253833) (lf 8043744292016778559552) (lf 14564253833) (lf 14564253833)) (node (lf 1013431976714698912) (lf 6493947545257412608012) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1695879) (lf 3506547) (lf 7674737337554715590692) (lf 1695879)) (node (lf 1062944631225090188) (lf 1026932871938015272) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436465227) (lf 1117009263874408532) (lf 5436465227) (lf 5436465227)) (node (lf 131407546245323) (lf 7674521155976508391444) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 2214780937) (lf 105562176487478) (lf 7969885249331675054128) (lf 2214780937)) (node (lf 34638441930775) (lf 8265060173910305767468) (lf 34638441930775) (lf 34638441930775)) (node (lf 121510599237781) (lf 6051198663690790535176) (lf 121510599237781) (lf 121510599237781)) (node (lf 2039929) (lf 6272586621870053474326) (lf 2039929) (lf 2039929))) (node (node (lf 2080595991) (lf 1026943869403299936) (lf 2080595991) (lf 2080595991)) (node (lf 106115288670369) (lf 1026943867054456886) (lf 106115288670369) (lf 106115288670369)) (node (lf 1558297154224209946) (lf 7453250292487068925960) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293467) (lf 7453340372176197894166) (lf 3293467) (lf 3293467)))) (node (node (node (lf 9740061023700435124228) (lf 3473749) (lf 7231952427191074488352) (lf 9740061023700435124228)) (node (lf 10920724719606218145828) (lf 1035913683719208988) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 58829040083011) (lf 8634103152771341254720) (lf 58829040083011) (lf 58829040083011)) (node (lf 15504007331) (lf 7453205258689818394636) (lf 15504007331) (lf 15504007331))) (node (node (lf 11879456909) (lf 136348502523915) (lf 7969786164642314584102) (lf 11879456909)) (node (lf 16040468655) (lf 1053959967663112232) (lf 16040468655) (lf 16040468655)) (node (lf 16040714443) (lf 9150621006130030886998) (lf 16040714443) (lf 16040714443)) (node (lf 15906676909) (lf 6272613642368306118676) (lf 15906676909) (lf 15906676909))) (node (node (lf 10330573028833030750228) (lf 981886982677020730) (lf 8781532985775163473976) (lf 10330573028833030750228)) (node (lf 66524279136297) (lf 9150566939844758159404) (lf 66524279136297) (lf 66524279136297)) (node (lf 103367511405016791359471638) (lf 7231799291609604079624) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 991345) (lf 7453205264187376533526) (lf 991345) (lf 991345))) (node (node (lf 123705863938193) (lf 1117019160485757030) (lf 123705863938193) (lf 123705863938193)) (node (lf 15235342531) (lf 8043699252721969889338) (lf 15235342531) (lf 15235342531)) (node (lf 14832853205) (lf 7305793433487435923464) (lf 14832853205) (lf 14832853205)) (node (lf 3260711) (lf 6493974574551758274586) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 286725) (lf 3522857) (lf 7453205266386399789082) (lf 286725)) (node (lf 123158188531868) (lf 136347495825415) (lf 123158188531868) (lf 123158188531868)) (node (lf 55531042021443) (lf 9150503897146556252218) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101304989) (lf 7453376393276635529224) (lf 15101304989) (lf 15101304989))) (node (node (lf 221195) (lf 3424599) (lf 8191183119025716002848) (lf 221195)) (node (lf 58827831877675) (lf 94561624227880) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291179273090748661770) (lf 9150620994035402981440) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 55531981545509) (lf 7010501415318493364236) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 11879587985) (lf 954848892238331932) (lf 7453313359374526644262) (lf 11879587985)) (node (lf 16040452263) (lf 119854284357672) (lf 16040452263) (lf 16040452263)) (node (lf 1712209) (lf 9150593986731289870426) (lf 1712209) (lf 1712209)) (node (lf 62129856929871) (lf 7305631310497920057364) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 32437539397651) (lf 102263910432826) (lf 7969903268128231079992) (lf 32437539397651)) (node (lf 16711688377) (lf 9150611975841031946284) (lf 16711688377) (lf 16711688377)) (node (lf 122610110881943) (lf 8191029983444245594120) (lf 122610110881943) (lf 122610110881943)) (node (lf 794689) (lf 6272631657866327261206) (lf 794689) (lf 794689)))) (node (node (node (lf 1597575) (lf 3408183) (lf 6789167515727921758234) (lf 1597575)) (node (lf 8338730055520019054755) (lf 8264916049926136627228) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369543813) (lf 1008908578629353530) (lf 15369543813) (lf 15369543813)) (node (lf 123710025195735) (lf 6272559594774731063308) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 95117487743109) (lf 3514795) (lf 8781623044573571514400) (lf 95117487743109)) (node (lf 6862972516324592599178) (lf 119852807667752) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8634058124478159274122) (lf 9150593979034708475980) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13208400238163494748198) (lf 7969786150348663422988) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 14161240211) (lf 105562176487464) (lf 8191291208715307974694) (lf 14161240211)) (node (lf 91882494582086001678942224) (lf 963864884029079596) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1008921229322190992) (lf 9150621011627589025888) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1657386792661942320) (lf 7453250299084138692628) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 981886983751221386) (lf 1053954472319729740) (lf 8191327254005001420868) (lf 981886983751221386)) (node (lf 104466155389082) (lf 981890277923356726) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332287348821) (lf 7010483398720960593928) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326217) (lf 7969741119849947774998) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 8781559990880253329434) (lf 2483200005)) (node (lf 1026915284114751620) (lf 8412580074508629049372) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503843527) (lf 8633995066380284166208) (lf 15503843527) (lf 15503843527)) (node (lf 12986944728738332016672) (lf 6789077436038792790028) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 385055) (lf 3162479) (lf 7231916400593078714404) (lf 385055)) (node (lf 130304007577771) (lf 954868679756480552) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724033677) (lf 9150566961834990714964) (lf 114912724033677) (lf 114912724033677)) (node (lf 2040039) (lf 8191264172823892541452) (lf 2040039) (lf 2040039))) (node (node (lf 3691241495) (lf 9329049640) (lf 8781559999676346351658) (lf 3691241495)) (node (lf 12550824099) (lf 7896071249239915102252) (lf 12550824099) (lf 12550824099)) (node (lf 8043744303020015894674) (lf 6051162634893771505672) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147495) (lf 7674755343157132083220) (lf 8121147495) (lf 8121147495))) (node (node (lf 121506840682637) (lf 117656804786262) (lf 121506840682637) (lf 121506840682637)) (node (lf 105565935583406) (lf 1117009263874179126) (lf 105565935583406) (lf 105565935583406)) (node (lf 16711885015) (lf 6272640657369000624136) (lf 16711885015) (lf 16711885015)) (node (lf 3277079) (lf 8191147084731138834454) (lf 3277079) (lf 3277079)))) (node (node (node (lf 188423) (lf 3457357) (lf 7969741125347505913888) (lf 188423)) (node (lf 1035923583015338118) (lf 981870488190664732) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564237449) (lf 9150548936441364922432) (lf 14564237449) (lf 14564237449)) (node (lf 7181475939) (lf 7453178237092054122508) (lf 7181475939) (lf 7181475939))) (node (node (lf 2214731789) (lf 3424633) (lf 8781587017975575740452) (lf 2214731789)) (node (lf 4228259887) (lf 963886874261880872) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 981902374027870294) (lf 6375989323) (lf 6375989323)) (node (lf 131407411765419) (lf 6125012668180596998164) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5973155863) (lf 125353654517814) (lf 8191327243009885143088) (lf 5973155863)) (node (lf 93694038668630720082395158) (lf 8634031084182186917932) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 972894631594852500) (lf 7010429355525432049672) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1941725) (lf 7674539171474529533974) (lf 1941725) (lf 1941725))) (node (node (lf 6375858207) (lf 123154631360608) (lf 6375858207) (lf 6375858207)) (node (lf 106115221553312) (lf 125351842578486) (lf 106115221553312) (lf 106115221553312)) (node (lf 121510733373595) (lf 7305703361494888349704) (lf 121510733373595) (lf 121510733373595)) (node (lf 3490077) (lf 7674728322658879438870) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 286731) (lf 3260715) (lf 6125057707475405668378) (lf 286731)) (node (lf 2617548835) (lf 774704900767809564) (lf 2617548835) (lf 2617548835)) (node (lf 11953940561512599404548) (lf 8486457139288823463994) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8265136760400524181660) (lf 8191264170624869285896) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 1269899) (lf 3391835) (lf 7453367399271520305184) (lf 1269899)) (node (lf 90068884478223274941366282) (lf 954857684640038952) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410416455883) (lf 954875278705459276) (lf 120410416455883) (lf 120410416455883)) (node (lf 1603336999258325028) (lf 6494001588452941152268) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1204243) (lf 1026906486276390940) (lf 8781478932684030279718) (lf 1204243)) (node (lf 35737416622125) (lf 1053965465221333032) (lf 35737416622125) (lf 35737416622125)) (node (lf 62128917192721) (lf 9150612001129799385178) (lf 62128917192721) (lf 62128917192721)) (node (lf 110620845065368920025317422) (lf 8191075026037589147668) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 85232590831888008332066826) (lf 963875882433953856) (lf 7969876249829001691198) (lf 85232590831888008332066826)) (node (lf 34638576050203) (lf 1116987273641852972) (lf 34638576050203) (lf 34638576050203)) (node (lf 122609976631495) (lf 6125012661583527231496) (lf 122609976631495) (lf 122609976631495)) (node (lf 3227907) (lf 7231862349700968775702) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335443) (lf 3391803) (lf 7305703371390492999706) (lf 1335443)) (node (lf 55528357404707) (lf 1008892084880850972) (lf 55528357404707) (lf 55528357404707)) (node (lf 1630279) (lf 1026922977138868282) (lf 1630279) (lf 1630279)) (node (lf 15101321423) (lf 7231790286609372577804) (lf 15101321423) (lf 15101321423))) (node (node (lf 112710479093893) (lf 3457381) (lf 7231871364596804927524) (lf 112710479093893)) (node (lf 8633913991695749628042) (lf 136347495350312) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 42336231399437) (lf 1035940071998275660) (lf 42336231399437) (lf 42336231399437)) (node (lf 15504007335) (lf 7674674273965792755724) (lf 15504007335) (lf 15504007335))) (node (node (lf 5704491029) (lf 117656804573224) (lf 7010555475006696325162) (lf 5704491029)) (node (lf 106114751766673) (lf 1116987273641377836) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107619411) (lf 1035953266137808996) (lf 6107619411) (lf 6107619411)) (node (lf 811091) (lf 7010591491709087449108) (lf 811091) (lf 811091))) (node (node (lf 15944730714125) (lf 1117004867103031372) (lf 8781623067663315697738) (lf 15944730714125)) (node (lf 35738356244535) (lf 1053947873035026486) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510288983) (lf 7969714090555602108424) (lf 6510288983) (lf 6510288983)) (node (lf 3260685) (lf 6789167513528898502678) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10000343173) (lf 3342661) (lf 7010501426313609642016) (lf 10000343173)) (node (lf 30239724216359) (lf 9150449837458353291292) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564253893) (lf 8043735284817523802176) (lf 14564253893) (lf 14564253893)) (node (lf 123710025179297) (lf 7674521151578461880332) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1187979) (lf 3309935) (lf 7969786163542802956324) (lf 1187979)) (node (lf 97318390243469) (lf 1026926274868150312) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 1026937270790029396) (lf 130305886822541) (lf 130305886822541)) (node (lf 61030076801099) (lf 6051207677487115059220) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 10134634630) (lf 1035922479140667403) (lf 7969822198936891752496) (lf 10134634630)) (node (lf 12013838485) (lf 8486367059599694495788) (lf 12013838485) (lf 12013838485)) (node (lf 1531272257522515988) (lf 7231754255613330292744) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 7986798647) (lf 7969930269934786052116) (lf 7986798647) (lf 7986798647))) (node (node (lf 990879889489084556) (lf 1026940571136852058) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362592289) (lf 1035945568885194806) (lf 4362592289) (lf 4362592289)) (node (lf 16711950553) (lf 7305658325498614562824) (lf 16711950553) (lf 16711950553)) (node (lf 3424537) (lf 7305739397988488773654) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1237127) (lf 3244369) (lf 6789194540624220913696) (lf 1237127)) (node (lf 31339370061863) (lf 8634085118581622439964) (lf 31339370061863) (lf 31339370061863)) (node (lf 1712265) (lf 9150566950839874437184) (lf 1712265) (lf 1712265)) (node (lf 6913024035) (lf 6125039685380314759180) (lf 6913024035) (lf 6913024035))) (node (node (lf 3288473609) (lf 3187075) (lf 7010528451209908797478) (lf 3288473609)) (node (lf 7449468971) (lf 1053958868151468072) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 8634085150467459645526) (lf 7449862223) (lf 7449862223)) (node (lf 1071986469458493610) (lf 7231817312605183361044) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 3825377289) (lf 9060614198) (lf 7453340390867895566392) (lf 3825377289)) (node (lf 93696104730989123407757334) (lf 8412679162496524402732) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 52232775721031) (lf 5903633718300100444168) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577716415) (lf 6125039690877872898070) (lf 16577716415) (lf 16577716415))) (node (node (lf 2214830097) (lf 125353654616164) (lf 2214830097) (lf 2214830097)) (node (lf 5033746499) (lf 128650377510966) (lf 5033746499) (lf 5033746499)) (node (lf 120410684874907) (lf 8191147077034557440008) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178789) (lf 8191264178321450680342) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440941) (lf 7453223280784909303834) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 1026906483658653724) (lf 11476967587) (lf 11476967587)) (node (lf 15369543875) (lf 8043744288718243676218) (lf 15369543875) (lf 15369543875)) (node (lf 53332690034719) (lf 8781587002582412951560) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 24740957921293) (lf 3539291) (lf 7453376406470775062560) (lf 24740957921293)) (node (lf 129204361732267) (lf 1026915279751708712) (lf 129204361732267) (lf 129204361732267)) (node (lf 129207314784459) (lf 9150548943038434689100) (lf 129207314784459) (lf 129207314784459)) (node (lf 15369543845) (lf 8191102043237306908684) (lf 15369543845) (lf 15369543845))) (node (node (lf 10134659219) (lf 1116978478555529244) (lf 7453367402570055188518) (lf 10134659219)) (node (lf 35737416605737) (lf 1117018059967332392) (lf 35737416605737) (lf 35737416605737)) (node (lf 12396716473473078771728) (lf 9150639022727563657306) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16040943847) (lf 7010501419716539875348) (lf 16040943847) (lf 16040943847))) (node (node (lf 102814874558611) (lf 1053947875249963072) (lf 7969903271426765963326) (lf 102814874558611)) (node (lf 1414162721943142426) (lf 963872580610506806) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 135804116066455) (lf 7305604282303086018568) (lf 135804116066455) (lf 135804116066455)) (node (lf 3350935) (lf 6272640665065582018582) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3522875) (lf 7453313352777456877594) (lf 1089541)) (node (lf 55528357404677) (lf 7084387479601361141788) (lf 55528357404677) (lf 55528357404677)) (node (lf 12027664488512300269574) (lf 9150620990736868098106) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 14967038159) (lf 7969660049559096819724) (lf 14967038159) (lf 14967038159))) (node (node (lf 7526974222789667537028) (lf 3408231) (lf 7969741127546529169444) (lf 7526974222789667537028)) (node (lf 24741897609229) (lf 963872580610506792) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495239061920055308) (lf 8043744303011894837332) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16577781959) (lf 7674701295563557027852) (lf 16577781959) (lf 16577781959))) (node (node (lf 14295408787) (lf 123154631229480) (lf 7674674290458467172394) (lf 14295408787)) (node (lf 864788446912544912) (lf 7896044227642150830124) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698586323) (lf 1117018059967430756) (lf 14698586323) (lf 14698586323)) (node (lf 2023651) (lf 7231979442191768993812) (lf 2023651) (lf 2023651))) (node (node (lf 1279039888305586188) (lf 116557561593940) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 96111964126363120197550110) (lf 1026932871938015286) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 8120901717) (lf 6493992579054663139336) (lf 8120901717) (lf 8120901717)) (node (lf 3211535) (lf 8781415873493153955862) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074117765) (lf 3260743) (lf 7969732118148251156512) (lf 11074117765)) (node (lf 88859811120682653817520134) (lf 9150503880653881835548) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1712327) (lf 8634031095177303195712) (lf 1712327) (lf 1712327)) (node (lf 123709622460577) (lf 6051225687487578062860) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1433739) (lf 3359091) (lf 7453340379872779288612) (lf 1433739)) (node (lf 792728653582860428) (lf 1116998268757737512) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707854107422429315212) (lf 9150621005030519259220) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1630363545428901930) (lf 6789077440436839301140) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1543675913) (lf 1116987274648551468) (lf 7453367408067613327408) (lf 1543675913)) (node (lf 11946721428) (lf 7822338316140471222316) (lf 11946721428) (lf 11946721428)) (node (lf 119311307530389) (lf 5534689829625983565832) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023655) (lf 5903651740395191353366) (lf 2023655) (lf 2023655))) (node (node (lf 2214846487) (lf 119856096477274) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389105) (lf 1053962166686400566) (lf 106115691389105) (lf 106115691389105)) (node (lf 50033349713947) (lf 8191102041038283653128) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195163) (lf 8191183113528157863958) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1140924421) (lf 3375445) (lf 7674638256163890004000) (lf 1140924421)) (node (lf 26940786647049) (lf 8634103132980131954716) (lf 26940786647049) (lf 26940786647049)) (node (lf 50033081294923) (lf 1008911877164236864) (lf 50033081294923) (lf 50033081294923)) (node (lf 15369789603) (lf 7010483400919983849484) (lf 15369789603) (lf 15369789603))) (node (node (lf 5436219409) (lf 9328459783) (lf 7305703377987562766374) (lf 5436219409)) (node (lf 11879702699) (lf 1008923970718318632) (lf 11879702699) (lf 11879702699)) (node (lf 16040730831) (lf 1026938370301657174) (lf 16040730831) (lf 16040730831)) (node (lf 15906726093) (lf 7969687075554907602964) (lf 15906726093) (lf 15906726093))) (node (node (lf 5972959241) (lf 918836587893719098) (lf 7453367412465659838520) (lf 5972959241)) (node (lf 4362543159) (lf 8265123224305089069100) (lf 4362543159) (lf 4362543159)) (node (lf 52232641372183) (lf 6493929528659879837704) (lf 52232641372183) (lf 52232641372183)) (node (lf 16510599358) (lf 7010483406417541988374) (lf 16510599358) (lf 16510599358))) (node (node (lf 6510092321) (lf 126452897808486) (lf 6510092321) (lf 6510092321)) (node (lf 15235326147) (lf 8633941019886220738618) (lf 15235326147) (lf 15235326147)) (node (lf 990912328639266970) (lf 7969822176946659196936) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162407) (lf 6051252716781923729434) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335429) (lf 3211569) (lf 7453232287984164061210) (lf 1335429)) (node (lf 12013854883) (lf 1116978477548240924) (lf 12013854883) (lf 12013854883)) (node (lf 15369609413) (lf 8412697184591615311930) (lf 15369609413) (lf 15369609413)) (node (lf 105784551419033653416149022) (lf 5682263784414951669772) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 80999653353768227677749252) (lf 3277151) (lf 8191264183819008819232) (lf 80999653353768227677749252)) (node (lf 102816082649251) (lf 1116987273641295912) (lf 102816082649251) (lf 102816082649251)) (node (lf 8043708269824413548682) (lf 8412724216084984234060) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 65428391780391) (lf 7969759128750899150860) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 10403111059) (lf 3624206347) (lf 7674755353052736733222) (lf 10403111059)) (node (lf 35737416572945) (lf 1117021358502264872) (lf 35737416572945) (lf 35737416572945)) (node (lf 15101206733) (lf 1026943867859796064) (lf 15101206733) (lf 15101206733)) (node (lf 16040911023) (lf 6789149498030877360148) (lf 16040911023) (lf 16040911023))) (node (node (lf 837755303000948874) (lf 981896878281670732) (lf 7674737355146901635140) (lf 837755303000948874)) (node (lf 105015911211163) (lf 102262098051126) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076770979996205891734) (lf 6125039683181291503624) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3178761) (lf 7231871356900223533078) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630585349) (lf 3309887) (lf 7453376403172240179226) (lf 4630585349)) (node (lf 15369281699) (lf 7822284264148849655836) (lf 15369281699) (lf 15369281699)) (node (lf 13893165251) (lf 8043699256020504772672) (lf 13893165251) (lf 13893165251)) (node (lf 53332690018337) (lf 6051207673089068548108) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 253969) (lf 3391851) (lf 7969759141945038684196) (lf 253969)) (node (lf 1351106279510458380) (lf 1035930175722176552) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 130305886871749) (lf 8634040113371674230868) (lf 130305886871749) (lf 130305886871749)) (node (lf 135805726941383) (lf 7453376395475658784780) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 954848892909928580) (lf 126450682626059) (lf 7453376411968333201450) (lf 954848892909928580)) (node (lf 3959873587) (lf 837764096207568940) (lf 3959873587) (lf 3959873587)) (node (lf 14430134467) (lf 1117021358502314090) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 7969849205141493235732) (lf 1859763) (lf 1859763))) (node (node (lf 86322065875085) (lf 1035945571099918422) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691405487) (lf 963886874261880886) (lf 106115691405487) (lf 106115691405487)) (node (lf 14564384981) (lf 7453223270889304653832) (lf 14564384981) (lf 14564384981)) (node (lf 3326223) (lf 7305703369191469744150) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221798021) (lf 3195211) (lf 7231871362397781671968) (lf 13221798021)) (node (lf 95668720124038) (lf 8412679153700431380508) (lf 95668720124038) (lf 95668720124038)) (node (lf 1630345) (lf 8265105220901695832128) (lf 1630345) (lf 1630345)) (node (lf 1013431976446263456) (lf 6789095450437302304780) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1695919) (lf 3539315) (lf 7969885242734605287460) (lf 1695919)) (node (lf 1062946280693858444) (lf 1035940071326973992) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436465223) (lf 8265123247394833252438) (lf 5436465223) (lf 5436465223)) (node (lf 131407546245291) (lf 7969669061156398088212) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 3825475607) (lf 112159514787894) (lf 7674755358550294872112) (lf 3825475607)) (node (lf 31339772698647) (lf 918828889500385324) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311307415701) (lf 6124985639985762959368) (lf 119311307415701) (lf 119311307415701)) (node (lf 1693419988264353848) (lf 6493947550754970746902) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 4228112411) (lf 1035951068658057312) (lf 4228112411) (lf 4228112411)) (node (lf 106115624272048) (lf 1035951066443415606) (lf 106115624272048) (lf 106115624272048)) (node (lf 1558295504352788506) (lf 7969759126551875895304) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326235) (lf 7674701301061115166742) (lf 3326235) (lf 3326235)))) (node (node (node (lf 9731907717) (lf 3490133) (lf 7305739403486046912544) (lf 9731907717)) (node (lf 10920724715757726105608) (lf 9150620974244193681436) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 58829979623499) (lf 1026926275673751616) (lf 58829979623499) (lf 58829979623499)) (node (lf 15772442819) (lf 7674566187574735667212) (lf 15772442819) (lf 15772442819))) (node (node (lf 14026940557) (lf 85771235426332) (lf 8781442903887011250214) (lf 14026940557)) (node (lf 11745452199) (lf 117655261069352) (lf 11745452199) (lf 11745452199)) (node (lf 14966972615) (lf 1053959968065929302) (lf 14966972615) (lf 14966972615)) (node (lf 15906480301) (lf 6493974571253223391252) (lf 15906480301) (lf 15906480301))) (node (node (lf 10330573028832359645192) (lf 1008908580172857402) (lf 7453376419664914595896) (lf 10330573028832359645192)) (node (lf 8120639543) (lf 8486511174787770613804) (lf 8120639543) (lf 8120639543)) (node (lf 122610110882003) (lf 7305586267904576503816) (lf 122610110882003) (lf 122610110882003)) (node (lf 991329) (lf 7674566193072293806102) (lf 991329) (lf 991329))) (node (node (lf 123708011454621) (lf 1117019159478976523) (lf 123708011454621) (lf 123708011454621)) (node (lf 14161633475) (lf 8265060181606887161914) (lf 14161633475) (lf 14161633475)) (node (lf 14832853197) (lf 7453367386077380771848) (lf 14832853197) (lf 14832853197)) (node (lf 3309863) (lf 6789122479731647971354) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p42987 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d4e037815126a30074926534f85fa0ce29a6c7250a254d2e07f81d2a6931ad413053478792082a9a2c08925094d0e428879e8f2b01940458795262d4d0693b885286570194195533f8352080a99ec8d9116d4cee1f7930ca5074a0c066533985d6497299bc10b26654cd6429885f91e2217a999c09105ee0382251c09309454cc607e80e0a65f019406687b511de1e7c03e800726114cb60838204a6571904310532987ba080a253c093094d4c9e03882f901c14c860ef808726414c9606a932381be0cd2990c113263f0d8c942531d8072028a98dc0d506714c66956880c865709c4195920324b94c5e26e806507de10e298ac06508711ee63dc80cca62721ac2895267a4ce03323dcc7b926234ab403e47bf8f7e0332987c2b106694c36368848aa5db190c976530b8f6a0332984d25f04a94bfe97f80cc91b323cc46c8734a60f085c16f5305871e0eda410d2ad10414c0e1e6832aa603190c28b5283a506096297fc7bb107b233441e52fd85620cc2965c3dd25954bee94387d8a4e3005c06692710f194be64508810a5ef01bc2c38150909b2384426485b9082216a97ac3d706714bce41f92f191421f72940d28101994bbe3db80cca4e70e3c06692730319475e06691d70a214bb6066851723af475c3da52eb822e4aea974d2ad0f590a361c7828ca5cf14bc30985daa4a301c492852e581120a32971c10707ba4b42970c31706363222417c8f3105d4b7e466880ea5bb01b496dc04f24994b1603692c4a5b3041c19c52d790ea21043d952d5851e027c969c81111421ec2968c2f906714b3e07e82cf06614b3604680fd059e4a92965c2cf06754b2690483e284bf0be412f480591aa201292bd25703f11e663cc887ea4a30be4928488f91e6223a473c8e911cd4b1e3de80cc90f323cc43c52c582064a22900c80924020c92951c21325464972961c1ff07c54b061f392bf81f6495295ec4f701c11e5e07c8796a57701bc0a752b987b247ca95bc28f256b0334938880aa56723bc40452b184261a8412d52af91c21fea956c8e10f454a1603380cd250a0532416c8f510594aae08492a98cae082a945c80b25160c9a3d5c8f10f55496692c8326a54f1a2c934c73524d222a2952c05701694a4e044806904264a4c951c28f25431fe494fc8f110154a0e94187faa53b01a4949529b83aa06b406680a125031ed447787a88f2f023402680b48f2b216c06687970f7d1e2e3fb87ff0f161e543cf885925014a663dc80cca5034a0403e5297819a10e43dc885591c2215294ac7ff11422162949c21304a94a460e18202a51f0fbc2bb843ca51b027c19287ab251723c440f5289809e0202943c8e10f894a163e2928391c21ee2411c79510454a060048438a4ab02340e19254a4ff0c1493ec07104bd49ee46687daa4d749ac3fb527991de1fda93bc8f10fad214647788508f23137c03581e1019a1ed43dc878b0f2221ac42a85110c2610da93ac0cd24e71f5c938c8f10f6d499e93387bca4af033492b87ea8347023c0d1526f81f20202936c117029d1f1e3e388cd0ff949ae477879ea4d323d446b42ab81220aaa8fac09323e9499e12992658f2a1ffa931c04d010122fe47988bea4c303f419a525f8ffe03343ca87bc85570c0415541a7811e069a92ec21304a5069e08f81a6a4b70c9492cc0cd103a495e47787b4a4ab015405a525380e20c14928c21504bd493e17d91daa49b0404040524b811e069a924c41d105718242b1479b8f3620aa923c21f04421d0a90dc60d243549160a582511f4d1e663cc88ec89b302ac26c5243831206ca920d1f7006948fe1908b84a47b14d42e0813b0ac9209647a8824a4771434892c251224948e6296854ea46f052c1b548db91b61cd291ac7e510f723a443d52338ea61dd2446c10907cd1f463cc87d08f3b1e7444685d8912b22544538834a46321dc917c8f5111948b60ff8660a457181c0e752298bb6489e39a889111d2236a2bcc579244b21dc441c8f51105488e1d283a7068e0aa2910c02f00621a0a90fc60d015607f40e7521d844a0c0c154521b83f602ac0e752198ea216bc0a5857aa42f0c04153521585fe0aa2299c52d0a66103400b884911de1e22909c52b0a993af675e82b922b1484610c82170751483e1d283a90122085c18082a8a40f13fc903520d87820e92905c5930b1e04a2904c06d020602022d0c3f90b41481e2c28638a40b024c27c83f9094d480e3fb920191de20728ffc0d5040947ee31c91fb0b3d215e42b88cd0f8d1ade35686b70e8547f61a08352a3f71d6431c51f981b2037401a51f78432086c3a151f589f6129a8f9c101040547c628180e0a3df04742a351ed8c0a13528f5c7370e7a16728f4c1010409479e08091e580da02028f1c4e10a2a188c435889991de22628f0c117027d477e37f8768a3bb1d4c3b251db820e0f7419c51d98a2221448ebc8ef10d5168604984f9093d166e2d087390b35475632a8768a3a708143258768a3a3024c1f984b909e2127a8e7c53f0a821d041a991cd848a08fc01a51cb9c92058475c51c98c1a1da28e3c6df238b0c0c15551c3843a0a9a455c8f31155470637f91bf8c0a1da28dec47f0bbd46ee28e852501c146e609381a0a36f46dc66585a919e146de2d685b3198146d629c853b0069099e10e82ff04cd46ce1bc8383155946c6128837504f9) (ReplayFast.packedGroup 6 0xa3c40588f10f6e0334219936121ad10ce172808704260ad4147880d11c21e3c034826900864a4c00b843308be46423c9c04d249910c6218903121f244c47e0808703be0e3c178821306c620fa218c2e726c61f5c03487fb20563ec474e808703be044c1b180e9086242f4028936120da0584284d14308b3021c0368081020a119c22e9141227644fc258804509be4a6a218c0e900d2083c13482b90086094c3ff87f7114223bc3de87930f621f2440e80cd002e028c0a683270862142489f845922811fee173808904261fec7b28e4d03be0e3c07482b50526203440888e111421fcc3d887dd240e3df40d68005813e00140c65207856a084c9b08f9104d2010c11c47fb8426022417381e306c6481c3fd8e67200e0ad41e6828f2706202a3fdc36303c6084c044806905ce0e3c0898293101a202c40888e111e222843fd88390fba4974982818d04de09a41e690531cfa42040d783511e11481e1b18213011201a417392071cce0ad4147880d11c21fec92e826923ce014480b520786c6078c109808905ce0e3c41f47d785ce01b4878901f1f463a4c04481df071e044c15a8291102222843ee818d035a06bc83192db1e411ed63da87d72222454c81d91391bf23f7403482e504e2021c10980ef03ba05740b281572112465c79d80fb0386495494382b123320a3c40588f10f6e207c9b38325232a0f2432b8206974f021c94147d78f6a1f5c87c90f11ba2407c7d18089071e077c0898ba7031a4c440d4808905ce03ec952920725fe448a903c80b11e220e43db9206a54b022404682930522084415892a521652e9e1c7808905ce2e9a988c15d20c54bfe0b292872241186e30d814d0f924df41de461b8c364bfc1de4ba78fb62334407829102ba055c1589063257e3c823ebc7b505e21f5c1b18f651f823ec404381df071e084c149880b102223c445088390fba2e9c7be92f3879a0ee25d3c1df01f62e9c1e4820325e3021c0d481c3031a044476d4ba785e20ee241dc1711fd91f5e17880690fae3664818902b1eca09c4044821302ba497480387fb02ae2384779880d257e0ac414747d785e2021c0ef8ba7011a44c47d88ddd02ba09c4077906d01f605940ab91431e4e070c02a92bf016e1bfc94387d710764a8e10392a18ca61da2943c64f04091f5e9bb877717ae1cdc37847b5a5461ed43eb90f921e2374480f8fa31d260b9c044838f01de077c01c82b50522202c40888f111421edc41c87b1013e06a40d69063240e448c94383c9040e193c0b29120a50f0b9c1dc520780ca0b9c9b3911f07720f240b282070cae44823ebc36327023d923dad2a325424a8c3eb808703be1ed487c90f11d260b9c1c782b50fde0a423e2c64f040d1ed60ef808700d20bc43da8de922623f04752838f0426044c07280390526203440588e111e21e3c3e287fb0f6e005c0a6825b019a0fa4219856d0d36136c8ad844b80e6112a3dac2f103be021c3da8ba7871e084c41fc2930fdf202c478883907791ed617881df010e174c7d88ddd1d3a057413880ef20da05948a1883b0f6a193c5d3820b240e18e4084913f0ada450426f93208f6b077c17880ef04e2055c79381652286058c89a815d20da00e40348087228a20fc32b914126ce1ed41a888ef217a1fbc10782b9047120fe8a2883f05e201a40ef8087040e06a4943932109d6138489f845522814a1e30d8613019a1ed44778be30f520c7404f483b82260bc403481df010e174c1e4883f228a193c5d386390ada0eec0a69287107520fe08982f100d2077c04383bb107620fc47088a10f8a1ef40a6861b01994a8e8889153207644e46fc8eb500d20b94043821304e203bc01c82b526fe0a3a3ebd3870fae4a8680f8d992062399c815806905e209c404282b525451f5e9c3808703be4e140ef808705e21f5c8988fc1071e084c0899283832a2e4696f82928faf0bc403481df0fae0f245c8827101de4dec74e803907764c4441d4ba780d2136c27f8503250644fc35091469723077c0438ddd1b020e3c982811325e606523ebc2f103be021c5d392f1172209c49bd92a10226057483681652286193c10381a9031e1f5c9c1c8f110720eea5c8cddd071e0e9c5c852f180d2077c04383cd27064a8408992f11bba3a7483680ef007205948a1864f040e06a40c79389a6221f62978c2f100d2077c043838f25e14a861788069010e3ec4726838f24ba0ad49508290a7070bc40ef808704e20c5c6ee8d81071e044c9c14ba7a6ee2f5c5d38bd9063a2ca437c86f10e6e1dda9c3d387203e0d8c7b25387810e077c9c09385a1f243c47d18e9305ce0e3c08982b52707065414892dfa5be1f6a9c0c08700d20bc41b18fc11b023ec4726827101de0e3c109803905264dfe988880ca6fb228441f537b85e201a40ef930526f64972978d25d032a4bc43ff537b8ff6238441d5379a29609c46f953778bf21ce43bb5375a6e63e8c1ae9106a6e70d8c1ad8fd090cb210443253718f521f5647787d4a6df021407482b90086027a9b6c03108594dae0479358a69301c49a453698892167a931c10324c54ad695a8292a38b02448e2536781ee138406647bb8f7603329b2c04d23cd4d8e026806d24dd4d8602891e6a6bf0144904535d809a48229adc10b09e603829acc10b26af13d40705355804a007c0405281a502028a9a8d351029d)) (q (ReplayFast.packedGroup 6 0x1e2e035878a8faf0bb43eb428d81120a3247ac0f10a2123ce270930091e30b9c98148ef81164c32474c08b26752386277862491bf0bc499048dd80d64ac246dc4e7251d235e039935a91ab137c98a48d1810a4c72467c2eb252501f6032807c831b021c0c6425380d2094a051c08501450a3e044828e831f021c0c74195810e065221cc06b0871027e042809e890f022c243443780d610da21ec06b087910ee035843a8323021c0c8425780d2095a12dc06904b50956034825484b301a412c414d80ce0532242c08b0909122604584888143021405040a5810a0292149c0890525122e045848a852302241484193810e064a466c06f2511231e47488da910f23a444347cf91d21f3a456c8e91159205647988148fc723cc3f1401791c2005a3f9c8e10fe5229e477930a8f1323bc3c4485d91de231a423c8ef10b921164238844906f211c41b481b908e206a403c847100d1fa642387e88fa7211c3e94889914e222243fc8a710fd21a645388688fcf229c3f348c391aa230a45cc8d51171219e46a8866915f2354457478f91ea1e3a08ac8f5022922f647a88bc916b23d445a484190822342451c841114521d64208874909f210442748a19142233a3fac8a10fe9227e466889e8fdb23343f6478d91e21e32425c8f110951fc647887f08e6b237c39a47c191ba1cd23c7c8d70e6904563e08114802f1e3c00b478d8f1a005a3c4c789002d470e1c781df05da0eda8dcc069267146460ea92fe84bf01c412f51538c1648f2408c0912439202e04892148fb7024490b449f8126127a05ec08d017902e604680b88943024c25044a581261292131c07104c50986038826084cb01c413242af81220aba153c091054d0aa604882a88f7b02448e142ad81220ab23dbc091238d054e0378152816f023405b40b5811a02d205dc08d0175054603781508f6b023c8dc41a1811e06820cfc08f033d069604781a484cf01c41334431838649ba066c4cb0ed1020618492bc800b10c4002911122a640ec89c806905ca021c10980812112075407987b51d6a0ad40d6828f1016204447888a10f6e1ec4066809f007201143de8df88f6b020484487b51bf205a49758f3a829f48041474081a272084c81d808722a60b949758f3b01023ad407482b5008206bc96a4081a5d63cec81d80811bf2454c0378153029e07848cc85870f2705c48cb414f807609c4077808705ca01a40b891970b16161c8c88809233102060378792800b10c400287db029e40c487c91311d4a021c0ef82f1071e084c149881111421f7404092ba90330adc3d1c3512195053e40c92eb05ce02240a78ef3203e3664733803b042603bc13882b525060a3a0a7d2eb05ce01bc0ef838f260a053c1738089071e084c149880d11c21e8c034810f0fae4c44077827124ba38cc01c807ca62335a40d78d50a60b02247498f21056a04440d7829125be06323edc4310fb640c487c9131010e077c1c782f104260a4c40888a10fba4bcc83a92ff25d63caa97fc087022206ac0c652f380de053c00e810f24a91f6e00284310fb6206681588191bb94a9633f8034a4db0d4485e513f8dee1da240cd0f100de053c08b8f270076054c138806903be021c173881902e2450a40cc0ef0b16161c89f9145101313ac3dc47f791aa20623edc00508621f6c03787f710123664803816924da3bca404c06f254a49b440452a585ce0224109838f0526203447087a300d204443eb81ab1b5603bc138925d807601f2404c2e70112084c1c78293101623c441c81df25e63c223fbc06f1ba2418c0b4926d1e411f6e00284310fb6084c173806f029e00bc00e810f022e49549528ef2876b084c034808900fa1e7c47787f7101249741da8292a54b49bc0e38d99007609c4077821301f60224173808d25060a3c15882b301724a9480b52db89964752941c06926fd495607d808d0fae06a492a47db800a10c46e8901f00de053c08b8f21021e0074017838f03be03ec04482e7011a4a0c13b90b324de06a40e3818d0fb623344078291056202e4952c2470df61da2941c03b021e00741c781df01de0194044926f03524e240c6526f81f6023492ac0b7016a20fe8e08204800b10c40378005206243e4898808703be0e3c17882130526204445087dd0f6a3a940a78081810e043c08b818d035e3caa002c43105ce001441f902b010e10cc83680f3079a1ed474e81ad010200dc02890bd04d20ae4946408180de49b474e906d01e640ac04380691e4e0104040810508be11a48a0913f2276137c258929aa40f1bfc16c483f80d20b9c0378089042610cc3da92071cce401c07482b503b20a3c40588f10f6e207c066883f04d2405c0288081249b041422f904109be40fa903c2e704264aec8c6c10f022e1f5c5c8cb91035a06ac7194b919cfa06bc784483f85ce03cc1e683248fff0a3c405881111e2228440f87b1064a027c1e4933e8ff70ad41598e888faf02240ef838f17220632002c2e721e2407c04481df071e10cc83180f30f6a3a4c15a81ad0522204445087b10fba00123dac04d00de49ba219c06f26a110c63da84312222454c81d91391fba01a4172808703ba084c219908901e64d8c75a82b5035a0a3c405881111e222843db87b1019a027c02287bda31a118c229919509be4642219c2130226077404382e500d24d9475a80e9056a) (q (ReplayFast.packedGroup 6 0x360470581dd02b603dc706864f1c1e1da427082d5258e02e497c86f725c20a3a404c26f26ca4de2023c00b0426022402380ef10124e1440480470016001487280d3021203bc10982e326fe4e0c9d082b500724c2e985828ea7074dfc077821305c602241ec92eb2706084c0348ec31c9a077408981651d8a4e6c9d44ec989c2138c7648ec6a7530224149880f253e49ec977818d09c206a43e28ec6a6ff084c171937f269a0ad49d492b3051d4dfe07782e307b24e943cf93a926fe38ca9d4c79f01de4e9e01c807ca74b084c95993a385264e6e1c583c6a1cb2024023800b000a4394077821305c61ffc9cd93a19d5a058c9cfd2eb1c994e6e109806901120f64975820b1c9a18ec0ee81651d8a195c3278ec31d8e138496387bb24ca227c129814b0c453b263b88ec8a1cb002c1098047000a1ffc40490e526991ffe07782e301120ad401c87fea6b706a404f534d9c6605bc75650e587b24c72404c04701de002c1718089000a43944048f09273a42049a680ff21364bac7be81dd2736084c03482e301120a3c945929f0e4a4d6c977539d81122024784939982c64bac7be534da1ca001404482e30016011c07788091e124bac7be808d01de4e640d4934d27370acc1a89052a69b044c0ee821300d20b8c04488cf051e053c945880f253e0f2493d92ef031a4d341c580db078d4e6602a80b5016e0d44903480980d200ec0ab81711efa42740a9858b0b0e425c84f81e110114e5e1f59096a5bf063496f8292a72b0e2c0c65391a136138c9adc4e121421dc484f50e5808e03bc00582130112001407d90e526b64e440ab816f222e3f429c8cf3102c6445c76d526f914e02e443584a911e9439607d80ef00d20b8c04483d90416080c30381c321ca4bfc9c8805724dd4e4601d815702e23fb432b864f1fd63fbc0f084e10f7149be07d8edb02ca3d2432b8f470ed24e44254863b03ba05947a4864f1e961384453886b11e9439607d83d90406070c105821305c649bc3cf92b3051e0a4c159838b1e320f1c0ab817106123e4487281530c9e16343b9526f81f60f6410181c301de49bc9bfc03b00f94dde2c58152a4df03bc78c803d00f9011e00582130112011c9378e7d056a03a49bb526fa4de03dc0748d5108de3b0a941c7f3047149be109808926fe4e0c6a84047808e4d42148d2831019011e07d829101ee4d8c70584311ad2011c6df805724de071c9c5d38b0ed14e4e07d83d90416194432b8e0d02b6360495d815302420ea41e387590a2b0c243b9429181f600140059363086235a41488dbf00ae4e4c15880b90a2a37cc0ac91171b014d9e31d820aa5b70c2407084db0a064b1c0f08e0ea22f445c95d4515895203ec1ec820b25b6382c28a92ff1b01145631d83d900d20b8c04481dd02b638343278e0f09c2229c43593670a294e4e02b80fb04260b8c044828f029e4a2c40683c9255e082c12983771be64d9c70591d525b64e4616a80b8a6cf1c947088309078e0d2c1d4429184260acc9b38290a71f0fac21c538da3aa082a9c5c2d52713132c05c53878eb21dca9c2ce7d27070ad49bb537b9cfa2e449bd8f08a6233544988937b1ad14dfe08091f326fd4e0628080e0a6ff084c3fd928b04261e140448291029e0ad4744537b8082027a9bbc14f26cf1e14945535ba57e070c158814f0792080a9a8d3631b554a2e171928b051d4d3626d870901c20c24850533b90d6144288bc12106a91e4618480e08017002c83187912675222644487c08f2303cc0ea82e326c63a4c15a81ad264242cc02891e5020a447c3c88f2125d63e8c03381612242119c22e91172236011425884df24291e460d681d5022201040aa816d013e3e8c89087a902a6119c2c3845d0faa445c891911b031e12c41f58790a677374499cc1691e424bac0ae8fa2898f03fc26380b8a643010c1089301813e4b4c147481f8df20b6a148c089056608440a7400b85c600149808e93056a03a4005881f1ba209dc13d90b3220e0d441ec8e9300723c840d7809f0f524acc148838b078e034c98ec203262b082c30381d0903f040496e8f21035e010404f87a925660a3c10891f32165002e74980e9056a0b8c044881f21664c5479081af0082027c3d492b3051e002c9b08dd102ae05c47d1912102a6161c2c591232236078427588a6a62b4c5488392dd1ba2058c9758fa2a633042410253159d26207c986c35121654c2e98c807ca6134ab403e481f81d20ad4171808904220a3c0a7929f103e1e1419343f787ee0fd43a1530580ae0b5426780b8a60707844535301a6c63744980930302de441a980d3631ba20014980930388623c82980c3d901f6082c0ab8fa325ff4aec0a9812107520f1c18492d58eb24ac63168772a5370b543b4404785c60acc023929584220a3c11c87f310194a4e02791e4a51f06bc92e521785ca09a407480430572485a40ec101103a42f48f9c05123c9207607482e50086083c15c82530ff249e43d5881d013e0c940d483c923e54a361299289a4ca1e9403e5283a55e46e2940c64f0cae4514270914088630154218483985264a7c41c47ef8fde0a4a92ec1110fad48f694a8438a43b203c41e83b68c37079c30d4791810e1e420a7c2e3029d485e042928ca42b0214940520180d24c22299c0e7253514c62988532a38f03dc9a6479589ca1e52195c2e50655) (ReplayFast.packedGroup 6 0x11c482140cd800a0b540668ead02be05ac7638e4c819b0b540029363019a05a40ba815d1e624bac7e840cd9be6057c0b593931b01001600280cd08b243e4898850920ea20649888de890333a9487c82eb206241d40d680e70f46432c043806900a2458c9758fc123ca04148af816122c2119c22e915722b6011440c51639d4a43e4175903120ea06b407387a32196014404380691e5601040b691e522c20414233845d22be455c8ad88198962137c29947a3856e4c82284d131042640c41758ea507b214246f480e50072458c79587a3257206a440c924ca5730bac10180d3274a4c4a3d1c26d0f45458e07283d90426021c1758069022206bc0b8815722c23f040a9856d0b0e162c8b1915b03c213ac96f87bb0716227c1e380d326ce188a941c6930e85493601c80e5260114261ec81012572082c30392dd03a11166066800b00d20b9494180f308b240ac733808904260ad4147929f0a123bcc9758f6503ae4bbc926815d1b314936172902b1cce084c2848ef3009e49348f2450981e606c402092e088b3116428493a182d205748d0cf271d774bac7d8450985ca084c2848039270914260b48e3325d60574726445981e60b940348ebb1d3a377422c8fb125d64aec793801d02da142222cc15502c23c9c8a1804f08b13afe25880a09d773aec75f93a12342010402293a725d611a47f253a788d23d028d0d3a71c9a05b4763d2eb1c653afe75d80f305ca055475f8d511ad20ad40d6932125b53afe0b093a7008a11c423491a09d77084c0ea808701e60b9403493851aa24ea472692eb2576054c719810f02da3b142c3858b1d8e3afc2759299002e0fac2338ebaa7530b94109938502c24e9e2388ec4a74335446c0804127274bac6b4538b820a47929c2c0f3035a4b8615a9300a507002c17280cd000a4a0c8158e67200e084c15a80e9051e203495692e11b3209c49d352e1a6c24ae480b81a926414a0e00582e500d2033400282d51d3a41b407483d92506377413892e11f624bac793817122864dfe3b18388a5c30f6404381dd02ca450c9558e9d0072450497087b8a6271e7c03e52e189c613848a3877122894a0e0749361257242f40d4820f057209a4021809f25061eb2005d01f001643c2066c00526c603346f492e120ea4c460b4815d26173cac9758fc0a5c3495c2188fc102ae3caa066d363000a03346ee92e11e4e4bac7d8843102ba41b2970d2e102d241b2970d25702ae3ec292bc3d901f6202697f820a819b4d8c97080690426202407f80cd04d209c46df8d9900ae0b5492b938b099303fc0e484c9016d495e0798d9903aa36fc02b82e3011235a40b681551c1a360495d8153005e048c09085870b1a162c3a18e0f1c0e1a4c2759313048d033640480ff26c64c449bf880901fe4c449708005019a495c975817702ba11ac7f6525783aa03cc07f821305c60224046816902ee05747a48edb00de054c2c3858b1e963d1427592010d4202047a64809a5c24d8c40480fb24ae09a41388dbf1b564c2c1a88d68a61705b40aa8e0d1b021d8c95d8153024604842c387590e861dcc35586930d95495e40480fb26c6011c9bf880901f6011c97080cd01c6084c98581d501c601a4171808924ae05a40bb815d1e923b6c0a9858b0ada3d1426f935b914e4d6c3df4047808e401a92bc1691e8d2026970821300d20b8c0449363011a0014404826904e236fc6cc8e0b00ae0b540ea80f724ae4b1c97c828f05620c6c05c84a90ff54e0e8fb824690134d8c988880926ff36649bdc1691de64bac0ae8f6490134c449708005019a03cc109880926174bac0ae930b06a23e42985c2e3056600f4985480983aa03cc03482e3011202340b4817702ba3d2476d806f02a620242b6858b114e1efc7a2935b8f3e216c03e8009086d4c4e15892b6a6234d8c00280471b32401c1ec820b08623bcc97f81571ec94b86005901ea1cb15dc0a647fb914e4c4a384c8370e69033616a800b000a1fec06680f901fe382c07981d5042601a4171808925c213842718e0f0ee23842066c00500160b543fd92eb21ca360402a80f303aa084c03482e30112058470693111c161c2496392f9051e0ac405a80b903920332384d3111c161c2496d53518ed21bdc05c470984260acc467928b0e1238443b88e0f09d611547035311811a084c03482e30112495c970d2c725f20a3c15992db86a236fa92bc4db09be138c7038e1100e61e42872c05523c9438e45087109013136c7a384e30f223d323fdc0f303aa084c03482e301121fec06980f901fe35a470581ab02224b7c1c5815502da36047068153078e162c2c383c91c0e383c275864324ad1fee0f4821305c61fec14782b105664d8c6df8057016a02e430681cc8a2b14541e347fb811a03cc0ea806905c6022494f92f925de4d8c6b4815502da3604706806f02a6161c96d8e0f09de384216ac00b04260b8c002804704d209bc16a87fb1cfa414c84082b501d20a3c97c87b106a24dea3fdc27104de09a410987fb25ba36fc1a893788ff70b8c3fd8ead1e620ad407481af00824c023fdc2e30ff60a3c97c87b121c603dc074880908de3542871d31123ce4d8495c803726b63a223fdc2b50ff64d846a848099c164d8487142d584e24d441388269042601a4171808901f620241ec93630406082c6df81c3038e015c6b492ff2726)))) (q (q (ReplayFast.packedGroup 6 0x457c9f18df8a2bf457c8f852db8c161da2943d38909921da28c8d1911be6057c8f8d2eb1b01464670591911bf20bac95c80fd1aa206b43d192daa32307541098069256a138426f8e0f1c0e457c6c081170b2605428afc21305d60e3c149880f107a044c1b187d703e2470a869cdab03aa35a49e6816b02aa46449ea4e119e420bac0028e11258a434a708c10325264d7c17582131c224d7c081806d24c62e448af92b9234147a61758213279d434e9af90071de6405c9ae8e6703621e8a708d363172238443d18f1920a605ac8694e119c663ab40b58e7c808f3c841758213000a041c7089287008d186e08983630c362e9a023c10705d6084c0238d991ad247a40d493d507b6082c32b86511c1a383c0b9815b03c246466f991911b0147a6083933f23e24872023c2eb26be011c779901723d206a43d193651ccd47a699f903702e6410c32b91e8808f4d7c1758213008e06a49865315a2de05cc8cb530d820e4d948ad930c808f041c99f820326be0f6c9b180469c2300140838f2105d6084c7089287a5ba366494382030352070c0e28d510f464b3c6df521d9be60bac1098df927a20e3c0ef835b07024872967c1070ed20b4419d528787b637e441cc38f10724b3a86bc62d0cb1384600281071e42084c03491232672435c6cc8d691be605640b98d811c1a01bc94381a927aa0f6c7089314a50f041c94382031c1e0f6c0f084e1256a37e286bc0051e424ce4175935f21ae3bcc81b8459a02e09ac22c93631ccd435e002935f1e424ce408390d726c6011c1ed9314a1af4d7c083936323e2011e17593d727a64ed475a804721ad4ed610993b104d64ed299cc2eb267236649af9365267e405c73381a90f454ce61ee9123020e0bac109806901124ce46b48203041606a49ea82fb101236040ee815b1c1a193c70784e127254ce6083935f26ca456c99f81a9261b457c8d0ceb50f46435a8afc7d7276a04443d18e32a247084c70590411e8e041c9b2915b1d864a3c8ca4f21a2be3744790933920c5447e2c5815087f70ff41fd87429e43457c6e880051e4203c4072911f1d264684083816f02e2441c89083dd25513c868af8dd1261a441c0b18fa3000a448c9758f20a7d7216c21b533f820e4ca2986d15f1ba200148918f21249e4fa474983dd020e444498682ed267e1e8a9f4c3dd020e4a42891c10700ca407c088816f02ae05c48838fa322420f74994820b0352195c327911f22460784270927325fe4442939c08905da49ca95ac08905da0e3c95a515f800a040c949800502063c848af906302aa4eb47d1515f800a4d7c8598f21203e084408193631d264a3c8af526ba4d60952148d3b104e60a429f3c3dd27cb475410353e385f64f861eb93c6a7bf084c79d93cf1e614bce10992f2a7bb399c075846f20814e261699388a7b74f6c07380f51d854f6e73e80eb21354f6646388910bb14f5e1488f3b1d6a116486b429184260e3c14893b0a7ab37e492e8d68a7a73c641358f30a7a3084c6fc8df3279f0e3c148c35b05220a4a9e6cd69035636aa9e5c07301c14c761ee931ca59703f496553c9835e06b479392dd20d94f1e0858338a78b13fc2255295a5f24a52764cec91d854f0e27088a6a78300a495d53bf8f0628329dec2fb277703f419c53b98ca2082a9dbc7590c5a1dda9d8d3b11d594ed6744928f1e314b2e96682cf00ae02e430692cb06a207329d9c6f70de14ec69478f30a7471c643b95295851e0ac41995191a5d64ea46b4838b02224b7a708c3db05f6023494a80e11b7e136c13593a303c2383c0a784ff1c22381c35092fd119d20261eb92eb275235a41c58293101e49ec8c888091b554ebe94f93aea7274e4c97753afa61e0a3a9d6d2bb003a47929d5c01b23c94ea617d83d7078d4e9e0ea81dd1ef94e8e1758213011201a496392f927454e969b28e4ca7270cc494f82b1051d4e1617e8330a6cf0bf419a532180de0382989c1df03aa422290ed21d05254c461688768a6170f6c980c10722614b862e98194a59f0f241ee91c325d64dd2818d03106614ae617d92f4a52b0f6c17d92cea42f0e3c0ef818ca3e30f6c10151a19e4245fe95f8055099240c28afd11122b70bec8a5c3db067144c617d8338a0eb0bec9ac503185a61da2795c13f02360d4a752c6790de120762df85352491206632285108a130fac21b445980821422005c56d02a10016002800b2062452c22c8de902c605bc9854459a296116440e907501ea206240ecf2b10391166898914b22be3a948ad90f905d611628b1c8411001457e795915ba0ea05e48ad4f2b88623cac0b9915b88e245828abc11702a13b1e0378080903b3a94075881988de457a284c2b7252911668f3804f00a23cac8658047835e1e8a005c0050016011c89a84591bba118e0b1816f2341116689a845920da05ac0af91a088b34d8c74e913504de40ac22c8fb1103a0ddc9758f27035e485c9b090bc88b3059c238914285ab4d8c74e414f861247c2066c6730de1011e00582e5000a02241098047056a03a4147880d255e033481b826f029e0ddc8dc40cd8016084c1728047056a0a3c97c80e9011201a400282d503aa06b49c292c7249a0114066826f07a2053a066cdf322ee118c8c284df08a645fa023c00b000a0334733903704de1424023817502f21162284c4311de605bc0b984599b32) (q (ReplayFast.packedGroup 6 0x35420c8c047000a0a4402380bf01c63c841758213000a448c07581910d7e0bec1ed87ef1b024d8c72647ef840606a4089939b25bd1afe90e935f0d7e3f747e88f9104d647a235fd3631c66056434e469f85d6084c6fc838f06c61fba0c8c0e322b6064234ed18501d63ab230dd2dd243915f69d28d80852336ac9ae93da8323038c109912301d60f7410181a927aa4d94719925d1d69011e023829103224dec80341918522011c79080050afa1a740c892eb1e8a0bec30d815d27c23f4230dc2fb27c242020c8c0051e42011c148869d0afa06449759313042601a434f92b50c3605dc0ae8fed1fde13ac22a8fe88c370e3c175821300d202247be861b213d064614880051e42011c34e81910af90ed634092a483234c4c175821300d2064408b815125ee164c35f8177232e46ac95a83b509da46bc17e93c68d7f4c4c08582eb042601a48449097256a0ed4276934f2141064627a931302160bac10980690d3e0e3c95a8293101e49ec41e8f3102ee05747f6864d07720f240f881910ba618e42c28fe909da4d3c7f8469d8d3a15f435f92eb1e8a0bec175821300d202249d38ec902ba3f448af8f4c9d930bec175821300d2022476490811e9b4b1c1eb92948d7f15f497586be9e8b0bac139817527391afe34e82fb05d6084c0348089274e1afc96392f9051e0ac47a6817502ba3d147e84f4d84260bac0448069258e4be414782b105f63df40b190811e8b0f5c19946bfa72205743b891988d3b1a742be46bd8d7a1afc3a1469da5d61a7c989869d079e3cc610982eb071e0a4c407883d1efa0d8c1de469fa11205747ee469d85d6084c34f457d871a01bc34e810b0afa4aec0a980290eb241d476387728afb0bac1098069262615f495a84db071e042c1c6806f1e8a05a40b8928f213a39f4798808d213e038427782fd21413d16989857d256a136c1c7838d1e1205dc7a48f3108aa3d12798c64d25ee161c31c810f0ba62e9a34ec06904260bac3d1838d0d3a3c6695d93a902420ea234ed3130afa1a7495a4ec9a136138484f469d89b60e34037869d02d24a3c84d8e7d09c6023407e90a110730bf4070469d89b60e340378f091e8e1a740bb84e31e923d3497b82fd00524cc48c647a38f4605bc0b490808f473c240ba8f308d3f0e3c149880f107a0ee234ed1911e8d15f679d816921110ed603792b509b64aec014801d021e46343eb80fd0352038419680b4871b0e347be81691db50e360ab815d1e110a460238f2105d60014148838d1de615f4175806901120f6c1ee8e0f207640dc733827302f6058c1ad803920863d948dc811724ca4bdc0a89045076a162c96384eb207d15f608382030352070c0e292cf1cce1e8c80b438d820e05bc0ab8171206e3d9482183dd041618ec32b864f208241141c692ff20750e3627082eb042601a404481e7258e1eec97c88a1113e0a4c147838d056215f49c290468afb079c38a86a10d3a1a7c31086230a5e22242be4291800a041c0238f21052220e489880051e42011c14888391e323b22926d16f02f6465a78cc10705d6084c101820b0352070c0e286571e324bac9374f1982260594978483985d6084c1ed88389d930014790804705223b2478c51a18d061d0a764c291020e0f6c10181c5038606a417d82eb042601a404492eb24de07749c983db05f6041c1018291038606a4175821306623b24158924c9e333c648d0525584e647a28d0c10705d6080c0d481c3038a495496791a0a4ab041c109806903be4ad43eb8113269e4952937ce4d0f464b3c7c85255a5d646667f584e31fe13c66175821310730f7441c916f02c64bac7ee4e0f87ba041c95f81c300aa0b4c16780b71e56235e30487688523041c707829107b6080c105865524a90a4646b91991c1e041c175821300d2466c1c781df256a0a4c26d880f24f647c49378f19052147c610982eb071e0a4c407883d03be0f248f883b706b64ec246bce0f020e0f7446b820b0cae4bfc41dd30d02ae20ea986cedb02ca3d2246bc3dd020e084c03482030416235c32a8f4b811a074246bd26f020e080c10588d70352195c328930d1e8b3cec7a58f4503be13ac95a526f820e0bf4101820b0352195c328926f261b04440b892f18fae465a937cf3b1e9a3d2c0ef84ef2569383e0838e0f07b6080c105860724ab4ef40e84e119e8e05bc8c24e0f9c220bac109919b052238448cd91f104260bac1c78293101e49ec0ef8069256a136c8cc810704063c640d48e0f0fae015c08893d327bd47c610982eb071e0a4c407883d03be0f241db835b26e63cc495d8111003a49528cdd16f02de3cea8ccc16302ae3cc2708c10707ba080c105860703a2041c1ee8e1104160bec1018607206146462708f4a9c23041c98e83dd020e464400e80571c223cec0ab92bb1fb938461758213071e077c149880d101e080c957927b1c224bcc978519187ba041c175821300d2383c99481c72061457e7f584e11fdd3c66046820301c201bc9784e1182ae0d8c78c826d2371383e083808905fa080c10581c70c76383c8ca8f3b233605c427191970c9e1da48cc82d303c249ba707c1df256a49540888f4709c63d32023cf2105d6084c0348089000a011c7088d991b56075486991910216457c6f9921d02f2057c17d8e0d1b02045c97b81511c1e162c70384eb275e4bba8afcd992322) (ReplayFast.packedGroup 6 0x2302823c2cd0ed1411607f80b8a07f1cfc34c503b8bfa14dc2b25037833640c61a083a88e5f21e445586890e5e153280bc5370ad13fc612183569fdf0d041ab4fe9833607427eec4231e9b14d42b34f31884615aa4fcc5350ac927d614e83a893db21ec41849e18ce61baa4d8c1ff07c126962ff84970be12656300894f833617ca49fc89110f6153a433c84b10d91b5e33b86750069113629b85f0873311344fc8f3113c21e141cc89948bc31cdc34c444d93f2113444988c310ce3cc44f0808b010a1c0c36b89f51e9a269425a893f0c0626c420489ed0d92178249fc44d1126230c38186d713ea27e43b4893f0df2253a7a6cf3113c22746302913e927f113444987f7010a022415f831b127d1b5e04580890dad27060fe80e092d304ec1ab48fb86121c82226c9f91e6227847a6844d13a218ac4b485f10e721ddc3b9830911f61c8427b86590b9e178247dc3091e62278447d808301160214044871901c21da436f8e9d01fe3b2432e496993f23cc44f0862b1fba25a44e087729fbb27e47f484fd1fb93fa64b487729fbb1c8418489690eed270636e8768889b3cc44f08f4d010e022c78485dd0bbe26c430885290a5e27043ac85bd0b32196422685629e9b021c04585fb0c06274478489b08fc320b43f04f45853a1bb279dc86711253cc63c189f89e4f0c0c790c217055127fe04580891e31260e47388c08faf1dbc1d247938fae4dd43c9911087330e644b4c7530bc31df44ff4399810e022c04487730eea1844315862d075a0f044e889c112d2260c297833f073222542f04f198cce1b62784c52d0bbd3bce034885910aa499494c800f04a93b2604680fb01c13b0e306921b01c202340e74ebb8bfe17da744d33d0d4939f602c80b6877b0e3c1de4e11895a4c5c4688e0f8f56214a6fcc439268601f26eec10926ad3666033857711b6215c0a64d698cf21baa41cc2e7079a4b1c9be83b6901303a4257804524291fce30381d2809b013405b47ef85fa13dc39047d7a6ea3f723d1c11f25751e4e1b1835f22dd1afe047862f0c56038401181a08c6318c429e85f08d3b047c0cf46578dfe135a313c5eb0f69186e3ac87748afb04941a0819e88c71a5c21684650bfa159222cc53d0bf6189c2f8438d823206e40cf4337848e0b561a18354852303ac02284b10145033637a80cc80ef067c0d181270be1011e159821125150016002804721e201dc6ee8291274241b2148c0771bba0a442319134852301dc6ee83dd05220cdc16a826d24d90cde07880e52282186c74e42d585223aec03b8ddd05224fa474e8039066e0b54927913885ab0bc416a4337841e49b216ac36325190a4608380771bba3c9c0ab81711f62450c148826d217a4b2c98e4291a056041c1ee820b0c9e45140f0865722824ca430392811e4e00ec0e880f12056021c034925722720bc43dc407780ee41b408192c51e4e47940aa801d25763ec203bc46f228201dc07582d480ef40ac03b91408323021c03482f103be499a03bc10300da021c034936523ce3a748ad801b006e014c9e4913922760bc40ef84b101421ea445384db09c620e48a34047800a3c8402380e3032201ec07680f100ee0394148909b1cfa0cdc3d1939921010cde175821300d215f4803838d1e1205c484e83371e32422219bc11101120e3c3eb82930352203496687f3002e414c11c82b1016a007402c911f272e423a148c29108b20cdc733903722fe05bc779433788b20cdc8bf8ead02f649547628eb50cae1a7a30dd2bf03860b4c9f2433788b24d3419b919b0c3647c4954433785f60f6c105833705a6475230dc2eb249a4f7c92a8171230d11661ee84591cce186c77981712552410a22cc3dd08b2186c9cf816525523b1230dd2bf03860b4c9f3445988b2082c32b861b1c6605c4762461b85d6495c97987931e751166954883a85233b0c1488e110386383c101429187ba0a447f5815702ca3d1c8d692bf03860b4c9514291a0820bac92b92f3232906460238005052206446cc900700da039c9318e6683230a440238f21000a064422c80e3258a36ac0738d510afb0154943445985d6084c23790d283230a440238f21000a064422c861b0afa36aa30dc0e3119915f607a8e0a88b34f6c175821326c6434a148c45905224b746cc429188b20a4402380e31e42186c002445985223c8417580050afa3664779903726be11622bec291008e038c79080050afa1a7435f83db0406082c30381d126c635a46f981731c191afe34e82eb243a4d7c9b193d7276a4c549e9469d8cae1a7434fc3db04151a76236921c8afb011c0718f21000a448c075857d05f60f6c101820b0c0e1a748188d508d3b038c1ed82030416181c9b181d08afb011c0028f21224603ac14882eb243a4d7c2be869d1d1209ac9eb457d9e420a449b1921c8523011c34f829125d615f234fcd9926ca4f722bec00507ba011c0718f2105d6084c1489329041606a4303857d27aa4d940e8457da75a2022148c191008e02fc0718f21042600141ee829125ba360434f82fb278d0a461ee857d25520a422becedb0afa456c9478fdc8523044c35f87d722b60a4235fc1a9267d0a4679d815b232d06460238005032207a407a93db26ba382a0c8c047032236ac9b193da8323064402380e31e420014148861ba2b6186a148c0e3258a0f7470580eb2522))) (q (ReplayFast.packedGroup 6 0x20d49c993e1120a24a44cf818904663ff29f0c08d27be242c4eb8933013a0c6c1198e84a7bf4f6c9eec77d12294f6e0468091011e062404e8ffd1cba0acc72d539385624e4a41ac2b106a2033c94990f11ece04ac06b833527ae024c0468091011e0f8c1d68835019a268c487893b139e27bc04e81890636397241ac08d011e20d414389111286269c9c8809d1ffa408672c826d1a8520d619f8393106a1f9c3be891513ae02440478189036a40847fe53d78562035c06786fb0dee0cd49e993d127ab1df44f753d38efa251a9e8c09104663ff49c88287217236d413890a8a7234e4448853cf811a023c9a193cd8c0e07fc0e753cb8126006c048802b019a1bc4123873f06ad4f2643f88ed0ebd4ed685d8f8706c642a29d3c667050e1b529d2c47f0bb14d962da9238a46f25943c189709ecf024c04785fd1ecd48967658e1d035a3b3281ec751246d3d6629585ab0a9d27ae9e080cf012602344c58f59207a24640c489db244a17ec2fe85ff13d626ec87889af040a04bc2da81f317223c3471084ad08d63c2a912c98b27823d6481e89190312276c4ba8093011e4d942fa85f7139a18442948537137644e63a8814b0b5604bc2bd92250a9d43c6014801b027d3ec6143847f1f6244e281ed03d0c0e4e727d8cfb106c643c281ec08d011e073c0ff939ca0430ae48124ffd811a02440478e5720220ad48094f678a6e17da7accffd123225d406c80d7019e0234048802b011e49f47ac8959274a4e9c3b3860d0c0e0b6c4d789eb141a149c1eb850d207a40841b18f66a74f0234047835103a14e960468091011e0b5c16e83dd202b1d9c0e74f599296033c00d8f5923ca4f227acd015011e4ed47ac50158562024c046801b012200ac0478351048e0744066860d0c0228144d789db050e11fc8154f598562024c046801b012200ac0478f5906a2091c0e580cd07b2281414390289ffb024c00d80910056023c9d282b1274e3ff41a88247019a2814143902907b23ba27fed3a7274a035c015927d1eb3252c067808d0036024404791e52792395c80a8f592022363415a83d707b205747fe53c981260244047823313e603345028287277f36441369018a74f4e944ba80d7019e024c00d80910056023c9d3927d12964ed411989f3019a479450293af27630a1c80c53a592ea0cfc4ac93b127494ef629791bca76b403c1b18f58a76325644ba80d7019e023400d80910056023c9d382d707ba479493e894b275e3fe46c7815d1eb54ebe1b18d6d04da3d629d3c0d7005649f41d681a912ea02340478351274e0f749cfd39f06c63b2c7ab81b11c794e9e4a580cf0036479404783e3040a4edc4e6814b1eb635b41388f5ea74b033c046801b0122023c1ca8831115a365416d82d70dfa1be411489f3272e28126cac3d707ba3d8c8f2900102ba36529d0c6ab0e854e7e046808f1ff23b9c0d88e5890670a1c1cb86d5118620ca9ced3bf13d54e6645786889ff708cc8a24ee9811a02440478e5b1ff606c477450078126023c82190070c8a41029cbc6670d154dce1d69372a727035c0678334a72306244e953898126023c29e86330bf1278e3bf89e29ddb02340478e779cee3bb29a1c77f0efa279a73bd3431e0606bc73b482f905e209a776ceed20014e161688334a6f70df447f53758c5a196a9b9d3b70efe24329b2c093011e14f42fb535d936616cc4f153578eaa1d92734c1b1035639a29a6c77d130d3bb677681b11cc14d0e0d581ad1c594cfe0d78e80a67b0be4994533980b202e299ac223044a1d0a998c743044a0ea2994c21504c14c7627283ef087a4cd424553158216149a198c10707ba0cc2989c4e907de1a8421e530d8d4210ea979c4a1094e17fc850501f8116139c453501da03e12bc80e52f185e2079c94c51a78c7a188a75ac4ab09623ad284ad1a70c7a191484a51a7a34e190c84952df87ba0cca967c10701c14b2e17b8334a5630bdc16192a9842e0a9a953c11303ba019c9779299250a1e34957843504b549b6037926ca54b14f44a7468f8cce1a3a951d24d01c2023c1d45295895a12ac7174ff59fea0e22948c77d191149be3c28d18a35721ec4604ff58eaa46ac1a08ff4a4cf1e145d74ff5a4ce1d548d5820b0406181c2e283a9011e065c95d926e9dc320ec770815702e23fd43688fb29dc33d540b28ed30da23b827aacf290da23d52946ce3702ca3872945c6f30dee127a943c15b1ae94a066bb8d6302b637b2937c3c50c5a1dcc32c859b09ee4f2a933c20b0b8a1d541018607012218b43b986591d8e499c936c0730b35499e3aa820b249a1714316859b24c714043b9436f821203ec71a436786ce1cb41b752578eaa495a92ec5d50909495e2e2862d0b3946ae1e391ab01a6082a92ac1dd02260632927c2fb078d4936048830101c1487690285a10dee1bb28f8c6fd017147a6092924aa35f1e343d051ad80be00d28d5c3c706124ac28cdc32f0dfe02b416d519985c60844159828ea32f162c8c8c11f02a146361cf917f86020f1a8b7c39f0fb50cee16980fd01710cce19d80d30665457e1f081c50ed1456e1f390750cc1451e885835d1f4d4516332868aa28314ac2d3854ea27722d4454513191561a2a891c665254d44463018768a1a7180c2b150a18a7a17ca84fc119033d425e91a81b4a11f14dc92450898a6e158a836c689115a) (q (ReplayFast.packedGroup 6 0x19e494586ee9217147c33044d58126023437b84d4920f1c0c3bc4905810615749e7809301224d0c2fd8605120e0a1c486890b120a11fc9bd9134921b0a1c048808f121a4084813837d12512436049808d0122027474e8e9b08fe0df449949078aba4f3c9a186050bf6241a484ce5f1c7a0d7c72c490781260234016801b0122023c3be8915140226dc4eb89a9019a062404e842d13de10247314901881223de3e0887f0a99239e43f87c0906b20dc0c4839489073c0477581ad1c5511ee2fd8e7081074f041c389eb010611ec241855d8efa254a26ac51f09a9120e241877d01ae00ac93e83dd07ae024c048897111ce20d406686fd140215743b489150c0e4d0a2aec0d9019e06a48788f6713ae06243b4855d0c06182429389e7135211fc803483587ae0f74473808d012227bc1a8883505b9239e046808f039624544b08eed071e268a41ac9470e960f741eb8373019e024c046801b011e1d9c37f86f905a2073c4d48a01122a199c8f28835115e1a242028409136e3d9c4eb8189136640749d78d94906b23ac3af93430b624edc4e44483811a024416d82d70ece1be437e877d12e228043a5833f09051b3e2e48562890727bc333822906e60d449cb88a9115e1e3c47585290ebe16942db8565136d11ee1c3934d13d5020e1c389eb01064d3223bc08d011e4f32198c75b26d108de30185bd13f108be77c81ad1c45025e23b847b24e1020e1c389eb27820234048808f279e20d44888083012e23fc117896121e23d9c30489331252062404e8e5a845f23fc00d83dd07b2479c6c88189138a24ca04bc0930122033406b802b24fa0dcc067808d012e0d44117823707ba0f641028d910bf618144d390210662027474c8d4b04e23a32198c093012224047d8890a846f02444b08901046e4dcc484814b1da635d40b48f70846f0cfc3a5839310621dfc473890d0c06241c2db875e812f025c06b802b24fa0ac400d8091011e4044854823713a642e211bc08f0122404406b802b24fa0f5c198904a812f035c015927d0562033c0488097045e08dc6e38277066a43aa11bc0d7011a024413693e71aea352c1eb83311bb636841b181ad120108be06793aa812f0ac406b80cf011a02440478e5d1cb5020e488883527820e1c4f593cf01ae00ac93e82b1019e006c048808f048e24b4041893b121e259c4af91e5138a273c0c493be8107024404987670dde0ac4015801b048e035c93e808d0106023c36788ff124223dc4a1895f046e08bc4e289330312396c7ae90192056025c0a381430906005c81682f309d24a624afc091011e40444af83d927691b3e04880930ece1bbc06b802b24fa006c0478233202242f485490c1134e1b3c34588b310360aec18589d384e236d48f390c4925b244441a93c1070e27ac9e793d3125a0ac4015801b048e024404793d50466404485d83d707b24312496c2b10056006c12380d724fa033c048808f075a24b4119890f12ce47944e289cf03124ebc80c49c5819e17f42fd90f1040a2582496c0d7005649f4067801b0122023c80893b512024d9c4af91e727c9244641a876727820e1c4f593cf01ae00ac93e82b1019e024c0488287125a0f5c198891126ce1bba4d9ce3d1cb20d8c730491192da24444d389a321e2180c4f149a3811a023c9cf8eec925b0a1c41a93c1070e27ac01582b10126006c048892d13a63ba47fe492da79e24b41f182870ece0ac40498091011e268c4d380cd0dde1bc43b8873d0bf23bf481086052685269e9c885fb13c5268e049801b012200ac1238351019a25b44889391271217f42fd89c50ba226cc9ae814b025e3b7a496c2870ece0ac4067808d07b224b41c78ea313460d449e593910bf60812496c7670562033c046808f13a63ff41a893cb1222081430186051366269c097809d1c3d20d69e0838713d60ac400d883507ba0f648f3892d1b220a1c4e993d11ff9364606b802b24fa02440478f5d203240948148d9106c64f82496c01b23ce0f641ee93cf01ae00ac93e809127264f5c9ef93e5125a4f9c6e3827721d524b6049808f11fe24840c4893308b217dc2fa8f67126214a4308913912594f9e13682691bb14f9606b802b24fa024485490b9276a36d49f0c27112414f7e3b4801b00560ac434a82469d3302340488e99035e3c929ebc3d907ba0ac40468287071e3a8c9e889a29d470adc1598ea2a7a3024c00d809100563ba612380cd1dd14e4e0678204906b0e1c4f588352685431604890b912be23fc18d8914a0974ed44af8900a04324140c4899e9dfb4f7c9f089ce9d0f052c4e24e5d85720cd481249d3811a023c15b82b31cb9268e74382b5218920d61c389eb279e1da441a89d327ba258414389a31dd31df450049a383120ac406b80cf0126006c048802b019a1bdc123833527b63ff4494823313453a0e119939693a70e1c4f593cf0ed220d47418e711216274c14389609d070e1c4f593cf0ed20ac406b80cf0126006c048802b019a1bdc12383351ce2273c9f0899e9ce3024c047862b0be925860488ee912c206b40d78efc92c33ba404680911c4e06ac738495f811a024474181ad209520d68788f67019e4a4c015835101ae49f4046808f106a2404490896103124e4c4af809d2042395a9c9c92101ae00ac93e82b1019e1bec37b8967066a4f4241ad0f11ece033c949835127ae) (ReplayFast.packedGroup 6 0xd763008768859f169406e80db01a201cc038806f00da018c2e386c70d92119423585cd06ba45e48c48fd3230244246fa86391dd609c4136803f229a435419a82cf05860b4475791370ed2021417586010bc6179410291852072420c25784e50a650d767598edb06ba0dec1e0892f125624f449c8eeb12461d4429586650af60cfc4444eeb925e052c48e4ee984e209b48614eb381a2082c7594edb92c61e0c4b74ed38dfa090c81f83529d6701bc0368eb31fa637d40ae90829d6701bc0368eb31b06057c6d64eb382ea058c7bf435d80e23acc1ae835f22253ace038806f1f4a0d6c7ef4ea5a3ca007c93e4ea385ca480274dc78b04a93a6639e8741044d365607581e1035e175475f93711b293a5e30081d29d0f083c738c2f304a9398607284e70baa0fb4257848510c22194956884d0f6601f4207823301453976288930910dd394e0108027005a00cc8da85669c9f13742558485081a392e42688609c2319e43794df381aa082a6edc2ff058e0cd26d0c3f3093d365608881af031d36462f5924a9403491c93e49fb8baa06524f7c1dd022605324f5c06703ca4b1a4f3c53f13c710043a149d785d6096a4e9c1bf213d273e2ff848f0c6127162e1865924da46ea486c2010a461972462c1cf0fe60464925483589fa1b8c20084a0846f16f411b92eb12191cae4e089a28e53230c44944598e8e1d243a5872d0e561ca43bf877d0f021164462883717c62f4c9db862d075a20d45d883c117b22e7c2fd90a103060e5241acbb1276e4b5418483ad07822fac4b8896f173e1c7438b8393072a03845f78287030606241008b2d146602a4915445997c62f4c9db92d50c5a1c0c184845917622fac4b8896f0e3a1c5c0708bef106a0804369847f14662eec29189a2906b0f045cf83ad138a20d444b4459a5aa1c0c5f58bd90e2e11645f784750da52716184870307822fac4b8896f173e1c7438b80e103122fbc41986d5237a2cb4142919b1775270e0388261005603824dec33f031248a24dbc7570ee526ce2e692489353199c34449a38c0e197226bc49709ad261e43488b09303199c83686d292f70d1409b835692cb199c45488bd0da524de382866b0da51e4e20b8427006915d600e936c858308cc18b82c089ab024c0488ea486e325ec3a9808312f61d942ba84d5000a0dc42e78783126d15d6041800509aa25ec1b885750ea61d942e7878312c915d64bd80830ffe024c9e08083019e006c2ba91e506f6035c015927d0f2625ec00282b101b20234016844b1386052c7238d791f9e01ec7088fd30ea611ac3b2497d8e0a19ac7444575810600144bd80d7005649f49e085750ea625ea2bac0d901ae15d43908251012602443b285c708e20dec3c990ed1f36443c3688e868aeb09443a78093011a024437c86f105b60b743778663061608a438186a51176201c1bd827c86e3024c0488971128e27ec19f82510e9e243c4f783710cca1be43a986ef0eca1c0c2e385cd1d12272429589b686e327bc4fd808d01222804335837111524514344822905ba1bfc1a989a90e7610243b285cd136d0dc64fd8a010cd6036406b87210e9e251c1288825116a1e3c353875324661d941d685c706e215d44e4497b800a243c365497984a209f23c9cfd1220e37cc3c9937902ba0f6c840490f811a024437e824305b913564c3877d131613543c18980800b0014487934d1315256e935807c921f001426a89810f06261a481c877110615ea26ac95b01064f04049808d0052006c04784770aba240c4bd84d50b9625e409f852b025e052c89c8ecb1db6489430885d50ca617d44be44d581064772002c005121e1352488c28702963d72484c12f1eb1135600284771222135404193c112b224644848605134639c44ed49a392b211dc48c80d7012200ac04781891346281414390271eba0d7c93e90189347024c04686f70a3e47b2484d3c101ae024c04680910056023c4d7809d13460a1c502847b13b606244848261134f19e438b86f293470234048808f1cb6062423d89da800b1354002939c934308cc348499f8256153a4afc74f127709447444005810600143ff89bd0f062722496c7210ee51ffe2e39356800b020c4af89112782036406b8093011a0244047892d0ffe18444d087530ee6052c3b286c708d6119439086cd000a258449d899e9343024c04786010be925864b08e4f0956392a4cfc9a10c26267a4b0c4ad095e3f9a3ffc92d0ada020c4af8911278203643a98765134618e43b980cf26ce0f9c046896101b2035c06780910d8e11c439086cd0ffd24ee306893a8fff052c7d48fd71f6a361c7e3837b04261ffa4d1c093003600ac04786010bee1d041a986c9048d259e1f7927092c33acc729835f1d2d257e06b8953805649f249dc093011a11ac23284d0925b020c06b80cf040a245619a83e6922348dc26a8975121f020c482c7530b9e1d922aec5c526ad135626a877d12e11356041855d120a1352486c5350c5a1d642ce4905a79e4f7448287690c064d0a482c77d1ece023404789d7031224141438a010dee26a404e890f1cbd24163be8091011e244226ac55d279e24149ee934301064f04738890d0efa024404784d513ae28040c482871223409c487c37d128d24363be80d901ae024c046802d012200ac04789a913ae02740c48e5b12120a1c1308a010e2e))))) (q (q (q (ReplayFast.packedGroup 6 0x10c8754ee984e63ba2752c2f91d4927ee0f089fa89af17fc26b530d89da4c3275fc0eb1d7d4fee17d92cea27314ac89c428d85da0a32479c0f511e523c607988f091df13a447748e989ca23a2470c1e711c1237617788dc91b701ac46d46cf8c061b3a9f8c60127e14f762fe93dca26b137489a537385f24dca889c04122254fe617e91daa54b180495253ad82064eb2468c0e511a14fde1a083a293c31bd44f044c980aa1322408c6e510211ef617f87bc8dc31b8426182cd27da4fdc05c494f8946128401983ff129e0ab29fbc01f00420aa406f84a0a7eb1d9c3b987790e720e7c2f953f38d423a6a9f8c19b0be94fbe3b3819b0be61d041d453ed81a60354154803309414fa6281830301c136fe9f48dbf04e2432a9f4c26904da37a29f3c73b07454f962e48658a7c3172433053df83fe268a9eec19b27114f5e10a927ca7ab16fc2b153d385f209929e8c23304fe45149e7c8ab10054f3610a8262a5174a2c3764ff587b23fd29e5c34107494efe27e83030dce1c8274dcdf91d35275e10989d6a67f1d6429e86330b3139ae735933f20154ed6301856482e705cc6ab53af8216041c32f53ab82060ce29cfccd7081232c26c8c1271b21013607c804ca73b013c8f053938d2e4e4610b8246a71314dc2f9537b8e860fdc9bcc67d006944d61f684ab0909202e10e880a9c1338241389134a6e71ad413253718dee19fc24a86eaa6db0a7416c53699ad6058c76f48678962011407584df07d6219c284885310aa212c437840d0b6a1442433c4b1008a03ac2d585af081a219c288535d810e044c0ee9270a6af16ac2d785b119994d361f584df0962011414892150f5a052442a84369ce31a84738534382d23e02984c16d1add4a7630681d2a4d709dc7c252378c1215a2915c52d0a9942a610790a8a45319342e98638a3db17b40d051378a8e1d0a735c1b1035639aa89ac26d2191444e0d880e7014143de30589f89b2b01246ca50eb8572028a86ac69706ad43160ae8e20a187083c12950c188b21d7a85ec213240142c6175929c9c0b1a8470250a984d23a8a836cd7120da370a852c7170ee9382e06d80d10671354e70584af1aa5420637d91c8a0d31df44f250078ebe1e3c47150058e7a1cdc2cf4533810e14ca73dc85f0ff139967329005035e39ea732c1b1035639927fec4970dd53e861f784849a8b350c6ad8d41035a35626a1cd431a8a06bc6c54d43836206ac6a1490384a23e6a2a8c7510a56240c2a84df9802a001c6fc4f718cca1a22776c5ff0ed13bae037806d1ee124761438fae859f24742e682ce9db7102c3c642cf859e1b1c7f38783204a2512167c91d0b8e0b3a759c79f10a210da49ece0f01410b3e48e876300e201bc03682cf1b9635cc775837b1db50b3e49e80dd0c72174c48e846500e21d8c167807300de008c00c80f11d663e847cd8f9f09be05bc0ba803f1da23dbc09f81c30352390475f84b10f6621d428887830a253ace07880d100e2058c775815d02ae440c03c905d1e3e08140dc81c30352406c7488ebf022607749b8818e925f1bf43b4492b84da09c483483dd219d2476840892f059e036c068806f041624ac48e90291d663e048528339128a0d8c83c8725211a1dc4853492b81a2082c495892f01b603440378339205209c47e2815d20f124ae49780db01a201c40368dd523ba0e1c1058daf0d8e0ce46f68eed12563aca497d007126a16bc7fe8755125d401e8039081870e4772803d081200e09c40bb816501a2082c06d806f06723dca803d081059e0344037806d041642a46b786450d8e401a854c0d10416420406d806d23ba056c0b08d5b06a2367413483391b454206068807100de01b410590811ae605846cf508180e201bc0b281771edd41b60b08d9ca04b25bc12889f6a02315cc7c24fd1931e0c844e34e09a16209dc87b493980e201b46e990b504ee43ea495c9f70642264a452c26904da37b2323c07300da386c3508e08859f4094068820b0ea63f44167806f00da41b481486471b0a384c6d781551d6624e46b5836306a237ec834826927c637b2323c0d1041641b4814806f0c8e0574759816904da3b7c1a890688c8f40a4039806f1f02055c786835120d209b449a8eeb0c8e167c80888a50a5224ac43c854ea0db01c40378ffd20da05940b881771d9a3dbc1a8826d1ed941b606d807100de01b4836816102da35cc6c18d5706a235c413493c71aed41b606d807100de01b46cf8dad1ade056c6ad83511b3a09a49e38da2a0d301bc036904b9f2a370c0ae9056a07335740ad8d70a05b09c40b88f149ffb24d47fe85af202224ba815cd7702b6358a814c07100de01b46ea90279f4e05748335025870e3f42810c07100de01b48108d7302e23b42810c07100da05940ad8d5ea03301c4037806d203140763a79268a03336cc0b28f84a02301cc03785350b3d401e4b1825113bd3ff649a85b512553f9e4b189df04a224d27e8c2cf23b93ec66b781671b493dc67808f711f6235947dac15f1aad3ec6037806d02d63ea60aa8d789ee301bc780806d1ade356c0ac8da49e033c040ba815d02d23b5a780cf711e02058c7664f7182ae05bc7ba4efd84b61f1c0a64eed92720944759c93503ee249a49ec0d100e201bc0368dd71f52058c0ae910d20d20e1c105493992c607dc4ae42cf8ec60b3a491c3c107c5) (q (ReplayFast.packedGroup 6 0x18343c38bb127fe199c3a9819b254a3194a4c85a70ea214ac0958f5910ee220c3c79219067a1844a6b9330aaa3524caa7c6012a0955363dd889f0c3d529601794a4a96b52d47a8554b815e4a729c0c08f28524e02aa4c60b02765262aa3c753068253faaa2c14b0aa1550e0c181ccaa830e1c3ff553f880a11d4268553d8cca2362a9dc12b2a7308a41ab52318b6a48c2a9bc0451c9d4cc6a4c83a9266204ac1428529235746aca96553582ae3f12a99c04b1c9d54c61aa952f82563d62a96c6670da94cc69989478a3f70f04a92923303361d4ca42860d0b8e1b1c39094eb05fa0e8c1f18741037647ec22b8451240a1342a95c251216d54a6335874f0e0a549e12886a4aa4b48cc2818f50aa4718d424785f4aa1f1d4ca87552182961d44297951f8c264b9c9f3d3e70af5547631b84450b35543ea8b945909f618e29c0d38128b218e427f950eaa3748144f386370b355466306938109a2516405586110c6e0b3c070551789fa278c25354298a3250a2a8acf092a271ca436953818c1a1344055950f00e64e02a88c0330a8d543e30684d1037e0d549b1876308e554362228720aa170f14919830327ed54262a483410c1a1d4c9e594ff28f20ea4a4c85c7004a00cc0959507080a542406a8519088a4a4c23955098c1a129c92680ab0a421342a83c553283626a2a82c7010ed1536ea6d94c4aa07066ca4c5463846653f2918c47f081248ac918887d0306230ca3183a8910f14bc44354ffa8f20ea401794fe910f184c44392e6aa030fec22554ff8066151c99a54fba9f63d22a7ec4092456506c34854fb9fda055484e54f98636094487e54938682524c91183c103364fdca7894eb042e0d5c0dc83e3066a0354a7486c50e4153de1c48354a9eb1e146654677806619daa79c52b11ed337e294852b287a337aa08c52d06ae1a640959410a9e30f049fb94eb055153be38194ed8c225162a75c0df060653a630d94e78c721de2a72c7570ee9538e084820aa9c31c0c1d69232a9bf14fca1e54dd89f6128aa6dc89110f648aaa6cc52f0c264862a6bc70328b15356a698b4b06422a52a69c31d06362b32911c3c12445534627d84a0a99f1c0c3b954cd9a0e1e0c68c5227a44e46f2a65c21729291e263c48849081d53263ac9484a98f1844a4254c58a5a176aa61c1cd03a203ec05c54c18a5a46f2952c633254952fe683852d199919de01785470ced52f6a4f83a2a9770094113829f01c152e6047802b28f13cd67ea8df702ae3cd2a5bc75307825214a5ad2330a0618e2a59c4fb09fa5162a58c66b0e0a1b52930c3a307c60bdc93054af874a0e9c048949ea95b16bc5ba54ab811e02441d354a98a6a50f2a53d49f006a52960cb9478a947035431c54a196fa4b9c5ba549f868e0d2401a4f4b811e3d2aa4ec20b039d488e1d383a501221cec9115447a88e5212a4dc3c107c152660e681d101f6082aa4bc3ad0eed525617b82a8a9271b2463c549197c6523e3c28ba8a4470f0491183a7291b0c0c3ba548b8e921d2c5e554898c72140c3ba5487874620443a1548587821ddaa41c3f3094119de1a386770e8552060fd83e28b8314d42e08562a6f71d5c9bd48879122221c90c541f8a6a507a9f3c88711213d4e7a993e6a8ff07cc0d9541f8b82507aa3ecad70f0e2c4aa3dc67d0e8551e61d483a506020aa2a3bc2711be951d63ad8742a8e717f43b454718bfa14dc02f805b0ad14f3e9e7827ca8df14b4a36c52b19d151ae69087871901136630684d8a8d3102491854678a5a515a397c4090e5d515e20493f5a8ae21f42a653ef81f602d2752c1031d49253e3b393ef129e13f49fa5465a576168aa31c2851e314f9e1e093e6a897512c458546188121a22a2fc5ef0e8551760a588810fa605f2a2dc75b08921662a2cc7530ee5515e45789a8896b12d44c389a8a8ab015c05e49e387fe278aa29c251013a3a42a28c057016d513e2788658a89b03fc05b544b90fe1552a24c545033a17caa23c73b2419511627884a0a88734842d38cf8a8831024909543f87f213e425053e7a7ce1ddaa1ec7590e8550ee3ad86c0a87307cc5235437918222b44d44397912a0e5aa1ad4350f061df4666543599961dfc66e4c7998f21e143c094338f0e34b263ccc790efe1df463b4c79991a1e0c63c543185ee0abaa17c8c31e3150b6017924aa8571e0464454298a420382a12c0272849509e29f8034a84b037425354238802129aa10c5c5283f1d542cc541d8aa6506e43f88b0a82b13f41819414a8331d5c360541786061de2a0ac2af0066129aa09c73d0e6e16627a9c3c11ea546ae8d5854e93cf279c2535411880a154aa07c25106d9503601a8349281715043a152318a5a3c24918854c9e1f03dc3fd463f8c7e3c3aa04c32f05bd501e46388c10db150167358f0ca807199447354018a3e173c32c53ffa34a1e1c3c28d28a34b31d43c18c88a12b1cc41cb50918efa34a27a9c7790eee1d5c9df4f518ea61dda787cf0d1e9e190c7a9463f8b4a18fc31e8645212a152c787463f9ea2469431f90909307260c36c4f518a963d4431f8f0a9cbb03c472e48c58c0e2312730c03d1cc1118e02f8462a4e7077c93952b583be4ad2727c3ed1c9d4bc603492f0a34f13848d34d9983ca36621dec2ed07794ff627191c68f2b03c43ca432b81de0caa9b6c6f926d91a7e083869ea1d7) (ReplayFast.packedGroup 6 0x4a42a8ac7810efa2d4aa2ec77d0f021164a2e8c6d176214b41bf951f0ebd3176296852b18b953c63be8cd8a8bb1df4a11c78118b122461a08890a2a7170c485455d8c5a15749db50db8c5626524e2c3c1276d22464e288908d1f1a3c9154ebd9d7a436a4e2c225297218b4a0b86071389267e4ce87851411157630385c50aba196c0fe8ff4910b14ac9fa457b8a561d440a591530af6060c44281cd10f2267a9f8c38707c149be42f886ca35714bc8a949a38b9e242a456c19b074a0efca5c8225033651e490f802501c2123c31493f09123253c11294a52972181c45681ff24460f041f183a305ee0aa401280330a8e5524a82818303fe148c9ef86110c5e038425380ab29e24a74202812b1346551c2ed889110f648ac6619153178d268e6638ce92a8a2f6a456c2250c0e508c3b487010ea6253c93795472ab21d5c45687852356322a456c7530eae34f45048d03171e551ca5c822528ba060c4d186110bb6224459088ad1ff5268ea0b85231346529e0dc94f6a8bb1d4c5f98a09044a52e490783a506a60d5c1e2876f06e604ac29189a30a9e07a4a2e51ab8cce0894a5c899d18ce2ecc6468c870e0a4fd48d584050306545423a94f1282e18448a95423a84608943039504a8475554aac8225297252944a794ff2a12545c1e287430306555caa394230f0a2824a9585232a32529c8fb83570372268c308953aa8471d0c33182252a2e0f140c1894f2972181c646899d191654ac29195192846529c64391f70e0a0d5c9fa9515037e54faaaccc5b0f0a3372aabc94f24df49bc6375555929e0894a5294b929fe5424aa9c7432a1e009401386c70d0555465b48785168955263a99516a82f0f14a0b83a2a8470894291867d294e02bcaa4862f1382508c94e805d29e155263b989a30e3a2702aa3c52d0a5e330aa9dccdd17e6340c2969152aa570fdc20094f0aa3304e4a7b5517a90e1dd2a87c94f29720894a85950f06ae47dc123802100be53c4a5984a6aa1f148c30381b90b9e1982a84c7390a8e009c1fb83ff29e252361e2948d074553c6303852309a206ec05589a30c5e0382291c5230a3603824a7c2252972181c0cd862b074a51e49f88769078a00944a7921f2a460382a67c60b0ac91ca639491bca98f11242d154c58f0634daa49c7831a7d08961a08224a8d71d6c3a193798cf64de29b2c8770a9d3cee0cd83a499bf0dfc55449f9883215a214fc611299d089614f8224901716fc4fc429f82760d5c907819b2a3253c41e0821707450896a498225053e202c3be8d1e90171dfc14fc2251e76524c66894931e7634841a0829f24460f040c1819b27ee343ca7885b50a5a085c1ab812b17d24d94a87887719f248bc3ac94c729890a7ea498f3b28d50896112880b19be0a7ca8c5091a4d2451214fd223011e0f049529493068253c49fb8025042e0d5c0e087690e020a7c84854bb89ba49c28fdd2d70a210a7e1e0861b24461d6438192a5068253c49fb9517042e0a7c1428357248a06fc202942909a1337e11292a510161d6479d8d2b1a0e337ca8c480ba3f6089495287591e760d04a5c951924460f04a4281830eea4fdc308863729e2521c18188111016009410b94bb0a52163c2bf835703f604ac1f192c526b211cc3bf84050aa6541c43b8d17245e5312a50c8470f5146ae1a0920f07520d5c142812b2355522e3c38b54a86f18dc3b95245a86e54b28fdcf3b2869337e1a09223078252140c1877527ee18443819487050a14a4a9687290bb50896a8c94a123f6522ca84922303360f041a093f729e2085c11285b723fa0d5c1b9812b0ebe239443c8cdea3f75424a8c94a1244646440cb819b07823cec9fb94f1101600cc2e88547266a1d5c8fd4cdf8a9e14b466f51fb99e62f945898d2723f64912a84d4a12a322f0465c8b65244646440cd83c11e764fdca7882170ba24d5c0a58aeb04663e52a50d5192446066c0c18f3b0efe52843bf9509178d5286a8c9223032e066c0c183c11e760d049fb94f10ba2202c01982170a8e0d5c99a812b0eae52845ba8bd5160233f42da82332a5552868a0887d10ee22bc91794a125ce2c247fd8d12aa3f2394a8dc8ab10f24e5ca9d854eaa333cec63c550f8ea2052ca8f51538ea2454aa84ccc3198e4d5ca9053e7871247f28fdc5b70b5633ca78cd5070a9e101443e84d1118611d478c51538296454a79dcf3b2926488c1e092332a4a47ec9f354d7a90203829f3c7010ed206f41f182fd0d8e1c828fdcf3b24464f9c0cb92bb23f552de295866711ed4f9e79d9223033652da79dd4931e764f9c63887851a3d4f9ea498f3b0f064e063c38c7ea46314bc8a95219900e0a0a8a9d3e70bb53cee8a98f3b0f0a2e04a4893ff0cce2c443638233062e1a2c69291b19166201c8d8468fa8361a3a79dd15318ee2d2ca4893ff0cce2b34a69823306f61a2c459880704fa09443638c7289673cec2595153a4321e1c3c18bb12a92454c0c1819b18ca221c636479d8f3a22a290cd4d7270248641a093ff0f0e1e0c624923118d9535e90c9550a7031e0c998c78718b148663c1878718b24864636852d13364ffc4cc83412a1652942da933127024aec3a985c72852546ca8c840527e94e063c38783243231b4296950927fd4cc63c1878718b216d4a858341243231b44cc8c652a8e184c0c194db2a1e10149c052198f06))) (q (ReplayFast.packedGroup 6 0x25364ef906913d24d3406e80db12c61d3c7f382cf0c223d441d687210e06034433286a5116e22ec455879b228a3fec1b48229129a0cf419f835312fe0e1c19c936ca69b41a44f494ed059d3d1637c8f44a54f1814a0043bd83be0ef232bc0b30cad268e30289a2a47b18049ee52238bfe548a875c6e72829422607490ea89af1bdc26b502d8c02543a5ebc5fd21112f46033934c812f022c04b4bb9810e4a9a41cc1d91071134e136902c89a3134c3b384d0973b1a8491e8e7094630144920496d865e0cb4070496b8bf656823f7d5b12b46173c3f795a512da25ac330865f0bf6180c30386050c2218b43178bd7178628c45dc8bd101c214bc2d5812f0a9e21dc440922f0fd2176c2ec818303122e749118baf03e2428c25681b6a4470f041f1832f2445568e3a987ef2b4a499c315862d17ae2f44adb877105fa173c3308607074e2e741f195a3175d56de06f80d312da25ac91995a92b6e2ebaad1c6030c0e2f0c51885ab03e248d2933c7530ee60c247a847ef97de568c5f795c12b4a1b1c93387ef0e420c243c283e3175d499eae0896d12d62fbcad892330a4a56a493355c18c5e13dca2c95b0ab7f1d5c38f8774ab7b1fbc3bc55bb868a0d52adac4ab214556965f792672b6a56ecad28776ab772fbcad1864f2b6a1d94adb8387175d0e9e3ba8303291a0e9c09281a0ab730804ad455a587b25692adbc78517dd5696ad295b58ea656c6ad88bf0ab67123c2f855b18efa2fbaad2c1ff14620f045ce896b12da0804ad4862f03d21dcc5f784fd09ee56c403b86590bea16945eb92352b4a2f0a91ac52d025e153c91a9242ab63194c3b295a2ab5f56a43ba83e12b5b0f7cad5c2fd259d56a61e180e0ab4f0f0c3ba82fd258556962e595a38efa2fc2ad0c62b0cb9567e27b87729e6b05bc79a559d85be0b7419682aea81302a4a04559b8dda1ef43605599ab1e0cd2a4ec08f011a5272acbc08f012617daacac16902aa35daac9c1ff0fe555ae215956aa95f00d40cb94aeaac30914ab054ad850e0aea7d4d4ad170536967808da51f523592ac8c41b0a7215a2a05c75b281556260478091075150b6a1682a6a93b033ca4e51338126562285fd0d922aa0ae475c4e9f832e04cc0e84e8b9d1644cc75382b7219d3a2e74582b305723a7a745ce8b056a42faa87c1992a1d563e17b82fd0dd9563617b82a69d7f011475f558b842e0ab29b4c34106a905be9b4816f02b23612456cce9115a3402890d1211c1a09c48b0558987e600d266fc38519bd561e252867507e61a62ac2d3431e1a35ac0ae8ede99932bac1288cc8a687560c9a18d84ab0705540ab8daeab031b44147557f87fe127aabecdf7229e09c4885557b8a5a23daabbc6010a8a0664abb9579a9a217daabbc6012aaa17cc250819923f151b6aa3946d198d558eab18f3eaac34734ab7813306a93ba645e86d49b7355846dc8ee9215955d60918742aae704cc01a557187120d4aab7c343068a00d2ab5c41b2ad5131e02c84c6aacb14f4aaa5561aaca5582ab6c30704c155ae09d9566aad30e241ac556792f60d5c1a18034aacb09dc1348dca996f04ec1ac494f996e253a09ac60b236a00d409a8564aac73f840ab8dfaaac343cc7748de0aabb5574aafc37707022abaaaecbb306f62b5aaadc11b023a1d0aaabc6f90ed1195e3068656aaab18042f855538242167aaa4c76322f1551610992b4aa7702a40e748c59382038405488c4aa1f15142f955098eba31e21dfc3bf01c153fe3be91b6a9731be4a53c6070ed1253e4a78c5a996f16dca53490b8b6e32da013c019004e01b4039842d08e522462a184a0898b224426282250c0e16940ff890aa4c316dc93054a78b62313265bc5b1196d529666e85ab1a05253e2d58c66898b22444a784c4a82f16dc2d88b62a43f16dc90f52618b6232fa90fc5b10f0231324a7c75d0b4a0d0411286070a3e1964330862f03fa529c4a744bd897a1da24a7c3a528f254ec1d444c5868252e444885a5044a1314316941724da4982262c2250c0e1da41a084c5112216944a786610996073ca52921f0ea6554a4a7c341098a487c4a795090ea653fca8781b9004a00641238356aa131314a528890aa0b2dac2d58b74a94b55642d58d030f0a319a90fc94f294a52e411287392a1253fa4e2d2bb0b3d2246448921f044a181c3a089c50ac61074a82553f975e052c631521f844a181ca8289c51122089490f8607083a147c924856b0a72181c3308659038647d4268542b8efa50aa948c28525214f760cd85f6a43f08940cd93dd074a51e41d4921f0c5254ee012924ca52311d436c52618c0e148c8d5c6590cc218bc4e04f198cce1b4a4e2c2250b922242456c47f192d13161a0813b06ae0d54a5c82250c0e1da43808f190ad622b421484c50c5e19844e283889e330d0409d8355044a172c1c449c5aa16091c01289c0915b15ac262865891233c6411292911122181c3b48701068222b411281ff0c0e27141e083e307460bdc19a890d0c2253c43be8cff1a2a15ec5f74f198682089494889c52446066c1e083a303fe0f8c17b82a9042e0094142818311221df423b86070ed20d5c3809261066a04ac291890d0c2246aca8f8f18a3572f1466291ab198154ae2978cc0aa3f14b42958ce6aa3314ac57a529186824a42a8bc14b1fa95176472875ea52322444a7878128ba) (q (ReplayFast.packedGroup 6 0x1c9431686330716081c0d494990c1a127c71995a110a6216442a9277114221bc0c9871108fe4ff2b37c1d52cdb1e8c70f566b8f46387c0ea81df02a6388471681071fe94e8635083eb09da10f297dc211056608e292ac9ef25f64952358c6b1274159a605481d2accf413432290cca917016c09f4e5f982a16d46144589a9162e0a241ce5f090516062c485810e8516462c78591248d3ec67d88daf210a058c7c04fb19f6205940bd8f74aa0b19943534ecd82ca05c40bb8ecca50f4a1c6b04e3f9c7e0adc1598e449c7f38fc15a8f88a82f505ca8256658b2e1d0a7a1d2951e853d1eb328f47095e38d2b32c4b1095638cab31cd2b0b6a336a9cfd39f1a61598626f86450a2d597e02f842caba312acae886d12cbb21b442f8486aba312acae8533d84ce4cf416e55138bca068a49fc52d127e17627dacfb503ee07cc5094fb5959a07c450a4f01824a067a6a1c1711a8536967808da51f6a356c0ac8d6ea8eb14d4a3a4ef78276182c7a54e9d8a5616a42a74e5b8a5a04bc2a74985850e024c0468091011e027474e8e5b08fe06244c24e6b9cd63bda9eac42327a93cc630185c91e614d060468091103d3fde23f95130bb13be615b82b51e293ba637c84d49dcb1bfc8e44e11812602447084813a95a0a1c7748812845f08bc7724ef19cda3fdc0d78ef892cf023404781cb019e082c3038f4a830f13944b34185830a061c9384e65835e39ba6a6ce651de1352e6a593411a8e0acc6a65341856a0adc6db503181ae00141e34db58122023c81848db91b64d044fd4d4b9a9636d415c8dd8acb714f42fc547b8eae51eab2ccf810ec63dd2b2bc2fb01c1595604880930199594e14e936d2ca30b7407e80b6a70f18cc9c3563ba3fa4da402d963aac9f1dfc3be8be2ac9b4d7c1f3564b8b86435ab24c5ed0c71095e107826d04ad591e45d8366930f12dc4c3869091771e6c45d54d792da535ab22c1ff0cb5590e3329269a4d21a22b20c77d18b158fe4288848927b03acad084ad127940d695d802f04c101260249034a8771124a1d563d8df219e4376563b853a0a9412355278e9e549aad6c38707825494ad69232ac730e843139486ab5b56b4a4d5637ac561b02b1ac6c10afe58aa34ec5f90d3a168ab19c3ff0bd2129ab18d55b006958be1e083de9d77427c75d562d80aa02f2b15c305140158a61a18352ab57140cad5562784a20cfc1b450e780ca439ab11c0ef2c455896547832116d1588e07980f71b59439e033806b1afd43860ee81d51add437687390e109c64372873c4df09da439ab10c64303f1587e03280ef05c61eeab0ec34d0751586ea2c9075246558562fd86070341517e3b382da9c970fb42438e4b081d1e76296866708121a2423f879c8af3484c2958578a74b14bc9d24fffa8be0ea272fd6151cbe06bc7ff5619823204742f956178c1615a29eac53527a9583e1ad960eac2b06c472f5613836206ac72c561199fa16ac66b560f85e20962b06c49308054fce27693f2ac17039403e56098e42140c3bb560786060aba4eec74f04a22772801d5a90eed3c36304856a9cf31964084865a9cc7398c0d781ab1cf1398e73181b120053bc67788e309e0f581c7124ef79c6e3bdc0d68f0c9e0b3bbc0d68f049de33c1c0d68ef0ac0f3b9c0d68efaac0b38bc7128e31173b13b410783eb1739397e73a81ab1cbd580e0188150ac030fac10984ed17394a3e109928eabff1df458a55fd8efa2ab2afdc77d1581254e4a980e0abf30d441f355f584e23e9a6fbd5f52bf205840af8df6abf357d46bc81791b0957deafb817702ba3f12afbd5f91aed53b6afb817729d957e60b08decabef370c0b08d70abeb05dc0ba815d1fa957ce089818eabe34cd415355ef89f636826abc1611aad4d2610e93489043208419255ed8d5e1d0a6edcddb0ed13d8e0ec8f629ed33da40bb81611ad93da66cd815d1ed156562e493b4a90713c4a414395867e0e527dac16b1f69543ea8795951ac53566765815d1ab13ed60f48f011f6a3692af5cc9702962ef2af4c15502be38aaaf3c08905c60acc92d484f909e1eca524ca6d03ee2922af2ca2f142a094453655e3843a0bfc93e55e18202082aaefc4f907f2112aaeecef30872576e0088015240157661f994d0aa071bd4a8155d789de1c52aeac06700d20db2ae9c5fb0c5617caa27c30704c918a6314944f0be10efe1df93f726660f7aae8c4dd0a25573e3d185a2ab9b1cf42f985f708025342ae5c4fb093d572609d903aaa0b2dac2da8b82a82f16e42db8b649f6f505ca824e559f6e0adc72a55c78a82167aae2c05f226555963199564912b22542ed55c385460a5411255c18dfe0cca3dcc0650f7156de92382629237024404682d7123556c69b487daab4b137c2b98508ab47024417f80e0ab4313941f78436aa47047c8f650e583ca439281ac3eb0a961032817d02f1ebe15dc81a550f82d2057476a55038ce61bb29c4c5fd271153b60ae8f94a82b0d8c8b9540181de01f29eec78314114d3633c8f44932b3f142bb915c8faf1cec39c819b0fae2652973c6012a0546be37384a0a0d306249734fe781ba036c37c872093d344ec35349e5867a1e3a4a6d1af00f924d64a6893493bf171c93649dd867e0ebc1b4497f816e0b7a4a6c9e5129a1b1c3be89e892c70a749fb494d929a0dec4b1494da0d227a44a686c913b9) (ReplayFast.packedGroup 6 0x5b2603596a90f7e216c34d96c7ad3a10ecb62ce1d2d8715b40a956c187b60f5c71081751c555afe26f84fb256a38cc98b88591142578c71382ef2d7b1b4438a56bb9c4e0834ac0c2ef2b014ad634d92b526ab4f4c71252b5a6aa350434d84df2d5201ac3508e3b0a060bf439087710d9a38b4b3e933301c2389c0478213256a387ab3ec06f1c3a058c71593f921894d562198e212cfa4d5471984fb264e59ec71282fd0d4238eab5cc6a104ce3892b5bd26513ad5aa607880f52d515ad62198e20ad67114471756b1807e38bab57c6430c455ab699a82aea5c30abc253838b25c15aae07980ef2d5338842198d40ad4f1aec13056a582ba3872b51ce271c4638a416b82b315115a862198e212ce30584b38569fa4fa389222ac4551c695a762bb843aad37578c0448e26ad330b0c19a569781e21ee2b4ad1e51a815a4e280844aac0b13ec71c5353820e4c828f3c4dd07da121a752c4331c4203d4217847108d238dc717960523ce59843928ea51c51479e02583eb09be01ac43788552b4a142421c8e1d0ada1a6c1338e270112084400b810f02a110ce22f8e3126a638ec8f38e2927f238ac2388e370866059c70e56918dfa1b2a8f3d1e708663872b3fc69b05fe389c033967710aa1aec21d8e30a40759fc7104efd871e0652009c1e300ce0d8c0069299250a4abc009825a801b00340078efc90bb1c9407b82e1060a0c047128e270e1e59ac71190b124062172b47c2e105f20bec7128e2d04260d8c4f7c25b0f8e27ba787c7251e1d55d6090957484ab0844175826d04a95a366a0968b820e4312b44c15d2d0f4aec70e56858ada15dc97d52ed89c24bb2b41c4571c695a0636682aeacff058471b567d812638cc2378e3508be4d54718567b80da040c070567983b20b9c453567781120bb494c533785ca0bac71493371c4d59d626f84dd09c638c47198e3b26e71accaef51ad87ee46b297bc17b25ed4d5607a806b09ba022c9aa8e2926924dcc437929903b2076c0eb81d51c5a38e470e8e1f023e59d4b3092f7a5ee38dab3ac7252ce71dc471d535588d24a54717810301ea137423891e51c6e007440c886f10aa5684ad29354ace311c471b537390aa56842b6967103ae07549b95671a69201ac04584dd01ea229c435847101ea137471b967110314d2617082e305ca0ba47138e25269238eab36c2e509be01ac07b850309fa38e4719808b2cda38840ed8643114e21ac26f85112ce311a494a566d8116137c035967110aa4a64ad1c1e503c259b470e503580d638a407b8277007a01f43cf8851206a389417292591c76140c27e8e391c66407cad081e503c215b49b9ce1d2322387a81ace2901ee09dc01e807d0f4e21d43d288230f3e21449b9869b288a38ec28184fd1c7238ccad08577206a3872a22ce2904ee03dc174872504ce0c9c1598e26a6e7136c07b93171c6613f471d87250e231c4428b514b82020dbc6a082770c6300f4464425d84ba087c10e821505ae0e8c318880d820e452a318c21d042a0b7437c86ff0ece087c1d482d71c4e097434d8033005e00ac03881d30342174c4068e3502164d64a2289531c7238cc31884f702a238ec70e86d10aee4c72406c21d005e38841588e270d360e2c10684df01ea4dcc71d82ef10194dce10e821526e60b5a406c06b01124b94406929f10aa4bbc21d81d726ab15b497dc1511c39479e9aa8e2505ca01ac23884691c6e38bc1f581671c564d848f38e23006e11bc10782691c6a137c07b95a526ba214c42c8e1f0fe2499412983631c5a4bec1ec918d1c4d4d569a98e3b02020c1c35a935504c14d4e2198e1d26a6568c714535388d238bc276935308e238dc284885924ca4d7c711967305f2476c0b38e2aace710bc712960505e61a84107826b04b638ac1b183dd260238b2ad1c10123ca04042348e2f26a613b4036802100a2388cb398e2508e238dc23785091c6a214c42a872501ee4a7c43785130a2e12a47a3863d1c7213eca6895a30d9a4664713567384d24e84350885924ca3a1ab38d5a126a715b42388e370ae64d4c70e48c981e201f242ec2b304d20c9a3fdc70f1c4a085407b885d10d6232442a84ed0a2e1c4434d82628e2313b446a931708761c4471986190ff638e2b19c4fb2c6559be1f783ed1c62114c71750bd811242f2b35c26904e2388c6a094998e1e458e2378e348e1f0bcc35084ed01ee1c9492c8d4108e24d8471b8e212cc221bc4398855114210e421d870f07d20fbc388856f0d9a38cc71c84fb22c61282a41c6a109da21549578439002a39c292cc0f705e609c49f944b98972520a8e3c2e500d248049639259041a084c45082b11c4e1c3c8b787db0d9a0e6ca3c495b914221ca001c003001e256a8b1c1e903ae075470e8e1f253a548a3fdc4df22c6232442e885510d610e48e383e9002a0fac25487fb1c5d458e174872509be1c4a3fdc4fb01260ba439284df2bde53442f685e90d9a387c23181df03aa07747118e2d1c4238743fd8e250d4209a4387916304a91fee03782e90e4a03dc26f830501c2064c0808e2b1a8209ec02395e31c4d1c4600882e90e4a03dc26f806b0f7e1fec43a88410a2e1c4425483ef1c660fa436694d10c8238e20c9d66f1c424aec018810f0242047cb3581531c3e38a42b681e103be38e4716920b07b23fd4718877101a603541b78e3b078e)))) (q (q (ReplayFast.packedGroup 6 0x13cc76384f51c6238ec71c86a103c242f21dec0c11c5a5aa471a83bd1a8203bc0768e291c42147434f43bdad52458a1b2c4db018a389408f8e1f002e0d940f081d51c72388428184ff086638ec7188d410d423a6c1398193832638aa1b2c4db01aa030471680c51c4a01a408f8e1f010e005c3dd92c725321efc93d926510aa21940fa8e3b06ca13e471886a1077200541f58e711c5e59ac714846906725b046a043b989b610e21b2c11f1c3e021c00b84db018a389403487bb24f61efc43281f51c764a6442a810f005e38cc1b082af071627ec1b243619c6638ec26d8087002e01a43df88652532215436683610baa0d9671c84ff1c621a841f7843886c3136c24583ef07da5acc71841f589b6043c01785010a0613f47188e391c6617544fd83ef10ad03060628e2500d2047c70f80870242005c087802f075a077c060877b25c649ec1b084db0a02140c27e87bf1c6238e471988650baa27ec1f7838f03ea122a1b0c0c10246048435892e324f603043bd811f1c3e077c1d680c51c4a048c090810f006200bc8d3859706c238ccaa2929523ea389c2e98efc86c300c406085970ef6047c70f801703be031471280690242048c8d392e3107a49ec1d6810f005e4cdc94a8e270ed60e3c93983bd0e8606541dc836506c2198c2eb88c70fca0f3c0db533780d21b343b587430dca4cda2cbc0c10ef6047c70f8087002e077c0628e2500d200c40908123234e1efc43292e324f60eb4087802f1c72575c71985d513f60e3c71392950dca1b343a1848b07de38c42cb9692abaf387caa2954d894e12842ff85f2aa8b01a436686e7266f551471351a7a34e38e427584e71c6238cc2c8d6930b2259928d3d2f31c62469c2728e32a5e7164cb4952e381821dec08f8e1f03be03147128069010e048c09080170f76232c71c92e309be13747188e330b261af4aef52e38242048c060811f1c3e077c0438017018a3894034877b0f7600a401184db01c2232c71c87fd075a00bc71a9359020a38a46a082712d0638c42728e33234e1a6c8588e270dce4a528d3c72111c31b8c3b58742919713842758863ad0638c23bdc0230052038cb5480e109ee38d2060c11f1c3e077c1d680c51c4a048400b810f004600a40178e3b0ef6038cb5480e11c6a13cc27a84f11c6238e471986a10baa030446588632bae23a40fac6cd252a389a060d6a91c6a13d471c84f11c661754060927b113e063c31081a90c7607d48ff8e208ef738ec08f8e1f03be03147128069010e005c3bd880f0f764a6444f885502a615b4470930d1c6123862b6811f1c3e077c01180290b26162c71c8e3711c2469c2e985d51c6a38cca1485a0901f048408f84ef09da13a471c8e311c66482caef477b8ef61d6c0a9477b9c76047c70f81df075a03147128069010e048c0908017021e00c401787430cf24a547138213071e203c14986d11c664b8c3dd927b032a174c8fa877aa5c700c4011802909b6138c25094291c69203e0438017021e203c94f927b25de065427684e90ba638c49028e32a52b0e94157485789160e2cb4040cb82a61d6caf64017802e0b84062c02f24f9030e0a688572b41005e1708031003a008c0148e2505e60bc41728e3b1c5a38a400b93fb2cf638846a080c5293e032c39080c30d61032e71282f11c5a0bcc71d80cb09131dc471c40cb9c4a0bac71382f31c761b9c71986cd05e238b4062839f1c3e0e2c1728e2900520b8400b967b1a82008c9fd8e2125c638d4065810f0baa27ec3ef8865091612241f792951c62113c0bb8e36818b38941728e2900520b8400b82f11c5a008c07082eb1c4e00bc3ed832f078d030e09196a4802f38941798e3b09fa38cc2808e3107de140c71c802325c638d41758e2705ca38a41788e2d0196031c06280c305c2043c017871905520abc161838b073e388c70f820f0baa27ec3ec87df002e228c01e86211a82190cb5a52e385e638ec27b9336a48f227c312521da8b20e222c8c4fd0dc64bca2c0c0c703250886032863d0b4a1384b5488a710d623d4971928d095216842e996c32a99087eb5c85911c72087c11085811c6e18f471d821d1c4e114422f8e2f1a82597490e853d248e165c946565d89c6141c7198f4725c61b441f6965cad7300cc22595df2d26136c27f8e331c7638e4b5c8e25043a389c368845b08be114471b8d411c5e4a5431e83ed2cba23d2b5cc4ff1c72136cb5c52ed83b64bb2b5cc45b08be114471b8d411c5e4a5431e83ed007e23d472e886d04da217c7118487042e1b4471349ef85e615dc35089eea5ef138c17a9298832301a410980892d5209cc1ad81912372387c95792f12cee38e40f18e1d023e4bdab00ce2d03c6064c70e540189da1a8421c538d82ee38829aac27128014c0634d96b8a5eb161c0a952e3ad52141c7198f4709ba144296fc30902064bd295ec2fd2579233e0bb8e21119e389425c966b1c51233e1f584ed0d3610e442a806b0b4a233c71480ef04ee0ba4711928d24a638b4af181932cee389a467c17725c6388225cc4331a82042c71284b904e609b47158e2325be0f74168938c89731c0c712869b086635040bd8e2b23b64b7c17b82b12c7a389c46796010da238bc25c8e3285df0bbc0f381db1c5a3884b60930085df13b417780892d925b1c3509354ad8f022417784ed00d65aa43df885b2d8d) (q (ReplayFast.packedGroup 6 0x3882425c5911c6238ec27680c11c3a07740438067002e043c018802f06c238a4b55927d2bc64bbc96380df1c4e49dc450838f032a174c94584a72d7a38ca407c2fb060238a471396ab04e242f23f2c4e30d6638ea3eec0c11c3a008c0149075021638b499383631c49175e2eb807c8f8f09c49aa85d7800e094a2cbc585251916460608e1d0b22350422d928c8b2310cc22e920289df1f1c4eb43ab81c259ecb464365a18a35021b0c2f90189032e3ee937d25f21f64957821306c60a3412983172385030600b810f0062047c09081231c3e021c0608361019638ec17e830906060c1c7148e2d1c4e3894b55838f00d20d941d58e3125e638e42c88e3313f6139c93a43ab8756054a25cc20b1c410eae06080cb1c760c1c71283031c4e084c00b801d01a60bf471483bd00d2047c70f83091c5a0e3cb55812107560d840438123021e00bcb5184b9032a1f7493d92f90f760a3427582b11c72091c2ca92828973007406080d3019638ec1838e2505fa38a400b91e51a8201a4b558361023e387c04385d309721e8497784e509be38cc71a935523a25ac225cc5d30182032c71d82fd0612048408f83030756387c7168e27071e00740698e29060e38941de96a30426005c8f28d4101be00c4017929f10960a3414982b10d9a091c25386850d2e38cc71783ef08fe00fc20743bd84e25a521b2c0cb1c76048c09086b081970d84060811f1c3e021c0918121002e032c71482fb05ee0be47168e271c4a0d943fc83bd0d36275c9d6835b1a8238ac25c86b71c6112e6712806909da4bbcb5480ed1c6a38841ee84b9255638da1dec3650ff203040658e2905f23894034811f1c3e0bdc713821306c2021c00b880f25de0ef47188e71275a01ec6a043bd8182032c71482f91c4a01a41b0811f1c3e021c00b8365101e4bbcb54968286cb047c70f80c1019638a417d8e2d05ee389c1c782f91c4a084c1b080df002e043c018929f24ee0a4c0ca86cd0da2174c2538e3281970d947128121024600bc065826286cb0d94138966b0b2e35021b2d6ab06c2047c70f808706ca38e427783bd1a8213cc2cbc45f1c6113ceb5586a12152526471143bd86c201a408f8e1f010e005c94c8855258e49941de8e310d4239c400a96c308790ef61b0811f1c3e021c00b87b9007e5aca1b2c36509c613b443143b988ae38c21b2c0692d560d84060811f1c3e021c0918121002e00c400e92c7104649941b28e2d077235042198e2111e21c949c58e3487730d84034811f1c3e021c00b92990182037c01883b9290638c21dcc59308961a6c997436581be0c0471382131ce20d9471843618182037c069811f1c3e048c09080170062008c01480bf03c207540ef8e391c4238b40a7843327f60c1471d8d411c523894138836527e638c2060c11f1c3e048c090803106c2165c71880c103c238e41b2c59309e50306014802306c203841de8e2106de0ee471d93531c521c94271836501c6030471680c51c4a047c70f80870bae471a1dec5971c620ee471d83bd09c65a0a1dec11f1c3e07542eb83bd1c660ee471d83650052008c1b080e101c603147128069010e005c0878031005e1eec963927b114242f438a8e270d9a4b822ebc5971c620ef4719811f1c3e021c09080170d36577c2c5920b08a2115c22f8e371c7238bc71a82211a81165e1dc8e3b06ca00a4011836101c2038c0628e25023e387c00b86a109da165a1dec3b91c760d94014802306c2038407180c51c4a047c70f801709d20ef471886a10b2f165c71081d52bb9165e071843327e635021dec3610246048401883bd09e71adc22543bd877238ec274802900460d8407080e3018a3894034811f1c3e021c09080170ada482c71c81e10baa491c3dd43b986ca00a4011836101c2038c0608e2d018a3894034811f1c3e021c0918121002e043c018802f0eda1dc43a18e3903c20ee471984e70baa1eec3df927b113e21944fd8625071615b41de82af1c4e42f434d8720877b1b3433c848b2d260fbc71843658052008c1b080c11c5a031471283651c62117c22d8d411c6e09c471493fb27190d96014802306c2038407180c11c5a03147128069023e387c0438017021e00c41b28e3b0d4259ac2768e292cf64fec0858d411c4238d413981d51c561eec9638795275249ec4508e33071606542e987150d9a129a1b2c031023e048409183610052008c07080c51c4a1ac48d380e3018238b40348e1f010e005c3b687430ee238e40f087bf10ca0d9471983b98dc655321b2c3ef0baa122c366872086c3030471680c51c4a01a408f8e1f010e048400b802901aa136c1de836506c20ee471884f31c763b1c28184fd0b2e38d2279d66b1c524eb46a082731c560ea49d443b986c2031471283bd06ca389c10984db018238b4034811f1c3e021c00b810f09fe13e42808e391c6638ec0f085d50da21efc5d38865071623bcb378d4104e609c471593a91c510d860628e25077a0d94713811f1c3e048c1dc8e3109fe13e42808e390bf238cc71d81e10baa1b441b08b04877313cc71a80c51c4a0ef41b28e2709b601a408f8e1f010e005c1dc8e3b0a0613f42cbce391c6607842ea87bb113e4caa1dcc21309b6047c70f80171ce21a8440090bd10b607841dc8e3907de13ec71944f3877a0d9471384db01aa030471680c51c4a047c70f80170052) (ReplayFast.packedGroup 6 0x3471c80cb1c3e019c00b92ef253e096c21a824b03ea38a41eb918d078e389c1c592e505620cca0fac27103e910d60628e250196387c0608e1d00ce005c01790bd2402389c107839f22de463471192b105620f2492d8e2884b71a84b394259849a38b40068e3909e659ca126c5911c62030470e85731c6e03147128067002e0d8c12c84f31c760edc94c92ef255a4abc12d8435049a175c0fa424d818a38940608e1d00ce043c126878d00f207d212dc0c11c3a005c0339299255e21540628e250b22096c71844f3818a38942c88e310182387403380170d420ef494c8855255e096a1dec5911c62031471286a10e06003471c80cb1c3e00c4044808b0732389c71984fb0bda129c374941884b30314712800d1c72032c70f85911c6200c406f82590112022c7138e33060617b42538e3b0dd21a84a0c839884b313cc71480d3018a38940608e1d00ce005c00e9299255e096471d83031c4e0ef48dc42598b2238c400b86a12cd60962279c0c51c4a164471880c11c3a019c00b82fd05ee38ec71386a10112497c4eb40c5801a38e42c88e31018238740338017018a037c17f830505f20c1c7138e2d1c5238ec04481e32d561efc43284ef09e63884311856d0ae618e43278e368c471abc0608e1d018a0be471496ab060a38b40f1967e89e7031435782ff1c4e022400b82f91c525aac0608e1d00ce0c1471681e3258e4df41e6967f03c6052c1dd44ef8196387c2c88e310ba617b44748e32875713ecb244361804600a407196a901c213d471a400d805e0034712927f1c5a003471283611c525aac0608e1d03ca16447188577005e098cb3f927c801b030470e800d06c6188c716400d875638a42c88e3109e638ec35084ef018238740f28577002e043c3e2800d2509188e1d58e2909e618440608e1d06be38ac1eb921c89df164471880c11c3a043c17b82fb1c4e38b41b184ef21c913ce1d58e29018238740f285911c6215dc0658e1f002e043c17e877b076e4a1427983631c4238b41ed8107078e065c10143b78196387c018802f0112022c71383b71c6513ce1d58e2905fa1dec0608e1d03ca16447188577002e043c942815d2bd20d8c6a092df1c590eae0608e1d07565a846a0448b8dce581a1d5d6ab018238740f285911c6215dc0658e1f002e00c40178271031a1a8471d83ab0112022c7138e3306060ede27e86e7055e067425343ab8182387400b81e502c638ac2c88e310aee043c942815d251a0d8c7108e2d07b24dfa0c6cef32bb610f2065c18d01950d963b88e2c83eb11c46a0418d89e638ec0608e1d004600a417e877b075613cc71d80c11c3a077404385911c62019c00b84db09fa140c3df8e331c72216c0c640cb89e638ec0608e1d03ba021c2c88e3100ce005c71496ab03ea1efc42d80cb09fa140c7198e39031b0fbc2bb8436819738a4b5580c11c3a077400b808700ce07d43df88a325de4a7c1db8e25031a0d7c71583631c5a032c2798e3b0ee238e41b28e27076e389410985911c62030470e857709e638ec0ee80170062189431185d30baa38cc253849f0d9a1b74149838b078e0f6471087690c8612ec71a43658b2238c40608e1d09e638ec714818d076e38941b18e2d0ee238e42bb96ab03ba005c043806703ea1efc45180310c4a174c2ea8e330dce129a0fac0c11c3a0edc712818d06c638b42798e3b0b2238c42758488831b38a406585911c62030470e802300520d94714818d1c5a5aac2798e3b018238740ee80870b2238c400b810f250a15dc244418d81965aac2798e3b076e38940608e1d03ba021c2c88e3100ce005c017871525de4b1c46f8857031a49dc42f937d0ada15dc2b98e27071638e471b81f5055e1b343738e3307de122c2e986390c9e0eec1e68e208e2b164471880c11c3a008c014836589b6137c0708e35020a06561b7836481975aac2798e3b076e38940608e1d03ba16447188017021e00c406f8309060638b47138363071e032c42b819509ca174c719871b094d13ce1db8e25018238740ee80870b2238c400b86a109da1c544318e292d5613cc41c8d4106c6203c71648638e2a037c2c88e31076e389435080c11c3a077408782f705f6389c71682132d1e0e3c1b189ef0ada15cc46e88391c7238dc3fc96a924ee38d491481948e2b164471883b71c4a1a840608e1d021e008c014871501c65aa4b5587c501c238d4714836306be13d42788e2d1c5638e471983d72736236a38ac5911c6213b41db8e250d42030470e81dd010e019c00b92c70f7e499442d88390e2a38a4b358e71002a052c21e4715818238741db8e2510720d7c71583631c5a164471884ed03ba005c04380670f7e216c96388a125de49dc350810f00620f5c1e3838b0e2a065436685d32756350419c93c701aa38d4253884ba62e38ca41cc5911c6213b40608e1d03ba005c04380670f7e216c9639265076e3894350825b84b6005421c47c58b2238c40608e1d021e008c01480e32d52038471a84f509e238e46cc8e32876f0edc357c02f04c50ede017927f0d3638b435a86af109506362c88e310182387404381dd021e005c94285731c6e15dc71c8067258e4df4977927710720edc0c68e21079206a43e248578b2238c40608e1d010e07740878017250a15cc71b85771c72019c963937d25de49dc90b838f238606a441c83c90f8a))) (q (ReplayFast.packedGroup 6 0x275a177c3b71a820034179843304e638ac1ee81f484bb0bdcb4c425b9c62037c12e83392646136c03083b71a82096c71283bb1c4203b40928e3505de38ec28184fd06c238e4719885501164bc40ba8e2d07ae38aa177c4db076e3504179843304da09cc7118e2b05860f5c713960105de1e541de43bb8792037c06e80d9076e35041ee83db1c5638b413982f106b6583c3fe8801107a216c1b08e3b086638d49ac8e3903ce0eea219c3b71a825aa49f94361876e350409284fd109638d212dd3230ece4cf435a8e3b26460ac403083b71a82096c71a96bf136d096e26d80df01ba03649ac84f11c72096c719425d9c62037c219833509b6037c1db8d4100ca0034158876906720b1c1688e271c460224108826d04f2389471591db07ae38840e98e2d01da076417692c727a6097c97c825d051a0d82219c0611c620edc6a081251c6a10cc9b384fd1c664c5c42d87a7119200f49888e228867136c71883b71a8201840928e352d521e2c6fc8e3b1ce238942198e3309f638e41778ddb1c4d10ce26d8e3100c20edc6a081251c6a5aa46fc878b1c7639c471284752d7e141212dc3ef04b610f4429929f04be578cb5d425b8aee5b120ccc4331c59018621a8e2500c24d3c71d86a1033238c211dc2f70671066621a8e2500c24d3c71d82f300e6115c22d84511c6a38bc11d93330332389c71c80890441066603993331c4e0edc6a08e370d36096c0cc95de84b738d4b2e863b0c8a12e211dc4ff09f238e4719808b0441018621a8e2500c24d9c19a8e3b05f60bdc3508e311c4e38b41db8d4108ae116c71a8e3709c606440bb8e2b07ba3882030c4351c4a1a6c1db8d4100ca0cb40928e352d5208ec718807308a238bc01f80611c4e02241758213044238e427f80e1011e00b40498e1f089638cc2c984dd07da4d7470e422188a238bc22d8e37076e3504ad1822080c3114403983b7001a0b0c9998061087e1114b5c91f8847710d471281251c6a1a6c95a8e3904761b2c1db84e91a8108ee71a84df2d520ac41db8d41001a1a1411d8e230d2e0b0c7178e2707d60224b608e2d04b64bc2274d6c11ea108ee136820f007a232411d87f50f4910d634d93d284af095c01e928888670f6c71043f185660c9a1ded6051c650ede2198e2106ca59c470e400b90aa002c21b4365801a4aea1b0c19f1c3d0a4e26f938e84cf38c471282671c460a4c71d92591d4a3502133c2e500d65aa426d800d0e1e38ec27e85031c6638e404583ef04cd0a4e18580df2cda40d46a0421d9c7613f471985031c720fbc045806b2d52136c006821d1c4e0b8c133d5a32532096e42a9685086d08261048501043f087cb53424d89fe093417c82098412270a126c45b09fe38a4126819908950966b54830505fe0c1c7168e271c76078c04492f6849b5aa401983e907e20fe47178e3309ba099cab68e271c761c94ae84209801a041c0fad6891c41032e00680ca800709c417296ab00ca1a6c00187e5114d06662c9928c831b0ba4b5593cd1c4a59ac9f941278ce61a62092c12508d638da092c46f1a824e342358e370866350400685a501974aec94640c58df20b7a060c3ef09d2214421c86a11c4a1a6cad0856d00d6211c959808b001a030471388e90da2174c0628e2905f20984106829307160e3c9258e1e818b0034b5588a703c64bea060c3ef09d221449808438802f076c80f401382164af2006c0310b2238c40658e1f024a049c00684db09da13ac2728e3b1c7238cc2f688e1094d0036006818d1c4100362c88e31002638ec0068e39018a10cc6a080c11c3a005c033819903ea0d841db935b03c60d92062c0131c760314712800d1c72008c014818d1c4210ccad58d4104e238a20c6c0c11c3a0574b388d408027030470e801d031a38a40098e2102ba48246a0401383ea003471c818d1c5206640608e1d018a38941b080170b2238c43508013101a38b20c6c5911c62031471286a1001a38e40fa83610332030470e8017004600a4b35818d03ae38842198ddd1a82496471a41f58332031471285911c62030470e801703ea09341048e3b0d42004c71682fb060238a4713966b10ba42c471a880110b64c4c9d08e3323a238ba126c0df03320314712800d1c72164471880c11c3a043c05f96a92d5638d471487dd05fa0bdc0a68e3b1c4e1f2435096b6841306640628e250182387400b810f06120c0c7168e2703c60d8c9a241f583320314712800d1c72032c70f80c11c3a005c08785ed1c66022c0fa82091c760c2471681e3263d08260fa80cb1c3e003471c85ed1c66174c0cc80c51c4a164471880c11c3a005c3508013263a38b436883011c4d07d606f8199001a38e40608e1d021e02fcb5496ab1c6a38a43ee82fd05ee053471d8e270f86217c2774199818a38940068e390b2238c40608e1d0ada15cc71b81992d525aac1b08e351c52037c32687dd05fa0bdc31c8e3b1c4e1a844eb8e7b09dd06662c88e31018238742b98e370ada0314712800d1c72032c70f8023005207d40eb81e31c4238b4219864f0ee2350471d81991bba38d492c8e29259e0f6c6f941998c9e034c06f86390786066410441f5818a38942c88e31049a38b40fa82fb06020c247148e271c76022410986a12cd63a8a0fac1f5076e0ef471d41f5818238740628e2504b20d7c715824d1c5a164471885731c6e) (q (ReplayFast.packedGroup 6 0x4a34195864f268d064e0a980cb8006001c71883b71a82032c70e81e50b2e38e2065c0071c620edc6a0858b0195000e0648e350006001c718807300c200dc71282e5076e350413896ab001a064c71381991c5e00fc0c687b90f3e022c00792791c66094c27c924d0779066600384511c61064e0018061006e389417283b71a825aac032808925320edc6a08061006e389413880c91c6a4ab40c68e2f000e38c422780ca831b00fc46440c9800e0ee2001c3b71a82063494680071c62000c71c84e108a9000e0038e31089e16147178455076e350401f80c9000e38c403080371c4a09c426e88c91c661e7c00195de831b001c718800d02a2164c4658e38818300340a39686800f04942178061006e389417283b71a8209c4b55925904ce137c71d80c11c4e024418180e100de38740c688f900ca4a643dc935b255e001c0a58252831b078c0c98e2c818300dc71283b71a82018413892591c7610bc13380c11c5a0c240c681931c3a4c840478e1f03c212220c9c1e5091106462f281a0831b00dc71282130112137c1db8d4100c20b9413896ab00ca003494c935b255e15b4129814b25f5030601b8e250426022426f83b71a82018417282712d56019400680c125324d6c957856d0776094a060c4df076e350403080371c4a0b94138800d03c638740608253100249e43cf9355001205442b693ea8183078c70e8061006e3894172835b032500de0c883071c7601840608e3505fe389c04483051c5a0b84b5583b71a820664711818d006e08847184037806e1a6c9e640378e4a087401b418d876e350403096ab03220b841838e3b05fe389c1828e2d0332388c10a80c11c6a022406b8071001a09ec71582211c62063410f86b9041108861db8d410d7608841268e38831b38bc1db8d4100c25aac0c882e1060e38ec17f8e27060a38b40cc8e23018238d41f593cd076e3504032800d0d36235495d885504b23872060c191060a38b417f8e27060e38ec17080612d560edc6a081991c46030413d8e2b08ae11ac2308e311c6e38bc467818c81830bfc7138089060a38b41838e3b05c25aac1db8d4108ae11847188e2f09da0fac01f807d0f721e7c0f381df03b221440608e391c3e388421b8e330ca215b41d541998112019401e82770566084403e879f0f4a4acc411919925ca066419283b10e0e229a10fc3b71a8209dc9e68e2284130d2c8d64191832204960928e34832301841db8d41032238c426f82090d361ad471d82e90e4a087401b82771c461fec3894037ad560edc6a088c9006e002401f803d11aa38bc71188590d2e0854411824705620c9a10ec72509be0edc6a096ab0f3e1e9c42888750e2108260c88e3100c20c2c1db8d412652388c01e827711921e94411944504c208744e1419985c60fc20c8c6bb043e1aec28089c280c30edc6a08e29033208ec71a80611c4a0be435d820880c308ec71a8e29033201cc12d806109c6137471d8e3305fa024c070406184b60edc6a0819104e638ac714819900e6018471d82fd269e038404183d729550186714806104aa389c175823b1c6a5aa41db8d4100ca0bbc0449299255e275c12d819900e600341b08e330126038417d83bd9c5a0d8cb4343619c52018412a8e2705d608ec71a96a9076e350403282ef01121efc42096bc85df095471382eb076e35040c882731c5638a406492b92c01096e12a8e2704260bac1db8d41032209cc715823b1c6a5aa4714819900ca037c26d84ff09f2140471c8e331c76096c2c081e51c39096e04492c725f24c3cac04255876e35040c8826d04b6388a0c8c23b1c6a5aa4714819900e601840c88e2b04aa4ccc12d84db09fe13e42808e231c7238cc71d820f01163a1c179926506c2480212ac1911c5608ec71a96a91c5206640398061076e35040328e2701120bac85892af24ca095417780e109b613fc9638e3906c316044f58e1c85df389c049894106c238ca12ace2701125aa41db8d4100ca0bf417d8e3b1c5a138cb0092f6832308ec71a8e29033201cc03083b71a820954711825b1c4e42c43fc929f05de0ef4719809301c20bf417d8e3b1c5a138c0c843bd84aa388c12d8e271c52018485887f9253e0bbc11d8e35033201cc1db8d4108ea13740c88e2d05f603844a083618d5a1acc3798e3b0da2250a177c213047638d47148199076e350406f84db09f214040c88e331c7638b4ac096c125f9096e12e8e2884ab08ec71a8e29033201cc03083b71a82096c3cf927904aa3a1c7138e3b0a024cca12dc3b70c62350211dce2908ae0666092825b1c62018471a82ef1c660d84713809126664c9c712823b00de38741db8d4103321e541788e2d07ae0f6c775419983ae078c0cc43619c6201841db8d411c6a0bbc719931710b2499426f83bd0866389417590b106c21e5413981931c3910ce12d807105f2254a1dec2ef1c6638c471a83bd25a238921dec061076e350498b885924ca214c94f84df04260bac858879504e64d3c7158e3b2c02560417d92fc85df38c471a84df076e3504b54825b00c201940068093264e3894177823b1c4e0bac74d827306724d3c71582fb1c7638b4b00967710aa4abc21d88dd0ada0eee1b192fa85df096c04993271c4a38c41db8d4105de38ec17e967d01c10d8626f83b71a825aa403282eb1d3609cc71583d71c5a58041b19677255e) (ReplayFast.packedGroup 6 0xf041d14ea380da013cb184e9b8a7a1672746d1391a052efe5df8e878b5616dc5ea4bbf977e16c45e34e7b89c63c3a738cef90005390e3ba95ab0eed38fe04482e325312d965b2878316d138ee204944b28c11b4e29781890da538e606a82029c030a6c11349dd83e616d491a482f9c0220bc4ee4e378f0a2f8a71ac785184d35a638b8d689c4703ac7114e33883e1ad2718c7590c5a1112717cd6702ca3b62716cecd02da355a715c2970ddd38a60c4852d112b22541ca4e278b4255fc2cf4e23895a388a712c53521a5388e26e92149c4339e4101865a9c3f1dcc3bb90d701024dd270ec785187938061d783949bff34b42da8cdc98f71e1c63d4a6f9e5e41ec0aa8fca85db0bc417690ec90c7218c63a81f114dd376e41a85f09b3b1cec3a096ac9b3318dc9314d658efe1df46784d61824205426a0c717251532e60cf85f6974f1e0c65a4b058c26143410a47bd8cf21ef2040c1090101216635d8858946313acb4e49fb81ea59824b3c38712cd27e66da95ac93bb0dd44ee49ef8112587a314c5fb0c51238601788e0898b1a1426249d789ca3e824e1c4ab23cd269626f850892a71bfc77649438c1227e24a0c0392c15247e2df8fdc921b1814486444d8bfa1132195c1c3065523e60dc83608af716ac2bd43a7878a0e9a478c06d146123be033935c91d31e8c97f48e1803a55da46fc3c329d523760ad958291b718148a948cf81f639f2465c05b248123263028660832304640e0819091770c0c3738f2091430c1413247e18cca16a43f0486383e607dc525485d8c6617f499f943f0899165e3328597283651821bbc377075e20f242ccee50449215e3a08739290a17ac90647898cca19bc3c445998eb21ddca2d859907865432427c1fb07cd212e3a796268fc31f849094841867a236241ec33f207920e6303915b1361204e303922c901f14b491c85db100304acaa147fd829616ac76f47fb88921d6c29a85988293181cb2241458292051493847f98cca549a3fac5b12a2d1f9620494410fc34e6443e47dd8a6e51c49c147c981c218d49d147bd8e2e35a437986f90f79135e1219568892f125c75d8545027e017402a84d68f8f022495b44e989d238fc72147c5820e082a3d2c59f022e27123cad33f08a22f5a3c6c2510f17052c1b6477b854a089a394c19b28f11c5682e8f9b02ba372a387c3870e1d1c460c481f1075e490c3f083948e1f0d4c39d8764824f1bd43a085390a764734093855906ad1b4e23f87290da51c1e0c483948dbb1994a3044f389e61dda35dc6f723911ae61e084f329091ad637a81268d5f1dc4894464d84f6374a312c33f11b1188e319853d1349175e022840d109e02822cbc5a728811646038806f00da27c44ab8949046653b4177458182ba05846aa45158cca1d3439a45058d6a513a280c7570c5e13e638e877289e70f841ef95ab0ee913c670084ad1bfd13be4b08fe489d3025471f8f8705723eb200fc01f005e04fa273c305078d136e0698202897304e40999378896712c42579194891303ec05d44558eae1dda222c5150eed10f617682f120b110d66b08d6305663572219d0491cde0adc82c442989e2127a200c4e724b90fc646484df1d650ef602d805703a1061e045818687770a1ca5843b98812541a1dbc11d284d0ec6b1388bb2a4d0dbe36b824303290d9602a944c86c304640d0432b81f60c9e02a80b6864b027414382511d1907d63b381f5060f40fc1ab42ff8a8a150c8e642fb8dee3ff217cc033054e0ab4181937085df0bbc17c8da304da416a17cc27704d2367a177d04d1b3a09c482442c5805e007412342678df20a7416e42618802129212dd5492345088609c822084b304e47f74255aade0d5a129c429246d093633c8021003e1b0493e95e301be4a2a11dc6ff05bd08861208fee843f2e3c5c1850d16c108769ab821d0b6e16e465c421da6ae33cc9ab85b51985018679a8061043a3b5c0b88d78843b05940ad8d64842b11fc25993a4841337dc7d841f5883610ac2b0956683cf0d140998ff08333107478641958dfa1a620c9c6f90dd505ce2d4944082df007409994c2829f1be414e86f0824b04f4a388fee8197090409e835681931c14335881281830d4c1ac811b00aa072405b8609027d01860b7816702f605ca01bc4e103ce229a007c0f52785003602c9132800f03f416292ca80070d9470e83b71a8243140038003020e4d247144007800e04942708e39001a38c41b283b71a82165cb3a400d86ca387400183b709be0652003c3651c3a0edc6a0815d1c42001c0b18e2b07b24dfc946400786ca387400183b71a82001c00180e3076e350403283651c3a38b40f1800f25324abc453879f001a38941b187c6801b0d9470e8e2d03c60edc6a080650006038c00788a70f3e034c00696891c424f5c01b8e22801f38b41b28e1d0006034c068800d0112022c0078e271c66018471182172b8a38bc06480c10f3e49e406593d71c49032e1b182528193000c06983b71a8209c4b4f40c180060edc6a0800d031a0dbc0fa406186ca387471683b71a8209dcb4d8e2506c6247a01bd14b0005001eb458e28800700340038e31000600dc27f8e3903ca38740658150806f000c0648e35000e38c403980371c4a01841db8d41032638740f181dd03ca075c7168e1f1c723884926808f029e389c71d87250182)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bc03680630032009490486c513e24fd4a2b8407081626b48e0833512ae0aa41238233063643346db90c921563e2485c807b09be0bac1098144862317f480b40c3924e1e144c980c30ec6470a061d1af1326249c06d80d100de01b400c8025243a030c18883512b0a080c96c838b0642135c12384eb0f861b1ca5389f71fce191a3e1c0c3132646bc188835100da01bcac2892701b64b641c58321237113ae0618993235e0c441a880db00de01b4ac292d9071601c4921827102ae3c8a1c5c06f00da37b418fd5351e590c4606191af00da0c446e191c71c1637b2188c311235e09c470592368623030c8d780db00e240a485b92d9238e43f2061d1af01b638b47e892d9018648dc13882772031030e06d8e2d235e3f4496c807100de01b40618d77029b35cc1348d708187036c71691af1fa2408496c80d10406070c0dc81a9243a249c039807100da018c0618dc91b9e363c6a49019063e0c4404381dd26de1ea445384df09d6194449c40c381b638b48d78fd120424b640688203038606e40d4899300e601b44a882691bce364c2b980c304a20d8c1c48de30d8e3fd44df40c38226077403680731bce46bc0a6925501861f0c3e5838b1b7e4a7c93b885b031e4c342e98df1284a43ac3668d4b1f0e37624a8c0db1c5a46bc7e892d913260344101921d124e01b46db8321062e0e2403680731b7a1b1ca53895113ee3f9c3508dc4a04346bc06d806f00da40848fc92d9204a09a481c51f982e205941368ece9fa338b44c980db00de0d4496c8fd1204a3b560b881651da94096037806d20553f464c991af06a2408490e80d11c5a080c303892706423f4450486c720493f4649391af064216c42db8fd1101626d226bd1af124e0c5c19086c909ae2542716c99300de01b492c83511c5a47e292cce0b235e01c4037806d248f0bbcafb817702c253b41348d72804f1814013521da35e249c068807100da24d410581f7248e47e490e8e0b05dd491e493893503ee034410591af00de01b46d79585205248741369056a48701c403795f51f8949066d18f7302ca41e291bd1af00e248dc0b290cf04da43f291bc07100de3e24916c26d1f3148a66a58e8b02ca13a290ec3511325375e93c879f26a913ae039807100da375c2758dcea42f1d042b4520b8dfa4b6a904c6c71291480e45589a8a403052c7c042158c2218ac10a89d8a3f301bc0368ecd1ade056c6ad514b8276452a323c07100da191c6ea51c780e201b413b82691ba9470e49391b98f0228228dbc0b3047546be49387851289267e039806f1f9e3f542b78fd69327249c3c08993133d469e09d9617133b1d041aa49998642052c7dc499381ba036c06880230032009436386c9067247743a982cf0b9a1844222945926d247f41a08721027e091c40f81bf13e9263e1378db692bb1e0c49a4927924e26644ce492781a2249c8d38993131e01c4037806d12ba09448ee85cf04160dec38a49998efa26628d3d1a713311f8620487e093bf180c9f249918c0619624c7c999131e249a167c5cf059d263e4c7877d1339263e4c882cf0b9e277c4c791a98c5a49b24efc991059e173c363899301b6034419c807100de01b44ae814b04a23e9c7cc902106a249ac6b949918efa267449389df0d9226424efd1a713261994308877d133a277c4c794590e063d441d6837312ba052ca9382512c8d469e3be86c71339468e03980710cf21c5ca0c47898cda1e228cfc2771ba946560fd953aa2df1d0472682a50751458e29b87b487431d0c1d095f08d730f04a5586b8a2b71df43bf8b10866f017c19b51538dd61bc418195f09b3b0c046ce51518f0630f28a5c60b0ad53c2e0978e9c9caf12b4468422f9cae08ba73fce7f035e06b47854e7f800606ac73f4ef1811e038272bcef1036206ac72b5143ac4a2d12894c81b29594396258804507d60a4cb1f840e9d833b048d484af233d17a62f484fb2afd43861d1924a802f190c00b4c8199021e1469b495b8efe347a389cfe512b61c4a404c1d7101113b6276843a8e27138c17487250e2534ce36889c2995734cc67b8d0d274a32aa86bcd331a1a333ca608caaa1a711fca3450c589ba12b428892d7014542f607580f51d0142c63be8fa0a1530c8418e8a0ea0f711fc49f50758efa31fa82dd397115e23ac86050598b924126301856aa07f46d42b4503da2aa15cc8a8503587d6313a80fc1551e5940363be8ad49f93463c8c98eb91df24672627c06b09da4a5a1e8c52f189d0f2e1e883cb079a3ee21e8cfcb07a23eea7d6cfad1f921b447e050018efa30127f5c7431c9b15142a1803487072fcc64683af18790de61bc8383145a0df4527438386ea0e0c51a43799422287c1bc8a1289df25842778e4d09623faa2d9c5a90b662bda7fec0890116450a7f2c4e30e4a145a7eec55923dd3ec633587051fed02063bb865b0102196273ec4cd1cf93e868db8d2d1a06169c66e4f8784260bac1474f6ba1c2362c0eb8d6c9ec71be4340829b0dd93d5e0b290a69e6b05948334f0f9e1e07740eb81e320013c3e78781d503be3dda787cf631ead3c367868f8303aa3daa786c1dd03ae403240fc29d103d3c0627e91ae9dfb15140944ef9934a383c1484ef381224fa2775c08726053b5e01e826d1cb9005e26e80f5002e4cea75dc6cb08b647721cec39d1e013ace07293f29d4b) (q (ReplayFast.packedGroup 6 0xeda395c0190e55407600c9378a0330064a3544b9803212e20fac01903e9003600c800ca02f00648d6500380325712009c01900251e4600c87909fef0064b2b4fe78032535a36bc0190dad3f4600c940c9f0f00648014f458032586a4fcc01913f13b2600c94bc92db00644b64ec3803256a2759c0192b710efe00c83be9c5b0064ad54e1f803252ba705c019226537c600c9560826b006409a4de3803255ba6eec0192ad5148e00c85229bb30064ab348c5803223126dbc0192851356600c949e9a9f00649bd479380321e4a504c019259d280e00c924c93fb006495149f780324fea4f8c0191d91270600c89c093db006476149d9803237724eac01926d5272e00c91cc938f00648e740e1803203824dfc019237500d600c8034937300648da49b58e060eb430d49ad917e22da4cfc38926d1171600c87530c5a171470f4993876a3d124c4c019235526068ef86bb0989224631595d3112217d24b9c52b0b4e515a4b7c6650e9a424203bc0770be92576397945c92af00643ab8501200523de0c4882e91cf19ac47347e9855e581c18087748903396c0979096881719e4acd4393a8363d621c8c0ab24960464ac942898312396c4f6839483df07bc9cb40b38dfe02cc16e41efa25222ca0f5c66708fe14b420490d3288223dc43e8391285d06d6296812f2a0e102c0c48667247248d443e8877110207bc0f588af118648bc41687e90d16177c2ed81b504661204308921505120e4a427c0192b5e25b4427495182564d924a4c40908fe1e74a778980853f11fc204879d053e26024a2d1e90e8524e60179510926b02740da492b8e7255fc2f493a2924f1684b1b4917a8c20cfc80e49138dbe1da247ec7572149234e36f877890d31d0c1dac019076920ae00c862b08f602043f347fd8e2e4d323f3c62b0ee51f2e2ff913e8f870f14393c71b0ee91b56a4287390bf63d4c2f8465b8c56196a35fc6330b390e4e3ab84550ee60eb438183930e621b52323c717136d190620c882a851b0e7c0d1421180860adc108809f25a60a322c8c5771df113c600c81392ae513aeaba815089af13c46a744b784e63dba23ec1631f0911e61798eb2881b0fac20643b384860b7a1c5c6fb237d0b3e9179068851714ac31241b7a42e0d5a06ec13b12d21d04b0b40db829613ba068c13b12d21d042b240c3867e093c1d98368813302641ab40718b6e04bc71d406f9e3a358c1368f14804f36fc85990f904ee3742011c12f1da1006600c802300e201bc013407180e200641b991dd12de173c4ae407192e61df44b7406f80de1e0c49a801906e62412037c01906f62512036c8b1013a1f9c0db402786f62522012c66529e5008e3be8019128a0df44b7401981ba009c012877f126a1df406180db01a201c4037806d138e006430185c90b621da44b7814b1f4e36147ea894524864e144954019804e00943be896f0186009c012877f126a1df406e89c708b2008c0ff89b50b5201bc036814b0032561410490291b0a0d444958944803311ac00c4023936a16a40114019804e00943be80dd138e26d42d484590efe24d4061801903fe008e14589128033009c012877d01ba271c4da877f126a25ac4ea80190cba184401189130af625ba011d13912dd00664da80d100de008c00c96150c0e1814489813f016e25bc097814b24490a2e9e48f0a81bb009c012877f126a170c8d44027804e1ffc06e42158296240a06ec02723ba173c49a8783059e1904037896f138e052c2358fd2804f0e1c0614025804e00942e480dc830b0d04752402581ba009c2e189cb137200940c286cb042a21f445c8a0913fa1da437a8949140654a44b942158186034400c8f59025604bc48b87692b261bec8f8418593721694061806f00da008c00c85fb0c92585430389d9288e245c09f8989031204bc6ac9234804f009c06ed3dd126901ce3078768804f009c8d489ca80c716ac9094027804a030c01386110c56276403980630c0e07fc4dc857b12e501ce315861113fa01cc30189d90a5e030c068801903fe1da43308a090a3e26b47d88a030df202e409d959280e701cc4b940998e824ed2039c0db01a21afc48b86030c56276429786110e9a01bc0368019029601cc28f8651141226b405b82091f62280c04c92251a86561204cc0db01a21da41a886f50df20cd42c84073818601cc0368473080a108c4f8866524d226f419e920d1311009e06180dd01b603440378019029225cc013851f016e018c301865b0296267c1ee876907b21de43bb8fe70e72255c9da83510e421b7c2744063922e25cc4dc85ab00de008c00c814b025e04fc76f40278186052448b806f004600644ef89b9027e04bc3fe402594121e0c8d18935140600948d489cb00c61b144f880990cb2277c013409980da01cc2398405135222a491791a91396184431589d90a5e4e944d6841d137216ac9fa4063a346280c5048783126a009436289f10cce118428f89ad0a0e1d5c061807300e2018c20489b90d9e41645eb85290e7a276436087031fee04ec3088917290a1b4c4c440638cce1e0c49a88fd0186018c10a86890ee605243bb9485115222c445589730e06245c1d68989105a21a44698981248a0e5425b872708f211f4171828b0132026c0c2402588d628243c189350b9226e42e189cb0a5616948d18a0311fa036c068807300e2) (ReplayFast.packedGroup 6 0x36d41df53d7842e56c25e8c0eb17a14f260799678801f076c00753c583b65aba12bc26d04ad4f0e37c9652a75b4a54b08529185e64fca40cc4df10313b260ed9620824f5954093436f921e0dba6f8d4ab1d91195e6f892f2816702cc948865694d7291c0fb8a6aa75328b40f98ba89e57017479553a3a2ae56ec0a850f7827643da4f2c66713c9377677b8ddc93cb14ac4f2951aa74316dc2d88c08997f17fc65f49438e820d344a15285a506128484f9284a73746fc63c53998efa4ca2969c74125a6574a9c7c3f7271b0174216538b9382073280ec75720394e163ad93849a9f109420a897b261a37642ac8d4ea70b112429a85bf13894dfe38e9020a6fb1df48d95279a6ba1b3a80ed01d24f14dee33d94dea6f308dc63c537181564a724a1c94304a54dbe2978624a6d70dfc82d4253868649541298de2a6cf1694330821ca1431d5c9fb93cb08aa58e43ba49fd878a27f265fc757089214f48504c4d829632fa1e8c3d118994d76212841524aa26e4aca456b8ac64d742b5536588921d6c29a87a51e994d7629c9254a6b74d84b2641cf83fe181cac98119039d4d6652c8f5914c133862e493470fe9150e91c8ce0882719ec22184130a8658329abc23f21214d563bf8be2a5bf04ec06e9617048a4b7a41cc7f518c9131e2e4860b027620e4068905903fe564c26387692cd24c129a9c62b0e5714044db871f0e554d3673a964aa6930dfc9a4534b8b86496295cc5c325714d261c28aaca57318b47638e7525711fd61bf87f4a68f05448ab853b27694b6629a85bf0eb6112497d87a506a918a62e48bd7211e14dc31492d9082a12823fdc5bf0ff54cce2e19332a68b4aec99dc03109414cde547831d158d46ce8d98ad506fa2ec2999c62d276e0f6432f532faaa61d0a8d5c20123554cae3c28ac6a65316c42db8cc0a64f1d5c415525d87821152850c6332b9e4282843c77d24b939d628e8e751d8d41feade83e2a0fb14742928ec32b7e26fa7bac4490eb63dd227ac4f52b3d3dd6ae7965a9e0f547c2a64ec7a76e23ec96a4e758a4a11249db862d25aa170c763859a8e931d243a58bd28b23421c8418e7520fa41fc2c88f7495c3109402d856a814f090405382de953719ac53a48338cd620ca50dca1b153602745704e659e0e584c7328ff8a64719ac990c47f24114c7e3198444979f1d1c5e7531d873a4c4e84f8354a623182c981530f8276469c1aa930d884a10546f153038eb611242df85350f4a202a980c53d205a519297fc0310a7e271297ec3b70f494bee3a0834513894bce1a983590272378a978c4f11bc60d52389c0f70e254b961628356a5c7016c01a52e186a60d54162948aa1230d0c8484a2f8efe28ba904c33f24112f3e3a4874b179d4b4604e92d094db1dfc5364ddb8bf6376a94bd29705b1376e39b8ddaa5bf08fc4dc52d9a50640ea96bc6ff11ad4b4e315839d0eed03fe07f9450a5a304bc00152cf8f022b52965d24b258f18ac22252bd8df63bb2409c5411395131e40984c72b254ae671c865e9bb71cf43158ddb0fcd4adeb4993c50ee54ad6a8180cd25671c6424f52afaab604fa955ca131562062456545b98b6e16e4665520f8232483a1d9c6fd076516ce06980df0a4d16b62d985ac911b4c544468526a54707c45245297a8a20b6a65dc5b10b6e32ea94ac5b70b6232f2946c5fb0ed14a260198021048d4a169c484fb250714dc2fe8cb9997204642fb527993721d0a93ac1fb039949b629b87428b5b2b9c2d68aeaa4d7150c2a284a1033e17d292ac13d24a949967e9815d1be940a64df902901c1498e08c81a4a4bf1dfc692525d8efe29c292dc5b90b6233c292cc62d0101495609b8034905717ec415524d8efa1e0463f5245937e2622921c2e7006d48de3be895aa03314fc80c4e25823204fa4c9c341044227d40cb89928b7b16f47124edb846607ba41cc13b214a4ed2203c4071db505260ff847710720522846cfe11bf605748465225867e0e5e1438396a43b184c4de52178c721112723c09d06fe052c7235209850e501a1cbc47f0a5e06241cb85dea3f313a40b28d4aa3e30624a9051cfac121dd28e6c3c12796061430187690daa0b1c16583e311f23fba45ec8a9117a54b28e3c6f711ad22563088894810302043b951c3875a11528ddc757203a1d0a8dcc34b202d46d62b481b70a7614e4120823d006946be7798774a35b18dc07051abab7e03828c2c60b2076159429d916ea2f3391c7c582b71f5d44a66c89128a2ef0f6c7214eada12656d484e4eab89de135c0b191791d5a12b42558eaa9d5b45dc2588eac9aa71c6c38044d789ae35466a984ab096235428bcceaf230a12bc8bc51a9a0623b0a8d1c7210ef113e63ac863709f145be92581d0a2671c6c0705129889a492a869c33905ad3d2e7a580e113824d2c4c445238a46262285cd5f720f142ce3a9808128b1429609d874129ed425e295896ea123007c1ab503f83420d841628feea0730f04a449484a053080433043498c4e06841a494868dab18ac36a49898c0e262205dc0fd0175006600c916ea04b006481f4ef380323bca778c0191de1408600c95ae9fd700647f54e4d8032393235cc0190d71020600c8080919700644654e438032390a093c019024d20e600c88388f9300643e444f3803213ca12ac01904a90bfe00c82fe86df00641b743b78032))) (q (ReplayFast.packedGroup 6 0x340c5c78bf3029645e2129c55f0832094a8f0c6fb11ad47361ab87410acd245606f80d523fe24528d5c78316d9469639f84029e5749541aa4edb82962c02769c14b17d139d6661814b178d348e572847f161133be18d8eda99a722d443b4c8982962f92641ca5b19a230545e38cc70cce1d44aa389bc91cf0cfc4734c6b9982304c8348cc48e631dc4b1b43a7842a0e9a2ccc1090a4d0d9e1a9835500b6478210ac215140a0d9c31485990e61318e224875b25f6167c1a983550a82522a2ccd2d50c5a4edc73a85990cbe150495d8be1aa3a3aca314c2151a020d9c5418d3f140a2fc40a58629163e2f842d585af19b634ac3019347086232cc62b8d3b04a21b2c4cd8f31171a04f418d809d017a39049e98e4498af140483e866107b246aa5f0c21506ce2c7c6808bf102962a0c69f8be119b61cc49a3843118ae34ec1288fa727a61b2c7e2899b06362e3262bca052222180c5f887510d8a1d5c99387010102345c8e686112462062461d4be18296281409789092272220430887d302fa07a40f98d2b17c2197c28e85251d861de41f18b0f85fa1c82314cd0117e2052c9d18fd50b5616bc66d8d2b0c520d049b4949b0daa23e49064629950630ec3148d1703124c4c7b049078eae140483e84f31d6619821b3c2151a7e0d9c2e18bf686cf08545418b1f17e22c3c1b34731842a311a1b3cd010ea2052c2d28cdb0ba204bc484913910fa21dc4408611117220943e9817d03d22f8469d825106da0d9c39883ad120e549a5f0ca0520fa497422a896b18760eb45f04b0f8b92311a10ac38723ba0e1c3ff93a30b9e1b1c3a989f906e213cc1e18265161e2fbc67f8d39042a2c72587d3a306e213cc1e18265161d2f0e5e18aef04a2334a623cd3f17ef1e0c6954be18512345a5d7c80510512c3e3c18be11a462c3c10a8cee96a33b4c1218a4b9e560d624cbcfd91fa61c947dc480d84a21c521d3cc8b234a2d442d28c89132e292c3638c83175e1d3c6238c570c061b242e08c7d18c654fc9a3866515a609443a9882b010218bc63586110a5e26f45fb83a7137e09948e787210cc23e944068fab0e4a3e62623c6c70b564ae46314b51a7fe292c36385cf19062d4462386c918fa50c462b94410b83180c2e7853510161d542e084510f4951066418baf15a60944a9f93471f4e3f5428282650ec250e61828774a86304bca17c6651c752d462e78baf0d8e320c64489970c0a268c26d8e391412477c569826529f22d42894c53b2251264653c81891a1917de29b899107e617daa15c41d062150a6620840918a13b1625584b11d894c7e952931e98bb16a462e5425845209f2a06c08d019e035c19c82da8cb717ec32d46bf8a7a1d6435f53d58b522572183d239245604ac2028306a62715f498948418ebe239433388412a354c7e3ac931ea64319ac2969320a6f354a46394fd18d063f42909c37d12b931761218c5c9e4f3c9c3bc4c5d98ba484a6ecd591036e10ac6ec5353885e11ca9a6c243121e3b4c1a98417084e378a8fac75725a61d0a62ece9d080a04ac8fa819487a331741e8524d847a0952924c66724d147d639f8ff0a14b0d1c14c908f86c20ea204cd05926ba08f404c5075921e090c0f38ff10e7e0d0c3c9819484a7094c1aa49918a6e55e49c444318c0606648479249083a147c29c89910cc210c48fa84d09337090c2119352816702cc4cd87810b6e59024cdc78113354036305813b214a15924cdc0b30b621d743be937918c920e602d9390816702cca15433788360cda059d3f30efa02ca399cde306a513de0f98b4a81671e044cd80b30e960dfc3af88e3104a239443c8a4d0efe31dc41c8c591e1604bc72d854f18ca31b429487330eb213dc96a862d10564b4ca0686bd8d7a168a41cc75d0712180c2e493d5268e20e2670c1f12771266e3c0899a996f0c5c5b9499baa1202cc65b877d06661d741c4899b0cae00cc0188ce113364fa2670cad506fe1d741c48c6502a2052c41c8fb908e21b146bc826304e23e6a65bd50901661bf4a5345bd86362d1a20dd1a71dee106c32b40b3a49a1e043be85bd0e960dfc3af88e50166542443c8c5913362934a128f0b0c0a4d3463245bd8efa54243a5837f0ebe239445589a9080a1e042de875d0712338463240b38f0241d43a5837f0ebe2394455939704521d741c48cb7201a08cc3be875f11ca22ac4d48405272e08a433388bf284a02cc5a9542785ba50c416f542598b2257462454238836378aa0dc33f0f1950360a092f5292e0daaa03d2532bc64fda19bccb702760cdc8d353fb8efa2f9a9f9c7810efa2ec29f5c12f15014886910943c89ef1d743be8c79149a508c96a8ec71cb613dc71c896b18d94f9639d92faa5734f9495c53e98c0e4c3a9f2c0d91d8d110639d92fb0882378a9e2c9b905323a629dcca4d03ee29c29a9c97b06de065439f80ca94d729ac0f8943918e1094e3a08252a69711ec9a9530f8eb24d2a4c9cdb5132549663ac9258a3530f048d449818c1a26027f2c0f71fc94b7e27093c4903303d440c4ec981ea3b226eecddd25bd4b4e39d92d2a5bf3bdc96f4fe99dee4c3a7eec6011fd1034630580d087eb0fd47ee4d998eb236626cec1092771238601888e087370e6c6ce414580ce05129eec39f2c710ec63a783b0929b01944a6418780d6061a73dc2e91cf53fde0468ff6877f) (q (ReplayFast.packedGroup 6 0x56e66908d2b199a52fca2b55b5878e473aad1c151043a568aad8c31108ca40eaad7d2cb2ba556b629692faab57199497d55a99a42343c67c888717d150cea198c8c8e4f0a9c3ed8726a2ff45fc3bc55a38ba25612acfc3012b371bb4377867f093d56663c28c4aab0700d41db81170b3954461a08fef13ea06fc133550f8e321baa9e1d3c300aa099a959c0d52a213dce37c82d90de21bb401092b29dff543c77f8da302ae3dca728c55b0ed135566aa8e5102ae000a214c4290cb95606abc92b50fb60a9c38d87789e2739c4789513787ee44daabec7410e76454c96995ef088955e63b595cb0dd555de02a813eaae714bcab94f2b9c9a3caaabac5e30ee527263ed87788a873a742a145b18b622722a8bd51724a905ce6578cfb02e63352496c6391259289e0fb8a268d4b1994352438d8e720e34ae955738312177aab7c7170eae139c3ba556d8a6e17f409d8cb8aad714d41a68137027a0ed4a1e55699826550c2a7541d8efa2faa469c8d30745401e0f881b2944f07c451345b78b6e14b4803530d86c251e297dc409283a51827bbd619027d369e6d3817702c235ea6d3cda702ca3dda6afc73b08924bea0dbd30d036d1d6e3ad85bf08924bec6af525b8efa496aab3cdd909ae55860ab84eeaaa7308c60a857b1839553620a9254aa934ca4a524d4b89d2055c6a55545987a2a145f98cdd05123462aa1ca39025e304aa9fc58120960ae485c54f982d23cfa781c5250cc129be5378f0302d6057c76c4f039e0605647bb542384061982489c13d29f110ae215942283830e941d181c112251a8e33286a32a7744ec34551a58e82469217cc67f05f21252a9ac52b2c8554b616e81c90ed1548637382ac9e57127420149878a1a261a757cccd19ba143464842d9aca20b62705c6b50dea382c8a9456586aa1cfc39d87410aca3abc3b38f2b22a551262fd9448a9f326e493c508b97e6052c6814fdfa2e23f7c0af908aa63b0d046f182f929f138f652d8c1516d632446638e75013a062471e44f58d2245142048cae891b408427a848d09a112662799021263a1262a79c70100e5126631a8498a6d7546c24dc77d28961dfc5f1936b1a3d064e33f8033204253cc38c849b032553ce35c84f320421f6ca79551ba8ea54363c18cf318522f946908d071a4e0cfca865475a8ea34b42d78d02aa2f127494154f38e32126ca795511889611caa86c52f12dd5426a8084729c8f1df46b290870efe2f8c5c08e47194950de3ac8719286d541e31993871c9a596c24e86e31bc650f25bdc9dd16f553e639f84951bc53c1e7838b68a9ef296c6638c1519221b4c66154bd99ba2a1468c9235187951469d694bc9d1b33745f98e8d150938a652b8c91193a38a4603468f99ba34643478d36a7675144755814b192d125624a93b2a9e719fc379493d808a24f2a77ccd70b6a349aa75cccf24723432a6bc40919b952f6689923919ad52be2238679251552b65428cdd1a3230f44ee8d2ca93f1e0c6835475950a340c5f98c3d1a5a47c468c547185ae0b7c37c96aca5e30fec2cf4f41a5e608f412092f090671c14419439b8df20e6a26ac4d51e8142d6a38827904e642d2a38cdc104d6374a968c77d1539445e9759116a51f04cc09c834d217b1b5c3a1502795e62a7c9688ae4a03328743be8a1e9a8b51c46a24d239a462c7a7a1c8791cb508466cd8dfb1c2635546ef8dc31b5e42f40d682108da31b447a14f47a09609b48134f439ad6366c6ea8ddf1aaa4a3c6fd4813a87a537c4094f418cf2502c80c80349bb33d1c7a18f409abf19e4a3a4d5d9aba09a46af47318eb61cc42d144b588fe12d20fac1f51bb152662b187670d31094e77b8253234d160672885811d01525e11282a527ed522e0fd8208a9132ef464b814b28a14a4613692909db73b6c557507f9d8641faa41c6f30e0151c6117826d1cc951ae3be8b18a6271d0429c925506ad3cae989809307e63caaa34cbe528cb1e0c5f9545dabc61414a81502f86360624817545b89a23aac5de545189de295c6038b61193a3d7614381891eb932ce7558cb2a59b36d400243bf85520ab406980df077d4b0696692c09a932df45978b4117062dd48f88a2a88fb11f46a48d4688fb09e4139847ca89b36d41b8439b87be0f9c195839b05ad3e163be93489e57378c7954eaf933a159a720ce41221605947cd4e4182f6058c7d340e5ad2e1ee40728eae856f3e147cb82b71c8149fe46783b2a33f041cacc43ff87fe1ac285bc2511cc9097e12f927f07c5229685b88a51b8609c486750b7a1fa467c85b541580ba4aba18fd31904e20c7a98ccf2302ae3e9a8ead1d52631126624c85f8a28f016c8fb8743119619d4123435faafa0d7c13782731bd90d7e6ea827b21f90d6e8a3835b282a3f521adc35f06b63f828a3d14722292fbe5408bef19b230e41448d14a8971df43bf8d28a4a71df458e5251a4a2494c1ef54478062008409f544591ca21e42aa9434a883034c10253ff8efa2eea993cb2121cb1e0c58950ab8586532a6e3cb8f16b71e0c5c14b33a2ee0822511cb3316b6288c91a8b569b8b09ec13c8273215535261358dc7056e35226a3cdbd1b8a351c6d98dc11b761a84872496592ca4e5a70dc0d926fe26dc27f96368da3377c70d86d11c194c4e02e805f06b14ae66da8082a4630274722517996022abc06d8ae48833) (ReplayFast.packedGroup 6 0x1da40cf8efd2a26100c3bc83d929f63d54b0f96218f0655645c144038eda286c99291ff07c5067e77f8035080610fc22f819eac3f5804aa15569ac0e546e3c1908a9dc308745e7875f11ca21e4a1a90871e16359250dc7210eda2c3c368d44107c5067e10e85d10712568c6aa83dd07b251040cf87210da23b8418f8a1a819b0d5c11f90250dea1c6c3b492a9019a12742f389cb02a63bf2a5ec69525194ace542902f8f0629ca5d3cba7194d3bfe00d80cf27820dc410191e507123692743ceff1a5531aeaeb8cda975f4d8c02b92b3016920ce3359208825304a41aa8357045220cc5d794ad2a1a0d541b9838906ae08a409488331e622ebc635821d1a9240bc7434c6ba95a08746358d48a05f0d541c486fb0ed2107c1ab94ad0ba20334a8195df097611cc9b0935f07c6054c3b881a3205d3a1e10e8d49295a08a430787690dea31ae10a87832ab12ebe10e83730efa2f3c3af88e5210e21e48f8888f10f2396c6358cca90671b2c094835507120f241ab93cd04520dcc1c59455175e054ca0d83a72b8a068c1cb80231c7a25e474385ab1f6e4eb4531883318391cb604e8cb0872f1cb41cb874d0e9e2f52011c023198d506ea0d877d2a91506e5e7875f11ca238c43c888f104a1df49b59027a3e23b2c72d8a8108fe2952765ccd908fe323a5d7c12906aa0dcc1c4838b06ae515411f93cd204a1c6c95492b5019a00c423a89e302a206943a28baf1f6e2efcaa493ad0efa38f42d580231602298c64b8c1d1cb309440c4809d1cb12ebea2a93cd0452506c71e8979004630f4542908b031204bc76549799c7a008c4bc8b2f17162d045158b75153e09440a581891eb525e64bc8a1f14c628ec53f8a3506360cfc128814b04fa2ebc1b64979a04e04bc72d831b000621f404e8805196225e45de402396122f6c6898ce914d209440a58022a8372f3c3af88e511c621e444788250efa4dae5e791f126d6330472d8a60a6d714bcab485df03122874519941b14f947c66738cc51e16299a812c6f52a064aa495887db01a61de48e983e29dff30ec6808bf1150647c468b4129a04a0d541c48d5306ae08a409491e1033216949b5412986aa0e246a9835704520dcc094951b24b652f2094c355071240940a98d5306ae08a41b9823f048a108c4dc81a30ace16949de8d4928ea0854aac8129063655ca094c23f048a26e40948423047e09144dc856713961b5c238845b0806128c99291ff1dfd55ce5848b01155e287c8f88ac2aab32c4c6938c29063603229decbcf0ebe2394447877d0efe421ca258d65194a34146138189277940961ab83550712354c11490252ab2496ca8d555986e652f4a8d54d187b218e43bb54bd979e1df43af88e50efe22ac5888d1f1a4a3fec5c0502586ae0d541c491c728aa354c79893cd06e61bd4093867308464ad406695030e86159c01884752bbe1dac3a285a502a20694812947526561e0c5898be51a4e42dc539532ba8ea35248cf902f8f062c4c6798c291a0e40bc53950258ebe2394447877d0efe421c6b28d052ae6309a798c8df2551354e30191111e6256542e494d10e72020431790290786354c3ba4bfb847e0914211902492fb4cac578428981665564a5e946f0f0a0a245d98c8717f6322c56b8745067e09444be561b999a102465346bd8eae4b5431686bcaabf25ec9c2491daabe1e148458b8f123a34fa384cbf31a0634fc66e8707067e14ac3a886670e1124463ab92c70513054c15581a3297a0a244888e1c85133edc14449118f0a293c5d98c6718de322c0c48910ac271c5cb1e94e5052e0f1ab08c757258d07ae64081eb0f0a30f45f98d03294a34fca5bccdd29ae0cfc62dc751296d07ae5d98c4b18ce2fec6378c8b129e316c3a881eaa8f73d9c6a78310a85714dca158f6728f64952636ca4d18da277463b560f83121202b06c29d211d582e29e943cac0f322467953cb86c24f2ab02c51f1971425e693909719e558065c7908b1a7e0a1c7d955f5a26e1a62af6ca7f19fa344c8348d269c3b38745fd4707950a30f41c18bf30e0e3462419c33f031220caaf4d46f0aa552f66468a85294a07c4a5e539b8dfe4e6aa68c9d1086138863158e2085132cbc5a08a2b16d62d545be83af051149ae9338720997349ac4b546f387521bcc1d145659972534484f85f285ab0b542b24397872e30daaeecc3714fe33f46898bed196248945c554d7a9ae32d2ae8d5d10f0a1e1c68f55db995a34d46188a7b17d2343c5c3922519f10e5e53f8cfd1a2632c41cb8b8aabaf335c33594f69e573cac01a55d198e21e0c63f528399fa335c2d38d26940b1bc4375871b2551261694289e3250525665028919131625644d7898513b55736ae887852b8950fea1f9300ab7738c463c55af986e301c60a8c31286228ea910c541244155ee204874f0cca55ea782d2f50889398e7318f0500054cee30087d703360ea4ae682991fd549ae31581b92b7611121e8cb551766321c6258bfb07a231bc645874f264540b6315902d0e821cecad749018cca14ac48046f3873e1db43794887994e2ef464b8887193917c631585fb1c7249ac44885f12676067aae8cb55149e2ecc6258c6717f631bc9128c8a9da73b4c67c55cf8f0a321aae2cd3f196a2fcc6818b8f150a34649128c3cab7b1c1436955bb8e72574a8e2c9bf26cd0aae8e282ab0ee9)))) (q (q (ReplayFast.packedGroup 6 0x4a434c82ad0df606940fa821f02a2174410e8e9321ca0a249b180bb11490a263c182b6843f38841ac83731dc107d60d280cd068a04741a180050f261cfc34c86fb02520ab434287410e7656dc0fa949922ae0d34b16847108b611ac279891507861c841449327057e42d423e821e857f085472a841885131cb48ad41a5819a0d1408e8343000a1e4c39f86990df604a43a0873b2b6e0cf496986cf02a206941b9834d0512085477e95c500460e5caee95470e0a19acaeb87c11e063a2443f8d3b04a22efc72d41a5819a0d14094811d000a054496981a50e820d0c3c986cf0e7e1a6437d873b2b6e0d64095962d288e0afa144c3732835047608e8211871631e208ec11d18f104a61a283430e7e1cec3a086b5084e382a08ec0cd068a4b4c08e834f025202cc4ac89cb0512180cac84129823a5154066834f06960d1496981a50e821cecadb86f522221da41ba877d0f02179c52691b30ca6120a08ec0cd02524b4c08e828882531cfc37a957d0d6904761a18741023a02cc4ac9278823b595421586b4819b084409492e1064a04a40668211094a0d4c114811d02564af4798838d11ce0b3c7d096210b4d0b3ea1a8c4728de58842a78d191a5a30f46818a85059e21da473cbcf0efe1df4a2594352c9e2a0c6138d252a3e239a1c6c673071a23dcaad4325825208449708129023a129410880cd06a64b0402d822924a238f45fb89c92b160c9499345a79a0234ac2d38cda864b2e9c6239621171e30f469e8bf3064a2a125fbc60f0ed21bd4ae2889117ed38f6094811d019a38860958bcf1c422236446915a9c4342c4659c75f11ca21e4541cd651d3a50d24e4c353047e001433986f51fd61da450288f70bc654844e4488d86fa593a094c1290daf478436541298d962a0c252811d0422245444680cd06a6321c0949157026e4b0402d8005047e1b5c21189b9228e23dc84f8cb30d2a51ca659c4a319664ecca2d4c87a5ba5932541c4a504220474066915706a64b0472345f5a2b60e142fa48f78dea540c3b683df233e0f822f8c0b317e2322c47b8a82894b047463c438dacaa0be44e58e32833f196c1c6882a823b1b2c10880cd033e00141a9805b047e244c712813f094a0474ae944a5819a498c0cf800504220d4c11f891325820e2c928812b22ae511c2f882bf894a197477e95c518960e5c15f8e3c989708541bd87ee81930324aee465d9f0a506a2f8c6730dea40945028f0125690de61d78b3486eb0bfc1ba8e9516a90dd617f83330be20de470e837518962ecc6438e5918dd0dd63c2837517e517c62f88c4b149e2ecca298c868be30c5c3c28ea1196a027454242ff85fe2c820cfc38b21d6067c31585fb0be23884235865ca1d71bd494686f50ce60844066835300b628148889447255e4ad4abc90eb22fd0ade5c18be51a4e581c15b53d3ab52343c618818914f54ef61ec91ff29cd4ae6ab98b12a15f4c941eb8b0f29d10c169e98265060a1b427cbd0c7215e09c46dd4f559eb257a42048c96842308443654f03965e2e2c5a08625116e54a2419cb15163a2bc44f28afe8acb1df4a754403a5ba3c0c8f24211819a15941c48403003e098c10e85d106a2455c1b98833055a3b8410a8e93213e084495e8d490f062f946938c291626581c12882871f2d3a4eb008c3c8423455c2e8821d2c5a4c9c00f826316b63a2c1ee932507ae4b1498a82109067007c131821d0ba20d448ab812b0d6a0174234841f08c23894b168833264e3d541ee83d72b1a08467a3821090671ad4202821d06e651148604403819a0d441c492b90aca455c1b9897b027a478421186d72c5a1ad44198215264e2244942926d0066100c13182ad1caa34f45f98b8f21160ada72acb5b0f06349caac96070e0a3952448d5c52bba19ac38286d3974e1e0c5398cf318521b4c6834833ac5a0d448ab837322b617d4942803304c60ab4396c77d0efe35945c08be31a4a052c15bc251056d17d692d93bc8acb03341a8838b071250e4a7d801f04c6511cb16915706e604ac84f8565094a506c10a95c5072e38f477e82bf857e34ec51542bf857e2e2c5a08b7516fa2d8433595bc857f51bc18d8e93050e0afc43e890928a22f544568832857f1fdc46182bf29621cb22b2c62b0bf6159444885f50e7213f43f354fb803e511c1c586730dea1ad49469581282950e695c835112f604f4888891308461b5c37a86cf0e720aac1138265289e50e29f9c5a717c93bf677e8a9ea44b42a450945ad8b5a2c4c58085a715e5487e18e8a88a1ab0c8418d8b3095af2e0c5f28d2715ae329a7aac6b508ca11a44524eff8cca487277ecb09163e287c5808aaf1586489457248f791ee30ea69dca6914ae298c51d8a7f146a2a0caa3847f0e9a20ca47bcd1711ee34ea749cc371742308c6038c3b04a211fc04e90f901763a4a74acb2f17162d0451588f716f93a3e2d38a6295af094404e8e8e8bcf1df4a8a878127e6487c56a8a4d1892321404e82511d290bfe3c28ad6833f02ccae640cd819a0d52094d2a925620f0c36840cd8d960e241ab8eff02524af4ad894bd0ba203340cf821d06e63b8410a9455048a08fc11486930d2a3fac3b484030bce178c3bc83d91cd65884542419fa1aa3bfc094838906ae56c417f94bd0ba20874066815306e64af477082152b165154122823f279a08a434986951fd6) (q (ReplayFast.packedGroup 6 0x179e33586250efa239499490c08b4f1df45784555983a30ec6188c29182a25cc603448398f20afc05a80612382120c969862b0bf60e241a9835504823dda241c0b303ea51b424185f10b4e19ac2aa8bd5174216b651a8bf3177a56f45ed45559c3a0cfc2aa45a7ab9e34f22aac2510cd63a24463870510621c1a2a6c38916a1120e05982fe88fb349c3c18d3c874f0dec1d3429b84c64f34b14428b937e1982073cabb24262ffa05ac0610df202d494682bf01ce0a2c0fa829b08fa120c2a68543178d153637c928d12a6123619f8fa1286a1e0c5d38d2719e61024a9a4483a886334223ec29b051607d403086f9016a4a3415f80e728d21be49468953084f0cfca1a8419084e009669e8d0329ae0092213c783174e349c4808cf288335314690429b80c21be405a928d09020a2e15f8061016a1be494694ff00c202d437c928d2c9e018405a86f9251a11f414d8bcf00c20afc05a86f9251a039c20c895302e71d7c47288790efa48dc3978173192a199414544198df24a34a1a429b80c21be405a928d0621039e37c890f048619cca2e80e70d6a1014213934d082e118423282d906e609546f1829b02563fac3a2821d0832120c246855510ee220441287d30a9a287c5398a7f146a2a1491d8a568a9b51a419f854d0f06422c0f9817c8a9b2c4c6938cf31912503a246ccd7178e3abc8928af2890730dc5618ba1185230f491d8c06883308749a68373196502d615f8061016a01cc20c848127a6120c25285ad091a3a3c539448d8906150c7d081f528da123445b94cd0f06349c679866504a226f42b786a68a874fcc5ea44a58902120ca3684a506e64acca3481f5067e150c69390970cca08a43c7895106b11296959848d104e22dca3481f5299a12942a1c5430f06340a2a1c1f5299a062430989bd29b61994343950d1a79129619f8b131a4e33cc12886650d4e0db42bb89bc891b07d444795ed0cca18945ea8bdb20d22f92241c1f528da335c6668a5b178e330c77f8cc6890345446144419857e02d4a7f8061057e02d40398419246e2234215447d86fa456a215cbcf0ebe2394a1a842b14da199423e8625145d11f6296852b14b910ae5e7875f11ca223c3be951f085618945f18bd920d22f4a215c66524bd01ce37c80e700e5106605a83118efa087e3bf8c26822b1df460940e7848638ca05ac2bf13a20c4405a821f056e026e04d80c9978e2fb451a8bbd177e50c204dc1f528da0cfc04d93ad0cca1e3c934887707ce152c7aa409b867e07d4a3683e701ce03241bd809a81cf327452b8cb12806396a04dc33f08121cbc934854d104e199433488772baa030c53f8cfd1a2648bc0c4812f227212040a592351e12045430e809b01ce025a1f3c1f519ae330c5798e750a2a09441bd879b06d90ade0fa8cd1162e29ec6988cf917d2094419f890906f63b4c43b882506d9087e60e8c150b5656ba05ac31113a20afc5e782b7016a087c5df8f85072f0a244ae93fe85131df45e2421fa732087c1be828906eb1df457142898efa2bc457f87e11631087e19f875f11ca21e410f877d02e6547ca9e421f8efa21e40b98cc50512330205ad3fb056e57fc1be8cbb043e2f3c3af88e3104a239443c833f019a02d472d8a750f1a297a15bc9d106ea0c9415b8b95172e2e6c3f08b92856f2f3c4e8839706fa0cf49d082b6864b2ad455f8ab70fc22aca15bc3250ebe239415b852d12ba23643328c00856f303c15b8c08872f27449d0839706e60df41a98ab515722acc11494fc872f4e845e789d1071b1d7c3be88e518261cbc60243758efa30ba192cc0b182e4f545fe431180c2274415f86f9121e090c33986b51ee60a6c1888427269a105c230846504aa5054abc865f07ba49fa188c2430d6a243c18883450f250c46121957085ab2224a6c42cf8f0630a215fc06113361b2a15bc52f2a790a26332936e843f1df468641f583ea2f543a68bec83eb1d3c3a88cfc836f2f943a78d26834b14ac924419386861cec3ee85fd2a2e06da08ecb6913ca2dca066c77d199d03265728b1b15e650c450f40bb8a8602ec296878f1cb62a6c53b40bb825e299205acaed1606396c50b40618d9603341a283430e760474002879301760d2c12289cb09e60f0c030838b257a4c7449680d5016a1232030c11d019a001405d834513960d3c1a18793019216947298060819306940648193017603341a7811d000a0d141a1879303ea018606481930176033408e873b000a0d2c2798d6107860d144e5834f06861e4c2e889150e421dcc31c86950ed2178c8d2845f00c107d618888911d0d069608e80cd000a0d141a1879301760d3c0c980c9034a3e1477041a5862217d2064c193019a047439d800501760d2c6b0834f068a0d0c3c987412b6e4b4c36781a51dfa571462580c92bba16945df8fb700c20dec128831b26be43ca064c1a503260334969811d000a571477e8741068a0d0c3c986cf0176515439d834b09e60e746b0834f045256dc0118c4b2a8e0e5caee866b12f20dec7818ba1063603220d2c11d000a03343a0834506861e4c36792d30cba064e05d9455019a0d2c1a7811d0e76001427993d7073a35841a289cb0e7e1bd450281932a061da4aef849d0ee2069430782d50b4a11c4723932b1b49069610083e726be369205dc0cd068a04741a180050f261d0439d95b70e7e) (ReplayFast.packedGroup 6 0x6642d040778c06444437c80b30b92026c04191110df202cc2e481530c06026c03b811d0efa16c208ed1110df202cc30185c90136006c06791e501ae00ac93e835f05a20d4c3a0873f0d9e1144230941913be1dc43be835b12e101de49087f5126101c603b811d043a01dc12f811d054200943ab80710d8a4c9c15583c90ba21064192830102a63a4a180c1ef16b50a8603b811d04be0094362944b043a1df43a493490efe50d46b28d1f0a56210208ec0250eae01c412f82ab000a01dc83e815305f6068c08e82a10602312c21380050a023acc1d682fb0eae10c42d28bbf0cbe232430895db1c520e9c2d5829f19d110c61d6946d2a8a10c44db861106d20e9c2418a2b19de28ea241d457025e153c43e88af272e08cc4aa8b7d036a2d02218c501235251b43818771121a576c33394f728ae301c215ca57135606d464e4427804a01c4002907d05f6047412f87570556054c0d1830118960a8403b946d0a025394adf84550e061844070820107c603f4b3d8369074e10ac21385a51f6e232411989650b5622b2213d45727ea10142688426885711d4253963312ca4a24a238a01046635145154427894652221d3cc8319850da66688a7b17d244e467c4301953e2c7c5618a1f1db63d7458442fb8c5625ac1008956823b00943ab82a105f61dd41d6825f00ee0da43be874926924ca45f7875f11ca238c455887906020e9c9cb823302390e9e6868e5b199d0da612f80770efa11649a4932917de2bc458a85f110810bee12f82a100e2009403b8703000a41f428082fb075a1dc475991a90cbe24342d28f85218223943be8879111e22fc5f78305204e3c62182cc2f1322435a17dc71f0eae068c002907d0a021154279837301c208041f180fd2cf61df43a493290ebe239447188ab10f2223c41983010d66141417d88c908ca13442539289288e3512180ca5914f229844f28a8085f718443808cab0ed21924239840513423c1a150c6c50049097e038800500ee00943ab86790e2e191c3ba83c30192064c31c82fb0ba208740a9825f134e17a4b1587432c6e117c18082a1264d0c06002915b05430a841eb8b3285430d7c1a588a484bf0a9c954909083271c5c33c819281931d5c38b87750c8e19e400285011d6618ac05d80330886097ca0c407180e231e205dc6790eae350439382a12be200bc2a3407180ee009403880b3122101de0648077004a02ec18083c9000a1b1415f93d328ea0adc18281ef064b0e9c5f843059f5235220f7c233063607bc1674301817631e215bcb13160216bc95c40bb804a180c05d80250eae01dc06492c72b9a09262e4843082e72d54645831b050e44b203bc02500ee05ca064c02501920adc05980050d8a1d5c15f83010e061dcc3ba83ad0c72245422383732c9e496c3a580b306021c0c91b800500c2239447188ab104a0c4419f836904921b04331873f0cfa19ec34592552a710c06b27925b0e9648dc03088e5117e0c443bf877d28964e9c5c042bf8eae1f74a39947b2ada1c0409e84931bc650aa15bc025019205ce3ab86790e2e3844362877302e618e40c9c44709f61ef4a0c4173832649b2064c60300ee02cc05dc005016b172404dcc57120d01de03887171c225394301850120fa3acc9f040718eae1c5c3f394e50cf255bc1e386c10602110ca574061911a1d7a012c2bf00c202ec012830500e22f1c5ea8bed17ca150c5f48597094a254c5de407180c20afc05d8025060a120405a8c4703ea01c419f80770dfe3bb4a3693d3094a3e8433392830e0a24ea03bc1f5083212342134025817607d405a807109060afc03091c1189605cc19282b7013618ac2fd807708ea032419f8025294a0dfc9d64025885600941bf8cfd273e2212215ccd719ba0dfe49b89ad2a510c960b981f50dfa090c9a69357251a0dccace946d012a0c941bf8bbf065a4eb21bfc1f506fe19ac19685ad17a90dfe53f960f1a250cb619f82510cd63a243128705104e422c1b6432599ae33743828c6a82e730dc5d08a3b183a305461e952919a6242205dc325057e53fc192964f057e01c405a8325060a01841889435179e0df419f81730ebe1bfc77688e511c610ac43c80ba860b01c424182bf016a018437e8243269a24bc2e8821d060a4d5cace9363114a0cb419783d71cfa17848e743258d96018405a82bf00e20c948e08bcf0dfa090c9a6928d06e60dfc2d3861d177e1d7c472887918ba0c1c5e4461d8c3a4eb4485852d0bcd187612186fd0ebe23944758879117231741838ce32a52339a2d3d3990efa2f3c3af88e3104a23944478879198a3b2c9b5437f84861bf45e792610fde1d7c19f88e511c621e4412837f060e3174672437f978631341b64325a3824e845e7832506fe04542d385f58efa2e7a2d3c37d0ebe239447588b90b4e30ac3978c008b4f19aca949543180a38ec617437f982230b46018c330fc23062192cbcf0dfa090c9a6928d06e61d7c47288eb10f222e4192837f18ba0c1c60b437f98262e54a948c0e864b304462e8c1880e30afc05a807103ea2c7c58d8aaf15862c045798a1f0cd60cfc295878f10ee2422038d15b2bfa01848e080b5057e494c5e785f5064a57fc33385a706fe28640388ade86ff0dfc295877d15fd0dfe1bf85e6864b0c9455e45f5a4a61bf49a6928d06e657ec2d385f10bce51aa2f8c52d2a31))) (q (ReplayFast.packedGroup 6 0x940388209089203fc16784f90eb2169497f849f072a08541dc839b14d2296c14f8a7a87370e6c1af43b9994e16d4648439b8f06333414f8d06871b01c4012875903460cc408e80950412112407f82cf09f20e346af92ff093e0e5410a836b072f4e34b2f8356872b19e438b87bd28750e36224875908ca0e0c10a836b86d629a452d838d14f50dae3c1836a870711243ac86790e2e191cb1a861a86d70d7c6668ca71a0e586cadc8189025e19e438b824d255e3bba1afcd211a1e2774668433180e204741048095004a112407f877d0b7211641d3423f86ce318a10fd4130b36502c95d40ff8c5a170c0d293c10b3502560128071041213e408e8759046e14d42df87fb06621d6c98193852abe4b646af885d26ca53740a093c10ece00bc11482c506e6502c20287e912da0b6c3319297012a03fc07d83e3075a087c10a823f196a34dc25a8d18847f0d7c1b58689115220b41c1823f06fd0e0e539898714ad08fe11f839486d7348453d8cad1a1e14340f9847f21350d7e6148c07130e30c210fc77d043e593c3a5833f06d61dfca2588272406347a184c9dd17b50ade6898cd714fe2774693423f8312527a104c11d0d95069696a93b70c5a170c18489bf2666197c88b8be0823b01c40128759023a08fc362826306e20694104825f0fd2183c0d1892f056e0bec1af8d3d1a7e34645c78bf3187a2a14128818927610d7e1af837f8f062f921afc2fb064b1e0c6958d27194e341c182c47f06fd0bee58d8aaf15862c7c5798b091a462a7c3a7866b0a5a482215bc071004a1d643628371034a0474104825f0c1e24bc150c77d26aa1d2c3bf944b286a2e046928c271a0a4c84652423f805608fc0d2909084bf1d6429e8633270e1ddc18487211b3213f434e42098eb21bd433987690c1e14f4319943d0eee0d0c1a2839d2a0e1e4c12286b4834b14d42df891f027a04dc22090bc823b4edc05a890f206102d69db92d50612170c3168759137e4ccc4e391170b39026e3c38b1080ef1df4967407198f238c4012c0770136047405a8071004a1b144a982090aaa311c0d28fa11a6e2fcca5b8d02834b311c20c94350f062f94679961b067e1d440d242098eae1be438b83971ad1047603b80711336009408e80b501361d5c10483c9054208a411e932706020c942d284190902097c5f98a851a5a422c0f9837b272e22c43e8817d025656c212fc2291ece4e5c3c188a917ca33cc412837b107a0eb427983512b6102d6012807100ee026c05a848128da1b149e98305188e199c12f8d1917e62a146818d2d0ea2487212fd46d060a311c333949f0f0629cc5f28cf303120cfc3a88735137a20dc30891c30729082604d8c78816b01dc0128071023a266c04d8757016a4f4c63c83c925ae0adc1929475293e40bc33387830da62f9467987030ea214bc3b98611137902d603b84810137009404d847b0c5658444ab852505f5026e05a809b00ee009403891c107361b143ab83db0412097c1af83b9070655221dcd1c1192216ac64b43838cce0e6c28091c1094651b43ab8383053e0ee40978a688707068c1c143db987630546118c07053e30c21c6c29f14ad02d60128071073614048e084a3013601dca3680b50412097c1af83db28ae0e3466e43dba3822b942158c90871b199c0d1946d28ae0e0e4dd8a5b198e53dc83e818908fe1c8c820435f87920d6e1928b1e84bf0d7c3844209804a068c038839b0a02470425186c500ee34d453d8d0f195a062423f81531da63d9205ad46d1876305460394570d8a30c204dc02500e201dc8e0899b0c06097c10485a506b61d5c05a809b071a283468c8bf3150a340c1c18081031214bc44a438d80e24704012825f07360d7e3c2835e8137009403891c104be068c301809b02a6252c4e689751232020c4ed818906f6052c7b0435f88622eca1adc9f30136320212fc5371bb647d2104c07700e24704012839b1336140425181a3071a082405a8d1917e62a146818d3f196a0624297833f0ea2199c913420980ee01c48e0802503460e6c28084a313360e3405a8025034601c41cd85012382128c3c282090fde28d45ed825f17790826301802500e20e6c8e084310b92054c04d802b0036033c06b894b010649f48f2835f04120f6c1ad4431867e56645278c67191631bc3a88667031214bc91340b58c06262c05a8e1c871b34d46188a7b1a1e32b412fc18908fe1724821407780ee097ca7f802500e21b141c6895304be01dc213c77d0e920e9e3bf915b2c9e50d468f921319490e5eaba8768871b0094362825f00ee0e34a7f877d12b61d24b27915b289650d41be951f10810e3612f8071004a0c163ab86790df21c5c37695e30d82111c31c877284bf01c4012825f060a11ec83e82fa860b01dc9cc8071238200941cd86c500ee1df43a493492182239443c888f060a0e341cb83a70cce1894a8f952b23e10e9e66c8d1527d648e21cdd1c10eae19e437c87170c8e35a494694e50bd2249a12fd613016501de038802513360474059825f0542047412f823d06021694114807709350c067b38bd72a9a40ea150d4731ece14dc96b875728f62614942834d07360cbc24c425f823a01dc92d8061a46e1df43a480610efe512cb278d6511ca309c682866726dd04763ab86790df23ba438b8d690dda3d8caf186c108a2116c2218bd724aa) (q (ReplayFast.packedGroup 6 0x4b0c3bc871b066901867c28095004a0184306913f1dca02d4073811d2c9d08b601280952102094c365411d8c1a07fc46d82490a3e1fbc9b393df2182416c30888e510f2223c08e8233154a203c553411d9652203c59240e7816a025401280610c1a44fc8408ee50952039c1ad825322b60474a2583090cce0cfc3a590c120b623944718233046a08b445588bf0c4a20944d489ff2baa14c43bf8b76823b456c3a5944b06120474119905a81cf025401280611dca00140ff851f27be18bc073835b804a0184144d0810d9502d604a802500c2183489f90811dca001405a923684a71d5c8e48ee52102183409d93111fd21074150856922de130c89481cd07b2534438e8774816b18340ff88db0492147c9b393df2182184431788e510f2223c45f80b501cf097c066c9ed0722038205ac0cd101e343460f8b791a120eec68540619f0a1dfc144964f0512094c05a8025026a018419b923706121d2c86080e711ca0cfca1a872f19320dac6514337889213e43ab839507064bfc24f40618512009405a8253026a08740c98060826b04ec9888ef70c164b6c0c98701236a353c2128415047a119409a41938c8e064c31c43318f062f12184c77d0b710be630886170c2a3e1c0719270859f212c4da87f881cf1d2c0738c0c856f015c06e42a1858a25ea144c0b5012a0094a53847727d2131c129825f0a022314064870084a702d4365423f8c5e1cdc3b792c3000e0cec010928a839f07fc0e7924b202902d63628095004a0dc405a8115047e094c37e8769048641d49a6812b039254b41d988df07ae473c3ac88e684a708fc05a8025012a0dc408a82a0847f02d4012809506e204548ad8311047e1df42dc925f0efe34145f1825106fa0cfc3a386f52182239447588e310f22014412830724720db4114815704fd093637a86730a5a177c1838475140908fe0128095016a0dc408a9434843f19cc9a681e7048641d435a834d1c021e4a08ac13b1bba182c5fd40b5804a02541b880b5098e529c37a8bcf0dfa181c0ff823f022a087c129941d049a4a541be90c111ca21e4447877d2a3e3444657854f100246f2129c77d1a7109363be8cd4843f087c12687ef27fe19ac5df877d165a2f649a4828708fe260c860424d86fa0944126877d2a3e179a10fc21f0efa323a126c33f06fa1df467f85a92182238c412878a843f0a24a78877d0cd63304662821f16d104568008371016a529c37a86fd047e04542fa94a70dea181c0ff837d0efa30e46108c1b0b5243044728879111e3a7440094c0847f57eca358375179e08fcafe85f1179e4b443be8b1d26462c1a11fcaef151e2a945748ae70cd6087e23f852f24110856332852d122d0826335852d08fe1d3c90441eb96422b945898b0916022c1458f41739b22251204ac09518f102ee6968d2b170607bc5894095804a025405980bb03d61d5caae8389294e47047188153055657040b941eb98f208540128209012a02cc71881ea842b1b1405d417385fe387448e8173191908261c48fe8836b0e24129900c81771b2c10895bb017503fe2e8821d036902ee012838908360254059934d07a20bec14d955d02a61e148458d3d12062fca04ad5bb004a03fc1c480950eae19e438b956f1c221b0422184471e8202ea0dad47d2aba50cc1c483330b120c6c8a74095812a31e207fc389066e469c80686f91ca1025601294a70dea1b2a039c74f04a227a47fd4071a66a1fa2012c02500e201cc22480ff012a20740da801b0052033c9e08083027e08141aa83e10e821cfc39841b5804a01c4039844901fe025440e8cbf04be1b1427c84a907921d6416782f9295a08fc10a8d5f043e09348d6835b056e0c2410481ef282e06d210ac02500e201cc22480ff012a207465f82f9295a1b14167823f04be13e425483c90b4a0e0c1ad8215061208240f781b596d62df44aa81b48613287c0f78a2a8413082457942f9804a01c4039844901fe593c04a802500e201cc22480ff103a32fc3a5877f0efa50d48438cdf0b721d7c3cc835e859f00940388073089203fc04a881d197e0be416794ac85f300940388073089203fc188424d88921d6438b86f7081609347b184d4856f1bfc4b682b6842b1d6437f82151f0e0cbc15bd19b015a4c1c3f4425f878656fa10ac7590afe46b4b56919a823b2cf459c8b3b166a14b44204073804a01c404a881d06e2069412f83310d9601c40128371034a025440e825f079201cc3be835b023a0adc382866b06120be4a1a85b5042a08240db94bf067e24ea12fc62304bd0dae33385b684132c4c2da8208866352b49a485b92182239443c8331210e0d7e3bf8e5b1a090cc63bf8cca861329a450f8a3514b614b419f895e85f319ac38294350412085419f874f04a23a243c194be842b0c245f2420996262c240f99234823b30dc5618ba11476305461195291cbe3d0c45b407380e2025420f92bd004a0dc40d2881d0ce601cc35a82f9048a378c409409580e200941048449012a03fc1988215023a52b211fc35f14f5085627c84490eb214f431986471eea4d142d1411d823a025401280710412112407f8331059e0f243ac860f03461da410a8373071a53cc1ad839b06d616946af823e8737112452582d12cbe0f7c33d853f222e1cc21c6c4490eb21c5c37c824d0706384422092e0842b0e34198811d012a) (ReplayFast.packedGroup 6 0x4b148bb8e96839f2abc5728b1716022bcc58f833f0812316a0e6c095023a04a401280610c0223840b7821d019a109a0cfc14b1789064e11e824106963faa0b7cef702dd062e0948c78815318043b987750c6a0f0c427896d1d860f6405491952cd257e42f5947082df04ec8da8425082a493401a412980c2009423d8129026b0334365411d804a018437c835c819b00940308601125e02560308025012a03343198647017503360308025023a553c08e802500c218040b780950eae19e438b87e71c2204d406680ff04be1dcc0c587c90c2250640fd842f08be1064a349435043a064c3c18d0329ae1d442bc4193843a1744b038cf32c364d0c2a840cd80c202543ab87170fce009408e81352c9e1d2c066418b8e2e1d5c3b9825f0f7a17a450041358eae04ec3ee947a82530324b08411d8d8a0252064d07d2695025e6668d211a5633ccb0d8884812b1b2c0648097004a01843008769000a025408a86f511c202ec95d85d1043a4c9c240811d06e6195c01982ad1d260dec1bf411d82525194094943503ea311c3c18d3d023a340a094c1f517ca349c6668d2b19e60476295832c8193032436540cd843a1df41d340c9804a025c0028095022a018430087690dea02ec188877d26921dfc5e78cf117c6332c6928d290a56179a05dc7592aca18cca1f409798f2025603080250c5602d40128061071240b41aa819f08d632e2030c061012a009404b860d21023b9489f800501920334116811d28da10642408c470cce4c9c0948e8303de02ec4548d1917e6340c44194d882532cbc5c18b7d16ea0cfc0db411d84be1d5c27c811d235a3e1a08ed21b03f602ac92581332539033612f81ff0a020332064c0250512025a061c11d17d1025e01280950192025c03080c30252064c09a8129286a062c5d341b78ea20b520c5c757083253340c5829f292656e20c9c025012a01840648097018604a4365418b843a1d6414f966282e72f1c66e8cd7060a336a094c6fd125e079c121907524164d343629587281204e497581c9038a54b4949836f07664cf446f840508ca11841eb91cf0eb208740f585811e8e384c7068d85095a57aa061c0c90326009404b86f925b6030c0648061025212040b98cb1177a32746488cad0cca0cfc128874f0a5a0dec39a88d90f3622dc1b682cf2bd505ce04a80610192009404b86f925b6030c1b88481025253340b98419081211f437c92db1ee222a44588825116a21fc915821d0eb250dc4278373059e16d45f2417380c2032401280970df24b6c666878319b904a65578ac315ca2bcc5848b17042a2c6a061c90f28ba087a04bc061019202540128005039a025c061812916c22dac5be8b8d282e519c5c341298186025c0128095019200140e68061264e04a469f8dff1a6e535c119868e825310643c180ba8187009404a800500c203240e680970d8a51a417d8dc7090253341928d3f19ba34f41048cb4812f009404a80c9000a073403081cf0d8a0324030946900c203246e3823f067e01840648025012a00140e6932728ba19cc11a8767299a50d429681291bfe34b469e8cb51416281c1bd82510e9e06dc3ac943703160a1c061836d1096051c0a183ad0eee186c30881730e061c6c0708e8904a6038ca40866f012e03f440188b7039609f4354812b0462061c49f418ba86e1d641bd830b061a0c6404b882710960eb430d94812265025e3a7852d10f2223c3129239049a19b43378131025a062c17c80970bb106de6ff85d12116054c7d3412980c203240128095000a0734993823f286a533419f8673046a1d9c18d81b70b4a53bc10e82510e9e0dec0948813282221f443b8805104a0a040b2836c825304a4122844084a707ec8cf80e10e3643fa0dbc23f067e01840648025012a00140e6932728ba19cc11a876704a61d64a1b87831a4e06dc1bd8251050e0db44258141075a13cc3bb861b02e61c6c07081fb290259ec07e81cb06a24a3c2bf8f471ba90a1e413882910f22014a12830684a717443c18d272c0e0dec1288fa721fa442c8c8915707ba563c19a80fd039508fe03080c9090108d60128095019200140e680610ed21bd40e7c235039e51a211ac0c903270cdc0c941cfa64e073c19f94cd083208d45b08b6b282e55ec5c54235867e08cca1a852d174e53f420494ef0e9e590a0e7cc07182a308c6188b411cbe518a0b7d19102de05420e6c13b0c160454150916f039a492c93a41cd81724ce415b40c9812a009423b80c9039a097c28088c4839b0094b4894a68193025401284c708ee4fa430381ff00c202d430880c917422ef45e38bdb165e2f545df81cf17e20a1c23f93a5127e224c44b812b118620dc0e686d9030642520e7c061165e2f6c01284c7178e2abca5386f528c62fa2064c02500c202540ff860708ee4fa426380b50c22554c07394a701921c04362833f28da07d40e78235047e094c335862527b222dc23f95291969094e2bd8cfc847f15ec680423583ea344c68b837b0659073e6638cdd19ae32447d88cda81930094030809503fe181c23b93e9098e02d43089553067e039ca3694a70dea032408e83e7039e471411a823316fa15ec5ba41cfab4e1c6c11f81ce846b51b411a94fd0af6325a11acce912de344a08ecd0f19a215ec67c40e795e62c242bd8b00816b11dc0ff93df20fa149428e907f2352))))) (q (q (q (ReplayFast.packedGroup 6 0x4a436586970d0a11ccaef844b2a022784729876b043a05bc8bc831f1c0636146a895ea82df35548ad9121063e35ac7018e131c32354402084e11c9504d657b8a151e162baa094c005003601e405991ff068248347528db50ba204a431c85e5024a2fec9c84129800a006c03c9361016617441e083411d4a085ca2082a9040a0424a2a920d2322060c7a988d3089a1da42ad80ff024f559c44340ff8efa1dfc6528be301b633c2073cc9b19ce036c5ec40b38682483436a8201207e02cc34a91d281670f046da80ff01061de2057cb2f16ea036c5b04079800a0d0400d8fef01660f04850920d1d4a01e4712909100ba1b2c35a82a9292a1b4203cc00500363fbc1e080af00f21c04a3993ca80f302bc0028fef0a920d0400d80b32c5a483409591fd06e60f04850919103063a94af182850d0a108c093932507ba4b1417b9315215e2c3c19a85d317ae4fb42d2845b01ce18a48bc8dc702521f34ab4817d02fe01e4118826d02e63e947278fa282531f8c45f812914fe51fc69340e7a182239447687e30fa2039c09a8d4702de01e603c815d1f223e4c7278f8e82df414482a8e6d2a6e414a09ac1350efe05bc0c8804b07d610444248847032635440c5419382ba09b427789d71f4506460b98dcd09ae3814650417382ba09b47cf416f82de012c0b98e4f1d82062e3be8ca482e7446c1368e0682df3f8c0ae8dfc826b060403c826d20be418c7279064824f00141a0801b241a3fbc2118685015e1524059962d025647f41b983c1214246440c18ea52bc60a141f181e923fe510447c92dd1de2042439085d317ae4fb42d2845b026a18a48bc81271a8e43747cb80791c120fac208884910a210e421b812911821f3c0be951b191104a633594b10db232d48458960824f049c09487cd0fc605bc3c181b3150905be56b8a72826b430447288ed0fc61f44073817d030201e4704812921ba3e5c1f584111092214421b814b2c9d04a6093818104da01e487a90f91c9e43ea093c26904ee37446e695331ba504767048dcf04d2379a057c0051fde04f41a0801b241a04641e090a11b6a0ed405786ca81cf1dfc54a8a15126a2b6a059d20d0daa0d8200dc005068236d400d80b32ae2066c30087d7075248441de8feb1c9a436c91e86e910b24cec39440b3816631e2064c11d0d9502ce0028db501ce0324120801b047a393405983410c5651248dd86ca81cf02cc002834101ce033207fcf2727ed039e059800500364f9c3ee87570d9503361c492e0816731e406494bd003502be35a945d0ef61e4a00dcc79003603340578005130227440598c80815f001400d94a70c0e03341a09571280e36d40578221059608f494d83a31d3e0f1401a899f0d961d5c25c83fb0d8226fc3b8872a815f001400d94a70c0e03341a095711b6a0b149448701015e04ec09c84f123de4e441da921123ee0e8c37981b90ede10a2066cc79000a0d0400d95710d2a529a012c0e7155d006e00d939b004a00141a080af211e0334054821727cd033600283892c750096108801b800a0d04057908f019a032416182c905960d4402d822900361ff4059875701fe429408e938f052a578c15892af22ae5574712866304c21ab435583a5024e081c2e8821d0049049e002955d068236d42808769137e26dc4fe86110c9619241b48e8d004a04343458997129e01d44598edb0642486208ec3411b6a032c09b901c81ff1bf412186711336556cafa40d9917a4e5a066c01b000a0d04057908f0d8a20e4064d3e7000902f635a930c815f267c00240a9868240fca3c4097882e0dba03bccc702e63242030c3a503221dda012d14f230642148bd918722163ac47ea82e500d61394404401b800a0e248fe801b04861b2a00dc005071247f41a09369211e085c02d9391261a19cc00d92af024e1d0a00dcc79000a0d041c49369211e47f402d93910d2e085c98682a30ce61bd419980bd22ae04ac14d8db52222511c7129579074a1db44df89e10b42127c06a8e3923ca197c2d2801b2aba0bfc012806117e6203469e4061932e0c6caf591491d4212c48a6402594562d540f88590803701dc1c290c111ca21e43be935923e21e0472d8c58800b018400d8005139e188c3198759004a4c043b9844911f61dda002c01b00c2254c0668757004a006c03080970152001495e80c908260afc2e880af058a054407f8351190e232c06c948b26fd03fe209825f000a1d5c30080ff0e821cfc1a58de309e6552c1de81fb1c363bc207fd2bd058a097c1aa811d04be1d5c06c871d01fe11547c383d926e10476209875723ee23c435b8db7202e11ca057c02500c203340548005012e006c3ab82ab0826097c97980af097213c41a68743044e141406c40ff8bd6486c07040d98ee61dd431a85eb243646a2057c3571bc6552c05784211b6e07ec268848f01c1033600d8061257a1b2a05dd1f7234102a604b8025003601840598389036a03fcb02902d06a9025e00d87cb00c102561de94c281071c6c38c80e0803701840128095023a02ec0128061012a04744708601019a0544094818b02de073404b801b005a023404980cf01b226bc041842d0a4e47947554097825200940308601012a0474470818b02de087406681cd012e04d43ab80a90e3a213c2aa81cf0ba2054435585050326546c7d38f9504da09a46c28fc526c6) (q (ReplayFast.packedGroup 6 0x1bba0dac2a5211d06961a381a48187030ca13409d813a0b020d9c0c9257501ce3328072834b1a043bd419d8bfa17da0cdc67f0929065629c8640832727e40024191aa1600120c5c6071e95061e303938a830b03d4976417d87924a8a0b9c0fd1fed05be390960909fa140c39c955480330d0412c819b003221a209ad14514a504a6119822e824f0c8490f412581d6431208ad33715e1030e02a80c281ff1dc42f486ea81cf382408e8dbc81b7172414540cd88c2119432c40c98a821d6499740c385b20c9c06982ae817b1d7400240b5a25e42ec13490ee81670244a4e8767281902be54a87871515025e04b83b481534d8c23784d0812f033c19c934080ef01dc3a140798e4e0ab2016c091011a033c06b90d2805700ac016868280ef089c4dc4061a6c64d7c16d40238b664f1a00dca9d0f0a2a2a003c2310456061a002c0050046061463c80051b6a001c9f4801a8047018400d80051b6a001c0118299068213c4a6f867526f61b2a030c0230036001c3ac8005068236d40308389034a0f0411281c10c35008e003800500364a941a087591b6a4da47f78389034a3a9490683c12992237c42c8217032e186c31b91ad202e3f9ca409487262a59ec2bf858f08e5006e0038759000a0d0400d853d0c66521401183a9033a0d046da83890f4647f49b485a307f6232a011c005000e1d6400d8633290a14f403b829d06820e248fe936904864bac2d183fb298e02ea00dc0050682006c0c280228037001404b801b00f231e204bc077000a4da41a08ff1053a001c1c4920d078206843da861b0d62488203bc0070eb200141a08db500ee06141d4838923fa4da402d908f0232389429b914680ef001c3ac8005068201841c4920d078253249ee861a80c30d046da91fd26d2016c10b83b727221d0c8a38673241d006e00d8007000a36d40d2823706820e241b3854d23fa4da411e8241076e389409f86bd004b27d4910401b8036001c0028db50bf64c3a00dc005000e36d40d283410036008e847899e8037001400383411b6a069411b92d5102250f41c489c70199001e00283411b6a006c752920d0782008c79d8197000e088414c8e1f004a40e43ab80970d950096a5382c72585001e00283410036008c1e08f3b1d4a009430690810d76216426284c703fe02d496189b10a3e1844003837326ce030c94e90c10256239443c8564804b00141a0801b241a008c1e08f3b23223a946da80252b8640e4112873900c2174410e807712464c94a74967b0382561203bc34107823cec81c920d044a02bc3ab8db503f6020c4f086ca80c30d046da813b022a25a4b0b84252721009600283410036483401183c11e7646440c18ea51b6a181c26381ff016a4b0c4d886110c5e0bdc00389d520524714ac9812b00c25374012837308ca039c03b88e5218234fc66e907b196901de43c888f24723b2c2ee40258046001400d80b507824b0c1a08ea500c252546da94a70e02131c79d86770eae07fc30382f7238a001cac9812b241a18440c18285004a1df4a3680770a9e21f443b88c3245e176c68b94b11a2500963be802480c3001400d83c10046529c37a88fd0d95008e002801b004601844a9807923820d047528953053a0f049b48fef05860f8c8ff93bd0c72534492e8a1a80c30f048508341241a01840548fef2122389421086cb257a02f2054c061078242841a0920d1d4a085c05485d1015e02cc79094cb0da102ce6da87cb054640fc20f81a11b6e00c45d784d0815f0eac7a940a98716274436a80a880c30f0485086d6804700141a0801b1d4a0f0401180610486090416582c32c5e0f8c9b091d50ed20d047528295053a0f049068db5015e02cc30791ff10ae06742f291bb234502ce3b483c106824834b0a92a10c9600c42ba925d0ef25a4c23940afa22251cc8ff93bd20721d5c3904061800a47f41b98fef0682006c752802305320a5490691912bc60f046da80790daa02bc1808e25043a0154027805d00c2032431a85ed12da0f8c45289d9016645e2064d25d0d9502ce36a821d2182239443c88a50efe04d2030cfef07820d0449781950e6e0182057c01b000a008c7f780790daa0d0475282990ba2266c064407986820d849064023800a006c1a0920d1d4a01e410b802300b60d449c88e2529360efc37a947311f1008e03c801b000a0f04850936901660f749af8023264a4c5405786cb0d2e11cc22580311ca6568a057c0b3000a0d0400d8ea500f2532c0119325262a4d7ca2a8217241a46440c185d101b61bd421194730c7202bc7a9812681b7091c092903e815f001400d83411d4a01e405994cb00461744992931528aa48348c886f5084651cc31c8f5301fd008e002801b00f202cc01186d506823a9417b94cb241a36d412e9325275e40a481f81a10f6a1d9c33980312af21d0a011c5a5003600146da86d51aa60d04752807901664da4185837328aa08a41e090a1241a4644af1828504ba4c94085903f034200c424f8697025202bc011816f01b60aec40b887b1cb505be6488e7509dd036e52b8a6301b628d2094d0c10efa2394475881510f220148f88129050605cc72d816f057a2da20b9d3592ac229520b7ce5b16d202746474129a032396c57840b3800a01e4a2a834100363a9410b83c1214248348c895e307c64d8405991ff2882081415481090d9a) (ReplayFast.packedGroup 6 0x4562d58115008d066e56c8ae715f217c497d4007800e067c0cd8f5901de40cc83c915922c2459475383ed1d8a06b42eb419b90fa220445787f70fa605fc0a581bf0f0a066c5d541bf94660b445f38bbb013a2ec20cfc5ab008e03be077832106362d12077cb69062e3162003c25d008e40cc165907922d2458486790fd22ba07541798006808f011c7df8fc31c8a219c7de40dfa1d2459c134912a808f05841674023869a006cac4915706a204ac3b187610d921b1c1c3825303220b540778023008e04e442c938f033e11cc06f9045057e0984133953f152a2a6454b8a8f0b2e2a3206fc19106a20ab40df81c9208e5872023c2d501de081c00f944702560afc7da80df1b6e11cca0a8047099a1a0c086808303ce099c142402385aa0644199829f004602c44a9892c81df26fc4c48473271e181402340df857e0984133904b217236bc7c0906701de052c12b8aab154a2844a188aa2808f007ca23938f282a44fc341401b86a20d343b187610d8e0e1c02381330272094c16a801b258a4a4c9b1846925ba0be406780d3055a11141e395b5294648cc1da8f2b06ba1edc113401b808e455c1a8834d0ec61d841c3801b01bd067e6f9821c81bf1b1c36482d905aa094c0cf81c501be183477291c9227e02bc15592290996133c23940df85b20b5409c812b271e037c130847304ce0af40e482c10ed10b561fd92b68583411437c95b4857b54fc05782ad85be031416b9015231a473a133c5ab0b5e2baa130caf715b22b9c57d8af90b6a50ba0e2c2d9038a070c6f99501043a3b9489f8267015d067e36486c7114a0afc0e281c31be6540410e8ee5227e067c15591f8805709842b98f89245a35da00dc6c70ec21d8c1a680470c0e0b54415813922ae0d4436483870056006c04681c3010249144d1861101a6091415082a30f0a2c1c58e8ae30f3a2c52151c78515e107f656c8ae715f22bf44a48af48037529c09982ad08e64e3c77282a32b8248a400d402b8d8e1d843b1834d008e181c16a8133070e4b2ca5382530272455c1a886c906e60af40e181fd00560ab422283ad08e648cc9c78ef327f23b9445291f9058216ac5a2837916490b065938b47075e2cda15ec9a3202a0cec15f402ba94e20ac1298133038607f4156844508e618bc9c784bf226e3b9415189d12b82198c01588a523f20b043c882bd0b562d145b38b252c4a052c7d642c1a4661c0c17d82c10b56450a17dcb71164e0ec459b42f98c0e100a16cc333053e3b94a808023a71e008c23942d588a2115c05a42c1a07a3eea06fc0df0b665422142caf70b6a2b9a10ed38f0439098e6d3908c816b11cc32c84ff2a01011e8ab835102561d8c3b086c90d8e0e1ca23801f04c643c495b8285258a4a4c9b1846f08d24b7475180d301c61cf43318683078e51c43669233054e1b8c05480470cb602d47da80af1d1613a41678281049a0c742d78afe816b0b0474580b505960b545358a27168a2d2c5a18597169d0b56851909921263e04740843d17a10b2e5b18b6f1c762d62160c19f09d20584167825d063616bc0a58be2833f2d942d585b516d9011e0cf82c11d1613a40b0824d08660b3c3c2804706c62ab20cfc19f1d160af416580b505aa2d140f88a2485ab14ac2a7887d079e22bc5a19461169902d674580b52326463c7f08eb922aa46741718bd085a32d7c5c28e3b16d10b2e7568a22833f0b2c2748161059e097418d85ab033d0b3e83b8e7320e2219c83942cb857a16acaa842bd968e1e145b942858d8e1d84a2392b722ae0d441a687630d920e1c15e82cb08e60b549f18207288e4adc00f8263057e3ed416786830fd24abc02a82d705090b3e15f82cf05a2079c06287db23f202ba16ad5252466081c00f8263288e0b3c3418b0f239e1fa495782bf0b6601549038284859f1c6c9e382bf059e0b461b284c9227d0b3e06282a7050b0a1405742cb840e511c00f826302564e3ca0a8683092e44fc26694b5249e0b2a15ec6c70ec2511c95b90f1003e098c8ab8351069a04ac3b186c9070e20ac8f787430d0627449c784730a4a09641b282bd27c60b2e0628727057e0a14160ca0f15262a2c5448711150d0afe92388a4857b020c91942bb85a20cca15bcf291bbe055c7d9425d84ba16f463242af89ce48ca156d2cb202a367422242a38c0e44fc04882ab0322148a150cac7159e2b14569894915950a7e06f931a81af035c06783388533151c05d4295a9f237ea023d06b008e413a143c2872ac50a263728682850f38bc0b8815b1af50a168fc953e8507278c24f42819552052c57b42799372159a133c2ab2451098608e90c884bf1d4cada425d864232da12ccd9d0caa0202129c8a1289e48ca126caa102962b22122c60729724d4211fca3d0f0a295211ac55707ea11ca118c231062e48fa118ca97063a2c52117c21305d61f1a116d26b28b108ae73f90091cfe39a477a421f9e7a3cdc0018ef91e7108762cc847281b7180c06d42158f062b32108cb1104131e1456642018f0e1e0c56a41ff800639c415c8f2483eb07d46e2898f1b6507d613a826b04f237220f7c33d224507ae64287871a49079e6d790a720ce3a0423c9098839f2bac3c18af0839b18d4ad941c188ee07fc9ef890d12ae146c83f419b975a2c8c7fd8aa081631bdc14e8267016202b40cd808d1ab237c44fe80830922))) (q (ReplayFast.packedGroup 6 0x43cc083810320ba0dc46e54379a21a0dbc1b2910707f2033c1bc8dcb02060404879905d05d20b8c88790ed1e021b9c25492052112444c2ff90ad1e3e586410b92e286f30d948838319221213841bc90f3020e41741b8c37102d23c7a1bcc3f905d20b8c1b5910f21da21bc78092ad0952250418688d086eb06b480d4371a0ba01d41ba436586324424270837110de21b4956884d10be1eac1b290f301fa041c0818e9120ba372c25691131e3e0dd60bb87152216162c8ab43658632442417382e905c6440487683751d220d9489a8ebf0ba617540d4828d20350dd607c8dcb063244242289103007e12ac0c683ed1386103c13b80d886e30c6488480e30a2212ac1b2436f8632442488684e106123a4407c80fd01f6372c879836f06d6441c228819f22050dbe6e5806520ba0c6488484e101c621ac77581770e2a406c8cb910a86d70c6488480e30a2212a42d0831922123f9488786b3106a582caef43098632442488684e101c602141848f9b00ce079445387bf10d6228c28884a9096212b488191070b42174c30f857106cf113c88543098632442488684e101c60c2482e81011b9601941b38eeb0f46406a1b4c1711e3d0d9e18c910901c621ac28884b106cb1144881435f9b9600e403290f3010a0c6488484e101c6034c25681250a22397415882b510d607d48768eeb006e4aa480d839f22010c26042831922124434270830906be003a184c3192212038c43585110962440c227910b08a60c221afc06508be372a1adc0671f350d1e0b08f9a866f3c7c19b9106867311448824337835206b480d811923d90cb645d90ec864b455c7cd4319820a042418043118e2a05a42c383068493372c82e871502d23c7c8ab856d0b160924882430982ee372a183d1571e3d0c160bb910a860341746e5871502d20bfe9758f1e85f71d4c1e3877485f30c6c119837b04a20b669e78ffa85a3280c8d742cb8c1604ec8da402b80562292156c5cf216509d62f695ca84cb367400c41ff9a9607fc78942578e1a121a124c509087645f43509102847f181c2e24231846231fc567831b169906fe301913f049105e6af791d10cb105ae17282692185000e00181bf03d20e241f192c50206479400e847105b1000e0df81e9047e05e40b5825707ca040c8f2804f00063cfa12bd37d2ab9000e22e846708da4d8c5378f3700063cf479c87a302a639dc2b68ebf1c1e269211fc47126c645cc0b681611e5e3f2c4668105047d06fe9b181bf04ae09940828471047f11a422f823e84cb06fc12b91e5009e3cbc0b6847122e5095e0df81e902f205ac13291e5009e29bc12b8f3e84cb057c15681bf26c607a4081810504ca0f9423382571fbe3e3472483cb1f763f6c15c82750962173c7da8a8b236e2b12156c05123ca04140df936308e2117c1328469047d09960af817902d63f849758f3e847f45cc754917122d6219c8b6421f959e07dc58541bf8d8e1d8c3b0821f26c608fc02782f903d24b141f1813b2526034c0828265019e0d4497591cb08d2117c00392ff0b3e15b42788e9924660ab4a4b87b7277e472416590bf008e0ae40df42cba3960b2c17f919c859707a40b082d109de2a3211fc1e905961e8c0e5421fa6c607a411f82fb00a247942e789a3019e034c08280db0cbe0d441a582cb02a64aec2b687550d92164c08a82c50562087c0b68fc885ff463c77c919285f71d8c11f81e908de1984301876108be0bec165804f255e401400342fb83d211bc3308603273a098a14ac76705ba0b7c17b93aa84c74aec0908356847f08fc13182950ec60b6695d82ca852b07a400e92c884c708fc0f492c507c508fe0f48763047d05f6524817d03e631ca12bc5c702a508fe363826305961e8c14a93631cee1d840a982950d92117c97f846927ca11bc1659363257600bc2a087430d0648cc37180a9047e095c6ec816d231d098e3638fb506a2098c9b192eb25264b14069810504ca117c23482d122aa4364134911485a305840df804704d23e72131d2eb04c50a5614a816d02ee359a165c2cb02aa058479f42cb9db205b47f042c1a77207cc6708c76855f141415741f583ea36e2094c12914990af63c38a4c850b1d4c78242678f0e2b52130c6c70009095e2598eb51d6d0936296812f0aa5070631581c0843b067c937913483cf12c48ec8292839f015c94d8246838b034c1e341bf82c205b47c692eb1e2d03a60748e3e833f137425588f48337041407c84d082ff24e48fb4095a536025208ec4bb097904561fb8396805700ac08a817f04d204742b98d7282ff36f42b98d70822b382413b82712021037e0b884d3004705947684019ab0a3b3400c88dd261100667668d571ab5001e3b187610d921b1c1c3837302560d341a89157003656240118075258a4a4c9b1846f08be11a496e804f01a6038c1328007035204cc4c482ad10b2089400c8869294624ac06f8261037e04543e688791eb2073a08ac18102fe0a040fb824c81bf04540cf80df132a03bc7ac88810fa605fc2bb911d04d2437a08ac25d008e45648b091651d4e24f48ae4007809e4b749b180750256511c00f8e25255e04fc1d486630d06043c372936d0dd202a408a865b000e3ed40cd81bf84ce09820cdd09320ce426482b8b9d214d0456003819b022a06fc3e688791eb225f20dfc18102fe09340a581f11421) (q (ReplayFast.packedGroup 6 0x2b60ef81e30159069e6e58039010a002407187b903ea05c41a78f1e830b440406780d501a6014c82e8a0921e60b9c0748e910202372c01c8065010a15b400480e30b0a161c8828f9b03c61efc3dc815710b607d478f95a10432046c801910680a7014c6e58185033f119c885418582da058478f92eb1f3503a607c80fb1b964174029c185060900260048dcb01d2012688580119c8205c417f40098012117c882400981f23a44042810120ba040c87980e92216004418c910901c6033c024910300a6002425484ad220e0fcc2f495d92bde09d42e9901b035a07540cf818f021e044c4348f9b0b2a05420cfc4df00d619143ef927b0faa21d43dd87eb13f60c540fc40098632442426f810120ba03e474880e92216004440c886f10da215442f87ab22263c7c0c68009086e15b42b98324831b03e4748810120ba444c78f80e30142067c0d481ad0ba603f61b0901a8093040482e80f91d220c6488480e30962011440c886f10da215442687ab2b4a103402480a11f36152478f81a9273903a6238818d1d220c64884845b220a004406a80d3019e372c0d3905d141203f40ed80e90452033c06a80d320ba28248798319221200e41f581e70f5a1ecc42a884d10ea2694149840f27fa1d34352913b2289079e06780d501a62824879864f0072038c46880a105620ad40d490ed040e58bc95441dba1e642b41b592e9211103f60c68e91063203f488441a783d204920cfc0e3222602844eb8336831b004407c80fb024906162c3815d1f35049682e83111b95004618c9109221a004431e910b002e047e22d9104802f034c06a831922124434321905d13e23a4431e910b002e03f625880e8802f005c88380d301aa0c64884864320ba27c4748810721e6138407e82b105720ad485690ed11763c8488786cd05d21c949fe90e310e503f606980d506324424321905d13e23a440808dcb0072019408390f30c7a442c27080e311a21eb43d98855255a21d44a085130626485430c89a501d31194881401786324424321905d020e43cc06980d513e23a440808dcb09c20fbc25680171cae1eb43d48855108e56843098484802f0c6488484ad01c6034c15882b9056a42b48768f210d9a121c4308847255a21ac4a0831b0a25004618c9109221a13840c6910500223a4407e905d0202041c6e590f30072005488384ad06be04941868e5c802b04046e58039020e43cc00b83192212138407180150a22397443681f50f56234415882b50659005608390f3010a01ac18c910909c2038c06a84a9096205a488190ed07e6368417184a10d9a005494f92f925de27ac0f080ac802b0ad417183f300d60a3c8cc820d002a42b48018545030a03a40f081e52036047c7cd418590aa10dc2b68577064a118a07ec08500d60c6488484e101c603f4007886b01b214446e584b108d2440a07ec0170632442427080d91b96040c87982e705c6440487680fd10de21b442a885f0f56061488383ef095a568420084850aee406c2e98f9b073e069a0c2c3192212038c06986e702d2422485682171e42122c158839f06ea02920b4c4a909623c041f9910281fb0c6488480e30a2212a4256836f220d036603a81e90601005e035831922121384071910f01b243cc083810320ba372c07e910707de12b4288801710de21b40c2885f04ad03f688780d921e6040c6e5810720ba01ac18c910901fa067c479886b11324b7c38a81690ada0c1a0cfc0d921e6041c82e81db0206372c18c910909c2038c06a870b03ce440c0c2886f113a144431084a90ba636820c2c85509da28c42b68f9b02d20c1a07ecdcb20ba076c042831922121384071929910aa05dc885846504910366042806b0632442427080e305d23f9443588a71dd60794056d01b0f463e6a008c18d220a01ac8868319221203f407d90f320ba0044883808b015a443c1748725030902b688383ef01f6417407e90f301f2372c03583192212443438180d9015a440a06cc4e1007e067c2558e5d10de21b400b8277109a217c171840f01b2270a056d10707de03ec82e81db01fa43cc03583192212138407180ad21da38fc42a84370ade0d92056c059220e03ec82e80fd21e603e46e58319221202b41b582c927250dae6e581f50c6242b2056c3ef011601ac18c910909c20354069879f10a24f2498b843722021a6c2b685770e423e6c3b686e509d5004607d905d03b603f4879806b0632442427080e300221e7c3d392ad10a221d471f80ad0a223f9487683e909523c04887401181f641740ed80fd21e601ac18c910909c2038c00885111fca12a4887836f21da38fc1b5885501590dbe78083ff277d0dae07d905d01f2372c1f5817722060d96232910a815b0c6488480fd21e63f9488784e101c6144425480fb20ba076c07c8dcb01aa10dc46a856d0aee1a6c7cd93bf21da27bc44f86210ba6580c24f401181f6417407c806b0632442427080e310de21ac42a80ad001e3bac0088715203610dc2b69190815b03f487980d505ce0ba41719101221e43b437380ad09421db44f140ad81fa43cc17190ed05d2443c07c8dcb063202b4884418d8632442488684e106de0d9488383f906e23a4407c80fd1b9643cc17482e306d6443c876886f1e024ab4056c0ad098222ec88181f503190dc6886836f06ca441c18c910909c20de43d9887506d6) (ReplayFast.packedGroup 6 0x3c82e930b220200446e58065096203ac0428001007e21b4435885f066a0b8417b82fd114e00dc876910f03c6077c8868d331f36406ca919106807f23d431d8204807344040478091012652ac80d90ed09a20e3c4bb4017802a372c74890f30072213400a8dcb21e63a4400b803989621eb4430886f11a242249fe82b1056a42b488790ed042e22ec18182a9220e1b348f34017a1e6372c03284b1008a021442a92ad128207d413b80171e3e016c01c803f220a4bac22d8e40807f3c7c007905d07d6137c21c840d134a103c3a685490ada199409f9157226206e47cd88b72036077473d86a480733c7c032810f022e04647cd8e412036077473d845b220a0fac26f8439134a103c3a687892a761a9200bc17102ae442c7cd811f2d86269200ace9108e2117c88588672209004627184e1221e38b4886400f800203646e5800f1f3605549498f1e801f03646e5800f1e3e05b4238910a801f03646e580011199002623591088003000401f8e9080030044886800920ba0c64884864309c2038c04280150a2221b443588710f561fb400b8ec9014200040218039001e42b46e5935f21e60c3c0524017802e3c7c004905d013e06a40d680fc802b0c6488484b1002a440a00bc31922120044886800920ba190c27080e3008206c40819103002a47ec0504015813e0c6488480d5095212b46d0910680130044886800901aa034c4f881071d2243cc0618f1f002a1f6400b82b1056a014c876901b03c2088c15381af02224e5200bc0150f5a034c06a89f11d2204046e58039013e0c6488480e30522395c0519103220e12a46d0401581863c7c06980d513e23a440808dcb00224434004885502ae05c47cd910b024205440c2856d220a005cad080148187027c008910d001223e480d81e1069e034c06a89f11d2202140808dcb0072041c87983192212004488684e101c607d4856894101ca0ae43d082e905c61eac88790ed1cae028c0b49106813f00440048741063244242e9809f01d2406c2f987670bfe030c74881ad035e417478f8101020e43cc08d805b00ba07d485682df22060ae42588a8c823700242e9809f01d2406c0618e91035e3c7c008938903521cfc39d92ae8187004400487410ba603a42f985ff0ece17e480d809f0352033c07d905d03563c7c02a962d069e0d046f18343093a030a074c009013e06a42be409f86324424008910d09c20024071803f1d220214074905d0202041c6e590f300ca00e408d863d002e442c8828125030a3e6c0cf95f32036014c0c6809f2202490c3d4419f8072019404287d924f64ab43d787bb12820c3404f418d8202372c004839d0372055c78f41858242447a092c011002e44148868319221218f488581e103ca406c8cb8f9a823703a482e8107020200fc7488011221a046c063830906be441400ac015220d046e07183192212004488684e1007e3a44074905d0202372c08390f3024a040c88180090c3e15b408d8184824b00e444e889b113e4ab43d588711282027c18d851681d300fc74883192212004488684e10012038c0f4864301d23e6c08191030e2a05840cf411b802244342bb857106ce4412081c4b123f63afa01fc009007e03a609092ba807f03ec07c8714802303a4092803f20ba002407c8e91002206b42be901a8023046c8818319221203e474884b1020643cc75f87b310ea4ff48878771020643cc0928009002200fc82e873f0e7644041f283cd148213ac7cd814b1459049608d91030012004401f905d031a0c6488480e30352049480d80e9020603e48798e91202a01142588ebf09b21ebc3d987ed10ea4ff4887877122020f941e682e7131a07e4299864509be442c22e9104824b03a40d4811b22060024008803f20ba063439f873b06324424071810301f243cc748804509623afc02987af0f621ecc3f6882310ea4ff4887877122020f3417381f90652142c275835b2429046e08d8dcb024a067a0c6c1d7030b35847cd4125807e417400880090e7e1cec0b084eb1f35046e03a80e9807e0044004873f0e7613ac38a403f8022002439f873b0202372c01f910309d61194720403f807e406c06980d513e23a4418c9109096202140808dcb00ca033c50490f30022002439f873b09d63e6c0ab81dd1e3e39ec887877122020b9c07482b9069e42b2074c319221212c404280651cf6443c004873b0e7e13ac7cd803917a2388c8829373220d00fe06980d513e23a4418c91090962033c50490f30202372c008805311a21ea407488470c9e528c1d585d3007d03a63d18e4080a7002439f873b0e82034c15882b500a500fe89a9106802300fc080905d002244142c28593068e442a008c011220603e4748804506324424258856d134a214c42f87ab031900fe0089103063244246e5811b220a00fc2c3910b10ce03a4748403f8ada004488183192212372c08d9105134a214c3d5803f07d60fc4004873b0e82035406980cf0b3e1c544f88a091d2207d425881e6823716142c98e4080230c64884801109be0ce2029c3a121d9004602980112216161c7cd84670012034c6e5812502ae3c7c08d805d0abe04fc0fd8341078d00462d281850022372a0c2c5a500121cec3a0818508a6167a0c2c0090e761d0409085931389014e06a80d3019e44040748e9100a641740808a0921e60b9c0c2910b034e)))) (q (q (ReplayFast.packedGroup 6 0x2c4413380bd16420e1c556800f15e217348ee404995aa026c022c04515aa01240318605128e011456a8aad00a62bfc3a9806d143a173c48292a70d8e268c28f8611040644e40808af11286107405a406381162c1c4a3804515aa2ab40298aff0a5e1d443a9806d143a2b8c2e786c70d922c6458a866500c62bc430190b30c2218bc4de8ac10682064414589bf01c2040405a840526ba1a2401788a9034248bc1d493a5054a2c72029c04300a502662e48098815311a405440e98116492a072c3490345036639e80fe818f14fc978406d808a251c556808b160e001411f875315fe14bc063806d0b9e1b1c364879b04b22c6458a851513120cfc0c88ac0818f031c4478aad128e001411f8aff0ea2022c583852f0ea6181c2e786c7055a1b244d192451632184458a8ae30cca4e943128b1d0f862b02063c82700db251c0228005047e2bfc3a98aad0c0e2b542e782ad06ee18bc5608341291a270414540498f022c82022c0050b9e01141c38148808b28744a38005008a04acaa083870d8e2c642e7870f0eca2ab49d186c904524d6c39c800f1bee2c545788665009226cc54e8ae300da1a2a022caad001e0e1c0228af0801f550457f87510b5614ac3638b19070e064c8ee8ac10b9e1194364833f16222c5433287e5036e1e3c5718b0710ee003c4848a1c80c71024296894728c24bec458812f10fe287491580630c0e169492c8afe80a70f2457186c9162a171c3aa86c7163219940638b070f0e2c442ae85c1143a014c57840c7811618cc98f87951d364cfc5888207143a2bc4975845108ae04bc31f40c3807a375c0b540bf8f06028205cc6ff236e55dc16f40b1952648e454740ad868236d44b481b5262502aea9394e11095028605e8c290d8e028201bc251006d029679987631e9d028e3b18de081432e646128abb06f6023c04fc251012b0e1c01d4091904a22a2047ce3517e9022e00285fb0c5611ec156408583fe2a3a032c7f922763dc202bc6510889014e09795ac809b48d40c4816702f635b2024c5c9013204f44898033047a1cca022c99d2b29010e30285c4808346c48a2403f8df2543a01dc29b000100e657594f518a22f04a1a86c7070e3324129803786f6000200bcf351b3d00467f780b12a224f0a005c56d01f23a1408290cd219612b426e810101c6011400580170f5a1ea43d98855134a432443a80370022433a01bc8990ada04148668101209a161496f90d0802f03e47428101209a038c88980a11e2a06a40d683612025002e022856d219a432c25684dd209a174c00591351e2a21844328847009e21543d9886b134a028486481a9035a404c08c8011219e1614226813e80234334b338510801f3bb437f86f70382003c42c8010802b36348078271202500463a08739000a4b341c391dd09e60d5423580112436488c761401193a617bc268400f8dee003c90d80ab0c1a0734008810b09a217b400a80048023003c90d81fb015618340e68011033617b400286f7002b1b1c116401181a6565c6db810c801f001430681cd2b2e1d4c1c3902080170fb4257911329421212004c08b09ba12ac8eb40018016372c02480010011002e000846f22110006008800126c6372a000c00b002e0044007905d00020814329860522160c9c1b4400b802e005488284df0022003c82e8001006e18ec101803b0072372c05f800b0002005c007905d040600e405f80c70792004401d82b10ed24a6c16990f303ea20841b54039806e18ec00b8015220a137c008800f20ba00ec6e580f10072002e95f848927de3c7c254801d00b2055c28891031f3621bc1f5800a8073004400b803b1b9603c41e48015220a137c035929b0ed242b416682d3007100ee02691df0f2d00de007905d0002081400bc015220a137c0358011001e417400081a9038606ec0e38f1f2036044400b8dcb01e2055c0b88f9b221600dc1058041007e440c1f592f5221a00ec88080432d8610da021c08710a6215493b929925ee063c170910f0baa27c427e91068077071c01d87690d3e054c2b6858d0b060fc40fa80570d2a4a6c9c1404183c24bd4886403f8792372c078876900b2000498284cf215a4ce419d82cd007343cc0fa95e721d900de008800f20ba070c78f80171b9605c488580f10376406c0e38015220a137c03580010c9e44343b481e1006e440c02c9305099e0cec05c836b21e60b349568e3f21d900de008800f20ba06ec80d81c31e3e005c6e581712216193c88681e10c7600ec00a8111010e441401b8039220e175410e4039801e417400881c70ed2005c6e580f103863c7c0dd901b022206a400a910509be01ac26186e1012a43b40fa92732616440201bc3eb01e2137c03e87b91cba25343d382e1095637e443a89f1220e145c27e870b221d005e9b18010802b00449b18011001e417400a8f1f257e070c1958001107d00566e5815702e23e6c9bb910a8023004488184691b96119402440119d2212c42028507001e417400a801700224c2c01c4011801e41740088dcb00ca12c4985803705620a443d9887511ea18ec3e2932d001e417415882910f524404008896d007e0bb417a82c7221e1da48af8e2d09fa06f478f910d220e365480d403fa20203ac042803e806f003c82e930b220200446e5806501d60214000803703523afc3d4833505c200fe05688a6806f) (q (ReplayFast.packedGroup 6 0x477400d801308be02a40498025296600f402e936308de0e1c10386c704a61afc9f2859b25fe167cae3862706ae01449af8035047a484405c80bf01de032408f80f3062e31b2079cb8116f628a2064c31b064228845a58b4913ba2cc2063c2c10636040a05fc04720f203fc87e40b9840e3ed4043804720f1021e024878301610176027801f25fa001a01ecbd7032a182489f84a6802700148ee83870036081c01286c70ea600641a6801317ae20748e382d508e6146431c822c802700148ee83870036081c01e8019069a0d447da8049004a1b1c36490f1000e5474009805d2482021c058d4d31529004eae08012810f00148ee83870401005e00b8f6e80bb00143a980b9240e556c910829d052e1b9417d403d807a017203ec7830089017600291dd070e006c1038019000a47741c3801b040e0094363825306a20d3446b90f1000e547415f8013800a1da42ff833300ba5834927923305fa004c9dd84d1277e0b7202ec0050ea62c3c4f392331e8a05cc268403d800a47741c3801b040e1b1c12995c100320d4415f401b803600f494e9363003100f600286c723ba0e1c10580d3022d006e00287531dca47741c386bb10b20aac306949d23925704012914b09521b1c12986c902560d441a681330272006c06380fd0d7e547401a89e7041a089c0548663200a115c08b84d105c2070c01e82bf001d00f601e82bf29da57dc7b4821f01e6017434488b110fe01f489e82b3016101f60bb81611af901760ea804b00ba05dc0b08d831ae636043228069001101760ea808700ba3fcc6c28fed09ba5a5a02ec1d5010e019c0ae81131c2638341f694ba807b0bbc01e805d2096428c7c08daf213a3ff4805804b09ba0774b4b405d80ba35bc7b78f6d1efe3df426e87831dad01760b28dad1b4641b46d58d8b01ee012c1f684dd11dd00f68498da902ca3de2012c0050d8e094c8ee83870ea611440128351069a4bac02e803d083a001c3d295c7200a04fc772860d10b21aeca4e82ab044e0eda01ec00523ba0094975834d06a211842288469080a1b1c12986c9070e1d4c9c7813b0ab2158410387a50e861da433180bf0192043c185962305de00f43c18280807b35bc7b78f6d1ef600f403e9291041e1e847c187f10db608e41588700821f490400291dd070e0dcc199829f0df22c3c91983ad021e1a2408881191a361c1468e411982321e1463e41198e0a31ea088cdb11eae3e0a087c8a9116622d442283d50f0631d45d49379159903261038fb514d605f415f8689066622a437c88b510c654a408c40bf800a477401286c9069a1d4c9c785610ed215643a1866308a21e941c3813b040e4bac1a8812b08d21014363825306e60b04022830b06660a7c37c8b0f045a48cc31c83ad033a060c05783d5108622ac3f18689200e29e2057cc7718ca2ec42d79200804b0014230845108d2101436382530d9247741c38373004a054c05f80190f8a082c6f980d301f6045c064810f015e003c09092e70c72516438181eb00ca0442090c00f000a47741c38753020a0bec8c2835d022a1be436f834b245200ac5b940af800a47741c386c7004a02fc234875302a600646f9820b01a603ec08781170f8a114412986c90242041417d918506ba045437c86df069648a4057802b2355048600291dd070e1b1c01280bf08d2054c00c8df30416034c1b986c904a611843e2811701921014973863928b21c0c3c1948f0412019408dc78518e5043e0028753125a3f74ada40c98192043a08bcee50d76042a087c00f19ee34bc5f38d1f029609442d793191ae503260648af919d633d45e68c6119260944190850d21f503260648d1b195216bc286809a819303245858bdd18e2052c12883211f3103262d7809b0a1a2b745db8c43063e09441908dc8817f0014012815308d247741c382070031009622893e5004a0d5a022c207001e0b041774025800a1b2422893e5267e043c3a992ff080a1b1c8ee838706e608a401280c90a6a06644058045295202ec2cf87670c6e198c0a081170e0602fc00781eb02362e7c0328c2e8237046c9c08d1e8237001434888a9104a22d4055811197621e1c5f140bf817e1e1410a40bf817e04443c2878318e5044608881198f06523a08bd2332b3e0bea088c33f04a21d3c1b6882711564514ae84025800a477499f93e50ea636d401295c7034248448dc4025a5761e8c01282c4819300148ee845127ca1d4c364811504520e1c99f810f040e11a420286c704a6068c08882c50192477c33184cd022e003c1608119023e046c15e411f973e30d485b8a38823739ac6a185b51dc60624662411994e202846828be318ee39ac6a18710822f5744346878311621e1401c887f18d209345224111800a477422893e50d920e1c99f810f040e11a495d8018821f00143a990f706ae04548e48ee50c1a216426782c522dd04369f28356821700148ee83870ea60894ada410784c60062082c753242d040e51384f7144103fe0be8251275207c43c395e481fb4c7c92540f9800a477414292eb26d103ae77b82ca81c318b4a0981b30b3502f6301935d0ad5029618b823305b1026e7098ff302ae0292036c6c90b96180c0688ef702763fa4ae4914b06962b8404c94cf02f2530c9c882c50e7a033487087690ee2520a031c785001d014e3c1800e808b1144a0f400f808a) (ReplayFast.packedGroup 6 0x29c40c48d04806b002c0098029014200140128bd7000603ac0d191dd070e081c00d86c704a62b346398a4518d209440c48ff9204605b40b08ee725d63d6a009c01b000a1b24009800b00060094363825323ba0e1c1b98039006a31dc6388acd188231cca1486dd04a21994032911911521c0c38285ab104a22d4a2c8c7518be02ac37c8637270e023c14e959a806b002c00d8013000a1b1c36491dd070e0dcc01a80a1008201163c28048808300e41d795d10f0a329469286dd0122212a01ac00b0072006c00286c90026000c01286c704a647741c395d10f0a003c6528d250812094403280450e0600d44c98d05129234a200dc005001647741c39490801700148ee83870f06002c00bc7871761002e3c180050d8e47741c3800b0f0e3212005c00523ba0e1c01280030f060104023800f0d92094400b85af001631fc6678cf701d62f5c0148f4d14f23434617812b0e21002e3a78783001e094400291dd070e00940018041008e002c00d4047858207dc0758c5880171e0c0078003004a0014363825323ba0e1c00b804701d6081c005846f26c6117c8328e6f10ce4182023c783008200148ee83872661006e33280410f06000c01280050d8e094c8ee8387008a03ac62c81f70d12417c00d88a8808b081c160905e80831e0c0078013004a001436382530d9247741c3878718fe2ec46248c85081209442da9118803722d4af094e326a6541200bc003004a0014363825323ba0e1c83387c52bc2081ca7188a51baa02cc2398351063e005c00d4035800a47741c3931f000e4b9a014c003004a00148ee83411b6a032c0148351047a09e2014c0030682032c6da8191004a2f5c0758013000a1b1c12991dd070e1d4c8e693c5214a158c3a192550ece0ff401480d5053e25fa00bc1910682000c01280050d8e094c36491dd070e1d4c3e295e1040e37cca7189f1114a0884239881f047a0b541fd8fd08017005c6cf92eb02e23bea001c00b0f06002c00291dd0d92000c16292bb06a208a401286c7070e0dcc007803517122cb45c28665228a09443a788a9116622d440387f90d4e09fc381842f00ea51641328472806b1e1c63f8bb1190a094403993d1085e01d423994e30031002e00286c90d8e47741c383730422002c68f8b811a4a2f8c0278c76801700148ee8387042200d418d800a806b00148ee83870d921b1c001822904220b1495d83510666094c01a804516fe2cac0208b4a808b00148ee838706e6046c7fd88b3100e09f4128948e806b2f7468d82511e3a43f40ad8f98800700148ee8387066600943638253000600d406e91cd040e0114975804700a202c47da924080a300148ee8025006a473497583870d8e094c199800301ba081c15f4047800a47741c386c704a60ccc0018025006a037403e4035800a1b248ee83870d8e011c01a82010b6a2d943c38c5918a6315417c8ba4809f094405240358026001436386c9006a327c56d8b5d194a2ed417c8ca0806b00e402380350006001436491dd070e0ccc01286c704a60844025854b08122f7468d82511e3a372497581651f31012e6f290f504da431a023c035000600148ee83870666004c01286c704a61b244529159008e2c2c01c840915b5011e00286c704a6000c8ee8387066622941004035800600148ee838706661b1c1298035114a021a00eca8d063a2b1200dc75302a6164c22240038026001436486c723ba0e1c1b9875300ea117c00e812b2526013c06780d301aa00a400387a50a52000c11880350036003c077854f10fa220445787d309ea060411983d316a500d600d800f01de16d45c0831718ed006e3c194d480170c845a54003800a47741c3801d2526034c3638753019e117c02780d5005201740858253000e4bfc27881a5267e004c0e2834d25d64014113942d041a389c07195e126c611bc19980250016006c02380031f8a43f48ac916522ba40cc17883630096137c5dc4029800a47741a680250d8e1d4c5eb8137005200d449680ad10d100d629a87a4805300141c387532b6a55ac082401d800a47741c395e108be4d8c2378025007a00740148153006900767f7800523ba0e1c9b195e1007a00948e6845f0d8e094c3648051267e068c00e4051800a47741c395e126c61b1c0a98061001e0b040578051062e060c5c48b2d105e2cfa030c00502a647741c3845f26c611bc199802501720c6c19087831695014600782c1015e03bc12e83170b565014514403d9fde074c0e583570c0247a201ac333040e031a014c45f021900761038231010e03bc064811f01e60c5c094400b8016431a00dc2cf20f1004e01280050d92004c97592bb068a4b9400286c90d8e1d4c0a991dd25760d1491086f70a821d0c018801d00521e8c975838713ea09542228593003611cc08e85211b6e020c715401b8dee02a43748060802700148ee8387002603f43a9801b08be02a40498025296600f402e936308de081c01a80510476031c05f80b881fb4d8c19991df26be0a52063c04720f2407c7e240bf806a00148ee8025002602a4a59803d26c60e1c00d82070d8e094c18580510476097407780c70b56419c134905680a300148ee8025015252cc01e93630d8e1b241c38753069601444f191e501a602fc4a986ff05b6129c14e8104817f00143a982472722086c0bf8fff0f9656d201ac0050ea6))) (q (ReplayFast.packedGroup 6 0x38c0538037001e00fc01d804104624cdca1784091d7a2a62020d1651d8a456201fc785158900de4528037046203bc01c803b174631140398b42807713bc0b284d680730c8418b8b892b562d7a01bc04b0072135c6f78d771bd600dc0f2878523c500e60b28f5f1f8e39147c48e611f8100de26b8de91bde364c2ea8c3e800f000c002800706ad00d60429229150e2a4489c8a0e804b2294015825d0037037c8154017800a1b1c1294003800a2414000c00500061d8c0004013806a06449d5401186362d0a000c0050d8e0014009800304a600a43ff815308ca11c40088053002e000401b8025003612dc6b7401b806e190c00d4037806e09bc1398d76806f35cc13d8f98803700e401f803b05fa03d40f480051d76439c3a9827304d635fc6c38d7109be1dc400d93f11af6473c01b8d74807f3eac1398d888073001475d87ff0e06516401c803b82ea35ca01cc0f503d209cc13582f31afa35fc6b883eb0d42006ca0083991aea214c81a885f1ed634cc1d58d808003005c00180130052001400880530ffe054c75d847121ce119412985a500023f347e78d7909be03c4138826d1f723e2c00d8faf01120bac01296590c863f5c01c8fd90d4207b481a4039800a1d4c17e877127e23f2c8e780378666076436682b1045d0096002875326161f14a268e4280374ac4b1d90aa802f000c0098029000a173400880530ffe054c75d847121ce11941298025000200ec00b814b006e093c0a1814704960e6467a8cfb0a1e142c977929910aa10ec2039174802f00143ff801b0b4a00142e6805300761d4c01c803f0f062cb45f586650fca2eec772895314662f640f99235173e1ae400b4039807200fe3c18be6807314ac119878317d600e43a688b110fe450409581ef06a900ee00282530ffe0cc40a580371979009600180130052001400880530ffe054c00284710b9a0dec198815906f600948a0887d115e00ec01f850d17ce1b745f5403f87020dec01f8783176100fe0af837b0f062cb45dd8193173e254c77281a317b20134519403b90fa22bc3c1803997ce3fec5f5402586f600143ff801b8f062f4a008c005000611c423587ff02a6094c00980110c223d440298039004a4c2c00d803b24c90046002800308e211ac12980130022014c01cc03904de51da01cc64d000100460028003005211c423584650ffe054c75d80130b4a00940088053000a1c0c919930b04a6006c01c803b807609cc0af8d82807705d46e940398002096c6fa8fd323020bcc07681d707d61a841cc8c4e80230014001847108d6094c00987530f06003c008944d09e600e401d827323121dc48c5403b8d5e449a01cce150ee2385a008c00f000a094c3ff8153000611ac23880250f8a0044160801ba10636b41399064802300143ff8153000611ac2388025053e0ccc00d82bb05860d740828639002208b200dc005000600a4238846b08ca1ffc0a98ebb23fa0d4c1ac873f06860d1409c801b004b37ac7e181632299006e002829f249e035c08292331e560bf40b74013800a000c00985cd0072064c0509541070e0984014801b15522c345858af7004a0cfc332874f0a5608a43e0835910fe54ba00dc01304c200a4002801b17ba346c1bd809e8037004c0018005070e11c423584650b9a00e4aa081530052098475d801b17be2f2c01280050006004c2e680392a822f2c1c385a504c22f7c33287e5176a5134238819304a608a4119835303ea2cac39f834323be25b419786ff018252cc01f959c804b14ac8a2896f11620cf443f9530803755041c3837b012a0944676814b1af23f4c7e68fcf00f6137c149840923b1004e002826104a6004c0018acd175231cc1bd82510ec60002009c003000a0f24012801b00260ccc14f8243249e1b0c9198b0f08ca1ad2009c041000a00ec12983c900060094142801b00c611c43b181f50486004c1c080a31f7205748374041800a00ec1e48003004a006c3a98207041637cc06995b50dea0d742e3810480770014361801b800600143b1801a806b00149d5924f05fa48ca00dc0050d8e0014012806307921ffc0a982af006a006c0224035800a000c238846b08ca17343a987ff02a60094050806307920ccc14f924f020a11149198953161e1c6caab93bb0702178c0208eab1769006e1c0801b0001009603183c900060014130802501f24da48fe812b045200a43ff85cd007200d415d8045070200ec1288bdd17960e4c8a240459a4a2f7c6768381133100d6002800304c200941a08db526d247f401485cd08d6119423883c901f21d4c3b480350e7a086c0238859039213c402289e31d563282023c05b2706511c71289f50175011601291fd04c20f2407c8035043600143b48003068236d49b4846b08ca11c4031875310b2072427889e307023aac01d8251176900d6002876900060d049b491fd0052173401c846b08ca1d4c3ff805b08e208a409585a50e86556c957852910b20d740e4854f0a8e21f44f188af1d56327c8a28ca080531b24002402580061d8c0024011802209041a083a91b6a0644002875310b240dc0cb809710d224ac0a7401b84a238da009c321062e2e02005c191068200143a98f5124660e948e7896301c9000e00291dd070e1b1c01280030016006c00980eb17ae00a405080350092011c02240498f0a3492023c82f0f0a) (q (ReplayFast.packedGroup 6 0x4d8c9af865f0c5a022c234905902fe006c03f86c9048e517c46486c701a603540078387004a0bec40f8046804b1b9439040218006001c1a580050ea600041c381532576048c9db92d5005e00c43a186b111d21a4c14440138002006c08480fb000e000c9b080d5019e0d2c1a88229000a1d4c3b1808b002618b496a804301c2389c8f58703085e1144359956710262b745518adf0e9e1a8a009c00100360424003800326c2034c00287530ec603541a8818b019e003c1a58229070e022c36486c705aa11cc20283f7003a39e43088013276a02f429491632422071414380210f0a2ac2010c02115560ebc5674021801e1a444548785245e2b2c95585da803f1e14509401382fe004a00ec6030c0a0e5a00dc003000e0d2c1a880050ea600043b1808b00361d9c3038603003a054c0bf86c90d8e004c16a91f300324754239401d8002000c0038351000a1d8c31693b71fea197c23784570032508409192ba8037000c00280010ec6006c9db8ff526e9006e0068007000a1d4c00080030ed21a541a583510ec60e1c045815302fe1b1c009801508de147400c8057040606440c540158cc24d8405a401380be0fdc1cb91c1048d0036001800706a200140008763070e412420e846100da508a003c0050002000c00b8763070e022c31d875d000e1524301823701a24d1c0df8013284611bc23084570a3a0054367957f001a006c6da891b11fe24cc49293db1251006e0038003000a00043a983870ec60344301801328461184367873d239a04f41a6851d002e02041688076802700140008007046e000c3a987630d8e06fc364934701a2180c2a48017070e022c31d875d019e034c06a8e79017a036c308803323b603ec08092b7093e00340078013003a007c00d8aab152e285c56e814b2461006e00280010116000c1c38753002e001c3b180d1046e1b1c0df80cf017a180c73c861101a6036c080875d0c7615249a391db00664adc06a849f001a003c00d8012803f003c118801b8f0a006c509401d8002001c11b80050ea6000c3638763019e02f401992b701a6036c08080fb23b61494068860301160264aab82d7214a08d4038401b8f0a2b445658ac515421d34332852f137a3ec455881a515a5004e3c28ac8801b2294073802b0b76222c42895a1004d001e00287530002000c3b18387000e1d041a1834d068a0d0413092bb01d2495c364800d08de4d8c234845f002600dc01280790036033c06981011312007c00780c7266e08c400e84091cc6489200dc003000a1d4c0008007069a0d04130834501d21d0495d9257001a11bc9b18025070e004c01b845f08d21d8c364873f01164794010801b0cc2197c01e87672b96454c016800f03fa0a8406382a3215216ac735402d800600143a980010ec600349b18007069a0d041a280e9003600f41a187412576495c1c38013006e01e422f846908de007e063825d01de16ac7458e6b145242a4510401b800a000c1c380010ea61114101864b03a1003600280030ea600043b1800706820d341c3800d00ae041a00ac00500060e1c9f1934f2465003600287530006001c1a0834d0ec60e1c0068333249e00b47218106801b000c00287530002001c3a083452576495c1a080e9069a09841a180170ec60e1c1b9863b003e003400d84a9238246fc4e88079099e097c23982e1256e00541f4800f006a00fc01d8d63086a4cdc2d58a908077059441d8edd1d9e00ec768403f81363c8c78d8f491ad600ee26e8ed6806b00d415b8ffd0136010407b9337025a04c40228dd51b0a380c7068d9b00d200fa01ac17102b640ac6be854b266d006e00280030ec6001c1a292bb069a005c01a88a50076037c00d815b029900d6002800300021d8c003834525761b2401a801f00b20d341c3808b001e006407d88cf048a011e3c282a0806b000c002875300021d8c0038343068a0d3413087412576495c00f800d011a1b241a080e9002e0e1c1b9808b0c7611cc95b802107d210fc01a8607294e061ca6182cd05c252e400a800f03fa0a8415185ab056e3ff404d80471e463c6c7968edf1ad6052c06140478b5604b40988041064601146ea8d851b86383410784dd0289011698c8213129901067e281571bd90056452803b003605c400a804100d236fc1348dc11b7635c407b803e8083374c6e88d731b9a03dc033803f83ba002201dc06f1aba09dc1388f10806b00140018763000e0d3405b80fb020d005600a8d9304d2363a006d5df001a11ca00fc003000a00040038741068a4aec92b834101d20d3413087630116009400f95df296636842394025800600140008763070e181446489d103a2136c12f401f800a1d4c0008003000e0d0c1a08741068a4aec92b803700f203a41a6873f002e1d8c1c3801f08a200ec8a98767004a07440668611006900ee00280010006001c1a080370ec61b241a68261070e097c38080d324ce529c8e98106806f0d041a180050ea60b5c06287e8803f000c00287530002001c3a083452576495c1a0834d0686005c3b18079003e2294ab381ff16b216ac5ab401fa452559c5464007800a000c1c38001011618ec3a98763002e001c2b6855d0c5a4edc96a926706ae04ac975801f288e43c492b91eb0b363a8cac19259008614a4a0a842f0d6636642d080550ece1b2439084570de2197c501828d27f2) (ReplayFast.packedGroup 5 0x50ea6000404580030ec6001c1a8834b04c21b2400491c103324a9c4e882c5251218b414c4009800a000c3a980010ec61b24130800706960d441c3808b00121574303896700da04540bf8015039e09643f9400984c200143a980010116000c003834b0036035414180cf00521d8c1a88021003e038c00680170c76004c005801d00320454007936326c2117c03f80250cc2197c316877102fe091ca2f828d1a9a399411580091e1a1a84389400f801e0084001800706a2001400b87630022009a00cc0cf276a02f48b192108023006c0108003000e0d44002875300021d8c00c80fb0052022c1a580d50506007c0078387022a11ccab382d50c5a495c76391eb0a52053c0778231025e00e40088c48803b4d7c4fb8018802700143a980010006006c06780290116001c1a580d505061d8c1a88021003e038c069800d002e0e1c31d81a3038a097c9db82d5003a0fdcb2f801301320cca00ec47326c64d840128f0f0011004e000801b000a000c1c381c5276e034c17d80cf0052003c010800706960d441148753002e1d8c202846907ee597c14380272222026412e82310dbe008c34888b31036435459f8bf9013a3012006c00f0042000c003834b06a200143a98001002e1d8c1c3801308d21a5c1fb965f003a114411b9111276a003415d853b22c6033c80b8099042e48440e28287004e09740118a39024e28da011c027005600b41388171004500b6943838f1b2e15cc6b6402b856e0c7c1c78d9a804f4a0476a831e80270084001800706960d44002875300021d8c045801b01aa0a0c00f801326c603ec00c401f88de042400c4013803e0eb401480010006001c1a880050ec64124007802104520e1c1b9808b0026009400c956703d228f452883d5108622ac3638134804b4d849af845f018d004e0098027064228f451f80251485009e5338a5514b200966ec84ef02b653f200fc0010006001c1a880050ea61d8c824800f00420d2c114838701163d4491993b70e061b2436382d5002a11cc325935f018e004c00f832114aa29f452c8a330812019200fca41147a28fc52185ab29f9004e53c8321148d003e0108003000e0d2c1a880050ea6000400b8763070e022c31d800f0036034c06a80e30316004c00c846f26c611a49af845f0cc2232432f80c70ece00943a187b50bd2009c06c8f0f003e00266a68e6b1cca398c115806b10ce0b940048b911ccd009e001800500021d8c0108013000e0d4400c846f1192022c23490590d92003c1c38046804b000400180050ea61d8c0108013000e0d4400c846f0cc2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42987 : (runProg 6 (evenMask 217) (s42987,get4 s42987 0) p42987).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3902 := (m.poolC true [19] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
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
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h79 h84 h90 h91 h94 h100 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s42987 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3506,Z7298,(R u1 Z3 1)⟩,⟨Z804,(R Z4712 u120 120),Z804,Z804⟩,⟨(R u65 Z1704 65),Z5537,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2384 126),Z6858,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3715,Z7447,(R (R Z188 u76 76) u84 84)⟩,⟨(R Z995 u52 52),(R Z5051 u120 120),(R Z995 u52 52),(R Z995 u52 52)⟩,⟨Z1885,Z5641,Z1885,Z1885⟩,⟨(R u121 Z2551 121),Z6942,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4064 u91 91),Z7588,(R u71 Z365 71)⟩,⟨(R u71 Z1169 71),(R Z5163 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2022 71),Z5812,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2821 u120 120),Z7072,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u12 Z572 12),Z4396,Z7749,(R u12 Z572 12)⟩,⟨(R u12 Z1411 12),(R Z5295 u120 120),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2217,Z6758,Z2217,Z2217⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7198,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3547,Z7327,(R u65 Z23 65)⟩,⟨(R u65 Z853 65),Z4924,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1751 100),(R Z5563 u120 120),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2425 u63 63),Z6886,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨Z269,Z3756,Z7478,Z269⟩,⟨Z1062,(R (R Z5089 u84 84) u91 91),Z1062,Z1062⟩,⟨Z1920,Z5733,Z1920,Z1920⟩,⟨Z2632,Z6982,Z2632,Z2632⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4132 u84 84) u91 91),Z7619,(R u65 Z427 65)⟩,⟨Z1200,(R (R Z5190 u84 84) u120 120),Z1200,Z1200⟩,⟨(R u100 Z2069 100),Z5841,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R Z2874 u120 120),Z7101,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R Z647 u79 79),Z4528,Z7804,(R Z647 u79 79)⟩,⟨Z1490,(R Z5429 u91 91),Z1490,Z1490⟩,⟨Z2240,Z6781,Z2240,Z2240⟩,⟨Z3352,Z7220,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,Z7383,(R u1 Z40 1)⟩,⟨(R u90 Z907 90),Z4982,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u100 Z1793 100),Z5601,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u64 Z2462 64),Z6904,(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨(R u7 Z306 7),Z3805,Z7511,(R u7 Z306 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5112 u84 84) u120 120),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1957,(R Z5758 u120 120),Z1957,Z1957⟩,⟨Z2665,Z7017,Z2665,Z2665⟩⟩,⟨⟨Z493,(R Z4172 u84 84),Z7673,Z493⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5233,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u121 Z2125 121),Z6713,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2963 121),Z7146,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z685,Z4603,Z685,Z685⟩,⟨(R u127 Z1583 127),(R Z5466 u91 91),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2271,Z6801,Z2271,Z2271⟩,⟨Z3401,Z7242,Z3401,Z3401⟩⟩⟩,⟨⟨⟨Z87,Z3665,Z7416,Z87⟩,⟨(R Z966 u84 84),(R Z5026 u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z5619,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R Z2506 u128 128),Z6923,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z3854,Z7551,(R (R u71 Z333 71) u79 79)⟩,⟨Z1129,(R Z5144 u84 84),Z1129,Z1129⟩,⟨(R u7 Z1986 7),Z5790,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2755,Z7052,Z2755,Z2755⟩⟩,⟨⟨(R u12 Z553 12),(R Z4340 u91 91),Z7719,(R u12 Z553 12)⟩,⟨Z1352,Z5266,Z1352,Z1352⟩,⟨Z2180,Z6736,Z2180,Z2180⟩,⟨(R u116 Z3106 116),Z7178,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z720 7),Z4655,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5490 u91 91),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2321 u61 61),Z6829,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3451,Z7261,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3517,Z7302,(R u1 Z7 1)⟩,⟨(R Z808 u79 79),(R Z4722 u120 120),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1729,Z5542,Z1729,Z1729⟩,⟨(R u126 Z2391 126),Z6865,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3722,Z7455,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1038,(R Z5059 u84 84),Z1038,Z1038⟩,⟨Z1895,(R Z5647 u120 120),Z1895,Z1895⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6953,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z369 71),Z4088,Z7592,(R u71 Z369 71)⟩,⟨(R u71 Z1175 71),(R Z5170 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2033,Z5823,Z2033,Z2033⟩,⟨Z2831,Z7076,Z2831,Z2831⟩⟩,⟨⟨Z609,Z4414,Z7760,Z609⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5304 u120 120),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2223,Z6763,Z2223,Z2223⟩,⟨Z3317,Z7204,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3577,Z7334,(R u65 Z28 65)⟩,⟨Z864,(R Z4934 u120 120),Z864,Z864⟩,⟨Z1756,Z5570,Z1756,Z1756⟩,⟨Z2429,Z6890,Z2429,Z2429⟩⟩,⟨⟨Z287,Z3775,Z7489,Z287⟩,⟨Z1072,(R (R Z5095 u84 84) u91 91),Z1072,Z1072⟩,⟨Z1924,Z5738,Z1924,Z1924⟩,⟨(R Z2638 u52 52),Z6992,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨Z436,(R Z4148 u84 84),Z7626,Z436⟩,⟨Z1206,(R Z5214 u91 91),Z1206,Z1206⟩,⟨Z2083,(R Z5847 u120 120),Z2083,Z2083⟩,⟨(R u57 Z2939 57),Z7114,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z652,(R Z4544 u120 120),Z7818,Z652⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5436 u91 91),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2245,Z6785,Z2245,Z2245⟩,⟨Z3372,Z7224,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,Z7398,(R u1 Z44 1)⟩,⟨Z917,Z4986,Z917,Z917⟩,⟨(R u100 Z1799 100),(R Z5605 u120 120),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2481,Z6908,Z2481,Z2481⟩⟩,⟨⟨(R u7 Z315 7),Z3821,Z7515,(R u7 Z315 7)⟩,⟨Z1108,(R Z5118 u84 84),Z1108,Z1108⟩,⟨Z1965,Z5769,Z1965,Z1965⟩,⟨(R u116 (R u100 Z2706 100) 116),Z7026,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4182 u84 84),Z7689,(R u12 Z500 12)⟩,⟨(R u121 Z1280 121),Z5239,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2136,Z6718,Z2136,Z2136⟩,⟨(R u57 Z3021 57),Z7159,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z696,(R Z4612 u120 120),Z696,Z696⟩,⟨Z1606,(R Z5473 u91 91),Z1606,Z1606⟩,⟨(R u100 Z2279 100),Z6807,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3428,Z7247,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3677,Z7420,(R u7 (R u1 Z100 1) 7)⟩,⟨Z971,Z5034,Z971,Z971⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5625,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u57 Z2516 57),Z6927,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 Z337 7),Z3861,Z7561,(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),(R Z5149 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),Z5794,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2764,Z7056,Z2764,Z2764⟩⟩,⟨⟨(R u12 Z557 12),(R Z4351 u91 91),Z7729,(R u12 Z557 12)⟩,⟨Z1363,(R Z5274 u120 120),Z1363,Z1363⟩,⟨(R Z2187 u122 122),Z6742,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7184,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z758,Z4666,Z758,Z758⟩,⟨Z1659,(R Z5497 u91 91),Z1659,Z1659⟩,⟨Z2332,Z6833,Z2332,Z2332⟩,⟨Z3458,Z7272,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3524,Z7308,(R u1 Z14 1)⟩,⟨(R u1 Z817 1),(R (R Z4906 u84 84) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1736 u36 36),Z5547,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2401,Z6873,Z2401,Z2401⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3737,Z7463,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1047,(R Z5064 u84 84),Z1047,Z1047⟩,⟨Z1900,Z5715,Z1900,Z1900⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6961,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u1 Z392 1),Z4108,Z7599,(R u1 Z392 1)⟩,⟨Z1187,(R (R Z5175 u84 84) u120 120),Z1187,Z1187⟩,⟨(R Z2052 u36 36),(R Z5829 u120 120),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R Z2849 u63 63),Z7082,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z623,Z4446,Z7776,Z623⟩,⟨Z1464,(R Z5418 u91 91),Z1464,Z1464⟩,⟨Z2232,Z6767,Z2232,Z2232⟩,⟨Z3322,Z7209,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3593,Z7347,(R u65 Z32 65)⟩,⟨Z876,(R Z4962 u91 91),Z876,Z876⟩,⟨Z1776,Z5575,Z1776,Z1776⟩,⟨Z2438,Z6894,Z2438,Z2438⟩⟩,⟨⟨Z292,Z3782,Z7494,Z292⟩,⟨Z1076,(R Z5102 u84 84),Z1076,Z1076⟩,⟨Z1937,Z5745,Z1937,Z1937⟩,⟨(R u116 Z2644 116),Z6997,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u12 Z455 12),(R Z4156 u84 84),Z7637,(R u12 Z455 12)⟩,⟨(R Z1229 u84 84),Z5222,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2100 57),Z5855,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2946 57),Z7131,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z663,Z4571,Z663,Z663⟩,⟨Z1556,(R (R Z5440 u91 91) u120 120),Z1556,Z1556⟩,⟨(R u12 Z2252 12),Z6792,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3378,Z7232,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3642,Z7403,(R u65 Z64 65)⟩,⟨Z926,Z5006,Z926,Z926⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5610,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2489,Z6913,Z2489,Z2489⟩⟩,⟨⟨(R u71 Z319 71),Z3825,Z7519,(R u71 Z319 71)⟩,⟨Z1115,(R Z5122 u84 84),Z1115,Z1115⟩,⟨Z1972,Z5777,Z1972,Z1972⟩,⟨Z2735,Z7040,Z2735,Z2735⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4242 u120 120),Z7698,(R (R Z541 u76 76) u79 79)⟩,⟨(R u90 Z1328 90),Z5243,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2160 u58 58),Z6725,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z3034 57),Z7164,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z703 u94 94),Z4631,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1623,(R Z5477 u91 91),Z1623,Z1623⟩,⟨(R Z2291 u76 76),Z6812,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3437,Z7251,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3692,Z7436,(R u71 (R u65 Z126 65) 71)⟩,⟨Z976,(R Z5039 u120 120),Z976,Z976⟩,⟨(R u116 (R u100 Z1864 100) 116),Z5632,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u121 Z2535 121),Z6934,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z341 7),Z3868,Z7572,(R u7 Z341 7)⟩,⟨(R u7 Z1146 7),(R (R Z5154 u84 84) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2007 71),(R Z5799 u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2770 u125 125),Z7061,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z4360 u91 91) u120 120),Z7736,(R u12 Z561 12)⟩,⟨Z1367,Z5280,Z1367,Z1367⟩,⟨Z2196,Z6750,Z2196,Z2196⟩,⟨(R u127 Z3257 127),Z7190,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u12 Z770 12),Z4686,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u65 Z1689 65),(R Z5504 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2342 u125 125),Z6838,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3489,Z7282,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3531,Z7320,(R u65 Z19 65)⟩,⟨(R u65 Z845 65),(R Z4916 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1743,Z5555,Z1743,Z1743⟩,⟨Z2408,Z6878,Z2408,Z2408⟩⟩,⟨⟨Z262,Z3750,Z7470,Z262⟩,⟨Z1054,(R Z5068 u84 84),Z1054,Z1054⟩,⟨Z1908,Z5725,Z1908,Z1908⟩,⟨(R Z2611 u122 122),Z6971,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u65 Z418 65),Z4116,Z7608,(R u65 Z418 65)⟩,⟨Z1194,(R (R Z5184 u84 84) u120 120),Z1194,Z1194⟩,⟨(R u100 Z2057 100),(R Z5835 u120 120),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u127 Z2865 127),Z7089,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z632,(R Z4458 u120 120),Z7784,Z632⟩,⟨(R Z1473 u61 61),(R Z5424 u91 91),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2236,Z6773,Z2236,Z2236⟩,⟨Z3337,Z7216,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3608,Z7357,(R u1 Z36 1)⟩,⟨(R Z885 u26 26),(R Z4976 u120 120),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1788 u36 36),(R Z5581 u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2449 u79 79),Z6898,(R Z2449 u79 79),(R Z2449 u79 79)⟩⟩,⟨⟨Z296,Z3789,Z7501,Z296⟩,⟨Z1088,(R Z5107 u84 84),Z1088,Z1088⟩,⟨Z1951,Z5754,Z1951,Z1951⟩,⟨(R u116 Z2648 116),Z7005,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4166 u84 84),Z7654,(R u90 Z483 90)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5227,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 Z2117 121),(R Z5863 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2956 121),Z7138,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z679,Z4582,Z679,Z679⟩,⟨(R Z1577 u63 63),(R Z5460 u91 91),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u12 Z2261 12),Z6796,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3385,Z7238,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,Z7411,(R u65 Z68 65)⟩,⟨Z942,(R Z5018 u120 120),Z942,Z942⟩,⟨(R u100 Z1851 100),(R Z5614 u120 120),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2501 u128 128),Z6919,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u71 Z326 71),Z3835,Z7535,(R u71 Z326 71)⟩,⟨(R Z1124 u94 94),(R Z5139 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1976,(R Z5783 u120 120),Z1976,Z1976⟩,⟨(R (R Z2744 u54 54) u61 61),Z7044,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u12 Z549 12),Z4248,Z7708,(R u12 Z549 12)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5259,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2171,Z6732,Z2171,Z2171⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7174,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u7 Z713 7),Z4642,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1638,(R (R Z5485 u91 91) u120 120),Z1638,Z1638⟩,⟨(R (R Z2316 u46 46) u61 61),Z6818,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3445,Z7256,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3708,Z7440,(R u12 Z155 12)⟩,⟨Z984,(R Z5044 u120 120),Z984,Z984⟩,⟨Z1874,Z5636,Z1874,Z1874⟩,⟨(R u121 Z2544 121),Z6938,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z3903 u84 84),Z7582,(R u71 Z361 71)⟩,⟨(R u71 Z1161 71),(R Z5159 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2016 71),Z5805,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2807 126),Z7068,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u12 Z565 12),Z4384,Z7743,(R u12 Z565 12)⟩,⟨Z1401,Z5286,Z1401,Z1401⟩,⟨Z2210,Z6754,Z2210,Z2210⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7194,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z782,(R Z4699 u120 120),Z782,Z782⟩,⟨(R u65 Z1698 65),(R Z5518 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2347 u125 125),Z6850,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3500,Z7294,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3509,Z7299,(R u1 Z4 1)⟩,⟨(R (R Z805 u76 76) u79 79),Z4714,(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1706,Z5538,Z1706,Z1706⟩,⟨(R u126 Z2386 126),Z6859,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨Z194,Z3716,Z7448,Z194⟩,⟨(R Z996 u52 52),Z5052,(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1888,Z5643,Z1888,Z1888⟩,⟨Z2556,Z6947,Z2556,Z2556⟩⟩,⟨⟨(R u71 Z366 71),Z4068,Z7589,(R u71 Z366 71)⟩,⟨(R u71 Z1171 71),(R Z5166 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2023 71),(R Z5814 u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2825,Z7073,Z2825,Z2825⟩⟩,⟨⟨Z599,Z4403,Z7750,Z599⟩,⟨Z1412,Z5296,Z1412,Z1412⟩,⟨Z2219,Z6759,Z2219,Z2219⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7201,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3550,Z7328,(R u65 Z25 65)⟩,⟨(R u65 Z854 65),Z4926,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1752 100),Z5564,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2426 u63 63),Z6887,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨Z270,Z3757,Z7479,Z270⟩,⟨Z1064,(R (R Z5091 u84 84) u91 91),Z1064,Z1064⟩,⟨Z1921,Z5734,Z1921,Z1921⟩,⟨(R Z2634 u52 52),Z6983,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4134 u84 84),Z7620,(R u65 Z428 65)⟩,⟨Z1202,(R Z5209 u91 91),Z1202,Z1202⟩,⟨Z2071,Z5843,Z2071,Z2071⟩,⟨(R u64 Z2886 64),Z7103,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R Z649 u79 79),Z4532,Z7808,(R Z649 u79 79)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5432 u91 91),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2241,Z6782,Z2241,Z2241⟩,⟨Z3353,Z7221,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,Z7384,(R u1 Z41 1)⟩,⟨(R u90 Z908 90),Z4983,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u100 Z1794 100),Z5602,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2463,Z6905,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z309 7),Z3806,Z7512,(R u7 Z309 7)⟩,⟨Z1103,(R Z5113 u84 84),Z1103,Z1103⟩,⟨Z1960,Z5759,Z1960,Z1960⟩,⟨(R u116 Z2694 116),Z7022,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4176 u84 84),Z7674,(R u12 Z496 12)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5236,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u121 Z2126 121),Z6715,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7147,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z689,Z4604,Z689,Z689⟩,⟨(R u127 Z1588 127),(R Z5469 u91 91),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u100 Z2273 100),Z6802,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3424,Z7243,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z88,Z3666,Z7417,Z88⟩,⟨(R (R Z967 u84 84) u91 91),Z5027,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u100 Z1857 100),Z5621,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2507,Z6924,Z2507,Z2507⟩⟩,⟨⟨Z334,Z3858,Z7552,Z334⟩,⟨(R u7 Z1132 7),(R (R Z5145 u84 84) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),Z5791,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2757,Z7053,Z2757,Z2757⟩⟩,⟨⟨(R u12 Z554 12),(R Z4342 u91 91),Z7720,(R u12 Z554 12)⟩,⟨Z1358,Z5268,Z1358,Z1358⟩,⟨(R Z2183 u122 122),Z6737,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u116 Z3117 116),Z7179,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u7 Z722 7),Z4660,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5491 u91 91) u120 120),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2323,Z6830,Z2323,Z2323⟩,⟨Z3452,Z7265,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3519,Z7303,(R u1 Z10 1)⟩,⟨(R (R Z809 u76 76) u79 79),(R Z4723 u120 120),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1732,Z5543,Z1732,Z1732⟩,⟨(R u126 Z2393 126),Z6869,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3725,Z7456,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1041,(R Z5060 u84 84),Z1041,Z1041⟩,⟨Z1897,Z5648,Z1897,Z1897⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6955,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z370 71),Z4092,Z7593,(R u71 Z370 71)⟩,⟨Z1182,(R Z5172 u84 84),Z1182,Z1182⟩,⟨Z2038,Z5824,Z2038,Z2038⟩,⟨Z2832,Z7077,Z2832,Z2832⟩⟩,⟨⟨Z615,Z4416,Z7762,Z615⟩,⟨Z1447,Z5305,Z1447,Z1447⟩,⟨Z2224,Z6764,Z2224,Z2224⟩,⟨Z3318,Z7205,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3579,Z7337,(R u65 Z29 65)⟩,⟨Z865,Z4935,Z865,Z865⟩,⟨Z1758,Z5572,Z1758,Z1758⟩,⟨(R u127 Z2430 127),Z6891,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨Z288,Z3776,Z7490,Z288⟩,⟨Z1073,(R (R Z5096 u84 84) u91 91),Z1073,Z1073⟩,⟨Z1925,(R Z5740 u120 120),Z1925,Z1925⟩,⟨(R u116 Z2640 116),Z6993,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z440,(R Z4150 u84 84),Z7627,Z440⟩,⟨Z1207,(R Z5215 u91 91),Z1207,Z1207⟩,⟨(R u57 Z2086 57),Z5848,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2940 57),Z7122,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z653,Z4545,Z7819,Z653⟩,⟨(R Z1499 u125 125),(R Z5437 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u12 Z2246 12),Z6787,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3373,Z7226,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,Z7399,(R u1 Z45 1)⟩,⟨Z919,Z4987,Z919,Z919⟩,⟨Z1817,Z5606,Z1817,Z1817⟩,⟨Z2484,Z6909,Z2484,Z2484⟩⟩,⟨⟨(R u7 Z316 7),Z3822,Z7516,(R u7 Z316 7)⟩,⟨Z1109,(R Z5119 u84 84),Z1109,Z1109⟩,⟨Z1966,(R Z5771 u120 120),Z1966,Z1966⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),Z7037,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4184 u84 84),Z7691,(R u12 Z503 12)⟩,⟨(R u90 Z1316 90),Z5240,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2151,Z6719,Z2151,Z2151⟩,⟨(R u57 Z3022 57),Z7160,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z699 u94 94),Z4614,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1612,(R Z5474 u91 91),Z1612,Z1612⟩,⟨Z2280,Z6808,Z2280,Z2280⟩,⟨Z3430,Z7248,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3689,Z7425,(R u7 (R u1 Z101 1) 7)⟩,⟨Z972,Z5036,Z972,Z972⟩,⟨(R u116 (R u100 Z1861 100) 116),Z5628,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u57 Z2518 57),Z6928,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z338 7),Z3862,Z7567,(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),(R Z5150 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),Z5796,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2766 u125 125),Z7058,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u12 Z558 12),(R Z4354 u91 91),Z7733,(R u12 Z558 12)⟩,⟨Z1364,Z5275,Z1364,Z1364⟩,⟨(R Z2188 u122 122),Z6744,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u127 Z3254 127),Z7187,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u12 Z759 12),Z4668,(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R u1 Z1663 1),(R (R Z5500 u91 91) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2334,Z6834,Z2334,Z2334⟩,⟨Z3469,Z7278,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3527,Z7309,(R u1 Z15 1)⟩,⟨(R u1 Z823 1),(R Z4908 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1739 100),(R Z5548 u120 120),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2402,Z6874,Z2402,Z2402⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3738,Z7464,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1049,(R Z5065 u84 84),Z1049,Z1049⟩,⟨Z1902,Z5719,Z1902,Z1902⟩,⟨(R u116 Z2590 116),Z6965,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4110 u120 120),Z7600,(R u1 Z398 1)⟩,⟨Z1189,(R Z5176 u84 84),Z1189,Z1189⟩,⟨(R Z2053 u36 36),Z5830,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R Z2850 u63 63),Z7083,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z624,Z4450,Z7778,Z624⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5420 u91 91),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2233,Z6768,Z2233,Z2233⟩,⟨Z3325,Z7210,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3594,Z7349,(R u65 Z33 65)⟩,⟨Z877,(R (R Z4963 u91 91) u120 120),Z877,Z877⟩,⟨Z1777,Z5577,Z1777,Z1777⟩,⟨(R u127 Z2439 127),Z6895,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨Z293,Z3783,Z7495,Z293⟩,⟨Z1077,(R Z5104 u84 84),Z1077,Z1077⟩,⟨(R (R Z1945 u46 46) u54 54),Z5748,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u116 Z2645 116),Z6998,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4160 u84 84),Z7639,(R u90 Z472 90)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5224,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u57 Z2102 57),(R Z5857 u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2947 57),Z7132,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4576,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1564,(R Z5441 u91 91),Z1564,Z1564⟩,⟨Z2254,Z6793,Z2254,Z2254⟩,⟨Z3380,Z7234,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3644,Z7405,(R u65 Z65 65)⟩,⟨Z938,Z5007,Z938,Z938⟩,⟨(R u100 Z1848 100),Z5611,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2493,Z6914,Z2493,Z2493⟩⟩,⟨⟨(R u71 Z321 71),Z3827,Z7525,(R u71 Z321 71)⟩,⟨Z1118,(R Z5123 u84 84),Z1118,Z1118⟩,⟨Z1973,Z5779,Z1973,Z1973⟩,⟨(R (R Z2740 u54 54) u61 61),Z7041,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u91 91),(R Z4244 u120 120),Z7699,(R (R (R Z544 u76 76) u79 79) u91 91)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5244 u120 120),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6726,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7167,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R Z704 u94 94),Z4636,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u64 Z1626 64),(R (R Z5478 u91 91) u120 120),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2295,Z6813,Z2295,Z2295⟩,⟨Z3439,Z7252,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3694,Z7437,(R u71 (R u65 Z127 65) 71)⟩,⟨Z978,Z5040,Z978,Z978⟩,⟨(R u100 Z1866 100),Z5633,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u121 Z2538 121),Z6935,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z342 7),Z3875,Z7578,(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),(R Z5155 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2010 71),Z5800,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2771 u125 125),Z7062,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u12 Z562 12),(R Z4362 u91 91),Z7737,(R u12 Z562 12)⟩,⟨Z1394,(R Z5282 u120 120),Z1394,Z1394⟩,⟨Z2198,Z6751,Z2198,Z2198⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7191,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u12 Z771 12),Z4688,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u65 Z1692 65),(R (R Z5506 u91 91) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2344 u125 125),Z6842,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3491,Z7283,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3534,Z7322,(R u65 Z20 65)⟩,⟨(R u65 Z847 65),(R Z4917 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1746,(R Z5556 u120 120),Z1746,Z1746⟩,⟨Z2412,Z6880,Z2412,Z2412⟩⟩,⟨⟨Z265,Z3752,Z7474,Z265⟩,⟨Z1056,(R Z5069 u84 84),Z1056,Z1056⟩,⟨Z1909,(R Z5729 u120 120),Z1909,Z1909⟩,⟨Z2613,Z6972,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z421 65),(R Z4124 u84 84),Z7612,(R u65 Z421 65)⟩,⟨Z1195,(R Z5185 u84 84),Z1195,Z1195⟩,⟨Z2058,Z5838,Z2058,Z2058⟩,⟨(R u127 Z2866 127),Z7091,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z635,(R Z4460 u120 120),Z7786,Z635⟩,⟨Z1484,(R Z5426 u91 91),Z1484,Z1484⟩,⟨Z2237,Z6775,Z2237,Z2237⟩,⟨Z3339,Z7217,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3609,Z7364,(R u1 Z37 1)⟩,⟨Z887,Z4977,Z887,Z887⟩,⟨(R Z1790 u36 36),Z5582,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2454,Z6900,Z2454,Z2454⟩⟩,⟨⟨Z297,Z3792,Z7503,Z297⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5108 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1952,Z5755,Z1952,Z1952⟩,⟨(R u116 Z2649 116),Z7010,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4168 u84 84),Z7661,(R u90 Z485 90)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5229,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 Z2119 121),Z5864,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2957 121),Z7139,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z680,Z4584,Z680,Z680⟩,⟨(R Z1578 u63 63),(R (R Z5461 u91 91) u120 120),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2263 u36 36),Z6798,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3386,Z7239,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3651,Z7412,(R u65 Z69 65)⟩,⟨Z943,Z5019,Z943,Z943⟩,⟨(R u116 (R u100 Z1852 100) 116),Z5615,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R Z2503 u128 128),Z6920,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u71 Z328 71),Z3837,Z7542,(R u71 Z328 71)⟩,⟨(R Z1126 u94 94),(R Z5141 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1977,Z5784,Z1977,Z1977⟩,⟨Z2746,Z7047,Z2746,Z2746⟩⟩,⟨⟨(R u12 Z550 12),(R Z4316 u91 91),Z7712,(R u12 Z550 12)⟩,⟨Z1346,Z5260,Z1346,Z1346⟩,⟨Z2173,Z6733,Z2173,Z2173⟩,⟨(R u121 Z3058 121),Z7175,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4644,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1640,(R Z5486 u91 91),Z1640,Z1640⟩,⟨(R (R Z2318 u46 46) u61 61),Z6820,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3446,Z7257,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3710,Z7444,(R u12 Z158 12)⟩,⟨Z987,Z5045,Z987,Z987⟩,⟨Z1876,Z5638,Z1876,Z1876⟩,⟨(R u121 Z2547 121),Z6939,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z362 71),Z3955,Z7583,(R u71 Z362 71)⟩,⟨(R u71 Z1163 71),(R Z5160 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2018 71),(R Z5808 u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2815 126),Z7069,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u12 Z566 12),Z4388,Z7744,(R u12 Z566 12)⟩,⟨(R u12 Z1402 12),(R Z5289 u120 120),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2212,Z6755,Z2212,Z2212⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7195,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z798,(R Z4700 u120 120),Z798,Z798⟩,⟨(R u65 Z1700 65),Z5519,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2377 126),Z6852,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3501,Z7295,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3512,Z7300,(R u1 Z5 1)⟩,⟨(R (R Z806 u76 76) u79 79),Z4716,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1712,(R Z5539 u120 120),Z1712,Z1712⟩,⟨(R u126 Z2388 126),Z6862,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3718,Z7449,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R Z5054 u120 120),Z1023,Z1023⟩,⟨Z1893,(R Z5644 u120 120),Z1893,Z1893⟩,⟨Z2560,Z6948,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z367 71),Z4080,Z7590,(R u71 Z367 71)⟩,⟨(R u71 Z1172 71),(R Z5168 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2024,(R Z5820 u120 120),Z2024,Z2024⟩,⟨Z2826,Z7074,Z2826,Z2826⟩⟩,⟨⟨Z602,Z4408,Z7754,Z602⟩,⟨(R u12 Z1414 12),(R Z5300 u120 120),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2220,Z6760,Z2220,Z2220⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7202,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3572,Z7332,(R u65 Z26 65)⟩,⟨(R u65 Z856 65),Z4927,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1753 100),Z5567,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2427 u63 63),Z6888,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨Z271,Z3759,Z7483,Z271⟩,⟨Z1067,(R (R Z5092 u84 84) u91 91),Z1067,Z1067⟩,⟨Z1922,(R Z5735 u120 120),Z1922,Z1922⟩,⟨(R Z2635 u52 52),Z6986,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4136 u84 84),Z7623,(R u65 Z430 65)⟩,⟨Z1203,(R Z5212 u91 91),Z1203,Z1203⟩,⟨(R u100 Z2074 100),(R Z5844 u120 120),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2888,Z7107,Z2888,Z2888⟩⟩,⟨⟨Z650,Z4535,Z7809,Z650⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5433 u91 91),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2242,Z6783,Z2242,Z2242⟩,⟨Z3357,Z7222,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,Z7385,(R u1 Z42 1)⟩,⟨(R u90 Z910 90),Z4984,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u100 Z1796 100),Z5603,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2472,Z6906,Z2472,Z2472⟩⟩,⟨⟨(R u7 Z312 7),Z3809,Z7513,(R u7 Z312 7)⟩,⟨Z1105,(R Z5116 u84 84),Z1105,Z1105⟩,⟨Z1962,(R Z5765 u120 120),Z1962,Z1962⟩,⟨(R u116 (R u100 Z2695 100) 116),Z7023,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨(R u12 Z497 12),(R (R Z4178 u84 84) u120 120),Z7675,(R u12 Z497 12)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5237,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u121 Z2128 121),Z6716,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3018,Z7152,Z3018,Z3018⟩⟩,⟨⟨Z691,Z4608,Z691,Z691⟩,⟨(R u127 Z1594 127),(R (R Z5470 u91 91) u120 120),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2274,Z6805,Z2274,Z2274⟩,⟨Z3425,Z7244,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3670,Z7418,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z968 u84 84) u91 91),Z5030,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5622 u120 120),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u57 Z2509 57),Z6925,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z335 7),Z3859,Z7553,(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),(R Z5146 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),Z5792,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2758,Z7054,Z2758,Z2758⟩⟩,⟨⟨(R u12 Z555 12),(R Z4344 u91 91),Z7723,(R u12 Z555 12)⟩,⟨Z1359,Z5270,Z1359,Z1359⟩,⟨(R Z2185 u122 122),Z6738,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R Z3120 u122 122) u128 128),Z7182,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4662 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1657 u128 128),(R Z5492 u91 91),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2325,Z6831,Z2325,Z2325⟩,⟨Z3454,Z7266,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3521,Z7306,(R u1 Z12 1)⟩,⟨Z811,(R Z4724 u120 120),Z811,Z811⟩,⟨(R Z1734 u36 36),Z5544,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u126 Z2394 126),Z6870,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3733,Z7457,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1044,(R Z5062 u84 84),Z1044,Z1044⟩,⟨Z1898,(R Z5650 u120 120),Z1898,Z1898⟩,⟨(R (R Z2584 u52 52) u58 58),Z6959,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨Z386,Z4096,Z7594,Z386⟩,⟨Z1183,(R Z5173 u84 84),Z1183,Z1183⟩,⟨Z2044,(R Z5825 u120 120),Z2044,Z2044⟩,⟨Z2838,Z7078,Z2838,Z2838⟩⟩,⟨⟨Z620,Z4425,Z7770,Z620⟩,⟨Z1458,Z5308,Z1458,Z1458⟩,⟨Z2225,Z6765,Z2225,Z2225⟩,⟨Z3319,Z7206,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3589,Z7342,(R u65 Z30 65)⟩,⟨Z868,(R Z4953 u91 91),Z868,Z868⟩,⟨Z1763,Z5573,Z1763,Z1763⟩,⟨(R u127 Z2433 127),Z6892,(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨Z289,Z3778,Z7491,Z289⟩,⟨Z1074,(R (R (R Z5099 u84 84) u91 91) u120 120),Z1074,Z1074⟩,⟨Z1928,Z5741,Z1928,Z1928⟩,⟨(R u116 Z2642 116),Z6995,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u12 Z444 12),(R Z4152 u84 84),Z7633,(R u12 Z444 12)⟩,⟨Z1210,(R (R Z5219 u91 91) u120 120),Z1210,Z1210⟩,⟨(R u57 Z2089 57),(R Z5850 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2941 57),Z7124,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z654,Z4546,Z7833,Z654⟩,⟨Z1553,(R Z5438 u91 91),Z1553,Z1553⟩,⟨Z2248,Z6788,Z2248,Z2248⟩,⟨Z3375,Z7227,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3635,Z7400,(R u65 Z62 65)⟩,⟨Z921,(R Z4988 u120 120),Z921,Z921⟩,⟨(R u100 Z1845 100),Z5608,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2485,Z6911,Z2485,Z2485⟩⟩,⟨⟨(R u7 Z317 7),Z3823,Z7517,(R u7 Z317 7)⟩,⟨Z1112,(R Z5120 u84 84),Z1112,Z1112⟩,⟨Z1968,Z5772,Z1968,Z1968⟩,⟨Z2719,Z7038,Z2719,Z2719⟩⟩,⟨⟨Z519,Z4226,Z7692,Z519⟩,⟨(R u90 Z1317 90),Z5241,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6720,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3032 57),Z7162,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z701 u94 94),Z4616,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1614,(R Z5475 u91 91),Z1614,Z1614⟩,⟨(R u100 Z2282 100),Z6810,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3433,Z7249,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3690,Z7428,(R u71 (R u65 Z115 65) 71)⟩,⟨Z973,Z5037,Z973,Z973⟩,⟨(R u100 Z1862 100),(R Z5629 u120 120),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u57 Z2521 57),Z6932,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z339 7),Z3863,Z7568,(R u7 Z339 7)⟩,⟨(R u7 Z1143 7),(R Z5151 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),Z5797,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2767 u125 125),Z7059,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u12 Z559 12),(R Z4356 u91 91),Z7734,(R u12 Z559 12)⟩,⟨Z1365,Z5278,Z1365,Z1365⟩,⟨Z2189,Z6748,Z2189,Z2189⟩,⟨(R u127 Z3255 127),Z7188,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u12 Z765 12),Z4675,(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R u1 Z1666 1),(R Z5501 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2336,Z6835,Z2336,Z2336⟩,⟨Z3472,Z7279,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3528,Z7311,(R u1 Z17 1)⟩,⟨(R u65 Z840 65),(R Z4914 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1740 100),Z5549,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2403,Z6875,Z2403,Z2403⟩⟩,⟨⟨Z247,Z3739,Z7465,Z247⟩,⟨Z1051,(R Z5066 u84 84),Z1051,Z1051⟩,⟨Z1903,(R Z5722 u120 120),Z1903,Z1903⟩,⟨(R u116 Z2599 116),Z6967,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨Z410,(R Z4112 u120 120),Z7601,Z410⟩,⟨Z1191,(R (R Z5180 u84 84) u120 120),Z1191,Z1191⟩,⟨Z2054,(R Z5832 u120 120),Z2054,Z2054⟩,⟨(R Z2851 u63 63),Z7084,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z625,Z4451,Z7782,Z625⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5421 u91 91),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2234,Z6770,Z2234,Z2234⟩,⟨Z3326,Z7211,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3595,Z7350,(R u65 Z34 65)⟩,⟨Z880,(R Z4964 u91 91),Z880,Z880⟩,⟨Z1779,(R Z5578 u120 120),Z1779,Z1779⟩,⟨(R u127 Z2441 127),Z6896,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨Z294,Z3784,Z7496,Z294⟩,⟨Z1079,(R Z5105 u84 84),Z1079,Z1079⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5750 u120 120),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u116 Z2646 116),Z7003,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z473,(R Z4162 u84 84),Z7646,Z473⟩,⟨(R (R Z1231 u84 84) u120 120),Z5225,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2112 121),Z5858,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7133,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4578 u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1565,(R Z5457 u91 91),Z1565,Z1565⟩,⟨(R u12 Z2255 12),Z6794,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3382,Z7235,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3645,Z7406,(R u65 Z66 65)⟩,⟨Z940,(R Z5009 u120 120),Z940,Z940⟩,⟨(R u100 Z1849 100),Z5612,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2495,Z6916,Z2495,Z2495⟩⟩,⟨⟨(R u71 Z322 71),Z3830,Z7526,(R u71 Z322 71)⟩,⟨Z1121,(R (R Z5124 u84 84) u120 120),Z1121,Z1121⟩,⟨Z1974,(R Z5780 u120 120),Z1974,Z1974⟩,⟨(R (R Z2741 u54 54) u61 61),Z7042,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u12 Z547 12),Z4245,Z7701,(R u12 Z547 12)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5245,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6727,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3047 121),Z7169,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4638 u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1627 u30 30),(R Z5479 u91 91),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2310,Z6814,Z2310,Z2310⟩,⟨Z3441,Z7253,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z141,Z3696,Z7438,Z141⟩,⟨Z981,Z5042,Z981,Z981⟩,⟨Z1871,Z5634,Z1871,Z1871⟩,⟨(R u121 Z2541 121),Z6936,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z343 7),Z3881,Z7580,(R u7 Z343 7)⟩,⟨(R u7 Z1149 7),(R Z5157 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2012 71),Z5802,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z2803 126),Z7063,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u12 Z563 12),(R Z4364 u91 91),Z7741,(R u12 Z563 12)⟩,⟨Z1399,Z5283,Z1399,Z1399⟩,⟨Z2204,Z6752,Z2204,Z2204⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7192,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z773,Z4695,Z773,Z773⟩,⟨(R u65 Z1694 65),Z5514,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2345 u125 125),Z6843,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3495,Z7289,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3545,Z7324,(R u65 Z21 65)⟩,⟨(R u65 Z849 65),(R (R Z4918 u84 84) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1749 100),Z5557,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2414,Z6884,Z2414,Z2414⟩⟩,⟨⟨Z267,Z3753,Z7475,Z267⟩,⟨Z1058,(R (R Z5070 u84 84) u120 120),Z1058,Z1058⟩,⟨Z1914,Z5730,Z1914,Z1914⟩,⟨Z2626,Z6976,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4130 u84 84) u91 91),Z7614,(R u65 Z422 65)⟩,⟨Z1197,(R (R Z5187 u84 84) u120 120),Z1197,Z1197⟩,⟨(R u100 Z2061 100),Z5839,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u127 Z2868 127),Z7096,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z644,Z4462,Z7787,Z644⟩,⟨Z1485,(R Z5427 u91 91),Z1485,Z1485⟩,⟨Z2238,Z6779,Z2238,Z2238⟩,⟨Z3341,Z7218,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3610,Z7365,(R u1 Z38 1)⟩,⟨(R u90 Z895 90),Z4980,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1791,(R Z5584 u120 120),Z1791,Z1791⟩,⟨Z2459,Z6901,Z2459,Z2459⟩⟩,⟨⟨Z298,Z3801,Z7506,Z298⟩,⟨(R Z1099 u54 54),(R Z5109 u84 84),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1953,Z5756,Z1953,Z1953⟩,⟨Z2651,Z7012,Z2651,Z2651⟩⟩,⟨⟨(R u90 Z486 90),(R Z4170 u84 84),Z7663,(R u90 Z486 90)⟩,⟨Z1235,Z5231,Z1235,Z1235⟩,⟨(R u121 Z2121 121),(R Z5866 u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2961 121),Z7140,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z682,Z4596,Z682,Z682⟩,⟨(R Z1579 u63 63),(R Z5462 u91 91),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2269,Z6799,Z2269,Z2269⟩,⟨Z3388,Z7240,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3661,Z7413,(R u65 Z70 65)⟩,⟨Z956,Z5021,Z956,Z956⟩,⟨(R u100 Z1853 100),Z5617,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2504 u128 128),Z6921,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u71 Z329 71),Z3840,Z7547,(R u71 Z329 71)⟩,⟨(R Z1127 u94 94),(R Z5142 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1981 7),(R Z5786 u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2748,Z7048,Z2748,Z2748⟩⟩,⟨⟨(R u12 Z551 12),(R Z4318 u91 91),Z7714,(R u12 Z551 12)⟩,⟨Z1347,Z5261,Z1347,Z1347⟩,⟨Z2175,Z6734,Z2175,Z2175⟩,⟨Z3071,Z7176,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z716 7),Z4650,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1649,(R Z5488 u91 91),Z1649,Z1649⟩,⟨(R (R Z2319 u46 46) u61 61),Z6823,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3447,Z7259,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3712,Z7445,(R Z164 u36 36)⟩,⟨(R Z992 u52 52),(R Z5048 u120 120),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1877,Z5639,Z1877,Z1877⟩,⟨(R u121 Z2548 121),Z6940,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z363 71),Z3967,Z7584,(R u71 Z363 71)⟩,⟨(R u71 Z1165 71),(R Z5161 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2019 71),Z5809,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2816 126),Z7070,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u12 Z569 12),Z4392,Z7747,(R u12 Z569 12)⟩,⟨Z1403,Z5290,Z1403,Z1403⟩,⟨Z2213,Z6756,Z2213,Z2213⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7196,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z799,Z4702,Z799,Z799⟩,⟨(R u65 Z1701 65),Z5534,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2380 126),Z6856,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3503,Z7296,Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3515,Z7301,(R u1 Z6 1)⟩,⟨(R (R Z807 u76 76) u79 79),(R Z4721 u120 120),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z1720,Z5540,Z1720,Z1720⟩,⟨(R u126 Z2390 126),Z6863,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3719,Z7450,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1032,(R (R Z5058 u84 84) u91 91),Z1032,Z1032⟩,⟨Z1894,Z5645,Z1894,Z1894⟩,⟨Z2570,Z6950,Z2570,Z2570⟩⟩,⟨⟨(R u71 Z368 71),Z4084,Z7591,(R u71 Z368 71)⟩,⟨(R u71 Z1174 71),(R (R Z5169 u84 84) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2030,Z5821,Z2030,Z2030⟩,⟨Z2828,Z7075,Z2828,Z2828⟩⟩,⟨⟨Z605,(R Z4412 u120 120),Z7755,Z605⟩,⟨(R u90 Z1433 90),Z5301,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2222,Z6761,Z2222,Z2222⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7203,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3574,Z7333,(R u65 Z27 65)⟩,⟨Z859,Z4930,Z859,Z859⟩,⟨(R u100 Z1754 100),(R Z5569 u120 120),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2428,Z6889,Z2428,Z2428⟩⟩,⟨⟨Z285,Z3763,Z7485,Z285⟩,⟨Z1070,(R (R Z5094 u84 84) u91 91),Z1070,Z1070⟩,⟨Z1923,Z5736,Z1923,Z1923⟩,⟨(R Z2637 u52 52),Z6988,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4138 u84 84),Z7624,(R u65 Z431 65)⟩,⟨Z1205,(R Z5213 u91 91),Z1205,Z1205⟩,⟨(R Z2080 u120 120),Z5845,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z2901 u52 52) u54 54),Z7112,(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩⟩,⟨⟨(R Z651 u79 79),Z4540,Z7812,(R Z651 u79 79)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5435 u91 91),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2243,Z6784,Z2243,Z2243⟩,⟨Z3359,Z7223,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,Z7387,(R u1 Z43 1)⟩,⟨(R Z913 u84 84),Z4985,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1797 100),Z5604,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2476 u46 46),Z6907,(R Z2476 u46 46),(R Z2476 u46 46)⟩⟩,⟨⟨(R u7 Z314 7),Z3818,Z7514,(R u7 Z314 7)⟩,⟨Z1106,(R Z5117 u84 84),Z1106,Z1106⟩,⟨Z1963,Z5766,Z1963,Z1963⟩,⟨(R u116 (R u100 Z2700 100) 116),Z7024,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z4180 u84 84) u120 120),Z7677,(R u12 Z499 12)⟩,⟨(R u121 Z1279 121),Z5238,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2131,Z6717,Z2131,Z2131⟩,⟨(R u57 Z3020 57),Z7158,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z693,(R Z4610 u120 120),Z693,Z693⟩,⟨(R (R Z1600 u79 79) u91 91),(R Z5471 u91 91),(R (R Z1600 u79 79) u91 91),(R (R Z1600 u79 79) u91 91)⟩,⟨(R u100 Z2276 100),Z6806,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3427,Z7245,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3675,Z7419,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z969 u91 91),(R Z5033 u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u100 Z1859 100),Z5623,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u57 Z2512 57),Z6926,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z336 7),Z3860,Z7560,(R u7 Z336 7)⟩,⟨(R u7 Z1137 7),(R Z5148 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),(R Z5793 u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2761,Z7055,Z2761,Z2761⟩⟩,⟨⟨(R u12 Z556 12),(R Z4348 u91 91),Z7727,(R u12 Z556 12)⟩,⟨Z1362,Z5273,Z1362,Z1362⟩,⟨(R Z2186 u122 122),Z6739,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u126 Z3207 126),Z7183,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4664 u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5496 u91 91) u120 120),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2330,Z6832,Z2330,Z2330⟩,⟨Z3456,Z7267,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3522,Z7307,(R u1 Z13 1)⟩,⟨(R u1 Z814 1),(R Z4904 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1735 u36 36),Z5546,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2396,Z6871,Z2396,Z2396⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3735,Z7462,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1046,(R Z5063 u84 84),Z1046,Z1046⟩,⟨Z1899,(R Z5714 u120 120),Z1899,Z1899⟩,⟨(R (R Z2585 u54 54) u58 58),Z6960,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z387,Z4100,Z7596,Z387⟩,⟨Z1184,(R Z5174 u84 84),Z1184,Z1184⟩,⟨Z2050,Z5826,Z2050,Z2050⟩,⟨Z2848,Z7079,Z2848,Z2848⟩⟩,⟨⟨Z621,Z4434,Z7772,Z621⟩,⟨Z1461,(R Z5310 u120 120),Z1461,Z1461⟩,⟨Z2226,Z6766,Z2226,Z2226⟩,⟨Z3321,Z7207,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3591,Z7346,(R u65 Z31 65)⟩,⟨Z871,(R Z4959 u91 91),Z871,Z871⟩,⟨Z1765,(R Z5574 u120 120),Z1765,Z1765⟩,⟨(R u127 Z2435 127),Z6893,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨Z291,Z3780,Z7493,Z291⟩,⟨Z1075,(R (R Z5100 u84 84) u91 91),Z1075,Z1075⟩,⟨Z1931,(R Z5744 u120 120),Z1931,Z1931⟩,⟨(R u116 Z2643 116),Z6996,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4154 u84 84),Z7634,(R u12 Z453 12)⟩,⟨Z1222,(R Z5220 u91 91),Z1222,Z1222⟩,⟨(R u57 Z2095 57),(R Z5854 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2945 57),Z7128,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z657,Z4548,Z7839,Z657⟩,⟨Z1554,(R Z5439 u91 91),Z1554,Z1554⟩,⟨(R u12 Z2249 12),Z6789,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3376,Z7228,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3641,Z7402,(R u65 Z63 65)⟩,⟨Z922,Z4989,Z922,Z922⟩,⟨(R u100 Z1846 100),Z5609,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2487,Z6912,Z2487,Z2487⟩⟩,⟨⟨(R u71 Z318 71),Z3824,Z7518,(R u71 Z318 71)⟩,⟨Z1114,(R Z5121 u84 84),Z1114,Z1114⟩,⟨Z1969,(R Z5776 u120 120),Z1969,Z1969⟩,⟨Z2731,Z7039,Z2731,Z2731⟩⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),Z4235,Z7693,(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨(R u90 Z1322 90),Z5242,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6723,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3033 57),Z7163,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z702 u94 94),Z4628,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u64 Z1616 64),(R Z5476 u91 91),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u100 Z2285 100),Z6811,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3434,Z7250,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3691,Z7434,(R u71 (R u65 Z125 65) 71)⟩,⟨Z975,Z5038,Z975,Z975⟩,⟨(R u116 (R u100 Z1863 100) 116),Z5630,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u57 Z2522 57),Z6933,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z340 7),Z3866,Z7569,(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),(R Z5153 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),Z5798,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2769 u125 125),Z7060,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u12 Z560 12),(R (R Z4358 u91 91) u120 120),Z7735,(R u12 Z560 12)⟩,⟨Z1366,Z5279,Z1366,Z1366⟩,⟨Z2194,Z6749,Z2194,Z2194⟩,⟨(R u127 Z3256 127),Z7189,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u12 Z769 12),(R Z4684 u120 120),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R u1 Z1672 1),(R (R Z5503 u91 91) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2339,Z6836,Z2339,Z2339⟩,⟨Z3488,Z7280,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3530,Z7314,(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R Z4915 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1741 100),Z5551,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2405,Z6877,Z2405,Z2405⟩⟩,⟨⟨Z261,Z3741,Z7468,Z261⟩,⟨Z1053,(R Z5067 u84 84),Z1053,Z1053⟩,⟨Z1905,Z5723,Z1905,Z1905⟩,⟨(R u116 Z2602 116),Z6968,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u65 Z415 65),Z4114,Z7606,(R u65 Z415 65)⟩,⟨Z1193,(R Z5181 u84 84),Z1193,Z1193⟩,⟨(R Z2055 u36 36),Z5833,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u127 Z2862 127),Z7086,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z631,Z4456,Z7783,Z631⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5422 u91 91),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2235,Z6772,Z2235,Z2235⟩,⟨Z3328,Z7215,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z35,Z3596,Z7356,Z35⟩,⟨Z883,Z4966,Z883,Z883⟩,⟨(R Z1787 u36 36),Z5579,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2444 127),Z6897,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨Z295,Z3786,Z7497,Z295⟩,⟨Z1082,(R Z5106 u84 84),Z1082,Z1082⟩,⟨(R (R Z1950 u46 46) u54 54),Z5753,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u116 Z2647 116),Z7004,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4164 u84 84),Z7647,(R u90 Z476 90)⟩,⟨(R Z1232 u120 120),Z5226,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 Z2115 121),(R Z5860 u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2955 121),Z7137,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4580 u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1574,(R Z5458 u91 91),Z1574,Z1574⟩,⟨(R u12 Z2258 12),Z6795,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3384,Z7237,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3647,Z7407,(R u65 Z67 65)⟩,⟨Z941,Z5010,Z941,Z941⟩,⟨(R u116 (R u100 Z1850 100) 116),Z5613,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨Z2498,Z6918,Z2498,Z2498⟩⟩,⟨⟨(R u71 Z325 71),Z3833,Z7533,(R u71 Z325 71)⟩,⟨(R Z1123 u94 94),(R Z5125 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1975,Z5781,Z1975,Z1975⟩,⟨(R (R Z2743 u54 54) u61 61),Z7043,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u12 Z548 12),Z4246,Z7706,(R u12 Z548 12)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5258,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2166,Z6731,Z2166,Z2166⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7173,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4640 u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1637,(R Z5484 u91 91),Z1637,Z1637⟩,⟨Z2313,Z6815,Z2313,Z2313⟩,⟨Z3443,Z7254,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3707,Z7439,(R u12 Z152 12)⟩,⟨Z982,Z5043,Z982,Z982⟩,⟨Z1873,(R Z5635 u120 120),Z1873,Z1873⟩,⟨(R u121 Z2542 121),Z6937,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z3902 u84 84),Z7581,(R u7 Z344 7)⟩,⟨(R u71 Z1158 71),(R Z5158 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2013 71),(R Z5804 u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z2806 126),Z7064,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u12 Z564 12),Z4380,Z7742,(R u12 Z564 12)⟩,⟨(R u12 Z1400 12),Z5285,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2207,Z6753,Z2207,Z2207⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7193,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u12 Z777 12),(R Z4698 u120 120),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u65 Z1695 65),Z5517,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2346 u125 125),Z6844,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3498,Z7293,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3546,Z7326,(R u65 Z22 65)⟩,⟨(R u65 Z851 65),(R Z4919 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1750 100),Z5560,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2423,Z6885,Z2423,Z2423⟩⟩,⟨⟨Z268,Z3754,Z7476,Z268⟩,⟨Z1060,(R Z5071 u84 84),Z1060,Z1060⟩,⟨Z1919,Z5732,Z1919,Z1919⟩,⟨Z2631,Z6978,Z2631,Z2631⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4131 u84 84) u91 91),Z7618,(R u65 Z424 65)⟩,⟨Z1199,(R Z5188 u84 84),Z1199,Z1199⟩,⟨(R u100 Z2067 100),(R Z5840 u120 120),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u127 Z2869 127),Z7097,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R Z646 u79 79),Z4524,Z7798,(R Z646 u79 79)⟩,⟨Z1487,(R (R Z5428 u91 91) u120 120),Z1487,Z1487⟩,⟨Z2239,Z6780,Z2239,Z2239⟩,⟨Z3351,Z7219,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3611,Z7377,(R u1 Z39 1)⟩,⟨(R u90 Z899 90),Z4981,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u100 Z1792 100),Z5600,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2461,Z6903,Z2461,Z2461⟩⟩,⟨⟨(R u7 Z304 7),Z3803,Z7508,(R u7 Z304 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5110 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1956,Z5757,Z1956,Z1956⟩,⟨Z2656,Z7016,Z2656,Z2656⟩⟩,⟨⟨(R Z488 u76 76),(R Z4171 u84 84),Z7667,(R Z488 u76 76)⟩,⟨(R u57 Z1248 57),(R Z5232 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2123 121),(R Z5869 u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2962 121),Z7141,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z683,Z4602,Z683,Z683⟩,⟨Z1581,(R Z5464 u91 91),Z1581,Z1581⟩,⟨(R u100 Z2270 100),Z6800,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3390,Z7241,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3663,Z7415,(R u65 Z71 65)⟩,⟨(R (R Z964 u84 84) u91 91),Z5023,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5618,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R Z2505 u128 128),Z6922,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u71 Z332 71),Z3841,Z7548,(R u71 Z332 71)⟩,⟨(R Z1128 u94 94),(R Z5143 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1984 7),Z5789,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2749,Z7049,Z2749,Z2749⟩⟩,⟨⟨(R u12 Z552 12),(R Z4328 u91 91),Z7718,(R u12 Z552 12)⟩,⟨Z1349,(R Z5265 u120 120),Z1349,Z1349⟩,⟨Z2177,Z6735,Z2177,Z2177⟩,⟨(R (R Z3095 u52 52) u58 58),Z7177,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u7 Z719 7),Z4654,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5489 u91 91),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6825,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3449,Z7260,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3713,Z7446,(R u100 Z180 100)⟩,⟨(R Z994 u52 52),Z5049,(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z1879,(R Z5640 u120 120),Z1879,Z1879⟩,⟨(R u121 Z2550 121),Z6941,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4052 u84 84),Z7587,(R u71 Z364 71)⟩,⟨(R u71 Z1167 71),(R (R Z5162 u84 84) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2021 71),(R Z5811 u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2818 126),Z7071,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u12 Z570 12),Z4394,Z7748,(R u12 Z570 12)⟩,⟨(R u12 Z1404 12),Z5293,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2216,Z6757,Z2216,Z2216⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7197,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z800,Z4703,Z800,Z800⟩,⟨(R u65 Z1703 65),Z5535,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2382 126),Z6857,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3505,Z7297,Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42987 ok42987)
