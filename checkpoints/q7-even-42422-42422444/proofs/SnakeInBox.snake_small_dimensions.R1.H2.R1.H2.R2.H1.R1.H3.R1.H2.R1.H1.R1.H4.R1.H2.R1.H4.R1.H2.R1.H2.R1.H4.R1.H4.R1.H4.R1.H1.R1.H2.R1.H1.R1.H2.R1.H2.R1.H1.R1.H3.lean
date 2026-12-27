import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s39944 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3350935) (lf 7674728333653995716650) (lf 90117)) (node (lf 1008894837821505680) (lf 1117009263874179096) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12953567408) (lf 131955086458956) (lf 12953567408) (lf 12953567408)) (node (lf 15772442819) (lf 6494001586253917896712) (lf 15772442819) (lf 15772442819))) (node (node (lf 756683911430455428) (lf 3473785) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1035923583015338118) (lf 954848888547246108) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933703852041) (lf 9150539929242110165056) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407411962059) (lf 7231799293808627335180) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5436219409) (lf 12885426187) (lf 5436219409) (lf 5436219409)) (node (lf 4228259887) (lf 7896071247040891846696) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192781) (lf 8412724220483030745172) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177905) (lf 936830092662407188) (lf 16175177905) (lf 16175177905))) (node (node (lf 5972959257) (lf 810742494416699416) (lf 5972959257) (lf 5972959257)) (node (lf 3557072917) (lf 123157382692916) (lf 3557072917) (lf 3557072917)) (node (lf 66526426882121) (lf 6124949611188743929864) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227913) (lf 7305703374689027883040) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1138823) (lf 3244363) (lf 7674737344151785357360) (lf 1138823)) (node (lf 15235113123) (lf 1117019159478976536) (lf 15235113123) (lf 15235113123)) (node (lf 15235375299) (lf 136353804124246) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 7305703361494888349704) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 80999653353768227677749252) (lf 92368036757528) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11342766217) (lf 8412670146501176623132) (lf 11342766217) (lf 11342766217)) (node (lf 129206509461699) (lf 1026937269984591944) (lf 129206509461699) (lf 129206509461699)) (node (lf 15906676909) (lf 7969732107153134878732) (lf 15906676909) (lf 15906676909))) (node (node (lf 10134659219) (lf 15704612970) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 8855446054063609479208) (lf 16040452263) (lf 16040452263)) (node (lf 1080978823360118928) (lf 9371999948313946046548) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1859763) (lf 6494001593950499291158) (lf 1859763) (lf 1859763))) (node (node (lf 18143888236565) (lf 589848) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120508441) (lf 8412634130898297126964) (lf 8120508441) (lf 8120508441)) (node (lf 136904298930389) (lf 6493920521460625080328) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293463) (lf 8781541979780278698016) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483134469) (lf 3391845) (lf 8781560010671462629438) (lf 2483134469)) (node (lf 99517413499043) (lf 7822230220953321111580) (lf 99517413499043) (lf 99517413499043)) (node (lf 125908377182341) (lf 139653412798566) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805726941383) (lf 882780300064096264) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 647185) (lf 131950455947288) (lf 647185) (lf 647185)) (node (lf 129205167038635) (lf 8634112140179386712092) (lf 129205167038635) (lf 129205167038635)) (node (lf 130305886871693) (lf 1117018059967332424) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203907735787) (lf 5903633724897170210836) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117108525670547) (lf 1117004866834595916) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030849709) (lf 117659287601196) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311307530437) (lf 8634112177562782056544) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130775) (lf 7969849206241004863510) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214846487) (lf 918839882200645656) (lf 2214846487) (lf 2214846487)) (node (lf 104466155389082) (lf 125356808634426) (lf 104466155389082) (lf 104466155389082)) (node (lf 696349) (lf 7231799291609604079624) (lf 696349) (lf 696349)) (node (lf 3227943) (lf 8781505953182282924068) (lf 3227943) (lf 3227943)))) (node (node (node (lf 319495) (lf 3285391) (lf 936857580453101638) (lf 319495)) (node (lf 8412526040113556504708) (lf 126454307012636) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023044291) (lf 8855446063959214129210) (lf 127008023044291) (lf 127008023044291)) (node (lf 1117024664420122792) (lf 5903624713299868942348) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 1433735) (lf 11275427880) (lf 1433735) (lf 1433735)) (node (lf 97318390292645) (lf 102265856147496) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 8412724216084984234060) (lf 7449731147) (lf 7449731147)) (node (lf 8855513644349823500462) (lf 7305649324896429572116) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10256777031044749778950) (lf 954848888546885656) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 8855234388183685070992) (lf 8265096202707324796972) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 119311441649815) (lf 9150639029324633423974) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310388927) (lf 7305676349792728727578) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 35736342732825) (lf 128649974579224) (lf 35736342732825) (lf 35736342732825)) (node (lf 140200551866543) (lf 13690830920) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101264080) (lf 7231844327605877866504) (lf 15101264080) (lf 15101264080)) (node (lf 3391797) (lf 8781442903887011250214) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 155659) (lf 3227973) (lf 8781541985277836836906) (lf 155659)) (node (lf 1335331) (lf 1035945568885194776) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 123159530176596) (lf 1597507) (lf 1597507)) (node (lf 195719848542276) (lf 7674593206973476683784) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 92368641532038) (lf 3219847) (lf 92368641532038) (lf 92368641532038)) (node (lf 22542605918217) (lf 1080949679992668188) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 9150593972437638709312) (lf 1663051) (lf 1663051)) (node (lf 1071986469458690218) (lf 6272586616372495335436) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 14026940557) (lf 589835) (lf 14026940557) (lf 14026940557)) (node (lf 7449468971) (lf 1008898681950765096) (lf 7449468971) (lf 7449468971)) (node (lf 101553901283135817486237712) (lf 9150593983432754987092) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974947) (lf 693636812295585814) (lf 974947) (lf 974947))) (node (node (lf 10404098780955983101962) (lf 954857684640038936) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 134152566751380) (lf 131953475846196) (lf 134152566751380) (lf 134152566751380)) (node (lf 66526963769429) (lf 7231754255613330292744) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195149) (lf 7231979448788838760480) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204363) (lf 3244369) (lf 972874282844225584) (lf 1204363)) (node (lf 55528894275619) (lf 1144050653250650136) (lf 55528894275619) (lf 55528894275619)) (node (lf 46734412161093) (lf 128657893703776) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911075) (lf 792708307516522504) (lf 16040911075) (lf 16040911075))) (node (node (lf 112710479126669) (lf 1138712) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879653513) (lf 9150539909450900865052) (lf 11879653513) (lf 11879653513)) (node (lf 1679437) (lf 1117009263874179144) (lf 1679437) (lf 1679437)) (node (lf 62129856929895) (lf 7674611223571009454092) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10403111059) (lf 17046757502) (lf 10403111059) (lf 10403111059)) (node (lf 35737416605737) (lf 8634112146776456478760) (lf 35737416605737) (lf 35737416605737)) (node (lf 5839151123) (lf 8412724221582542372950) (lf 5839151123) (lf 5839151123)) (node (lf 2007269) (lf 6494019608349008805910) (lf 2007269) (lf 2007269))) (node (node (lf 2214830093) (lf 15033171992) (lf 2214830093) (lf 2214830093)) (node (lf 1405189057927249944) (lf 8412670159695316156468) (lf 1405189057927249944) (lf 1405189057927249944)) (node (lf 136354006221012) (lf 7453151213295266594824) (lf 136354006221012) (lf 136354006221012)) (node (lf 3244315) (lf 7969741127546529169444) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11074084997) (lf 3539301) (lf 8781623061066245931070) (lf 11074084997)) (node (lf 95119098552453) (lf 8633886960198017777692) (lf 95119098552453) (lf 95119098552453)) (node (lf 1026937276495052932) (lf 136355548954736) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9076870067985174806694) (lf 891787499318853640) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 647199) (lf 139647037456408) (lf 647199) (lf 647199)) (node (lf 8633859947400709554314) (lf 6641602578033813061672) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1062963875027697860) (lf 1080992560946430024) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507192058031) (lf 7674521155976508391444) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117110136348821) (lf 1117009264881107028) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751766697) (lf 128654404042796) (lf 106114751766697) (lf 106114751766697)) (node (lf 1098997070630109380) (lf 9150639026026098540640) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1144050661371723990) (lf 7453367393773962166294) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 4228112411) (lf 1026926274868150296) (lf 4228112411) (lf 4228112411)) (node (lf 35738356244511) (lf 139650460008506) (lf 35738356244511) (lf 35738356244511)) (node (lf 69825498701903) (lf 7969669054559328321544) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162411) (lf 882795693226885156) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1368199) (lf 3408241) (lf 8781623070961850581072) (lf 1368199)) (node (lf 10846892702916925472774) (lf 139648446742556) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1035945575395639430) (lf 9372062984415078187066) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136355549839528) (lf 6493920523659648335884) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 1695919) (lf 1144006672784883723) (lf 1695919) (lf 1695919)) (node (lf 97318390243469) (lf 116559507521576) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448523) (lf 9150593979034708475980) (lf 14027448523) (lf 14027448523)) (node (lf 1974385) (lf 7674638249566820237332) (lf 1974385) (lf 1974385))) (node (node (lf 117657878806662) (lf 1053928081825431576) (lf 117657878806662) (lf 117657878806662)) (node (lf 1466419) (lf 9371900847131911159852) (lf 1466419) (lf 1466419)) (node (lf 1108004270019068054) (lf 9150666053121420951658) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 17114710206) (lf 7969876230037792391194) (lf 17114710206) (lf 17114710206))) (node (node (lf 87045020344130017658339344) (lf 954875276826345496) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1144019871287689374) (lf 15301640264) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 123709555343520) (lf 720650713478463496) (lf 123709555343520) (lf 123709555343520)) (node (lf 3178809) (lf 7305793449980110340134) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 548883) (lf 3260743) (lf 855780692532379696) (lf 548883)) (node (lf 11208532131) (lf 1026943867054456856) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 131955623329876) (lf 13356277955) (lf 13356277955)) (node (lf 195719848296484) (lf 7010528434717234380808) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 352267) (lf 3408255) (lf 352267) (lf 352267)) (node (lf 3288670245) (lf 8265060165114212745244) (lf 3288670245) (lf 3288670245)) (node (lf 12175328513094792527882) (lf 954875276826345544) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175177963) (lf 7453178237092054122508) (lf 16175177963) (lf 16175177963))) (node (node (lf 11879587985) (lf 14362402902) (lf 11879587985) (lf 11879587985)) (node (lf 11879702699) (lf 8412634124301227360296) (lf 11879702699) (lf 11879702699)) (node (lf 132505178595533) (lf 9150611997831264501844) (lf 132505178595533) (lf 132505178595533)) (node (lf 2023669) (lf 7231844335302459260950) (lf 2023669) (lf 2023669))) (node (node (lf 10671595675) (lf 12080021528) (lf 10671595675) (lf 10671595675)) (node (lf 4362510361) (lf 7822284277342989189172) (lf 4362510361) (lf 4362510361)) (node (lf 66526426865689) (lf 7969624018563054534664) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211535) (lf 7969849211738563002400) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597587) (lf 3211615) (lf 7969876249829001691198) (lf 1597587)) (node (lf 55528894341157) (lf 8264898035527627112476) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042086981) (lf 126459138850916) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911047) (lf 7453340364479616499720) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552966797) (lf 116557292929048) (lf 112711552966797) (lf 112711552966797)) (node (lf 58827831877675) (lf 9150548916650155622428) (lf 58827831877675) (lf 58827831877675)) (node (lf 42336231399437) (lf 1117010363385823304) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574823) (lf 7674701295563557027852) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14161240211) (lf 116557292929096) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446953) (lf 98967589650476) (lf 62126769446953) (lf 62126769446953)) (node (lf 14295916691) (lf 8634112172065223917654) (lf 14295916691) (lf 14295916691)) (node (lf 8523817079) (lf 7010555464011580047382) (lf 8523817079) (lf 8523817079))) (node (node (lf 88521223348365) (lf 16107044888) (lf 88521223348365) (lf 88521223348365)) (node (lf 1414164371814629418) (lf 9150593965840568942644) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1720522) (lf 8781316786604770230280) (lf 1720522) (lf 1720522)) (node (lf 3277089) (lf 7010555471708161441828) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221601413) (lf 3457383) (lf 7969903274725300846660) (lf 13221601413)) (node (lf 99517413499013) (lf 102265050841116) (lf 99517413499013) (lf 99517413499013)) (node (lf 56630687899719) (lf 8855301948771138011194) (lf 56630687899719) (lf 56630687899719)) (node (lf 16712081639) (lf 7969930263337716285448) (lf 16712081639) (lf 16712081639))) (node (node (lf 1187975) (lf 85770967253020) (lf 1187975) (lf 1187975)) (node (lf 1417261) (lf 8264916056523206393896) (lf 1417261) (lf 1417261)) (node (lf 1062963875027648652) (lf 8265096220299510841420) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 131407411994831) (lf 7305604288900155785236) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 954862087519248530) (lf 1117024658043895920) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 132504104607917) (lf 864785691287486508) (lf 132504104607917) (lf 132504104607917)) (node (lf 1761367) (lf 8634112179761805312100) (lf 1761367) (lf 1761367)) (node (lf 136905708437720) (lf 7969885235038023893014) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 6375858207) (lf 1116998268757737496) (lf 6375858207) (lf 6375858207)) (node (lf 11732417495893935505438) (lf 117660629778496) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1843297) (lf 6272586614173472079880) (lf 1843297) (lf 1843297)) (node (lf 3375405) (lf 7969930278730879074340) (lf 3375405) (lf 3375405)))) (node (node (node (lf 40133852274697) (lf 3506545) (lf 40133852274697) (lf 40133852274697)) (node (lf 10847144907794593103878) (lf 8265006121918684200988) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166964805) (lf 1053947873035092032) (lf 48933166964805) (lf 48933166964805)) (node (lf 1630363545429098538) (lf 7453151215494289850380) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 2214731789) (lf 954857688062918700) (lf 2214731789) (lf 2214731789)) (node (lf 792728653582860428) (lf 126455112319016) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714443) (lf 9150611993433217990732) (lf 16040714443) (lf 16040714443)) (node (lf 1657386792661942320) (lf 7453367392674450538516) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 2214797335) (lf 11274616856) (lf 2214797335) (lf 2214797335)) (node (lf 12148170915) (lf 9371954890327439704108) (lf 12148170915) (lf 12148170915)) (node (lf 1777753) (lf 1103500666968145956) (lf 1777753) (lf 1777753)) (node (lf 3227907) (lf 7010501426313609642016) (lf 3227907) (lf 3227907))) (node (node (lf 106113677910173) (lf 1053954470104891416) (lf 106113677910173) (lf 106113677910173)) (node (lf 1581121) (lf 16643981384) (lf 1581121) (lf 1581121)) (node (lf 7181492323) (lf 6493992579054663139336) (lf 7181492323) (lf 7181492323)) (node (lf 3391803) (lf 7969885243834116915238) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3457353) (lf 7674728336952530599984) (lf 1138821)) (node (lf 11476983971) (lf 1117015860944044056) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 125358687682646) (lf 13624729795) (lf 13624729795)) (node (lf 15906676901) (lf 7969759126551875895304) (lf 15906676901) (lf 15906676901))) (node (node (lf 1400971) (lf 1105931) (lf 1400971) (lf 1400971)) (node (lf 97318121824421) (lf 8855355975473992138780) (lf 97318121824421) (lf 97318121824421)) (node (lf 13758980291) (lf 1080976068271767624) (lf 13758980291) (lf 13758980291)) (node (lf 16175177957) (lf 7231844329804901122060) (lf 16175177957) (lf 16175177957))) (node (node (lf 1204243) (lf 15435874311) (lf 1204243) (lf 1204243)) (node (lf 11745452199) (lf 9150539916047970631720) (lf 11745452199) (lf 11745452199)) (node (lf 132505178579089) (lf 9150621005030519259220) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023651) (lf 6272631657866327261206) (lf 2023651) (lf 2023651))) (node (node (lf 12550660251) (lf 1026919677798285336) (lf 12550660251) (lf 12550660251)) (node (lf 8120606745) (lf 1080962874132201524) (lf 8120606745) (lf 8120606745)) (node (lf 66526426767385) (lf 5903624711100845686792) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326223) (lf 7969876233336327274528) (lf 3326223) (lf 3326223)))) (node (node (node (lf 872488965) (lf 3342687) (lf 7969885257028256448574) (lf 872488965)) (node (lf 88255274414891845003001860) (lf 9150359765465805717532) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125908377182403) (lf 139653278580836) (lf 125908377182403) (lf 125908377182403)) (node (lf 15503777959) (lf 7305793433487435923464) (lf 15503777959) (lf 15503777959))) (node (node (lf 7527046286980976582794) (lf 125353654517784) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 102816082665643) (lf 8855446047466539712540) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724082885) (lf 1080987063388209224) (lf 114912724082885) (lf 114912724082885)) (node (lf 110620845065368920025317422) (lf 7674737324360576057356) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 46731190542357) (lf 126452897726536) (lf 46731190542357) (lf 46731190542357)) (node (lf 91882494649641645491191824) (lf 105564659515436) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1728707) (lf 8634103170363527299168) (lf 1728707) (lf 1728707)) (node (lf 8523800663) (lf 7231979443291280621590) (lf 8523800663) (lf 8523800663))) (node (node (lf 86321998758028) (lf 954865381221548056) (lf 86321998758028) (lf 86321998758028)) (node (lf 105015911276699) (lf 112162668904506) (lf 105015911276699) (lf 105015911276699)) (node (lf 794709) (lf 6124994647185017716744) (lf 794709) (lf 794709)) (node (lf 3260709) (lf 7969786163542802956324) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7231862348606289805445) (lf 3457387) (lf 7674755370644922777670) (lf 7231862348606289805445)) (node (lf 6641602578041397330052) (lf 116558702215196) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821735768226848774) (lf 8265096210403906191418) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16175112361) (lf 8781623031379431981064) (lf 16175112361) (lf 16175112361))) (node (node (lf 1302667) (lf 1053928083772227612) (lf 1302667) (lf 1302667)) (node (lf 26941055082509) (lf 6862999535715749363752) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 8855392030659290234956) (lf 6376005711) (lf 6376005711)) (node (lf 140203773452495) (lf 7231844334202947633172) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 47830433718291) (lf 10469212184) (lf 47830433718291) (lf 47830433718291)) (node (lf 132503030800529) (lf 9150449846254446313516) (lf 132503030800529) (lf 132503030800529)) (node (lf 52232641372183) (lf 9150639028225121796196) (lf 52232641372183) (lf 52232641372183)) (node (lf 69826438225983) (lf 7010483408616565243930) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10671579287) (lf 117653516124184) (lf 10671579287) (lf 10671579287)) (node (lf 106115691405471) (lf 128655746220096) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332689952801) (lf 6051252706886319079432) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178801) (lf 7305703377987562766374) (lf 3178801) (lf 3178801)))) (node (node (node (lf 79791760605864921497911300) (lf 3375481) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 783718705347707014) (lf 8855301932278463594524) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 48933166964745) (lf 8265060184905422045248) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407546245323) (lf 8781316788803793485836) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 3288473609) (lf 98965375221812) (lf 3288473609) (lf 3288473609)) (node (lf 1062946280693858444) (lf 139649252048936) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62127843434569) (lf 8412679184486756958292) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194321) (lf 7674737328758622568468) (lf 16175194321) (lf 16175194321))) (node (node (lf 2214797333) (lf 954855485616750616) (lf 2214797333) (lf 2214797333)) (node (lf 837768498751226002) (lf 12080185396) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 48934106603545) (lf 5534653800828964536328) (lf 48934106603545) (lf 48934106603545)) (node (lf 3482023) (lf 7969741125347505913888) (lf 3482023) (lf 3482023))) (node (node (lf 123705863938193) (lf 1008922871206674456) (lf 123705863938193) (lf 123705863938193)) (node (lf 4362477601) (lf 123158993305676) (lf 4362477601) (lf 4362477601)) (node (lf 15369789603) (lf 7674584199774221926408) (lf 15369789603) (lf 15369789603)) (node (lf 3162431) (lf 7969786166841337839658) (lf 3162431) (lf 3162431)))))) (node (node (node (node (node (lf 155653) (lf 3473729) (lf 7969876238833885413418) (lf 155653)) (node (lf 1008911880453079196) (lf 1144030862041055256) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12953567392) (lf 136353133035596) (lf 12953567392) (lf 12953567392)) (node (lf 15772442787) (lf 7231871349203642138632) (lf 15772442787) (lf 15772442787))) (node (node (lf 79174032212100) (lf 3506553) (lf 79174032212100) (lf 79174032212100)) (node (lf 1384489) (lf 1008892084880998428) (lf 1384489) (lf 1384489)) (node (lf 12101460473106039095364) (lf 9371900858127027437632) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 131407411962027) (lf 7453160222693544607756) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 9731940489) (lf 12886040640) (lf 9731940489) (lf 9731940489)) (node (lf 7449485359) (lf 9371810772940340330536) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192777) (lf 8486511196778003169364) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057660081) (lf 972858889681436692) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5972893705) (lf 11543085080) (lf 5972893705) (lf 5972893705)) (node (lf 1387137825643986964) (lf 125356405981236) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48934106505241) (lf 6272523563778688778248) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260681) (lf 7674638256163890004000) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1204359) (lf 3342667) (lf 7969885249331675054128) (lf 1204359)) (node (lf 8338730055520019054755) (lf 1144040757645852696) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8338874188302428700867) (lf 139652339056726) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13208400242012121219142) (lf 7453277314084833198088) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 81000833945388945089052676) (lf 94567060045848) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318121808009) (lf 8486457122796149047324) (lf 97318121808009) (lf 97318121808009)) (node (lf 15772278987) (lf 1035944469373550664) (lf 15772278987) (lf 15772278987)) (node (lf 15906480301) (lf 7231889365801174908940) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403094675) (lf 16107233392) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 9150593959243499175976) (lf 16040583343) (lf 16040583343)) (node (lf 1080987069898670224) (lf 9150666041026793046100) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1728691) (lf 7674593214670058078230) (lf 1728691) (lf 1728691))) (node (node (lf 18143888236557) (lf 13690830872) (lf 18143888236557) (lf 18143888236557)) (node (lf 1405158271601672216) (lf 8633995059783214399540) (lf 1405158271601672216) (lf 1405158271601672216)) (node (lf 1117015867454570708) (lf 7010429355525432049672) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3326231) (lf 7969930276531855818784) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630618117) (lf 3424613) (lf 7969930293024530235454) (lf 4630618117)) (node (lf 125905692565667) (lf 8264952078723155656732) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026937276964839618) (lf 131957099724906) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 135805726941351) (lf 8781532959386884407304) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385035) (lf 131950724382744) (lf 385035) (lf 385035)) (node (lf 102816082649251) (lf 9371981903129110954012) (lf 102816082649251) (lf 102816082649251)) (node (lf 130306155323589) (lf 1053968763756265544) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507192090831) (lf 7010438369321756573716) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 117110136283283) (lf 1008922873824018516) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751783081) (lf 123156845821996) (lf 106114751783081) (lf 106114751783081)) (node (lf 119311307530389) (lf 8855473106447699329120) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114783975) (lf 855766398881218582) (lf 17114783975) (lf 17114783975))) (node (node (lf 4228128799) (lf 954868679756480536) (lf 4228128799) (lf 4228128799)) (node (lf 102816283967642) (lf 126456320278586) (lf 102816283967642) (lf 102816283967642)) (node (lf 630813) (lf 7305586267904576503816) (lf 630813) (lf 630813)) (node (lf 3260711) (lf 7305793448880598712356) (lf 3260711) (lf 3260711)))) (node (node (node (lf 581639) (lf 3309935) (lf 972886377472131142) (lf 581639)) (node (lf 8412526040113757855876) (lf 128653330300956) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127008023109831) (lf 9150593969139103825978) (lf 127008023109831) (lf 127008023109831)) (node (lf 131956832239784) (lf 6051198665889813790732) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 1695879) (lf 954855489039663144) (lf 1695879) (lf 1695879)) (node (lf 130304007577771) (lf 105564391079976) (lf 130304007577771) (lf 130304007577771)) (node (lf 6375989319) (lf 8486511192379956658252) (lf 6375989319) (lf 6375989319)) (node (lf 9372026984762365821102) (lf 7969732111551181389844) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10256777031044682629126) (lf 963856087935844376) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8855301943827497320592) (lf 8412670155297269645356) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 118211661586583) (lf 9150666050922397696102) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114775790) (lf 7969849208440028119066) (lf 17114775790) (lf 17114775790))) (node (node (lf 53328528777241) (lf 131948912115736) (lf 53328528777241) (lf 53328528777241)) (node (lf 140200551866527) (lf 14227767368) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101264032) (lf 7305631303900850290696) (lf 15101264032) (lf 15101264032)) (node (lf 3424565) (lf 7231979452087373643814) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 286731) (lf 3162439) (lf 7231979457584931782704) (lf 286731)) (node (lf 2617548835) (lf 1053959967663112216) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 125358553464916) (lf 4765294659) (lf 4765294659)) (node (lf 195719848542244) (lf 7969741112153366380552) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 92368641532036) (lf 3416479) (lf 92368641532036) (lf 92368641532036)) (node (lf 3288670247) (lf 1116978477548503068) (lf 3288670247) (lf 3288670247)) (node (lf 12175202411205714526218) (lf 9371954901322555981888) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1071986469458493610) (lf 7010456379322219577356) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10805715081) (lf 13691314252) (lf 10805715081) (lf 10805715081)) (node (lf 4228243495) (lf 1026913080728682536) (lf 4228243495) (lf 4228243495)) (node (lf 101553901350691461298487312) (lf 9371954912317672259668) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 974899) (lf 6051252714582900473878) (lf 974899) (lf 974899))) (node (node (lf 10404224882845061103626) (lf 1026915279751708696) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1098977826827436180) (lf 136351522422836) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332287332377) (lf 7305541231908302716936) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244301) (lf 7305766425083811184672) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335435) (lf 3342673) (lf 7305793463174249873470) (lf 1335435)) (node (lf 29140078370853) (lf 6641584557038233780252) (lf 29140078370853) (lf 29140078370853)) (node (lf 55530505183301) (lf 131956428636256) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007367) (lf 8781442887394336833544) (lf 15504007367) (lf 15504007367))) (node (node (lf 112711552868493) (lf 9060286488) (lf 112711552868493) (lf 112711552868493)) (node (lf 792726454291169416) (lf 9371900838335818137628) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 44535388921925) (lf 1144030862041055304) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826572574827) (lf 7969759128750899150860) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12013723795) (lf 105562444988480) (lf 12013723795) (lf 12013723795)) (node (lf 62125695672361) (lf 8855473075661373751336) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430150867) (lf 9150593984532266614870) (lf 14430150867) (lf 14430150867)) (node (lf 2007253) (lf 7010528442413815775254) (lf 2007253) (lf 2007253))) (node (node (lf 88521223397525) (lf 15301640216) (lf 88521223397525) (lf 88521223397525)) (node (lf 11511308769137906745368) (lf 8634031088580233429044) (lf 11511308769137906745368) (lf 11511308769137906745368)) (node (lf 136354476007638) (lf 7674512142180183867400) (lf 136354476007638) (lf 136354476007638)) (node (lf 3326235) (lf 747687704405524516) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13221568645) (lf 3359079) (lf 7674737355146901635140) (lf 13221568645)) (node (lf 125905692598437) (lf 8855247889082935050268) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670172895966150788) (lf 139654083887216) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175128805) (lf 8781541966586139164680) (lf 16175128805) (lf 16175128805))) (node (node (lf 647215) (lf 139647305891864) (lf 647215) (lf 647215)) (node (lf 8633913991695816810634) (lf 94569274638376) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 936861435992506508) (lf 1144042956669141064) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140203907735759) (lf 7969669061156398088212) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117110136283269) (lf 1144030862645379156) (lf 117110136283269) (lf 117110136283269)) (node (lf 97318390276241) (lf 131952938975276) (lf 97318390276241) (lf 97318390276241)) (node (lf 1098997070630109332) (lf 9371999954911015813216) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2039929) (lf 7674728322658879438870) (lf 2039929) (lf 2039929))) (node (node (lf 6375596059) (lf 1035933474257109016) (lf 6375596059) (lf 6375596059)) (node (lf 69823350956091) (lf 12885491776) (lf 69823350956091) (lf 69823350956091)) (node (lf 12913153249393488019486) (lf 8781325793804024987656) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3195179) (lf 7674737337554715590692) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1630343) (lf 3441009) (lf 1630343) (lf 1630343)) (node (lf 88859811084653856798556166) (lf 864776895194464284) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035945575865442438) (lf 954868679756546112) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1925227) (lf 7010429357724455305228) (lf 1925227) (lf 1925227))) (node (node (lf 7600842271574581133446) (lf 11543085063) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 130304007577765) (lf 117659019165736) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448519) (lf 9371954907919625748556) (lf 14027448519) (lf 14027448519)) (node (lf 62129856716849) (lf 7305766418486741418004) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117658348609670) (lf 1080949679992307736) (lf 117658348609670) (lf 117658348609670)) (node (lf 3959857203) (lf 8412724198492798189612) (lf 3959857203) (lf 3959857203)) (node (lf 9076770979996205891734) (lf 9372063010803357253738) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204243271870) (lf 7969885237237047148570) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 87046200935750735069642768) (lf 963882476215304216) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 9371810785588751483038) (lf 15435874376) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1859683) (lf 8781370829800298774536) (lf 1859683) (lf 1859683)) (node (lf 3227961) (lf 7674728331454972461094) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 548899) (lf 3293511) (lf 8781505959779352690736) (lf 548899)) (node (lf 11476967587) (lf 1035951066443415576) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 136353669906516) (lf 13624713411) (lf 13624713411)) (node (lf 15369789637) (lf 7231889363602151653384) (lf 15369789637) (lf 15369789637))) (node (node (lf 614411) (lf 3441023) (lf 614411) (lf 614411)) (node (lf 26940786647049) (lf 8412634117704157593628) (lf 26940786647049) (lf 26940786647049)) (node (lf 113813212455107) (lf 1008918473160097864) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906726117) (lf 7674539165976971395084) (lf 15906726117) (lf 15906726117))) (node (node (lf 14027071633) (lf 15033491552) (lf 14027071633) (lf 14027071633)) (node (lf 11879702695) (lf 8855355982071061905448) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353743) (lf 9371972926716181774420) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007267) (lf 7305631311597431685142) (lf 2007267) (lf 2007267))) (node (node (lf 102814874558611) (lf 98960878764056) (lf 102814874558611) (lf 102814874558611)) (node (lf 8120705077) (lf 918833285130944564) (lf 8120705077) (lf 8120705077)) (node (lf 66526963769417) (lf 8781280757807751200776) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244303) (lf 8781505950983259668512) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597603) (lf 3244383) (lf 882809986878046270) (lf 1597603)) (node (lf 55528894275589) (lf 6641602571436743295004) (lf 55528894275589) (lf 55528894275589)) (node (lf 97926681079912863791333380) (lf 128658162139236) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 7674701293364533772296) (lf 16040911015) (lf 16040911015))) (node (node (lf 6346382602072256233604) (lf 117656804573208) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90067113590792198824411146) (lf 8412724189696705167388) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436448837) (lf 1026943867054456904) (lf 5436448837) (lf 5436448837)) (node (lf 69826572574799) (lf 8781505939988143390732) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7748434236364146507923) (lf 116557561364552) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 91880723694654925561987088) (lf 7822230229749414133804) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1761491) (lf 8855473100950141190230) (lf 1761491) (lf 1761491)) (node (lf 8121147495) (lf 7305703369191469744150) (lf 8121147495) (lf 8121147495))) (node (node (lf 720662262378037388) (lf 16643981336) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1414164371814629402) (lf 9150611980239078457396) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1720474) (lf 5682272789415183171592) (lf 1720474) (lf 1720474)) (node (lf 3293473) (lf 7231916400593078714404) (lf 3293473) (lf 3293473)))) (node (node (node (lf 11074183301) (lf 3359083) (lf 7969930296323065118788) (lf 11074183301)) (node (lf 125906229502117) (lf 105563585773596) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687883331) (lf 1144016568389795898) (lf 56630687883331) (lf 56630687883331)) (node (lf 16175128745) (lf 936823495592640520) (lf 16175128745) (lf 16175128745))) (node (node (lf 1302673) (lf 954848891969896476) (lf 1302673) (lf 1302673)) (node (lf 26941055131685) (lf 8412490009113151242280) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 8412670172889455689804) (lf 1695823) (lf 1695823)) (node (lf 131407411994799) (lf 7674539170375017906196) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 954862087049461892) (lf 756690501989793816) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 132503030833297) (lf 7822284272944942678060) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232775721031) (lf 8855473108646722584676) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007277) (lf 7674755344256643710998) (lf 2007277) (lf 2007277))) (node (node (lf 10805829787) (lf 1144019866924613656) (lf 10805829787) (lf 10805829787)) (node (lf 96114251527134608856825886) (lf 123158187999296) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 6510338129) (lf 7231817306008113594376) (lf 6510338129) (lf 6510338129)) (node (lf 3391789) (lf 936838888755429412) (lf 3391789) (lf 3391789)))) (node (node (node (lf 40134926082057) (lf 3359091) (lf 40134926082057) (lf 40134926082057)) (node (lf 96218610196643) (lf 8412580074508629049372) (lf 96218610196643) (lf 96218610196643)) (node (lf 40136939708425) (lf 1080969471201968192) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630363545428901930) (lf 7674512144379207122956) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 3288473613) (lf 12080701492) (lf 3288473613) (lf 3288473613)) (node (lf 1062946280693907620) (lf 128654135607336) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040714439) (lf 9150639015030982262860) (lf 16040714439) (lf 16040714439)) (node (lf 202317723467824) (lf 7674728321559367811092) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1677910025) (lf 837761893560287256) (lf 1677910025) (lf 1677910025)) (node (lf 12148170899) (lf 8634112148975479734316) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348821) (lf 1103500667370799146) (lf 53332287348821) (lf 53332287348821)) (node (lf 3252619) (lf 7231862355198526914592) (lf 3252619) (lf 3252619))) (node (node (lf 123705863954589) (lf 1080976068271767576) (lf 123705863954589) (lf 123705863954589)) (node (lf 4362592305) (lf 17046683720) (lf 4362592305) (lf 4362592305)) (node (lf 15504023779) (lf 7010501413119470108680) (lf 15504023779) (lf 15504023779)) (node (lf 3440955) (lf 7969930279830390702118) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204357) (lf 3490121) (lf 7969876242132420296752) (lf 1204357)) (node (lf 12013854883) (lf 1144037459110920216) (lf 12013854883) (lf 12013854883)) (node (lf 14161600707) (lf 126458199326806) (lf 14161600707) (lf 14161600707)) (node (lf 15369543845) (lf 8781415865796572561416) (lf 15369543845) (lf 15369543845))) (node (node (lf 1663115) (lf 9060286475) (lf 1663115) (lf 1663115)) (node (lf 11342766245) (lf 9150503880653881835548) (lf 11342766245) (lf 11342766245)) (node (lf 129206375243971) (lf 1117004865827602504) (lf 129206375243971) (lf 129206375243971)) (node (lf 16175177933) (lf 7305631306099873546252) (lf 16175177933) (lf 16175177933))) (node (node (lf 1543675923) (lf 15436144742) (lf 1543675923) (lf 1543675923)) (node (lf 12819226795) (lf 8486466136592473571368) (lf 12819226795) (lf 12819226795)) (node (lf 132506252353681) (lf 9371981933915436531796) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023635) (lf 6493992586751244533782) (lf 2023635) (lf 2023635))) (node (node (lf 12550627475) (lf 1080962874132037656) (lf 12550627475) (lf 12550627475)) (node (lf 4362412057) (lf 1116991671688036404) (lf 4362412057) (lf 4362412057)) (node (lf 123709622509781) (lf 6051198663690790535176) (lf 123709622509781) (lf 123709622509781)) (node (lf 3162391) (lf 8781532972581023940640) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1409359877) (lf 3490145) (lf 891817186132803646) (lf 1409359877)) (node (lf 95119098552483) (lf 98966515908636) (lf 95119098552483) (lf 95119098552483)) (node (lf 125908377247941) (lf 128658296356966) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143526599) (lf 7453367386077380771848) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7527046286980775231620) (lf 126452897726488) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 129204361732267) (lf 9150593952646429409308) (lf 129204361732267) (lf 129204361732267)) (node (lf 130306155323595) (lf 1117015860944044104) (lf 130306155323595) (lf 130306155323595)) (node (lf 110621361578709332567638062) (lf 7969885229540465754124) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 46732801155093) (lf 128652189450312) (lf 46732801155093) (lf 46732801155093)) (node (lf 91882494649641645491159056) (lf 11543314476) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1728659) (lf 8855464099248444571744) (lf 1728659) (lf 1728659)) (node (lf 7986798679) (lf 7305766419586253045782) (lf 7986798679) (lf 7986798679))) (node (node (lf 87971467526284) (lf 1080966172666970136) (lf 87971467526284) (lf 87971467526284)) (node (lf 105015911211163) (lf 116560715481146) (lf 105015911211163) (lf 105015911211163)) (node (lf 794701) (lf 6272568599774962565128) (lf 794701) (lf 794701)) (node (lf 3309861) (lf 7305766427282834440228) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1105927) (lf 3539307) (lf 909835982688829510) (lf 1105927)) (node (lf 8412526040113757855906) (lf 117658213859356) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98531217821735768159698950) (lf 8412670162993851039802) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16711983273) (lf 1071931485487611912) (lf 16711983273) (lf 16711983273))) (node (node (lf 1433739) (lf 1116978478555529244) (lf 1433739) (lf 1433739)) (node (lf 1351106279510458404) (lf 7822230227550390878248) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449747535) (lf 9150539935839179931724) (lf 7449747535) (lf 7449747535)) (node (lf 140203773452463) (lf 7305631310497920057364) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 47830836387863) (lf 864776894657298456) (lf 47830836387863) (lf 47830836387863)) (node (lf 132504104607889) (lf 1008900880974020652) (lf 132504104607889) (lf 132504104607889)) (node (lf 103367511432038939215151174) (lf 9372026978707803340900) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1720444884563640414) (lf 7231844337501482516506) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12819095707) (lf 123151745351704) (lf 12819095707) (lf 12819095707)) (node (lf 140200686117051) (lf 131954281152576) (lf 140200686117051) (lf 140200686117051)) (node (lf 6510223393) (lf 6125039683181291503624) (lf 6510223393) (lf 6510223393)) (node (lf 3211569) (lf 7453277330577507614758) (lf 3211569) (lf 3211569)))) (node (node (node (lf 79791760605869319544422404) (lf 3408249) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8486285992611741450374) (lf 9150449837458353291292) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933703852101) (lf 8265096213702441074752) (lf 48933703852101) (lf 48933703852101)) (node (lf 130307900334283) (lf 6051207673089068548108) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 5435957257) (lf 954862086109429812) (lf 5435957257) (lf 5435957257)) (node (lf 1433647) (lf 8264979106917989695528) (lf 1433647) (lf 1433647)) (node (lf 62128917192783) (lf 8486466160781729382484) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194289) (lf 7969885233938512265236) (lf 16175194289) (lf 16175194289))) (node (node (lf 1677893641) (lf 1008898681950502936) (lf 1677893641) (lf 1677893641)) (node (lf 1482805) (lf 112162266251316) (lf 1482805) (lf 1482805)) (node (lf 53332287348809) (lf 5682227753418909384712) (lf 53332287348809) (lf 53332287348809)) (node (lf 3514795) (lf 7010528447911373914144) (lf 3514795) (lf 3514795))) (node (node (lf 123708011454621) (lf 1026937269984591896) (lf 123708011454621) (lf 123708011454621)) (node (lf 1441187619047604256) (lf 125358016593996) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15772475619) (lf 7969732104954111623176) (lf 15772475619) (lf 15772475619)) (node (lf 3244351) (lf 7231979454286396899370) (lf 3244351) (lf 3244351)))))) (node (node (node (node (node (lf 286725) (lf 3522881) (lf 7453376411968333201450) (lf 286725)) (node (lf 1008911880453079184) (lf 1008923970718318616) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115624206496) (lf 139651667968076) (lf 106115624206496) (lf 106115624206496)) (node (lf 8634112179769926238370) (lf 7305658325498614562824) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 756683911430455428) (lf 3539321) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26940786663461) (lf 1035913683047874588) (lf 26940786663461) (lf 26940786663461)) (node (lf 12101460469257547055112) (lf 8634085138372831739968) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 131407411765419) (lf 7674521151578461880332) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10805715085) (lf 589831) (lf 10805715085) (lf 10805715085)) (node (lf 3154468903) (lf 918826688061177896) (lf 3154468903) (lf 3154468903)) (node (lf 62127843385361) (lf 8634085149367948017748) (lf 62127843385361) (lf 62127843385361)) (node (lf 16174948529) (lf 7010456384819777716246) (lf 16174948529) (lf 16174948529))) (node (node (lf 84628054144109948558278664) (lf 864785690750451736) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 99517816152213) (lf 126455917625396) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426882073) (lf 6493884492663606050824) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293449) (lf 7969786161343779700768) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335431) (lf 3178833) (lf 8781541988576371720240) (lf 1335431)) (node (lf 1351717) (lf 1117021358502264856) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 125359358771296) (lf 1613893) (lf 1613893)) (node (lf 13208400242012121219110) (lf 7674638242969750470664) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 81000834017446539126980612) (lf 98965106622488) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879653541) (lf 8634031075386093895708) (lf 11879653541) (lf 11879653541)) (node (lf 15772246211) (lf 1053958868151468104) (lf 15772246211) (lf 15772246211)) (node (lf 8855504637150434525356) (lf 7305676342096147333132) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12013707411) (lf 16644104312) (lf 12013707411) (lf 12013707411)) (node (lf 8781505959783715651750) (lf 8634103139577201721384) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1080987069898653840) (lf 9372026969911710318676) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1108019663920054450) (lf 7969741119849947774998) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 15944730714125) (lf 14227767320) (lf 15944730714125) (lf 15944730714125)) (node (lf 1405189058732654632) (lf 8855355988668131672116) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 123159866687700) (lf 7231790284410349322248) (lf 123159866687700) (lf 123159866687700)) (node (lf 3490073) (lf 6494001601647080685604) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9463472261) (lf 3457381) (lf 8781587032269226901566) (lf 9463472261)) (node (lf 125906229436579) (lf 8412526031313100505116) (lf 125906229436579) (lf 125906229436579)) (node (lf 954875284410613892) (lf 136355146301546) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407143297191) (lf 7674737322161552801800) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 385031) (lf 136348502523928) (lf 385031) (lf 385031)) (node (lf 129205167022243) (lf 9150638988642703196188) (lf 129205167022243) (lf 129205167022243)) (node (lf 130306155323533) (lf 1080990361923141704) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507192090799) (lf 7231799298206673846292) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516339626117) (lf 1026937272333533268) (lf 99516339626117) (lf 99516339626117)) (node (lf 132503030849705) (lf 125355869110316) (lf 132503030849705) (lf 132503030849705)) (node (lf 117112149942421) (lf 9371981940512506298464) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783959) (lf 8781505945485701529622) (lf 17114783959) (lf 17114783959))) (node (node (lf 6375612447) (lf 963875879145439256) (lf 6375612447) (lf 6375612447)) (node (lf 855786745484361882) (lf 131953878499386) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69825498701911) (lf 7453160220494521352200) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309863) (lf 7674728330355460833316) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122439) (lf 3342703) (lf 8781623065464292442182) (lf 1122439)) (node (lf 1368103) (lf 131951865233436) (lf 1368103) (lf 1368103)) (node (lf 963883583311200390) (lf 9150620990736868098106) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136354878750888) (lf 6124985642184786214924) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 1433759) (lf 1035920282600914984) (lf 1433759) (lf 1433759)) (node (lf 95119232770189) (lf 11274879016) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 8634085144969901506636) (lf 7449731143) (lf 7449731143)) (node (lf 9372026984762097385646) (lf 7305676346494193844244) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 86871553228934) (lf 1026906483658555416) (lf 86871553228934) (lf 86871553228934)) (node (lf 8855301943827497287824) (lf 8855392013067104190508) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1108004270019068102) (lf 9372026979807314968678) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 140204243271870) (lf 855768597904474138) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 53330676293661) (lf 136347495497752) (lf 53330676293661) (lf 53330676293661)) (node (lf 864796144299262110) (lf 14362001480) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101198496) (lf 7674566185375712411656) (lf 15101198496) (lf 15101198496)) (node (lf 3473717) (lf 7969849215037097885734) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548875) (lf 3211591) (lf 7305766433879904206896) (lf 548875)) (node (lf 2885984291) (lf 1117010363385823256) (lf 2885984291) (lf 2885984291)) (node (lf 5033730115) (lf 126458065109076) (lf 5033730115) (lf 5033730115)) (node (lf 1603336999258325028) (lf 8781397851398063046664) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 106507) (lf 3359103) (lf 106507) (lf 106507)) (node (lf 26940786663433) (lf 7822338307344378200092) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291179273090748661770) (lf 9150611986836148224064) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1062978719843958954) (lf 7231817308207136849932) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 11879456905) (lf 13691347020) (lf 11879456905) (lf 11879456905)) (node (lf 7449468967) (lf 7822338313941447966760) (lf 7449468967) (lf 7449468967)) (node (lf 101553901350691461298454544) (lf 8634103163766457532500) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 811059) (lf 6493974572352735019030) (lf 811059) (lf 811059))) (node (node (lf 87421711769747) (lf 1080958476085461016) (lf 87421711769747) (lf 87421711769747)) (node (lf 134152566636692) (lf 139650057355316) (lf 134152566636692) (lf 134152566636692)) (node (lf 66526426865737) (lf 7453115184498247565320) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293453) (lf 7453340377673756033056) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597579) (lf 3490133) (lf 7453367415764194721854) (lf 1597579)) (node (lf 55528357437477) (lf 92369446043676) (lf 55528357437477) (lf 55528357437477)) (node (lf 55531042054213) (lf 136354475212896) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007335) (lf 7231979435594699227144) (lf 15504007335) (lf 15504007335))) (node (node (lf 112710479093893) (lf 9328721944) (lf 112710479093893) (lf 112710479093893)) (node (lf 1400875) (lf 8265105201110486532124) (lf 1400875) (lf 1400875)) (node (lf 5436448843) (lf 1008923970718318664) (lf 5436448843) (lf 5436448843)) (node (lf 62129856929871) (lf 7674638245168773726220) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14161207443) (lf 954868683179196480) (lf 14161207443) (lf 14161207443)) (node (lf 62126769446957) (lf 8855491090059883266088) (lf 62126769446957) (lf 62126769446957)) (node (lf 1745107) (lf 8486529212276024311894) (lf 1745107) (lf 1745107)) (node (lf 2007221) (lf 7674611229068567592982) (lf 2007221) (lf 2007221))) (node (node (lf 88521223397517) (lf 15435874328) (lf 88521223397517) (lf 88521223397517)) (node (lf 1531963) (lf 8855392017465150701620) (lf 1531963) (lf 1531963)) (node (lf 136354476007636) (lf 7969660047360073564168) (lf 136354476007636) (lf 136354476007636)) (node (lf 3178785) (lf 7674611236765148987428) (lf 3178785) (lf 3178785)))) (node (node (node (lf 10000375941) (lf 3408231) (lf 7969885260326791331908) (lf 10000375941)) (node (lf 99517145063557) (lf 9150395794262824747036) (lf 99517145063557) (lf 99517145063557)) (node (lf 1026937276964839556) (lf 139654620758136) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16711999717) (lf 7674755336560062316552) (lf 16711999717) (lf 16711999717))) (node (node (lf 81605370723245044590002182) (lf 810733703893778460) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8633913990596238000266) (lf 6862963506918730334248) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1062963875027697804) (lf 1117024657037197384) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 140203907735727) (lf 7010456383720266088468) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 810733704834072708) (lf 1008923973335646294) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 132503030833321) (lf 136350985551916) (lf 132503030833321) (lf 132503030833321)) (node (lf 1098995421161226388) (lf 9150666047623862812768) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 206716307161176) (lf 7969876227838769135638) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 4228112407) (lf 1053947873035026456) (lf 4228112407) (lf 4228112407)) (node (lf 69823350956063) (lf 112163071557696) (lf 69823350956063) (lf 69823350956063)) (node (lf 12913288357932668928030) (lf 5903651732698609958920) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3309867) (lf 7969885242734605287460) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122313) (lf 3457393) (lf 1122313) (lf 1122313)) (node (lf 10847144904496058220550) (lf 7527136358968959959068) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8486466157489704943750) (lf 1008911876090298432) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61030076604459) (lf 7231790286609372577804) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187857) (lf 11543830572) (lf 1187857) (lf 1187857)) (node (lf 130304007577741) (lf 123156577386536) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040730831) (lf 8486529206778466173004) (lf 16040730831) (lf 16040730831)) (node (lf 202317723713616) (lf 8781505944386189901844) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1677910037) (lf 1116978477548142616) (lf 1677910037) (lf 1677910037)) (node (lf 3557187619) (lf 8855446056262632734764) (lf 3557187619) (lf 3557187619)) (node (lf 1108004270018969750) (lf 9372063014101892137072) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3187075) (lf 6125057710773940551712) (lf 3187075) (lf 3187075))) (node (node (lf 87046201075363972919787536) (lf 1008918473160097816) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1144019871287591070) (lf 15704342600) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 6913040483) (lf 6125057697579801018376) (lf 6913040483) (lf 6913040483)) (node (lf 3277113) (lf 7969876236634862157862) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 7305793455477668479024) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 1053965465221333016) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 139652204838996) (lf 14161584323) (lf 14161584323)) (node (lf 15369789605) (lf 7453250292487068925960) (lf 15369789605) (lf 15369789605))) (node (node (lf 1155211) (lf 3473791) (lf 1155211) (lf 1155211)) (node (lf 2751766537) (lf 8486421093999130017820) (lf 2751766537) (lf 2751766537)) (node (lf 13893214411) (lf 1035940071326974024) (lf 13893214411) (lf 13893214411)) (node (lf 15906726093) (lf 6272613637970259607564) (lf 15906726093) (lf 15906726093))) (node (node (lf 14027202705) (lf 15033524320) (lf 14027202705) (lf 14027202705)) (node (lf 12819243183) (lf 7896161319033439420456) (lf 12819243183) (lf 12819243183)) (node (lf 132506252353741) (lf 8634112170965712289876) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007251) (lf 7674566193072293806102) (lf 2007251) (lf 2007251))) (node (node (lf 10537361555) (lf 954862082686615576) (lf 10537361555) (lf 10537361555)) (node (lf 3557105689) (lf 954862082686779444) (lf 3557105689) (lf 3557105689)) (node (lf 53332287234073) (lf 5534689829625983565832) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260687) (lf 7305793446681575456800) (lf 3260687) (lf 3260687)))) (node (node (node (lf 7158066364012550996100) (lf 3277151) (lf 8781532989073698357310) (lf 7158066364012550996100)) (node (lf 88253503491431971867082756) (lf 94568469331996) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111747289283) (lf 131956697071716) (lf 117111747289283) (lf 117111747289283)) (node (lf 16577781959) (lf 7969849198544423469064) (lf 16577781959) (lf 16577781959))) (node (node (lf 7526974222789667537028) (lf 123154362794008) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 90068884478223274941366282) (lf 8486511165991677591580) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388872717) (lf 1035951066443415624) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438324327) (lf 7674728317161321299980) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1220629) (lf 117656804573256) (lf 1220629) (lf 1220629)) (node (lf 91882494649641645491191848) (lf 8264952087519248678956) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14430134467) (lf 9371981935014948159574) (lf 14430134467) (lf 14430134467)) (node (lf 8121147479) (lf 7674638250666331865110) (lf 8121147479) (lf 8121147479))) (node (node (lf 87971467575444) (lf 17046683672) (lf 87971467575444) (lf 87971467575444)) (node (lf 1414162721943142426) (lf 105565599039546) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1654938) (lf 5903633718300100444168) (lf 1654938) (lf 1654938)) (node (lf 3195173) (lf 7305703376888051138596) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221666949) (lf 3391851) (lf 936856480941473860) (lf 13221666949)) (node (lf 125905692565637) (lf 10469572636) (lf 125905692565637) (lf 125905692565637)) (node (lf 98530627489893313900199942) (lf 7822338323837052616762) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16711999657) (lf 8781587002582412951560) (lf 16711999657) (lf 16711999657))) (node (node (lf 1433745) (lf 1008892087498440732) (lf 1433745) (lf 1433745)) (node (lf 26941055131661) (lf 8633850937998068514856) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 8486457149184428113996) (lf 5436465227) (lf 5436465227)) (node (lf 140203773485263) (lf 6493974571253223391252) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7822230220957683957892) (lf 774704900767711256) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751733905) (lf 8265006130714777223212) (lf 106114751733905) (lf 106114751733905)) (node (lf 52232775720983) (lf 9150621013826612281444) (lf 52232775720983) (lf 52232775720983)) (node (lf 1999084) (lf 8781587010278994346006) (lf 1999084) (lf 1999084))) (node (node (lf 10805829783) (lf 112155286896664) (lf 10805829783) (lf 10805829783)) (node (lf 11732696719620923834398) (lf 125357211287616) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 6510338081) (lf 7674539163777948139528) (lf 6510338081) (lf 6510338081)) (node (lf 3440941) (lf 6494019617145101828134) (lf 3440941) (lf 3440941)))) (node (node (node (lf 79790579942186610048679940) (lf 3391859) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127004935774371) (lf 8486367050803601473564) (lf 127004935774371) (lf 127004935774371)) (node (lf 48933703852103) (lf 1116998268757803072) (lf 48933703852103) (lf 48933703852103)) (node (lf 1630361895557480490) (lf 7969660049559096819724) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 5435957261) (lf 12080734260) (lf 5435957261) (lf 5435957261)) (node (lf 1062946280693907596) (lf 131952670539816) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1071971074416656582) (lf 9150666036628746534988) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16175194349) (lf 7969876226739257507860) (lf 16175194349) (lf 16175194349))) (node (node (lf 48929945346057) (lf 92363808899096) (lf 48929945346057) (lf 48929945346057)) (node (lf 12550824099) (lf 102266661453876) (lf 12550824099) (lf 12550824099)) (node (lf 48934106603593) (lf 1103500669920936016) (lf 48934106603593) (lf 48934106603593)) (node (lf 3318163) (lf 7674584212968361459744) (lf 3318163) (lf 3318163))) (node (node (lf 123708011454623) (lf 1117004865827602456) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362592289) (lf 116561923440716) (lf 4362592289) (lf 4362592289)) (node (lf 15772459235) (lf 7231862342004387381256) (lf 15772459235) (lf 15772459235)) (node (lf 3473723) (lf 7231916403891613597738) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 882802290296651824) (lf 1335429)) (node (lf 15235080355) (lf 1117018059967332376) (lf 15235080355) (lf 15235080355)) (node (lf 15235342531) (lf 128657222615126) (lf 15235342531) (lf 15235342531)) (node (lf 9003074083391570215076) (lf 7010555456314998652936) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1155085) (lf 85770966892568) (lf 1155085) (lf 1155085)) (node (lf 97318121824393) (lf 9371864809538799108124) (lf 97318121824393) (lf 97318121824393)) (node (lf 15772262603) (lf 963886874261880904) (lf 15772262603) (lf 15772262603)) (node (lf 16175177901) (lf 7674566187574735667212) (lf 16175177901) (lf 16175177901))) (node (node (lf 1812111379) (lf 15435874315) (lf 1812111379) (lf 1812111379)) (node (lf 16040452267) (lf 8412724196293774934056) (lf 16040452267) (lf 16040452267)) (node (lf 1080987069898670284) (lf 8855491114249139077204) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2023603) (lf 7231862349700968775702) (lf 2023603) (lf 2023603))) (node (node (lf 6862900449933387776138) (lf 12482723864) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120705065) (lf 7822338320538517733428) (lf 8120705065) (lf 8120705065)) (node (lf 136903762043093) (lf 6124985639985762959368) (lf 136903762043093) (lf 136903762043093)) (node (lf 3227927) (lf 7674737335355692335136) (lf 3227927) (lf 3227927)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 8781541996272953114686) (lf 2483101701)) (node (lf 99517145063587) (lf 810733699665920028) (lf 99517145063587) (lf 99517145063587)) (node (lf 117111747289221) (lf 131956831289446) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143526567) (lf 7674728314962298044424) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 253969) (lf 126453166161944) (lf 253969) (lf 253969)) (node (lf 102815948431523) (lf 9371954881531346681884) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724082829) (lf 1144037459110920264) (lf 114912724082829) (lf 114912724082829)) (node (lf 110621361578709332299202606) (lf 7969930265536739541004) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 46732801187861) (lf 136348502523976) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318524526761) (lf 112161729380396) (lf 97318524526761) (lf 97318524526761)) (node (lf 5704818709) (lf 9150612004428334268512) (lf 5704818709) (lf 5704818709)) (node (lf 17114800375) (lf 7453340372176197894166) (lf 17114800375) (lf 17114800375))) (node (node (lf 1302559) (lf 1116994970222805016) (lf 1302559) (lf 1302559)) (node (lf 104466155454634) (lf 117660227125306) (lf 104466155454634) (lf 104466155454634)) (node (lf 794653) (lf 6493929528659879837704) (lf 794653) (lf 794653)) (node (lf 3162407) (lf 7674701308757696561188) (lf 3162407) (lf 3162407)))) (node (node (node (lf 73735) (lf 3162479) (lf 8781560015069509140550) (lf 73735)) (node (lf 8412490009117514285188) (lf 123155772080156) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 118211393151171) (lf 8855392020763685584954) (lf 118211393151171) (lf 118211393151171)) (node (lf 16712081577) (lf 5534689831825006821388) (lf 16712081577) (lf 16712081577))) (node (node (lf 1695883) (lf 810740300963545128) (lf 1695883) (lf 1695883)) (node (lf 1351104630041640972) (lf 8412526037910170271784) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5302214727) (lf 9371900864724097204300) (lf 5302214727) (lf 5302214727)) (node (lf 9372026984762366017742) (lf 7674566191972782178324) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10256524826167014998022) (lf 85766739034136) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 7084346957107568115856) (lf 7822338316140471222316) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 119311441748167) (lf 9372063007504822370404) (lf 119311441748167) (lf 119311441748167)) (node (lf 1720444884563640382) (lf 7305631313796454940698) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12819095703) (lf 125351037042712) (lf 12819095703) (lf 12819095703)) (node (lf 140200686117039) (lf 136352327729216) (lf 140200686117039) (lf 140200686117039)) (node (lf 12986944728738332016672) (lf 6493974564656153624584) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3244337) (lf 7674638259462424887334) (lf 3244337) (lf 3244337)))) (node (node (node (lf 79791760605869320014209030) (lf 3424633) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1035920284480454790) (lf 9371810766343270563868) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535120437257) (lf 8412670166292385923136) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307900334251) (lf 6272568601973985820684) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 3288604689) (lf 12885426183) (lf 3288604689) (lf 3288604689)) (node (lf 3288719403) (lf 8412553059507934543912) (lf 3288719403) (lf 3288719403)) (node (lf 53331750395977) (lf 8634040113371674230868) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507191877809) (lf 7674755343157132083220) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5972893717) (lf 1026913080728420376) (lf 5972893717) (lf 5972893717)) (node (lf 3557187621) (lf 116560312827956) (lf 3557187621) (lf 3557187621)) (node (lf 66526963769431) (lf 5903588682303826657288) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178761) (lf 7231889376796291186720) (lf 3178761) (lf 3178761))) (node (node (lf 123708011454609) (lf 1053958868151468056) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691323553) (lf 126457528238156) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007363) (lf 738665111987978248) (lf 15504007363) (lf 15504007363)) (node (lf 3277119) (lf 7969849217236121141290) (lf 3277119) (lf 3277119)))))) (node (node (node (node (node (lf 548869) (lf 3547567) (lf 7674737340853250474026) (lf 548869)) (node (lf 1008911880453062800) (lf 1026938369496236056) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12953452704) (lf 117661971955796) (lf 12953452704) (lf 12953452704)) (node (lf 1876069) (lf 7453232278088559411208) (lf 1876069) (lf 1876069))) (node (node (lf 92368171745412) (lf 3187075) (lf 92368171745412) (lf 92368171745412)) (node (lf 2751782949) (lf 1053928081825792028) (lf 2751782949) (lf 2751782949)) (node (lf 12101460473106039078920) (lf 8855446067257749012544) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1071986469458690250) (lf 7969669056758351577100) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 11879456909) (lf 1105992) (lf 11879456909) (lf 11879456909)) (node (lf 4228243499) (lf 954855485617012776) (lf 4228243499) (lf 4228243499)) (node (lf 101553310987325458780586000) (lf 8855446078252865290324) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1085498367919390896) (lf 7305604289999667413014) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1269787) (lf 94562832187416) (lf 1269787) (lf 1269787)) (node (lf 134152566751396) (lf 128654940913716) (lf 134152566751396) (lf 134152566751396)) (node (lf 53332287332425) (lf 7010393326728413020168) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326217) (lf 792721501656055840) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597575) (lf 3211601) (lf 7969930285327948841008) (lf 1597575)) (node (lf 55528357404707) (lf 1117024657037197336) (lf 55528357404707) (lf 55528357404707)) (node (lf 55530236715075) (lf 126458870415456) (lf 55530236715075) (lf 55530236715075)) (node (lf 13208400238163494748198) (lf 7969786148149640167432) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 95118293082253) (lf 1105944) (lf 95118293082253) (lf 95118293082253)) (node (lf 11342749833) (lf 8855392004271011168284) (lf 11342749833) (lf 11342749833)) (node (lf 8634004080183119200394) (lf 1080980466318344264) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1957999) (lf 7453250294686092181516) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 16644137080) (lf 14161191059) (lf 14161191059)) (node (lf 1450033) (lf 9150611973642008690728) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 9372062998708729348180) (lf 5839167571) (lf 5839167571)) (node (lf 2040053) (lf 8781397859094644441110) (lf 2040053) (lf 2040053))) (node (node (lf 18143888187405) (lf 14362001432) (lf 18143888187405) (lf 18143888187405)) (node (lf 1405189058732654616) (lf 8265096207105371308084) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 1117015867454570708) (lf 7305577260705321746440) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3195163) (lf 7674593222366639472676) (lf 3195163) (lf 3195163)))) (node (node (node (lf 10000343173) (lf 3506533) (lf 972881979425620030) (lf 10000343173)) (node (lf 99517413531813) (lf 8486313007608072929308) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026932878448541828) (lf 139653681234026) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805189808295) (lf 7969885227341442498568) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 385055) (lf 136348770959384) (lf 385055) (lf 385055)) (node (lf 6862972516324592599178) (lf 9371999917527620468764) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130305886822541) (lf 1144040757645852744) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203907735783) (lf 7305586274501646270484) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117108525670533) (lf 1053958870097805396) (lf 117108525670533) (lf 117108525670533)) (node (lf 132504104607919) (lf 126455380754476) (lf 132504104607919) (lf 132504104607919)) (node (lf 119311307415701) (lf 8855491120846208843872) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781975) (lf 7305793441184017317910) (lf 16577781975) (lf 16577781975))) (node (node (lf 2080595991) (lf 1008911876090232856) (lf 2080595991) (lf 2080595991)) (node (lf 1564735) (lf 136351925076026) (lf 1564735) (lf 1564735)) (node (lf 53332690001951) (lf 7674521149379438624776) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326247) (lf 7969876235535350530084) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1237127) (lf 3375473) (lf 936859779476357194) (lf 1237127)) (node (lf 56628003282983) (lf 136349911810076) (lf 56628003282983) (lf 56628003282983)) (node (lf 1035941177349128326) (lf 9150639005135377612858) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355549855912) (lf 6272559594774731063308) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 1695903) (lf 1053934681110429736) (lf 1695903) (lf 1695903)) (node (lf 130303739125925) (lf 112161460944936) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449862223) (lf 8855446073854818779212) (lf 7449862223) (lf 7449862223)) (node (lf 9372022478413690945710) (lf 7231916391796985692180) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 963857191810515078) (lf 1035913683047514136) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8855301943827363070096) (lf 9150539918246993887276) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 972895731106496662) (lf 9372063008604333998182) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 17114775742) (lf 8781505947684724785178) (lf 17114775742) (lf 17114775742))) (node (node (lf 53330676293657) (lf 139646433034264) (lf 53330676293657) (lf 53330676293657)) (node (lf 1144019871287689390) (lf 15033172040) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 123709555343520) (lf 7969714090555602108424) (lf 123709555343520) (lf 123709555343520)) (node (lf 3522869) (lf 8781505954281794551846) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 286739) (lf 3227975) (lf 7969849220534656024624) (lf 286739)) (node (lf 2886000675) (lf 1144031961552699416) (lf 2886000675) (lf 2886000675)) (node (lf 5033746499) (lf 128657088397396) (lf 5033746499) (lf 5033746499)) (node (lf 1603336999258325028) (lf 6494019600652427411464) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 221195) (lf 3383707) (lf 221195) (lf 221195)) (node (lf 2751782921) (lf 7896125283639350624284) (lf 2751782921) (lf 2751782921)) (node (lf 12175328513094859710474) (lf 8634112159970596012096) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 1071985919098699946) (lf 7305604284502109274124) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14026940553) (lf 14228185172) (lf 14026940553) (lf 14026940553)) (node (lf 7449600047) (lf 8265060171711282511912) (lf 7449600047) (lf 7449600047)) (node (lf 123709085573325) (lf 8855464092651374805076) (lf 123709085573325) (lf 123709085573325)) (node (lf 1666396739890462770) (lf 7010483406417541988374) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 102815008792731) (lf 1116987273641295896) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362510377) (lf 864790089333997620) (lf 4362510377) (lf 4362510377)) (node (lf 48933972287513) (lf 7674476113383164837896) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162383) (lf 7674701306558673305632) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335443) (lf 3424599) (lf 7674728344649111994430) (lf 1335443)) (node (lf 55528894308389) (lf 7527028272577902870556) (lf 55528894308389) (lf 55528894308389)) (node (lf 55530236715013) (lf 139653010145376) (lf 55530236715013) (lf 55530236715013)) (node (lf 16577847527) (lf 7305766411889671651336) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552835717) (lf 112159246352408) (lf 112711552835717) (lf 112711552835717)) (node (lf 58827026571307) (lf 8634040082585348653084) (lf 58827026571307) (lf 58827026571307)) (node (lf 44535388921869) (lf 1053959967663112264) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856929839) (lf 7969786150348663422988) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 12013756563) (lf 112159514787912) (lf 12013756563) (lf 12013756563)) (node (lf 62125695672337) (lf 9372026945722454507560) (lf 62125695672337) (lf 62125695672337)) (node (lf 14295916739) (lf 8855464093750886432854) (lf 14295916739) (lf 14295916739)) (node (lf 2023543) (lf 7969759134248457289750) (lf 2023543) (lf 2023543))) (node (node (lf 86322065875085) (lf 15704342552) (lf 86322065875085) (lf 86322065875085)) (node (lf 34638576050203) (lf 9371900851529957670964) (lf 34638576050203) (lf 34638576050203)) (node (lf 14161633435) (lf 666607517949919240) (lf 14161633435) (lf 14161633435)) (node (lf 3244321) (lf 7969759141945038684196) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11074117765) (lf 3424615) (lf 891820484667686980) (lf 11074117765)) (node (lf 125906229469349) (lf 9371756723147742019612) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 7822284280641524072506) (lf 1630279) (lf 1630279)) (node (lf 15504023721) (lf 7969903241739952013320) (lf 15504023721) (lf 15504023721))) (node (node (lf 1187979) (lf 10470088732) (lf 1187979) (lf 1187979)) (node (lf 8633913991695749628042) (lf 7527046293573482151976) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1062962225558880396) (lf 1144046255204073544) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140203773485287) (lf 7231817312605183361044) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 954848892909928580) (lf 1117015861950873696) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106114751766673) (lf 139649520484396) (lf 106114751766673) (lf 106114751766673)) (node (lf 1098997070629994644) (lf 9372026976508780085344) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16712130777) (lf 7674737329858134196246) (lf 16712130777) (lf 16712130777))) (node (node (lf 6375596055) (lf 1080969471201902616) (lf 6375596055) (lf 6375596055)) (node (lf 69823216705583) (lf 116561118134336) (lf 69823216705583) (lf 69823216705583)) (node (lf 105785658228184424395685918) (lf 6125012661583527231496) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326251) (lf 891802892481642532) (lf 3326251) (lf 3326251)))) (node (node (node (lf 40133852209157) (lf 3482023) (lf 40133852209157) (lf 40133852209157)) (node (lf 10847144907794660253702) (lf 7822284264148849655836) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 44535120453701) (lf 1035933474257174592) (lf 44535120453701) (lf 44535120453701)) (node (lf 1630363545429098570) (lf 7305577262904345001996) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1140957193) (lf 11543085067) (lf 1140957193) (lf 1140957193)) (node (lf 130303739076749) (lf 125355600674856) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893198023) (lf 8855464088253328293964) (lf 13893198023) (lf 13893198023)) (node (lf 202317723713584) (lf 7305793440084505690132) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 18143619768329) (lf 1144000075715018776) (lf 18143619768329) (lf 18143619768329)) (node (lf 12550840499) (lf 9150593961442522431532) (lf 12550840499) (lf 12550840499)) (node (lf 1108003719927611542) (lf 1103463281961631756) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3195139) (lf 6493992592248802672672) (lf 3195139) (lf 3195139))) (node (node (lf 87046201075363972785569808) (lf 1026932871938015256) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 1144019321196232862) (lf 16107044936) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 7181475939) (lf 6272631650169745866760) (lf 7181475939) (lf 7181475939)) (node (lf 3359035) (lf 7674737338654227218470) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1106053) (lf 3408201) (lf 7453367408067613327408) (lf 1106053)) (node (lf 15235063971) (lf 1080987063388209176) (lf 15235063971) (lf 15235063971)) (node (lf 15235326147) (lf 123159664394326) (lf 15235326147) (lf 15235326147)) (node (lf 15906676933) (lf 7674611221371986198536) (lf 15906676933) (lf 15906676933))) (node (node (lf 1269899) (lf 3506559) (lf 1269899) (lf 1269899)) (node (lf 3288670217) (lf 8633995046589074866204) (lf 3288670217) (lf 3288670217)) (node (lf 129206509478091) (lf 1053954470104891464) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906726061) (lf 7010483400919983849484) (lf 15906726061) (lf 15906726061))) (node (node (lf 7674638256168252833928) (lf 15301927012) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040468655) (lf 8412670153098246389800) (lf 16040468655) (lf 16040468655)) (node (lf 123709085556881) (lf 8855473099850629562452) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007219) (lf 7969714098252183502870) (lf 2007219) (lf 2007219))) (node (node (lf 12550643867) (lf 1008905279020367896) (lf 12550643867) (lf 12550643867)) (node (lf 8120606761) (lf 1008905279020531764) (lf 8120606761) (lf 8120606761)) (node (lf 66526963769369) (lf 5682263782215928414216) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293455) (lf 7674728328156437577760) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1089541) (lf 3318163) (lf 7674737351848366751806) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 7822194192156302082076) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840311491) (lf 136354743648356) (lf 125907840311491) (lf 125907840311491)) (node (lf 16577781927) (lf 8781505937789120135176) (lf 16577781927) (lf 16577781927))) (node (node (lf 7527046280383705464964) (lf 125353386082328) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90068884532267569981440010) (lf 8634085118581622439964) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5167947789) (lf 1053965465221333064) (lf 5167947789) (lf 5167947789)) (node (lf 69826438291503) (lf 7969876222341210996748) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 29139004497941) (lf 123154362794056) (lf 29139004497941) (lf 29139004497941)) (node (lf 91882494582086001678942224) (lf 102266124582956) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430134419) (lf 8486529217773582450784) (lf 14430134419) (lf 14430134419)) (node (lf 8523800679) (lf 7969786155846221561878) (lf 8523800679) (lf 8523800679))) (node (node (lf 87971467575436) (lf 102259413696536) (lf 87971467575436) (lf 87971467575436)) (node (lf 105015911276715) (lf 12482838586) (lf 105015911276715) (lf 105015911276715)) (node (lf 14094516378) (lf 6051207670890045292552) (lf 14094516378) (lf 14094516378)) (node (lf 3227941) (lf 7674638258362913259556) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221798021) (lf 3441003) (lf 8781623064364780814404) (lf 13221798021)) (node (lf 125906229436549) (lf 112160655638556) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217785703672605851654) (lf 8265060181606887161914) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712081637) (lf 972852292611670024) (lf 16712081637) (lf 16712081637))) (node (node (lf 1695889) (lf 1026906486007955484) (lf 1695889) (lf 1695889)) (node (lf 24741897609229) (lf 98967321215016) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 8634031101774372962380) (lf 5436465223) (lf 5436465223)) (node (lf 140203773485231) (lf 7010483405318030360596) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 954862087519248516) (lf 810733698323546136) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 132504104607913) (lf 8633941012189639344172) (lf 132504104607913) (lf 132504104607913)) (node (lf 48934106488855) (lf 9371981942711529554020) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089087) (lf 8781623039076013375510) (lf 2089087) (lf 2089087))) (node (node (lf 12819112095) (lf 116553870278680) (lf 12819112095) (lf 12819112095)) (node (lf 106115691405487) (lf 126456722931776) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332690018385) (lf 8781343808202534502408) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522861) (lf 7231916401692590342182) (lf 3522861) (lf 3522861)))) (node (node (node (lf 79791760533807327459983364) (lf 3252619) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005338443943) (lf 8633941003393546321948) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535120453641) (lf 7822338327135587500096) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407546245347) (lf 666609716973174796) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 2214731785) (lf 98965106786356) (lf 2214731785) (lf 2214731785)) (node (lf 1062944631225090188) (lf 136350717116456) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712209) (lf 8265105231896812109908) (lf 1712209) (lf 1712209)) (node (lf 132507192107217) (lf 882786897133862932) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5972893719) (lf 918826688060915736) (lf 5972893719) (lf 5972893719)) (node (lf 12550824083) (lf 105565196386356) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882133) (lf 5460866824533992112136) (lf 66526426882133) (lf 66526426882133)) (node (lf 3350935) (lf 738678306127511584) (lf 3350935) (lf 3350935))) (node (node (lf 106113677893777) (lf 963886874261880856) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738356162593) (lf 117661435084876) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789635) (lf 7305649318299359805448) (lf 15369789635) (lf 15369789635)) (node (lf 3522875) (lf 7305703380186586021930) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597573) (lf 3195211) (lf 8781532981377116962864) (lf 1597573)) (node (lf 12013887651) (lf 1053968763756265496) (lf 12013887651) (lf 12013887651)) (node (lf 14161633475) (lf 131955757547606) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 7231916385199915925512) (lf 1892455) (lf 1892455))) (node (node (lf 42334217805837) (lf 85771235328024) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879653543) (lf 8265096193911231774748) (lf 11879653543) (lf 11879653543)) (node (lf 13893198019) (lf 1008922871206674504) (lf 13893198019) (lf 13893198019)) (node (lf 15906676941) (lf 7674584201973245181964) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812127763) (lf 15704580202) (lf 1812127763) (lf 1812127763)) (node (lf 12819226791) (lf 8634085125178692206632) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229322190992) (lf 9150639019429028773972) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1859795) (lf 7674584207470803320854) (lf 1859795) (lf 1859795))) (node (node (lf 1286173) (lf 12885426200) (lf 1286173) (lf 1286173)) (node (lf 8120705049) (lf 8265060178308352278580) (lf 8120705049) (lf 8120705049)) (node (lf 136904298930391) (lf 6272559592575707807752) (lf 136904298930391) (lf 136904298930391)) (node (lf 3277079) (lf 7969885240535582031904) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630585349) (lf 3375461) (lf 7969903271426765963326) (lf 4630585349)) (node (lf 125905424130211) (lf 7527082315773431414812) (lf 125905424130211) (lf 125905424130211)) (node (lf 125907840311429) (lf 136354877866086) (lf 125907840311429) (lf 125907840311429)) (node (lf 127008828350631) (lf 7969876220142187741192) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 385041) (lf 128651921014808) (lf 385041) (lf 385041)) (node (lf 129204227498147) (lf 9150611967044938924060) (lf 129204227498147) (lf 129204227498147)) (node (lf 130305886871749) (lf 1080989262411497544) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192090855) (lf 8781623033578455236620) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 99516339626131) (lf 136348770959432) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751783085) (lf 116559775957036) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544182333624451366932) (lf 9371972933313251541088) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16712130791) (lf 7674701301061115166742) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214846491) (lf 105557948629016) (lf 2214846491) (lf 2214846491)) (node (lf 104466155454618) (lf 123157785346106) (lf 104466155454618) (lf 104466155454618)) (node (lf 696397) (lf 7010438362724686807048) (lf 696397) (lf 696397)) (node (lf 3211559) (lf 7969849213937586257956) (lf 3211559) (lf 3211559)))) (node (node (node (lf 188423) (lf 3260783) (lf 7969930297422576746566) (lf 188423)) (node (lf 8412526037914533249156) (lf 125354795368476) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127007486173379) (lf 9150539925943575281722) (lf 127007486173379) (lf 127007486173379)) (node (lf 136355549855972) (lf 5682263784414951669772) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1302663) (lf 11275395112) (lf 1302663) (lf 1302663)) (node (lf 1351106279510409228) (lf 9371756729744811786280) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6375989323) (lf 8265105227498765598796) (lf 6375989323) (lf 6375989323)) (node (lf 9372026984762366017710) (lf 7231862348601457147924) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 84023517438318590189256710) (lf 918820090991050776) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8855301943827497320616) (lf 8486421102795223040044) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 135804250415303) (lf 8855491124144743727206) (lf 135804250415303) (lf 135804250415303)) (node (lf 1720444884563509310) (lf 7674566195271317061658) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1318945) (lf 126450682888216) (lf 1318945) (lf 1318945)) (node (lf 140200686117023) (lf 139650862661696) (lf 140200686117023) (lf 140200686117023)) (node (lf 123709622460577) (lf 7010483398720960593928) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309873) (lf 7969786164642314584102) (lf 3309873) (lf 3309873)))) (node (node (node (lf 92918464454789) (lf 3449251) (lf 92918464454789) (lf 92918464454789)) (node (lf 1035923583082487942) (lf 918820090991411228) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 48933166948361) (lf 8634031095177303195712) (lf 48933166948361) (lf 48933166948361)) (node (lf 130307900137643) (lf 6493929530858903093260) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 5436088337) (lf 12886007872) (lf 5436088337) (lf 5436088337)) (node (lf 3288719399) (lf 7822284270745919422504) (lf 3288719399) (lf 3288719399)) (node (lf 62127843418185) (lf 9150548947436481200212) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175177937) (lf 7969930269934786052116) (lf 16175177937) (lf 16175177937))) (node (node (lf 2214797321) (lf 1116985074618007576) (lf 2214797321) (lf 2214797321)) (node (lf 3557187605) (lf 117659824472116) (lf 3557187605) (lf 3557187605)) (node (lf 53332287348761) (lf 6051162634893771505672) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211529) (lf 7010555469509138186272) (lf 3211529) (lf 3211529))) (node (node (lf 864779649745649808) (lf 1080980466318344216) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115624206496) (lf 128656551526476) (lf 106115624206496) (lf 106115624206496)) (node (lf 15504007331) (lf 6272640657369000624136) (lf 15504007331) (lf 15504007331)) (node (lf 3309887) (lf 8781505956480817807402) (lf 3309887) (lf 3309887)))))))
set_option maxRecDepth 524288 in
private def p39944 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1df23bbc05d01261ddc8e150c580ba43128cac0692329476e3118875109946668cc81eca37b103c8de5141a28203328ecc3052229475e08a91d2a3ab203440fc889103d474e04c831101d54746147878f80ba03343c788870efa01e40029116a39f0d4c075514382220802597c0cd2286057a596c10723992cae5958b2d0d6a2cba8e6c069062603aa8e5c1c9011e047c8b951c98d52332a8e3c5d10b9d4316146833b218a44528e1c4d500ba103c8e151c580ba470e23b84568f271e4c06651c1904a142288ed11d01991e4e3c9878100f11e663cc80cca37f01740b7815ea37b19b4248509d8bb242728ddc78110511dce02e8772a3730b4c19951b78f1e033288bd11704d546d60b987c4a367431419d4875911621d438751b187962b828d7c05d051200f403a51ad875e0f428d5c7810fb946a60b780f7051a0bfc3e251a787ee0cea892c5d90a191f1602e9153106e1f14134800f000a44928a9c05d0f0a1e848a95141a28209ba3fec8610ff946963828360a3470b441ae512f802a0334897876e8f9b20dc3e651a181d2148a404c8771011205640088148f231e44066509d819a143484e878e83d345dc0f4519f81a60d728cec7810f150ace1d782b2911b01a4446519b81220aca3f8c88b0fe146668a287ae810b0194023810d0109465e3e688370f19465631c846aa2cf025408382e922cd1dd63ba882aa3270c4c13c408181a6037c040488d8626223243ec87f10f91e5e3cb80cca1870dac1d947c98f92430c1995191981e16e4614518f83f610128c6c5150e0d1d7e39c85c50ebd462e0ed83eea31326bc1cc8b86a30f44ec2035185808a040c853513b820a44ea8c1c049010d460627680eaa2ff011c043513d820644f2885c0d301b2442a8bec8870f91432602490c8a2f7083c3108270a2f321dc3e051778f5e1e0643b8780a2eb05bc0f4517380be03348a181628fdf223c3f751718226177c102516f81ce0fba8b6c7cb229e0cda3c4c8890f1145ae8888336a2d341ec41f511f8e1e447c41f5167809e02ca8adc09100c2083c8ad82b50f7e459644487caa28345043e0516383f6101a8b0c06122b544f604a804501652b0e3558ac28f7b011402381b88eef20543bac0cd0eee1e623b6c7bd0f8a1db43ba877d102644f2407c79301991dce066878f0f261db43b9877d101e44f689e8078a2bf21dc407515d8f8a20dc409515b841e09aa8acc40f0ab2116a8abc173221d455602390a88f3b017c07c829702e603343c787930eda1dcc3be879d22a701d4001815ca1430124850515181420ccc3c4914f91121f6a040c04701014536023810b0115452e04d914989d203aa8a3d143019944fe89f80cca28b21dc3ce51438f3a450643b8792a27f1e5485d815c8fbf1dd43ef513d800e115a89dc0950362442a3cdc8870f3544e602f803d01ee05bc887c075019a443c3be5121a2421ef289bc1c702b944d644387bca267019404047a791121e9a898c105080d202e443880aa25f22243c8512d8f5a07aa895c09105fa0fe407e912aa23b44743cb512b83d244a6066910f0f59449e09081648f3f1e7c43087c2a24b057403a91238f364486443877ca23f223c43942638132098a88ec26922371dd43e2511983f6179242ac88b10a9445e3e280cd0eea1e5a131c31b0595096e12d801d04c544561078268a2270ccc888c0cd0fb2443e443878ea21b0a94203510b809a02ca884c0d3220f03541f7510580d20c7c446c21104f121b6446875c810f019404347798ef221b2881c7310eba41f683e874ca20313dc26443e9849e0e1a1f3c3e901ca0f9a3a8c72b0b3a1d4210ec21b043a1c9287fc72b0ea943f628186f2a1f702a426850f98e661d323f0c88b0fc1156e39d84510ab543de8588034a1eb1c9c295859d0292152a879c7270ea143c628c87068f4b1cf43b2477b8ef61e92877c05304b943b60fd85e8a1d70efc1e08375059143a687087248fc721fc3f150e7880a43961ad834701d5438e37a8754a1c300bc0188604a1bf02a40fc81b6a1bb07dc05481b6a1b71c4c3aa50d986360b1a86bc3190591435634a849d0991434e3ad888d8dda1496446888f10cd147628e80d70a49434600d80310889085610a82130785433e1df83c3219b0264109831b0591432e1ed83bea19301941538086870f1cb41c350c7829a00bc12f50c58f7a430e44387d88ff3221c3fc50c181ae039c10050bf80d6119c3a38464a17b204485dc8610f3d42e603584ef216f119c31586350e4942d61b78386a16703740718034a163085410b87248acf1d1c2b3806b09de119a857c06b09de1192856c7190e3e15a2855c4d50a1542a608590a780ca020a103c121029d080e10380d304054296393873d0ea1428e33486630e7e1d42151c065021a0a8c04250a180ca0a9c042509f82220d8a84ec8871049426e39e87430cbd426618b86e48adb15b438d8566a12f15a42b38747212b13ac849c06b0822119a848c065021e020a847c4eb08c9423629a85370e461c541c3908b84ae091401a50898e2a1d52843c31d0595421610c82c6a10721ec420c88b1081420638a907f8d461d5283ec87920f7223c44650798a5e14c401a5077865a1bca83ac21906320a02839c57b09fa41aa838d07117ca164c60b50718afa16045f3506f865a0b6a836c4ff0a0633a2835c4510905) (ReplayFast.packedGroup 6 0x1cb4394825ea57b17ec34352bb86020fdc3cb87ff07a14ae601f847308ae4ade8ee8076a56b4ad4811847f20294ad6239847920354ace18b86fd256313b437052af82524802956c1d902520672955c6a3099d4aa63a28764a34b0a948d252a78df60d8a952c12f06de0672045c10d01154a8e0e6815ca54314cc2d8529f8246074c0d5819ca53b096c12e83710711465e182820f232d48163499204a537067409885b0a2db0b4c106916ca5330d840748520a4131c443aa506783ae081282dc6032411416682d84d909c6416282dd06709ae416a320c63b0c821c9294bc6050e494a5606687ed0b954a4e20e841b0e494a4640a8454a51f0434863528d851e4762945c4eb08cd4a262958548a4570bb491552878d961d8a942c20b235e4484134528389e6119a940c7010ea949fe03381dd01d549f63a28766a4f700e423e84b500ee467405141898d2a1a3208ec11d031149e636a8762a4ef1ba435c52758032429a919c305041e024403087970f9a48ca939c3170df60d828f4c06723d149c63818754a4df0bac3aa526d83ae07fa935c3d901d549a60a78157024a0e1a933c40b08a91b0e36180eaa4cb15440b352638d361d52930c69705ed497e0908166a4bb059c0188464a4b7472c2245259a402495e00d90a6a4ab10442324189834a0622929d1370f3e09ba928c6910d1946ee8dd8506a49f45dc0f55227a44e4762926c7b50f85486616b9218a4970dac1d852498dd2198a923c4490d3e1332922c6ff0ea9490e0198446a483120403e523fa162097291ec7270ea948ee2ac8162a25b20f489651c1907a470291cc3230dc948de09f823d006948b691683e4a46b10442365233856e0eb41f25231a1620982917c78100f148b61918762a457131405b522983ba449a913c7c30f6a0e8a8b6c2fd22da0ad2912c02f02560e241305223a3b21e7c89b52218c36112290fc79b226d48761d683f107c944e620884488f930b5417e8091227200143e4521b8d2e0bd290cc041041a465e05091970569485e04882d3041a1f2290ac0492265480e0bd8074a3c7041490180b4a397105c20a8724a38b013c17784c7016d46fe0e5883ca37b01d48919136a36f0bbc3aa51a987ca0f9c19191a78e8a1d8a8bdc1130a3d456e30c8754a2b345e48ec515182de44da8a0d15d08ad1f2617e87c8a27302348a8511780c2445a892c061228142de03590b6a18f011c853477789ba1dda862c2ff21891db6031876ca173070489c45678ace15a2447c41921710ace04882b29117136489248898602469a443c093237921fe18591ca90ef018c8bd487389be4562437c053218d219603591e290c707048df4861838246a242ec4d723892166182915a80f3017403c407580ba01d203dc05d00f501de02e807680fb017403e426980c209a2052c08d01490ad604882b48313023c0c4418b811e062a22bc06308ad028604680a0891b024c246445580c6115222dc06308b51166031845884db0184136426b80c209aa137c06104dd058e02f816282bf017c0af416180be05820aec05f02b9122e049848a891f024c24740a3811a028a15bc091056d12460498490909f21fc427482f90fe20ba421c87f10851f4e44587d2802b21dc00a47eb90ee1faa3dbc8770f6d20f644391b6903b221c42e4807910e2072402c80710091fde40387f68fcf201c3f347d7900e1f5a41dc83d107520b641e882c903720f440d485390de2162428c86f10a120664378818908b21bc422470f911e1c3a425c88f10a520e6447884a900320044324837900220e2415c801105520d641b88628f7720dc3dd47ed90c220d23dac8610fd91ec643087b08edf22243b7477191121ed2387c8730e1d00563b880148edf1dbc00a41e981ee01740f4521386361b041ed82cea3b301848ec5137823e017c89b521182060114899519589d646528c9c06923251d463a08750a1af026486b50d981324362847c06b211d02ee04a80ba816f025405b438b8e5a0e2a13cc06904f1129e04d84a6850301a4140427d80d209f213dc06904f509fe034827e859f026416742c781320b1a164c09905910b2e04c82caa10b026484242cd81320b322a5c72b0a95119e035846682cb019c0b2416b80ce05aa044c065011102d604a80b48167025405940b9812a02e20b4c06702d1059e03381668c3b1ca430e454f8e56153a2a4c72b0a911536395854c87131cb41c4438d8e5a0e320cec097033911a6035846888d701ac235446580d6119285ac72d216942be20c90aea41f012c854507580d241d23e4c7c90569483634f875483d307a403a520b83aa449e0339126a413180401a52078d2a1d52902c5f50d19480e2628754a403019c0ea8164a3ff1a8c179514f860203f41fb83328f97453c3e551fd809242a28fdc5df0a4511b6035846ca22b0a3488a51f9a28a1fea8fbc5330b6d47d63608768a35b044c29047ff906e1ffa88ac0f923691f061858061039246b43e091149c470a2c71151f3838e1f123e0c7c110ee1fea711c28f1c45208e4008822a3e30a2c57151ef8062006c22451ed821a44ca8f5c12300690a8e02482a2a3d3075407550878132421a8f3c04b2121479618e86e684e30184138479580924242066c7950199478e08a84eb01d5022e02582a90115020e0758019010547863758508a3bf04240dd51dd9016)) (q (ReplayFast.packedGroup 6 0x445aa31c76d04d5518638f87230445517e2b08166a8bb082ca2dc30d04d548be9178828a8b3012c043480990122082a2bd0b308cd515631c93b492af25b44ad839312ad514e07380d70409514618c821905c6435c3488360a89f087413c411f838e047c0b1544d80be073c3cb544b8a6a51262108724a88f049400e83710299511606880cf0826015401a5443860a09c2a20c055088d50f60d78156a87307340b14c51892a4a824ddc44100a61872384d43924fa1c24a1e944118a20e7c4dd5441a87251049c98a64a88350e49f6943f8b823042a1ec3db178950c6396907ea85f0e7c4d8470b83fa50c2384d43924fa0f1c39987350e161c249a6818707661fd4429942ea87713c43408421094d4fb62cd93e10bc6482c9f654378a6650daa1cc735183d50de38587090b6616c40c3848907663d643375435830e50ce24485b4a85f50bc60f54318a2e1792a17d1a70d4e30f436792a118861224337542da85a50bc4b2813b154150be09b813d13f550b64cc8a4502722ea2469c89d116204f445248cda85a233409d88d2a85b04e409b88faa85701a413d802b01d550a64c1809f12b11b1e36394278e861d8aa12c42d284717bc30454218a6616c49a1856ea83f10ac304541d8a5a177c2d9929f265d506e0eb9376a8331cc43a65417836e06d402680b6a82b127426754138d5617bca08d3390cdd503e1b98143071550362f7940b907e212c33754098d5217c433754078d4602c417a54058802500e19386eea803210c43553ff812a0264350825305ed4ff604a809906924fee12382f0a7f319b47f05247813602540168019248e132a9fbc22d0c213a1627f86ec9d034fdc74284ab1d014fde25784b11e954fd637f8522a7e70d8420353f18b4a43ca9f7c59f26614fb629593eb8e8a15a29f1c09b0132481404a802d00321a549f153e98d4e1da29f3c65305014f96346868f0d221b929efc69b27bd4f8e22484ce8fcb21143f253cb812a02641a893caa7b3025404b93d8a7c3166c98c53df8136025428a84cca7bb17bc30553db8136025c2da53d983f606da9ebc2b10ce54f5604d809727a714b42db53d1807201d29e7c6290e494f3604a8019013200ac3aa82f505ee0d2495f53cb8d3a0bd29e4c2b1076a19c47acc8530fe93a2e7ac8e8aa78300a406c81649eb34f0476b81a51d2d3a2e7458f58a78f0a8c20353c58a4613329e1c09b012e47da766c095012e06da749c1a703423a4a745cecd034e3a2a9e0c1a1034639aa9dfc319043209ea9ded12302b94eee1898211053209ea9dcc051016d2c3658b8b0d08562c1a10fc21f04421c929dbc09105fa1e5a9dac211053609ea9d9c4e1081e188422d53b1823e2cba9d7c09309be20f29d6c30b03a2203a9d5c5d70b9d4ea60ed83bb03394e9e39b875ca74b04449d1c1d701d54e8625f8754a73f13cc235539d8e0a13ac290539b86220b849ccc213058d4e5e0eb831507fa0f929cac10b24294e4e2999308a723166c965c52b25954e3e2f7860ea71b015c92d538ba6ee03ac04b83c2a71312bc2558e6ca70f1bbc9c2c77911014e0e2f685f118654ade95b845482eb39d40ba8e5ca70313cc3b1537f82260414739537d89ae11dc8ee8458a6f710743b1863b08cd45b6336916ca33b014c0a940a1a33a02829bcc66d0d754dde04c831b01d54dd608d811f1cbd4dce6e5866d1b892cbe02f8b2ea6e30b54107919aa6df015c01a536d869e1a8c9b5c0ab05e91f2e17e83330f96466a9b4c2fd041a0b4c15a536781d2035c9b2c27b003a44ca9b1c6eb06754d860ec812902cd4d0e2779342a28f07048a38160a6bf076c1dd831b07c94d761dd90d8a6b70bb41b3c107016d0d7e1b380d506bd4d6615886ab1ffd4d5e29085e4a6ab0c541f753538bda182a9a8c839107d4d3e38e8388a69b14cc2d94157824606720a8c157003605429a5c6ab0eb94d2618d83eca68f168499753458d221d529a1c41908cd4d063508754a67f14b42a4533d8a924cee38d90f2a673182499bc84310ad113611283868887110c00f844ca66b042405b53338e421872998c74121e54cbe296854aa65b1274950532b86de0f0a994c52d0a994c9e129838aa64b0dbc1c5532386de0e22990c52d263f10ec2a6531d849e0e3298dc69925b94c66295854aa62f12742db531588761872989c72d0ea94c463558672a61f17d4343530d83f6100a985c49d0b614c260cb85b2a60f1cb4964530586ae101a981c72924194c060a3854ca5ff17e42fb8034a5fb14b42d851cf8e3616c21a0c341239d4bee9048762a5f34bbc2f252f78d9a1b2c07592ef25eb146c2f252f38d9a03aa978c6f70ea94bbe0fc81f301d54bb60a4838aa5cf127497385b0a5d70c8c37052e99e121792973c715240d4b9637092e38cf21d52970c351080d4b7e1608688a5bb1ca43aa52db85820ef296cc36f07794b5e1a88706a5ab084c16452d382920e32968c87d10ad4b3e1a48400a59b17bc33a52cb8292152a964c6970ea9462e18d83bb23154b1e030881322be446c407800b04d53d9604984e110793c2604a810501d53c1686e80eb012a06da0e4c1c9038e4b1a0e4c1c91e0a073c7b241c9839a07240e88f08a58f072c0e48f42a58b07440e78f309d5b03ec07780f91d594b0e22b91dda3ba01e285ec05f0ab221cc85e8162a5830c041fb83d0a57f) (q (ReplayFast.packedGroup 6 0xe4c63d43538a320d4c268956f80ae0be28a3c05f228d55b61c98d1eaad70d44200556984320c6416755678ed21d9c3a19528aacb035406982cf005e0672ab1c73d0ecd15ce2c385890ae632c2ab0c5870ae6276215cc2b9033203aaaafcaa9072629baaaec31d0dc5493e07b924ea6f7157c9bd5237849a48da8f9c28f23e548960909224823711cc08d54cf8e6e533aa34c0fb28d1519e1809466a36b0a3c8da536382024d8a9d6c06127594eae26c93aaa6fb03ec9be50bd839e42f23e4c0f30f91445617f9114aab7043c863477781f61dda862c0f92189480e01d9202a8d70c4ca3555598396062a9cec11527394e9618a93a4a34b04548d2527b81ea49ea159c3070565222e07f888a911303f4444488789ba221a43bc30910ed21ce0318872aa2b015ca8a550989aa5422aabc1d502cd48ae084922aa61f1a4c98754f98c5a53e2842c3192109401e02b8446a003401c80084731c2d5556a9e9549016d554e0278260aaa3194c233554f894e14b4aa6c4130a99552e2238548aa93007400f9547859203a425355458c42518aaa1c1970b6955060cb953f8b661c8c1e1553d81aa035c1648033094d54ee38e83bcaa730d242025537832e5442865c71d219554d61938406aa671684879533d8b424cf2a98c22d26a554be189827eaa4f084413e411b881600fc14795270efa202c89a8457019609ba05fc173051e046c01d80bf02ba031c05e826f224201d205fc03b051e1e8485d911b0f0609bc05f9202aa5b448c03b552b86de0efa446c2991119453e169914eaa5313c418e86850dc1518ea4c9462aa4f05cc03d552584160a1c1345443841e510aa91c7450a6615926d6cec11b9205b46d6417d82fa36528e4ccc32392331a661c6b10d56330aa90c3c305c2433aa8fd51f171e0e644df551f87260e7c4c9551d886210b458240a180720282a8dc61128021bbaa8cc79f02c1545e105830b04d1545615282e10c36544e109825caa2314b42d9550f8e4a472ca86c5ff006941f6398907d0eb5542e208908eaa131034255848aaa0f0f0c1f755058c624a0a86bc21921ad028607780a100e9540e0858088aa0305fc07b8074a9ff1a54300849b0d0d53f608894fb86ba52fc1b246df83ba0fb236ec6dd01d21b7aa7cc7190e261c7c14f821d062609ea3b8c7710f7d53de02880b29d9736b40b98ecaa9eb15e42bf85851a11534e02590a68f1b0bfc10582d929a61e2c3c687b70fbe08d41c88332a9e70434a3654f18112021c06b94ef803e1192a2dc62128b5523607180e10d365232a6ec06729ba11cc23b8f4aa9db1c54388856ea9d711bc72954bd841652f2a3fc0e3004e005c25f947f088d53a60e794e78ab2057aa72c42d0aea4132a71c71f0a995386295854ca9bf37846f2846f1bc5535e17f94d6a9bb019c0328dc129b711bc6e354d9a70a1bb2a6bc3051c1d535634f865ea49f05bc9278074a9a70b6405247758eea142aa68c20b04d1533e3588622a99b1c8ca65c71d0add53262398f4ca98f03e414682ff107a2cbc3be800300e953161079116a2c30c148b054c381c6034426194a50a414a161449284a98311c471054bf8d3a1d52a5ec28528c952ee01380170e561ca422454b98046005c396872b02a552de72684b11b1d52d625d85209f2f009c00b84490d3e11127cacf9508ee3e5aa59d24f235d1c3e3878878902320448af90bb101e00240af54b18cd2199c2f9861ca95f17b4304548f86161f12910c747291d3d76013801724413a3e7478f5d034a3a6a747c1a703423a3aa56c79b02b94c7e295931ea9571cc43ad54a9893a1a1aa53c6a301621342a52c027002e1a6c34c8446a947038c013949ea763103c2454d97838e4ec26becd7d1b3235dc0d18d969afb528c6be81a51b99528e0d381a11af552861188610a93f1a6c34884a6a93b229c47f949b8736237aa4cc013000a4b0a2adc5270ab552460359491292b11dc23e8eeea92301ac0328da59b4e11bc6d2548780ce0194a43546f922651bca4889070a06248c32e88dea923525439394990ca2524448354998506198c48384fd24c6242aa4bc5b91261250e9a0825e916b22d428188c0926f250c3a08936a92b195c4839493922652462818922a573102c95c494d850a0a247134943929a24dca478942929b22d449b88ab291e161c4584937a92224dc4a68595126924de2bf8583126d524645a88ab0af622caa47c06b00ce14ac2b549439286163c2c589369287250c2ca8930a91b1a54370548b82ee36d2a43cec1290e05e4a44c1711b29521e0338ec100ca52166da816d1b313b060bf817b02e63b02a41c2710f3e058aa3fc693094d4fd607180d127e951c600b80250d3e1a8c13048d385c20d72466c8cd11a551be39380e301a251c4a41946f0e4e51dca3f80df01a2009c00b820102921d541c683890c321c8c94e854d0d46111aa41c7510caa197445380e301a2148c035806700ca2444a418f4f02e63912a41c90708a2246aa40c8bb11561144459547fa8e6229aa3ec6a104a64cce9998386a8f71a7c9895479829e0e32a3bc8a711be0e54479547380ce0194a3994759b8e05c46f2547382fe05cc78a5471922616e4487546fa48a148a471c5b911c551b61548088a8d70a74899801d04f151a63c1881108ee11540038076a583070c960546787e60a2c19d546585fe) (ReplayFast.packedGroup 6 0x23ec5d48b909297145404d8489175e34844a58b691a26320ca058a73846217bc3838aa527b9235e5398b7d2ada235c1c98d1104624f7441f884b05723464329838f163129ce5d783931a4d28e61ae85bd181125a61ab840091af0e4c5b3435da5ba170411084950932097c46b936b0a2a1794ac2835d14e62afc51c82312892145404d84890bde4f7441f884910961f5c33786a70e0e0c9c16f809d09a2112400b940b14f629f432882b914e90d76244954706ba29241c8896886bb0fc428a85e50bde2afc533954904624f7441f884b0cde1a9c383865d02220d74aaac0e503fd55261c88954aa8f29141c88964a6d7235c2e0936aa89348f4562536bab0a48f4974c5b9157528e691e8a38957f48f45264a73ab0a48f455f48d98b72352246bc5c10442125404d92e911ae29cc28a85e52b0a23641c98ba914ed29ceac285b9156d235e97485c10442125412f809b26d6512428a85e12b0a15c446b8a3504624f744228881283229a246bc5150bca29cc46b8ba8a8931704ac2938f8b7229729b5c39325d31704974958514914ba62e08221271e14542f085712b0a4dac24492e8a81707d4872538fab0a16e452152e9a5d2509451e536bab0a2912974c83f108a212c44092cd055a5504a0c8a4e97531d543858717175134a61ab8706975307d487280eb0e0e0f5c5d44c778a2a17925d5d0e5080d2ea618e83bc86b314542f0434586b20d140754ba78e7a1d8a5aec5c319a52a96353940a953f16fc5494221844255045528a9f14b12a961108a9f0b862fd254fd541152317042df8a56951b013c05d47b7883e512225bc5770b1234a215cc5f10d6a19ba11ac7b70469088612f8489055a0ae41108a9f16ba2a4449684b7154924b615c95492aaa24b225bca37151a2a8411892cd10ae216c42187d7271e12dc16e4b5d833e170caf98b5d173a334c2f792cd0462215c421860a953f16fc2e0958514ad2a4612f82b904420ab42448b9d17562ea42f792cd10ae210caf6492d832e054c0dc48d58e3616ca15cc02f0062551a110d549044200cc21084130c3a196412c4221894e42cc1108213088a187212fd23d04be0ae4af7959b2b3a1d5438a87110b661d8c1dd819726d6235449688fa91ab170446742b984be125491e809b057254fc0cc81971522579446a8a9f0b7a557a54fd571174d23562dc85c111a92a4696e95e291ab48f404d95e52ae6290a15cc25f2b16235415c83538b7a296215cc8d504be026caf88499057a0d4c24a923d153e302454885150eaa55ec84092d70e224d34a8282b900ce15ba54fd23d1292342415c85152b312a4646a825f013657c424c82bd06a6125460490810b660ae4ac0956e91ab097c04d95f109320af41a984952b1648f42dc85c10eaa1c5438885b30572019c03588d50ade55ea12fd58504be566cace875507c21c542d983bb25d229065208a91151a16ec54f4a918b7a170c6684a418b7e16e42e08a9084bf561491e8c7704be2902acbc04f016931deac2809b057a31dc1a887552b2e1c5425385b3004e007c1dd82b9080a044c08292d705f2479432992be98ef48f4520d5cb18ee2904affcaa90b86336a63bcc770b8629baaf9ccd70b862a92520d5f307262902af9c5c307262e72ae5d23d0b7e1704af98a3eab43304cae58b7caabf557c52052e981365684253802701d60d0428d92e905e957f687c8b8484bf0d44acb82f305ea129c0278033016a035408492d70dce194c325825eabf71824afcd083283157de2108604abeb13dc2f055f394da0e4c54d559789d2565aaf8c53b033616caaf7c3db2b3557b6a0f8b94abd713a425355e9878e1002657c5770b1a32baaf3c41909de129a9d3c6b5274d56160cb9584a6d7026c278832326d554eea9d8766925b24b41c98948abcb14543aa8717077a579407083ecabcb0d049b583230e0d578e24a809b0eaa0d449b687150e2e0bcc17a85b3077a12f4057819907ae4b5c07586e7004a194c12f536b86824dac07555e189724cfaaefc7450e49577639f8648abb71c1c1a68664abb313a42f049c78732271aaebd40925a243e2aa6c09b006a0534aa64c8d991a0e4450e55d581ce0fb2ae9c1e512d147ae04d85490a96104c8f55301887a4c02ae8c8571086508aae7d29f0bc55736018801f02a5572e1c98bceab93140c37655c786920be2ae2c5350069570e4258866ab8313dc37655bf873225a2adec7410ac956ee4168846ab731ac488155b78226148aab3c3db2acd56d627886e2ab6721a437655b18e6e1ac43ad55adab5a3472ad7c11506c956b63588d14ab570e3c57c4cc58d561ad466255a9861646d2ad3c6ab0d6a350aab0c6ab0d6a345a2c5c58b2ac1569629b8724ab471cf4943558d8bde5634a1255a1a4124a1aacfc057089156761f1959aab3317943aa941b2b31566e9048766ab331c5c1df559789e21c1aacad1d30801564e29194a6ab230d3c17c558f81ca0812ac6d3370ce9562e0cb90810b65346e3548d1aab1311443114cc98d5641f2661ccc31991561e2328648ab0b42242d955838d56440aac0c393125955fe98886ab2afb214c44a875c84ab10fc12a861c86a703440558353006955ee28a95798b521782abbc6b1274d55d60e980eaaadf125424c809b03360af447982b9006a145c05585e509a20444ab7557395760e4c53855719a12)))) (q (q (ReplayFast.packedGroup 6 0x2e72674d60f19d1584698196112a6e584e2dc85bb17e943ae1ed90eaac23584498185bf17f15846a9b8c08ac1f16e42dd8cda99d334242df8ce8a0ab41549c290f8aa1f084ca87560d836a06e408280b6ac1700740198444ac1332442dd8c9e98eb162463a560795ae0e745bb470f8e6617c438790f8ac0b0dd41de5603985a161c5f85097a416425aadec1532b79547e6048c758b1a2f9a5cdd51f173627941c88c74ac035534afec393072e2b8a9e2c0950136033c06e93c4abe7025c01083c0a9eb0ddc1de49d9804a088c16180ea8ae757cc2b989d9140253d467f55f3ac0257f4af9560199ee34242c08c9eabfb15dc2c68cacabf7025c0158abaabf3044c87d55f3997615d469555ef8e621ccc62055ed970257962dd8b7aabc713c45d355e18be21aa433855cb8e6a2dfaadfc36f02920e22a6cc4ff29b156f6aaf83bf2b47075c0da559da6b6101aacdc5ab0a910f061df83c101320ddaaccc09701320f024ecc5970afa164c4ec558b819e03641028eccab03064c55d437786ea0ddc01a5573812e02540dc5571933e0e54571556d8e6a2f42875c3c1077e026438e90eaaacf55b4ab350cba1965122ab7c3db080555b61f88aa5072226caab3caa517b9557e0da81b9020a0812aa6caf7071e2f72aa4c4cf0212148aaa3c9a907222f4aa87c311059143ae1ed90eb078252ae18e8764a9471cd460b544987b61d9aa20c3990b76268aa08c43b2817104c253536b8d5652aa99cc72906ea17e43925337873226d297dc1f708094b5e34c923ca0c314ac2ce8548a0ab1ac43764f1d985a0e4c5e94e5389e61192693c3991351337ea50940120ed2e8e3a1950e955b12ec91e4a979f86156478e4a8f88a2533a527c5030e6e1ac42e290d2949313c43b14a478a56349a4a3d567128d256e0b2856e84bf415483084731ca50886110872b12b6097c2d092450bc1097e110953704be29145238a490b862e8a523ca472b7e2b12523ca450b8633cc1cc89f092b7088412f8a4f2a6e256ca9b85bd0b762a5a4adcce50b862ada12fc22104be256c2d085e109d25784253852d082615224adc25f04421cac4ad9263148d256e12f8651044214b412f8a4f2bce349c32b84892a6e2a4ca9b8a43155a16ec2de8a7f151e256c54a4aad99be170c5568ab512b62a0a66fccdf19c6256c6494d278b3a56f268cc70d070532362ff872498f3013408380b297671d1c2d54bb1873e26425cfc5ef26720ae255dc3c3077e0c6c1644ab3873226aa552c3930732267a539d0830e99293e1108a458e56498a12fc25f04422914a9b8a66948b097c522822090871f8c42183831742183a522c72b0eaa1a6c51fc5c31805256e39c85ef0d6a0ae42288857109e188a12fc25f044214b42d981990e561d544ad869b0d3254dc51f8a450bde29342b88a730b8628f463c8a4e94e7088439587550d362dec51fc2212a6e28fc1cc8958949b14b468c4a3f84421cac3aa869b0b86271e1cc89a292b70f6c5524957857a0bda12fc22104be1a6487f425f844214b42d981992be254dc12f89c712b654dc53d839112ad256e110825f0a5a54dcaf885b30332271c646848912b628fc2de8c2c938f12245d989c7173e28fe34d85ef1a4d271e526895b97622aca12fc2212a6e28fc12f92d70732256a12fc2210a5a54dc2d995f103322aec51f825f0d36122496b8bd5138e14542f2839903fe26140888a72938f28fc2de89c725af0e4c51f4a6d8e8e1c9212fc52d1762097c1c98a6d14e1097e2e185bd04bd28fe11095371476088429695370b6657c40cc8a3f0b7a2e0c2f7852d2a6e16cc34d819909122e04693c5150bca07fc08881050e0e13443538425282128fe5d88a3e9a3315249978c83882651025d8cbb1094e00cc013801f2a992ec606b84e903fe17925d0c425026a15325cfcbb10b7a293255dc69d21fe088254dcab3153616ec55d4ab38b8616f46744a93956616ec2de8a9294db16ec2de8a6c956733842e18ab29487290c67585c31579290e2dd85bd153928fe51f8b9f0b86290a51fc5bb0b7a28fa522cba10b862912640c52d18ff015c029854c98fb1a7496b4c79885657ea5d7c69b24792ea628c90fa96d357e4a1149458d6a1cdc3ad425f872631e2110c2210d3a1a6c12f894516d229625c8c5591ced2da611089450b861a6c5fa4b198b7e2a6a55fc5bf16f52a9634d94a30d3a026c3b4953b09e21b34a9e80ea948f1cf4ab195a30ec6129ca1d841f0b660ee4392494787b654ea4a2c5bf04421a7434d825f0b821a6c52b435d8b8a1d6a12fc92d2a81088696e835d128a088412f8c0f25f61a9c2448b3f128e302a51cc19907c628ae2d9894b8e361d9a4a3c5ef046219bc99b93dc928b2df4110d2dd044123ee1c98a6691af22044288622844308841ae958504be170453192fb0d4e5614af7848911ae297c52985ef0cde215c421954904624f7246bc6c7091229145198a470bde19bc42b887d108654c451586c70b72290c28a85e10ae257f432e8a4c86bb0d7446b958514b123c62f886b52b11235e96e835d0442125412f8a39247a14542f085710bca026c24488d7129623ec478894504622a944a38ba918fd2a9628a809b091217bc9ee883f108a212c440866f0d4e1c1ca0c8949281632024a2c5150bca25145d48c7c91e314542f288f117522d4a47dc5150bca) (q (ReplayFast.packedGroup 6 0xd2b55c1d72d560812b4dc09701320f0a675d69b19d53ebe04d96cc9d5701541c64ea19d423fe475782d71f713a8675082d305b23aaa750cea105aa3ebab6cc3cb166d2d565a985b916a959f60ca967c85970c4416556d786220c5c34456d586220b1a9e4c5f10d6a4f228cfc0e5233d5b4e10982ccada30e545c54ecb9d9605ec0b68dc8ad9f07640948164ad9b104c01a56cb81d20b1ab64c35105f15b1e19183eea0b3137c82c56c586360b3a15ac66d05695b0e0a496c18a9a547e39183888b13547c2c98588929f25242dc894e831b0c8c3734133831a06d40ea8132ad7f15646cb56bd95d216e457656bb89321322b5cc4a5261d25ce1d78972a3e705cc8f950219c4a40642399020ad6f14ec2d885b3094e065485956b5832216ca2c4cbe317ce16245f856a9a1165a8cb5455abab562f72b59c3cb176d5ac64258670ad5f1044b5151b1a3622b8a7dfd00f1f7e0b4c7fe56ad825a1c92b55c0d501a60faab54c13f07115a9e34686c5058d5a9609f8034ad470dc41b98034ad3b10e4b4e56a181aa035c373569f9c4215646de45918b22275c2cb8c9e8b2316442c489daa98f0184a63569d8292503c1c583710069319e28f870698cb319c35a8c64ad3716e42dd8cdcad3341e401a81410a955a5e05884ccad2b2684b49c581134d2ef61e58bbcac07580c6095691ab561d72b47d5ef0e995a3627f906aad170fcc1fa8f84993b0f2c1d8458b8b163272b44cbdd2d0f26cc1cd8af6ad0b0e7c1ce8970ad072f7c1cf89b4ab570f2c5e354abaae22b5a092c125024e1c92581c73129552b7e56f95ab16055a061b58bbeacff0f2cabb560789fa581ab3ec53b0b655536afe954cac0f10a42c39052aa9b55345c555fdabfa581a935c3d724d55926b248386acf74c24aa196798a72129ab3bc6ab21a559d618b8764ace72244420942293ef16344fb56118052584267eccfd0b1a15dc5f24cfd97c616046034caf995e32942c08cfc93ef16644fb567189761d5267fccff2ce2163c2bc8be499ff33fc5008583195159c64f28575141959be0cb9348acdb3d2c6e084771e8d59ae3988c4a954b2a945d8492daa6e24b2b34c6a521fd4cee99d854aaccf035406983ecaccb1c748795663882211a2b12c5ef0cdd57ee9389118925b589c4965581873e275a496c4b72c4a065c1e18abb05860094ac095fb2a8624b424a92ef2c655986b268386ac9f14d4a258422a70f1aac9c3941899f310c467c5641898a1792b18d2450bd1584600c81532ae5583e0398dfaab131aa4ac455b3908256caa9ac42d2a350b7eb2082dea9571ce461050dfaa6a1bba6a7d5fb096e065c55d90df1a9d43ae88f935287c70f8c0c783be99f310b464d4cc9a5ee1d8a559c3e129560ef24ecc5170a1e03aa25bc9d92c2230944ec9611096e16e4a9b8d0c896f54dcb2789d92c2243ac2dc85bb1a26334c9c99309096e33e438a85c524c63324687457d95662e0a25bc4b70afa33e24ecd6272a6e2762a86c7470e4a50ce2fe950c93b358c4614943313b24e4c2b95433a1d6583cb18819707860ab4a198c2eacbf065c1df565d886a1532b2dc52b0a9a596602b84472caf00cc12e4bb197622ddab18d3932c6159561808101222558c6a9b964f2c6258940cb83c32ca659542be8589180d5956b2a8b49055a065ca19d4332831595639882310b72420c60756538b722df2a19c87b10aa50cc9665651aace2e2ab27d5372c1d593611e824d0069592686781ab071158c62dc90eb1829583e4ec960f1859589e3919308ac371a6c268560f8b7227646094d3d9a7a16e468855d1aba25912875d0eb2c1e2f4cb0d83932c62583c5c0561b93b230b2b07c5b913b258c4ad050838e9a420c9ee55bd979e0e7c4d252fb8d9a439497d80ea993310c42168c98ab4f1ac4a8d5581805e560286bc0ad037527660cb87272c222764b13875521ae4c24352872321ba57ec1df8abb07b20f5c6a7c0252c9203aa5ced5a72c1e353a4eccb9d13b2551a5cec9d92c622e024eccb9d06f656f4b0893090e3e1c8c4ec90d7832e4c243918abb0a5a586a4ecc1970786435c1df83d91576433cafd87270eaa1a9486e964913b1586e5d7961aac9716e46904b9dab7a58c4b08819726121c8c29683bf07862aec012964b175e2e72b25c3d90e4e1d540cb86a521ba4ddcb24c4952a854fde039848727ed591e40d8846ac7345a49ee506f865a0fecb16963920dd55f6abe9644aae355c41c8838f12e159162f7867085bb08c416e964127b956f60cb93090e462aec00e90cf0a7614b485a95bc994316e4650492d832e24b42da56438462528416e96418fae2122b1fd4010de558f608581baa7e31cf49f85625832e5892b1dc4950b6943ae0cb90eaa7a7065c9e94487908e206c2435639844a42d2b1bc65d2c6b1a943aa561b803a00bcb0d50518852414c82884af1d6d58ce0da81b72c4701340a94c9dac4632742bf89d6940b2814656857913b558c60cb962690071de4401562f825a05a2b16c3c7055a4b62b15c5352bbd4406244910091b3236468f562986561bbab13c36f2c4b433c85a4a058aea163c50256238af616544fb56218a0213f4653561fac1a587602881b8ac37054cb06534987864d241df5619865a1bbab0bc5bf1811585641c886699d7342c2df8cea99cf16fc673560f8d5235125cec5b90b76) (ReplayFast.packedGroup 6 0x5c0abdcd0d905924c8c9878260af6f0c7c13c554589ca5512bdac7670db95ece18e82ce9eb713ac2354e8d8bc2044c2f141a7834e06940d08e98834f3a340d38f5a9da33b4473757b19d9e068c76c4ed19db6068c76847c9834a1f22bd7d7af170608ac5a257af845e08b4598493b8cda24eabd6c0eb005609e2bc9c03d2f255eae6df93a91b755ea60b8817f03023722bd3c28d28d15e96017814caf47087c16357a183b60eec94d579f8c6609eabcec7df06655e6e16a82fd06655e6630d976eaf2f087c86c5795a3560cca8bbd17700e95e4e1498074af231d542619271022a1482bc7c0d301ce1482bc6c12d02cd5e2e274940aaf1312242d84ec788ee3b1abc3c19d2f03006cbc057858062006c34a8693088d52260bc81df1d825222744c091011e3a22888c30322225c623e5c20d05a61f2abc1ce691cc6485c73357818062111abbec03300625df2bbfc10d080d5df61bc91caa33307048cc815c956b043c0444a758d2e48f24b3cab512ce079c53a555f84320c6413c4081824202040b2525781aa44ca88bd55f03aa06d2645c04702a52af60b5816901a6495a53ec4ef083211b250dc00d0026445a4b7c96f1916274c0f18a7c92df25bc55e81e1143525be0f381e512dd5d163499744aef7461415557798d3a0bca2e4c6b30b921d6abbbc12102d15dd6190827eabb307740b55595abb216c23b7d26b2b2a4b62294c5290edd5dce19093b4aee31354284576f80ae0982bb6c7230e3a15a2bb5c149265d5da634a923caecf1aacad993dca80b1ac49a9916910820f1c4349404aecb13fc21594018dda50043045763aa2e493692683a4aec3075c0858200aebf4364200572f87fe5cbc440565589b20744b2a575d90a22252badd3872e4b0f1cb92572b894a16c28b4d57722d24d4a889c10109b2444a422c5ef108a214cb95860aa1bf1aac3988403078e4d2c44a877921bd5d663f783b2aeaf015c7d74adf95be2e341c78bdea293074c04b811322915d560e9819ca3c304048f0479380ba1e4aba9c63921255d4612c974fa6464362ba6c21104f15d2e08585e8ae93026418c80eaae8f13742078454a477073c91d555d8d0a55727c3cf871f02156478657458bea1a22ba1c6c10d115d0607c8078ae7f1c6c984573d89ca082c8a0573b8d0a129ab9bc8f32e625cdab9cc6930ea95cdea378924ae6b2494b99c8f32e630e64453572f8ef2500ab96c42d152d5caeb228225055a0bcab94c6632e4f1a4c91e5725864e100296fc69725bd5c661819362adb71a44b6d571581624aaa12ac6a304a94c5634f9314a82b1a54a0a55578242555a95dc4c321fd44fe02f913e8387070c95d52a7862e4a9aa59c0f72965204602f8810a2bb18849d9915d04dd4506310914128b55c2e23e803f00ed51a63e1878300ea001413552b782de51a423b90bb10c6004400192b6ae0f023c6cb5649869e0cfc075538580aa43440a74921ae164e144908c0f8e7a1d8c1919562924324845ec93850e7a303c5ff850f0a2a26bcb8c876292434e146078bff0a2e143c490891f2dfa558a9c2c9af181e2ffcb838c1d0a2a310c28b850f09ee5924490891f188a5c9444087790de60c9c9c296fd08095c1e6078bff0a2e143c4d796491242247c93e85e32dfa167c9c2d70717b1303e9c293ed181d4e169c286f92e294e16b8a86a71886307427b89af270a3114b9385a1181f16fc60753858dda4e14b925727ac92178ab92c7350b0a1d32b8ad725174e31143b4851b135e5c84490891f2dfa5c52b92cba7188613dc62291a7183a1cd44d785850e9a22043bc86f3064e59242039714ae47091c1c3572189da13a48e78762ae3f1d0c36d8764ae3b0454203571b87fe4acc3b4571794c61704607571186e60e22b85c5e52c9359244d7570382264602b24d717188a5c2c3b381d70ec60c8cb8183e517b25c44b8d80d703fe0e441cd8b8715e60dbc85a82472c915c6e19197198dc219541cd8af2ae2f5c0cb865715873e2f62b81d70b2e061d9ab89c2250c215c46b858921123e1d9c943970f17b226bc1cf839b188a1974579570f83fa5bf2b85c73d188a5c2cb86cbd9073e26ba1fdc32d07f55c2eb8181fb14c607d40fe87430e36248448f87690d965c2ca9485b0ae171c4438e871b077a17042e18c0f17fe16c42d992f3a7424a7c2a646cb8d964bcab84c24721695c1e1cf8c44ae0707ec53181fd1242247cb7e97030e36170c5ff9705892a16c2b81c1fb07b6247c49081fd2dfa07d43b184f12e034a6c2da56ff8ece5bf61ef83dd01d52b6e17c82f7067e0b3a4cac99507320e8456d4995932a0e5c4bc5591814e5642b7dc0d501ae1b8ab7cc0e501ce1b8ab7bc689210a1922b7ac0950136133ab45c097013616daaf9c0d901b60fb4af94103820602dab28c1fb2609559eb45900f07f23e4278ecf1d17012ec6b2895671761028616b80a08c87190c39256f383f606ea4cec3cb13395826b0485b90b7e324ab01c1f7080d16262c49602ad3b1104b4e56f183b606dab77c6bf0d920b3aac7c0d52b1d46760dd81b702464672b76c05502a50f069e196b70069064e01a819307815bae29a8422ad53095cb5456e995c65b9e1d0899eadcb06acb71d52b03ae4d22b66c1bb036e04fcb6656e185620b6ab6fc05304b15b7621c852f0a995b6e35f8688ab4b1d1cad256cd812e))) (q (ReplayFast.packedGroup 6 0x11bc736808b1cd21f3c8e08e6101fe135c03181c50f2e20f488d85cf01ae534a3e7c2fb05fa0bfc1818e671cca39e410c82a12f3d173e8e08e610bb20714207809308de39b40458e69009603fc26b80630fb2021c864828305421f3c7318e651cf2082c1fc951705fe519419d8e6b019a187c22886e924721fb43ab85ceb0d70bfc26b80630202035c2788e771ce2024cc358e61038a176441e882530ee11bca698e6cb0f70fe40f6587789ae141ca699388b0d7024c26b8063238261ac8af880f039e072c72e92af1cbd5fce8e080631cd20404149803d00f21df440597f31cca0bfcc2c8e7909e239dc73893af2e8e073c0e585511cba4d8472f57f3a38239a40808293007a01e43c3882b0f0a1f7c3be880b30ee187cc3c8e7909e239dc73897470ab25fcc72e58799cd20a4c080830330961bac9df833705a6399ac3bc4d30202470c73884f11cf21bac2e3c5c70a1961d60b38e5cb0e7138c73b58718c3e0a029b2c0491cf2042c190863305424d92024d86d009239a2c36c2a92a05012608594d31cda102c024909122661f3c73940498216534c736986d0092398cc388e6505420222c38c28530321884409911b28b961bea798e68b0db042c2a88b911cba61b4a69840b1cd961b608581d502ce006c84891331ce61f3c1548e68b0d75d1cc34c55117223974c33c1d502d5619608591e9308f2e4472e51e181f601e28e0c47708de35dc9078e6c8f9f611c8f08d768f230c7427886852a52129c01994bf0591171e23b84e510ba11648e085c71ced0ce633682fd01224da416987cf22ca20043ed879126f20f3419c54c581225312c31ce6726be397ac30c1c51ced5fe60bf97f8b0bf02440498e671ce213a49bb57f984de449489a80012ff16176142828d1cc635dcc2d87951ce5616ec2c90c91aed6166080830d051a615e23b9544af1712e4bc55855897239b2c29c1d11ced445688a8e5cb0a339740ba87c4b09f35bc3aa584982ca39728e0c00d06061bac08084d700c61e648e0882b309161361498e62b09739a48f0c30302020a0c23b95451cca1bac26b829b1cc600f403c878710564784c24c5bb0a19611e18186eb0506040415082a71cca398c310973d28ba11bc8bc8e6d0fba483c19d83f91cc161168488d7690bf0c3c26d846508ce15442b0861f1cee39d43ac81d10d7a4eac3f6885ea4b3042c92c58198c42102c272845aa38f1544aa88e770a46139c3ac81d1238d4f3e31793ce814f029c0dd5053a50e03aa63acc751c7e11dc8294c7588de11cc72845918b2231d42cc859313f15b66029814ea9171a741a69818a2eb2f541e58bc09e372f5c1e58bc29e2f157c2ae87249cff2ce4b6c8b4e933b26744da4de79cfe379c0b98f169cff060ca454e7bab563132519c0f722e926064c082d705a639fa4c0ce7b05aa3c6a4aac955130228dc09d8a32930304dc09c8b3292ab26244aa813d13013c460bf81731e215dc69c48ef29dfb5dc477e84b11ce55dc625a84ab1ce148be07d922f2ee1610e00f8466b083139c41e482789565dc43368827103e1232c1fc28f00f95dc62559770b07b012c899583b869a0d44aa6537986124de2c1cc3c303b60ef24cec99d133d60de5c08b4304623092c1ac7210d06541ac19c3cb177d52269ed80eaa90b04bc0ce4ec19d825224a425831803a00cc224582f8b82170c66a582d8a5629b2c15c1492ae523e61c988f8a4a3026c04c9250ad631a7c21d96f4abe704043e5490392060e7c4544021a7aa008404a802d00520064015814f2d9a054a9e2c02d003257ca3e8d6e105625ac43e84ed18d3e4f12747ce8f1da137be6f7982b1afe0b4c6c2582b85aa0b5c6f85275819e49d29b9d3731b754f9606e80db013602649f24dff9bfe19b470658298a8e1122995c099012e4caa6f7cd831bde0b64707444b805a00649ea844ab04f05c46f15825806600c41bc58238d3a48f2a71c43b29c64c52646c7431919608639a981e98f714e42d84a6f98f616f4537581f94e6508a974c6ab0e621d349c3884511012aa69748aa8b03b026404d9204b037041c05a53418e524d02c0cc24705e5605e85a932300a65fba8bbc649215e1a1a0f7d17703dd60562dc8c2cb02717640e281ecb02346140dd580f8b722862684c5bd1a1160364c889a5027a2562c05c4970d0d6026324865eb00f014426658058c921992c01c3971701600617f833aafff082c144826caa9b1c9c396954caffb0e5c4be44bd897a04242748520aff707ec2f1511fa23e1822bfcc77d00e95fde14082aaafeb03ecb8557f382ca00bc140511182024442bf8c36b05620ed2b1cd63926955fbe16082c504b95fb60e99142a197074c86557eb87b6558abf4c34b05f121161938844afcf5f8c32457e5863e441413c821b070d5f8e18f944eafc30f6c20057df878e0ec2beec21f05915f6e6fc84791f95490e00e9242afb30dc41c349979a4e265abebc47d20355f5621d8548afa71b3c5d357d1852a0a5cb1fd63f0c215f3e24e9542af2b0174bca4fe186120c1417e8fe0af2b017c0318dc29013071c0df8db488675e4c1499794820710342468809086501160228102af9b50942c68a72af974f842cd97c980aa1522be3c6ab0ce15b6e2fd96daaf8b1beca9457c382465f0609385b2a1a71ac439b90d2af7f145426457bd8d7e4af2bddc099063a) (q (ReplayFast.packedGroup 6 0xa6c6bb988d0ff206f41e28e62a9cf06f40ee81db1cba4dd4a738e76b11b1df49b38d77277b0a840af536782be0a7c14d8e691cc603e4bc952619cda4254737443383aa074c72e91371cbd0f460eb81dd03b639849b38e5c878b03e41f9830108660f4416882d31cce0eb484242b388d639ba0afc15f311a35da0afc15f03aa39840bf83c502be075473080f700ba39dc0ec8e5f03ba39acbcf81bd01a6039403a877d0f0a1e048be87df04f2557c10482111cce398c8a78307056639a427384d905a20d8473c86fd1ce50f16072803d2e9a398a0afd88d1cba35dcc32815f078925cea2a8e6288db05cc6bb43c581ca09e473081d71cd6074c72f979f043608641e28e6682bf35dcbcf80f702de4ef473c8973042208647318e67007a01d43be87850f361f7c0af8e6b229e49820afc1bd03b611b49ba815ea77b35dc0b780f7037a624c9de8001000600f489f8e630606223473453bd82de5e7c07b81bd313201d400493bcb133619402e979f037a03dc8de910f1cbe0c3c0ed8e6ab12f00f473154ef81ce034ca779132af3f0a0cbcf8283311b034c044586d89ca39e2bcfcd7701ca09e4108915292e70394bcf43c5878a25ca930d2611cd161a60ea81811cc161960bf8e6103aa61560b98e5cb02739740ea97bb82fe3982a94c55908b153863be879b254551ae3ef833aa4c3039c06980e50df618cc93986e1277e49829b3d1511cbd4d961708360a4bb4954736446d8c661544019846d172239ba236c4f308d949661848e7905fa39a4319988ca44709e40178168a3d34eec8a9c2951cc5365e08891e8911703ec0bf98128d670a0c19084f705420a7c14d86331aee39a47568e63007a1acc737847709ae47843be878322fa201c3d8888b01ce5fcc7308e7702fe07141fc85d903d9222e73483210dc219ac9b48e672a5239c420784908d6700f431984f709e6424c3598e6d0cd611f48f0877d22fa201c9b48e672a5239c477e84d5081a1232359c32109e61b822e5c0491cc203fc0b880650b96187c3108e79111639c4359810d1cd20bfc1fc952524b21f0a359c4f101360c8c0758e7703b6156472f808f2446365c73382ff2f8a39a22e5c20b009239840b881c10d6609b205ec0bd1ce6012473081c102e203fc1fa85cb228a1ebc8a945cb809239840e085caa4b3012473080ff02e207043d891538bb607b23cec20b050e0c2c13487c322f242ec407800902b902f60248e6102e2070405e8e6504160a1c18582690d671f0c85d85cb9722058205ec10f009239841fa83c7009251ac73483ff05220a8457140838aa205aa024c0bd1cde01240418e6a817b042c05e8e65054261fc00f9132817b042c05e8e792a0a040600f90a6817b540c2e58e6b055239a405e81011cb902f608590a11cc6540c14185cb1cd6545c8bc87dd055239a41f997191ce613ac3e187ed03aa4974853801f238d020e9b28e65017a540a024c0491cf21acc7329503055239a404184ed30d639ca359c10b0d660a8489946b38542007418f827b0c7218cc73780491cf1172e9b38082866b4d0c738411f88ce10447364101839a0c041f981011aee03e48da8173052e39948a987ff0fbe0f541e8833306761d5c1d682d10dd2421473380910f3a134c3598e79064219143724101839a042c85090a7011239dc731801f023e1fec080411f850645e4a8b82a11cc9040618083f307aa1d64060d5051cf102f608590a11cc60a0ca8b91790fba1f0c3f690bb055239a41f9830b009239e405e8e6701320c7406080e703a60754c32811f1cbd030618e809902160194bdd8e7330d603aa05ec0491cf2042c8508e6305a60cd419986e9017a030408098691ce613b429185d10b9639da041c10b00ca075c92c8e6f009239e41918082a4b30194085941b1cce42847319503055239a4182820b0506075c13487bf22ca4da43e187ed30aa39e43368e7126861954c4a920f215e14cc2a8841924b2538472e8e770ace073c2d685d10b954d9ec368e65054218e49b3586d89de13ac032810b03ae615473c989730da39a2c4bc30d02164284731820b1ce239cc145920f1cda09a43df881f2a116156191950509e600b4075485fb0aa148235ece790dd6136c080861f05f603a42a8885f1cba017c0e694831cca0c6473393b7106a1af43ac8e76a907073402f9465101e45cc8bc800f04e15196004800b2905217e230885ea42b024410794bd28ca398c141828d242a35dac4ace793127139c73b56ad82ce04acb565891841a0c14144826aa243448403c588d822a39ccc4780ed021a35dc0888e61311a399406a98931cde62441405893822239840868d77022a39cc0768b91256d624601980d708cd623e26c8e76b11b070418291b4b11705bcc24521d85fa0b4c219921d233562262a8855930e94abe0e781cb038a397472f92af1cc1621e3199074823f047c72e509d89b24272c42c6850b6d54662a8830d2a32620e3ca95251cc56206007826ab0ff18e49b38466b0fb019408680eab0ef0eb40cf819c860f0244183880eb0c319acbc151d785fe0c1473491d71ccd4dbe8e5936e9117222c2e78e76911703fc03184d5012653cc73487cf11166184407488b89aa103c8af84570c3e03fc03180930f9e39dc0e285d9107a033441287ed111661dc37486eb01aa035c73c91c18dca1d5c2e645cf8126) (ReplayFast.packedGroup 6 0x172c1838e670efa202c0048011107a0c2c1808e651cd20a746bb91b90f4146ee2de81eca373187c322885d1cdd0a7614e8633277d46662e58d6f2e1639b48e5807708ee12047378e7529f218e478b8468a303073402f85cb0002001c001803d02ba398c3d191452776205430f885d1cde191473c84db061e203a894c0910b960a3c8ec9179275a39da43fc31130a91fe614697408f430a7c9df4459822a51b219ac31723010ad63e39135102a1df422b800700f5020e23b85cb09ca018c1848091010607440e28e6b1cc20c5413682b50506551414f8e64856b35bca7e408388ee172c27280630612024441e877d056a020c3108e652776398c01e91e900f1020e048830909ca018c2e58799102a11dc05e8082856b018c2e58799102a11dc05e861f010754a422c80831cb909b61f885cb07fa39840e2912911150826733820904cf0c2415a41d98616019c72e81cd236906f6408845482bf01247308e5d0382546205ece7704ce35dc19a8e730b9602f4737815f1cca06f407380d309b242848538e63003e119c30f81d9297a61ba133c267066a39cc2e580bd1cde057c73280e7090211f473a8e6d2126495430f86310aa2158473b8e791cba2224c32830d29065c1c73581db1cbd099e19a8e73311e0cd473985cb04ce21fc73087f91aee46e473581dd1cba05c473b85d903b64dd472f815f1cca44dc8cc87a107f2446c73482a31cc6082c143826ca3730cd473985cb04ce1fe46bb81d910fe398405e8e6f02be399403081bd01ce034c18580cd0f6246e472e8e770bb20fd40f691bb0ac2040423251bbb0d239d28dcc15f1cca0cd473985cb03b206f418580bd1cde520c8928551050653ba0ecc3351ce6172c05e8e6f02be39940738093011e030c7388e5f083207640ed8e5d1cd6520c2a884648ff321fc73083351ce6172c3fc808f0002002472f81d903b63974735816f2a5a4a8a3fcc87f1cc20cd473985cb017a39bc0af8e6501ce46e473c8631212639b48e0830b060a0bfc7358e671cd21fe4be28e772e163bf42ec91baa3830cd473985cb04ce057c73281bd23a146e619a8e730b96099c05e8e6f02be399403081bd01ce6194186880f0f1e1e04144970b00ee398c73680370006104430d84652272154498c8b2f0ac2397243fc3351ce6172c0af8e65037a01240ea81d71aee3974ad48e6a8b9703ec07f91b887a3012473042678c3e099c6bb80bd1cde039c069810108cd099e30f80bd1cde057c73281bd01ce099c2339343082239c47368093007e0a3c3c9426782be399418582671cd61fe4bcf83d0817b057c73280bd1cba0774735830b066a39cc0ea8e6101fe172c6bb847709ae4274310887f1cf14276147946290ff0cd473980bd1cba075473080ff09ae076472f808f037a057c732806103ba39ac1858e770bb2172c6bb8477213a1ba406687ed01ce039430f91c08b97057c7328061066a39cc05e8e5d03aa398407f84d703b2397c04781bd03ba39ac185880f22be034c853804b157a39b42a8843388de499a05ecb91066a39cc2198e6101fe135c05e8e6b03b6397c2e581712e0d172e0af8e6505fe39a405e8e6b066a39cc2198e6109ae03fc95b8d7702be39941518e63050e172a05ec3351ce610cc73084d701fe4adc6bb80d3214202f47314433866a39cc26b815f1cca01240e981d71aee397c73b8e6b01f6156443f4335866a35dc0248e6102be39946b794e91cd20bfc07e8432a9d3034c07282a90e0a0d8483f978e88670cd46bb87951cc60124730815f1cca10cc0b88e5d03ba0764a748e6b1cbe39dc8bc808f11124eb2219ce771112604c04780091cbe076472e84330f3e6102444c4e3111239bac20c15f1cca0cd4c418d76b0270cd46bb87951cc6057c7328061037a1e5c88d94e982be54947324433837a057219ac3351cd607740ed87f91cba397c21990bb226d10ce19a8e6b1cee1fe40ed81d71cc203dc2198e6f1112397c047815f1cca01840de8783235e398ca7480cc9113139c26f8e79111239c2a74c15f1cca039418282ff311910ce19a8e6b03b6397c04781d71cc203dc73b81dd1cba4dd43fc815f1cca06f407284e30ab253a4a6396bf217639a418287831cce46bcc2a8e62866b057c73281bd01ce034c18584331cba07640ea8e5f1cee398404780f730260cd4734870507ea61043d681ed0ba2148ac20c15f1cca01840de93af107a39c427384e31cf239bc444c4192a090cd6c0984331cba075473080f703b2397c0478e7702be39940de80e701a60a341fb833503da1744291815f1cca0c2c03081bd0dd21be44448e7930821f6219ad813086639740ea8e6101ee076472f808f1cee057c732830b00c206f43d687b1107a51a4271861f066a39bac09d813086761940af8e65061606f4c4c84331cc203dc8da589982be39943d0911b051e057c73281bd01ca523ca8b91d901f2398cc46ce671cd2615617091a4af3f448c03e47f983ae0774730816f1cb90f1610f82ce866b137c19a415f878a057c730804903aa61546bb415f82be1fe40bf83c582be0f14a73c29f1cd14ef607380d30a450f161e2936781fa03e48dcce61009235da1e2c3c507f20fcc73081d71cd50f160af83c50fba1e049b387f9854235da1e2c15f2f3e0f14737829b1cc618e483a8e6705fa46e21e2d3bd311a1e6c0af94e71cd6))))) (q (q (q (ReplayFast.packedGroup 6 0x39841fc80d526ce18cc9da86e10cd641d4bc140619cd21be427680bd00c239d4098811b01d6026473380c31cca18cc37286e1214a04ba08dce7500ca019c0358d7702ea39bc23c88aa81870a2c73a936723b244d408d877d07f2398402480c282370a2c17f9367023504c69b382fb06460c741908e6b1cce39941f9828b23b2046e8bc91350fba1df419982d31cc61e54061cd77030601f423f84791cda39bc208950480c31be427685230a4239a49b380bd0bbe39dc7308889038a0fe408d8e6500c20a2c061861f031604c4191831d1cd6399c8ac830682631b8409880ea831701940338163a22a35da08dce6926ce02f403483210c6650acba4829b0dc20a0cc3040c3a6ce02f417f828b242a5fe47338d7701320c7403280ea80f71be42768d6f022a058c30f84590c6618c46bb8e651cde1484291807b1cea177c73b8e61111203dc0bf92b92f2239b203dc28f08f2060c0618e6d097239c426e840f08ae0ad440a91610f0e399c03d887f312d030e01f840b017a060c147811b00f639743be806710160464061845682c713b408a92b30df235bc9038520826360749f185a10cbd04bec0e865e8253004c05e92648233045419a40c3802600ac00c802d013639c426e8e6f0c62515a00ac32110c23992009c1631cde61cc73b802f031639941d7831f04f2004c9b394e68027004c72f83af005e062c732831f050235bc098812f018611b473380911cf2187c13c81291cba073c0b18e6f0ab2017c00a811900462cbc3cc83d1102a39cc4398e7102e24524730446da84e462a1d7c18b1cca00bc1d793671cd20c4c322861f053e09ea1d7ce6b02c639bc08c81291cba48ec3d18815228a062c73281cf0ab2017c00a802f22e60c1c0068e6708b60c64c38418b831639a40b18e6f075e39e4310846d025239740e78559002a0464322946522e511b60b18e6f0252397408c83111cce190c91d43af831639a40948e5d039e058c7378559002a046418b85cf22e6004c72f802f0122024c73383af1ce1062e0948e5d039e058c7378559002a04649b3818b1aee012473084911cf211b40b88b2e88db00bc04880931cce39c4236863d8d0a5eca248d367025239740e781631cde156400a80298c426174014446d8026397c0b18e6f0252397408c83ad077639ac91d91f92581062e9b3818a875f1a140cd82ce831704a472e8015039e46d2014d2c71436116a009c18b002639e42368e65025239740e38015005202f418b85cf075e61f48da8d76875f004c73c81291cba071c04781631cde017c00a84d309e213b43cc8e711cee39cc40a840f0ab2031422a418b82c639bcc398e6926ce18f2009c18b1cd24d9c009418b8922058c737846d1cca04a472e81c702320c4418a8e671cd60ebc0c588768923058c737846d1cca1884322801382c639bc27281291cba071c00a808f00be1e6440a8797223611b47328621023244fc892827130ba004c1058e6908ae398c03984908c8b058c73781291cba04640118029017a03b42e580eb1ce613a473b90bd1ce111b6017846d0c8a4d9c734831305011916236863d02c639bc01784e51cf20c84140446d805e11b49b38e69053e464a236c1291cba18cc73c81631cde1394236463d82c639bc0948e5d08db023c0e38119002a2e448b94341851e39920b1c1631cee04a472e84d3039e13ac73985cb023200542778e71012644fc06b801b214e11b20b1c01b0f3e39ccc22863d1cd200c423285370aa2119c0948e5d023239dc0e78163217605cc9b3861f0252397400a8d6f2f4e39941a08645025e39e472f84e72e0d18f63cf8e73004600a405e863d022a0cd4c4a479f9cee172c01884670c3e119429b85510252397400a81191ade073c26c9173011e519472f8e65025e0d023c7c28d0ff2191e00282688c7b04a472e8119006218f41898315062239947358e6708ca119c2a8861f2872190e3cf94428c7b04a472e8015023200c40118029017a35bc075987d01da04446bb8e6102de070489f808f1cbe04bc09890b683171efc3d3818a823f1e3c3c9861f007e047a096c63d1cbd04a6094812d0b6518fe1478d768c7b072c73b45cf804600a405e80ed0b9603ac2768e7289230a8c6bb43d1854235dc14f984a868318fc3238724802b0bec1a08e79005e0054319828086830c0c734801505f600bc14f8278818b11dc2e78d76818718f4321401585f600c400d8023005200bc05e8e65061a0bfc1828e791cd2399c00a80c306ee031416483410dc214ec6b793ce818b39941828e67061639ac06183bb061a39e429d98848187399417f8e69017a00a417d8015061639ac01180eb060a399c01790d9069e0f9200ace65061639ac17d80bd07a20fbc1868e7909e239c42798e6f081e39dc01191c11ce60c1473382ff1cd20c2c73580cb018a030c08c8031003600a41d683770776397caac87a90f56208c24895090cd639b4a908e630416005401e808b1aed0f461868e7909e239c42798e6f081e39dc01191c11ce60c1473382ff1cd20c2c73580cb018e031406182fb023200bc3ab86d505920b3c17083ad0776398c72f820b2ab21ea43d58015106e00f42e68d770bb20f428e0c30d1cf202f427691d6a37346e4019846709de4a828dcc03308d11e8626d84e509c239cc7378e710136219214ed0751ccd00460e6878100be) (ReplayFast.packedGroup 6 0x11dc04180bd0596399414f94f901864734347893b1cf10b2e0e2800d1aee470c409911b051e45820ecce6f1ce6135c0068d7708ee172c04181c5017a026c8e68e65059607640de84cf1ccd06f60e2800d1aee0c441b1836505c20a0c0de8e6283b3020c05e809b239a399473785cb038a00346bb82e31cf20c5c075802509f6399c342955d059e0f6c0ec8e6a89f7135c0068d7708ee172c267c3052139124618893648597020c05e809b239a39947398e6f001a35dc37d82cb1cf1115618888d285c700346bb82cb861a0a3c11bc00d1aee172cc2b4129801a18fa041c1c51cde0b2c074800d1aee020c09483610e024c4c14a828f1cc6399412d864b277504a60068d77309e0bac8a94083838a39bc165800d1aee35bc0948e73010649cc2788e71238620543c383d5007a49bc731408389a639bc0068d77038a04a473985cb08ee1db4a4c82cb1ade39e4a2d8e651cee020c73394510ea904a60e282cb09a603a40068d7700c21c142748e7906c239dc7388129007e00f47368e630c360bac104d23d0cd104a61688705025239941048e6310fe399c3368858841351743b882368253103c094845b101a45948c9955f041104a62ac8128846f0b44a2e820b0f7e08dc8b286070cd2099c91e82e31ccd0b2e0068d7705060a9414f8e631cca00f41658e7928ba1f1c89a88150efa0f5473984e91cee39c443993b3025304a472e43d588ee4782165c00d1aee00f400980bd00c239cc73b988926f907160068d77002602f40e28e6505960a0c1528e63007a0f547378621092239e403086fb254e39cc23b91e11cee1df4405845509e239c4c44974688ab188473c83170c3e35bc96486e087ab187c1ea8e730e0a13ac9ce90951eb6148c9a184cf27de53521eac00d1aee0b2c1528e63007a0a0c30f845509a613bc2798e711cf20f5427b847d1dfa48bc20691e10d521df4403848c88ab00346bb82cb054a398c01e81c51cca0a0c30f80bd212639b423e91e10efa44d4a8b8e6b062a1152248c1c51cca0b2c1a184911ce60fc40068d77054a398c01e828308ee478473b877d0f0644d43d895171116012e0258e6a87a7517c72e42cb838a399430f82cb07a639e43108e6f268613ec7398705273a4254955835e89f70b2c6b784fb062253ea286d88b1cc113ee2e582cb07a639e40e28e650c4239bc30f93431ce200346bb8e6702060f567368411254211a2081c66d09ee138401f847d1dfa103408188270c0e49221e9c6fb062e0d92165c1c51cca187c1ea86e90df61c141a383511cf239cc18686211cde172c05e87a107e200346bb805d268639c473b809304da39ac3ac81d1019a1e643fe880107a61aec9bc83ad0cd60b2c73343d5838a399430f83d524e60d8473c80e9062a0c443108e671cde424c73686670cc6119c9a187a5240a102473884fb1ce64e7434f84ce89f713840068d770b9611f48e4882687ab0714732833f092239cc168861f001a35dc02e86670cc6181c1ea8e6f0c4211dc26b8e791cee13ec73182e11cce0244182826d2ac6426436e84f1240913ee144820b007a478411b87bb0f090f5630f81c51cca124473980bd268611541ea84f31cf10f5673b8e7109aa024c2e583f1001a35dc02e830d04da39ac3ac81d10f2e1ffc1ea445580d6115407544918c3e02f40308e790c4239bc275886508ab00b423341c58c3e0f420ded7ff007a4482025c3fd1cc101261698336801b0124730811b1cba017c0e0804b1ce6172c006828305520a841538e691cca398c0b887cf07f254943e19179223642ec3d887dd02ba071419d800909f61e5a006c4551cf200347379505003e021a006c0491cc2046c72e8171023639745c880491cc2046c72e804b1ce6172c0af8e690f9e135c8a3815f1cd21f3c08d8e5d009639cc26b80491cc207042e5800d037a11bca2c8e6c88ab012c73984db02be39a43e785cb0092398408d8e5d0382017c0b883f91cee17640e287b30f5a1f7c41e971901220a2c733955f1cc9057e0868088809761bc0308e79023639740248e61021e05c473b84e70f2a398c0e0805f00ca02f49b387cf0096057c1508e652a4a1e748bc8e6b30be203a0afc0611cf2046c72e80491cc2043c0b89133003e423cc3f815e80971f3c9b380611cf2046c72e80491cc205c473b84e7038239bc8488559003a012c4088e6d3032102c732845b0542187c13e41c5a6ce61ea062c013017a059a031ce6f1cca018c731820b038a39e4c2c945b1aee45e402487dd1cc20fe4b8c406385fe018c2e584d3002602f4c2d8e7909e239c473b8093081e031422a446d839e61220e2c2ff064e13c47388e77018a024c2e584d301d202f4c358d77007a5fcc3c981c51cc1116673c84f11ce239dc062840f0126018c2e584d3002602f410c8e6705fa1156957880f22be622422a441d852a398c31993ba87a30a7ca974175851a4d9c00980bd0f0201f40b28174818310449b3850d0dd603021d7ce5d039a614219ac47908fe49820afc15f1cc90ad62fa861c831700f418193672a8a01e4732877d00d245f405e830326d2551473397491cc904c631890932a0a1b8432f841d0d261872097ce672752397a061c3210c6650aa03dc1130df213b48fd406180f639a427b806126fe39840878d7709da1be40618e6510c2397408dc013017a0592061ce69052e)) (q (ReplayFast.packedGroup 6 0x39e473b84d909be39cc738914b2686005436491fb1cc100a6318939e800f004c05e8007019200a2003c07900c639cc0068d7700964d9c0248e6505fe0a3408180611cf2518c2398e6d04de1f1c400800702c6457473884e92f160764335927682c7004c05e855102b661d2003c0491cca018c7398103001a35dc025828d05fe09bc89a877d0f8e205403c9367002602f403a800708b615440b3812d8186397203cc013017a00a603c92650051040e3108082805361cc0318e730096012473282ff26ce00a4041c0611cf101e602580491cca00340b14063889e012c0248e6505fe00346bb828d26ce02f4c2c806308ee135c73c80791cce026418e80eb00ce3974061889b00ba203c3c991790c8d01e60248e65001a35dc025828d30b239e4227806300f239ac19180830186397493f80970259030e0e78e7681070124732820f0122135c0068d7700960bfc146936700ba447203cc0491cca083c04884d7001a35dc02582ff051a4d9c02e911d09ae00346bb84770096012473282ff051a004c05e81cd1cba09a43e391350efa1fe400381670aa24a42024c04b001a35dc04182fb064239e40618e73020639bc024861f052e01e2024c00d1aee012c9b3808305f60c8473c83191cce0c7c73580c31ce6040c73784770092398c193984b2a4d040e0618e7301060c7c73583191cce0c8473c82fb01d2012c9b3800d1aee5d4c31c8e6d268600fc23e8e7105c6040a03cc327001a35dcc2586eb038a08da024c09100ba00f414982d3041a01e43be878522fa1f7c9b4919b00920ccc1e486ad1079030e04183191cce0c7c73583211cf2012c0618e6f0c724d0c738866d03160a6ca93418b9cce4d9c0068d771cc60a4c1f992168187020c18c8e6701220c7c73583211cf20bec0259367001a35dc02e84e50596030c738978b082612e43359745088e614c02b87971cc61f349b440c381060c7c73583191cce0c8473c804b26ce0c9c33680c305060a6c1f997828187020c18c8e67064239e4336826d09ca0c7c73580e900964d9c193800d1aee01740de95271cc65e0c19c818b07ee1ba40618e6085c74d9c0068d7705060a6c03c8e630f0a0fcc169979c859700346bb8e6d08e600fc04183211cf2139418c8e6701220c7c73582fb00960a5c9b3800d1aee614c3c9426d81060c8473c84e5063203a40259367001a35dc30f862d04ee09b4738829d1cda00fc2058473037a4b0a14ec1d92db65e2a136ce791cce1224336868f15e606f600682971aed020e034804b001a35dc05e80831ce6452c738826d1cde0a5c0de426d810639cc03480bd09d603ac0168639251506f673b80831ce6012c0068d77002602f40de847900c239d473c846d0606103c26e809326ce00346bb805d002602f4407915f04da622422d426d86064d9c049800d1aee01743cc88231eca1f643be80bd0c3e4ed473197932f76099e18185df22e20fc419d86e90d521474254848c837b137404980831ce6012c9b3800d1aee018473c8303255e1dcc3c9861f007a4ed4731408380960c9c0068d77010639bc0de861f0c6639e4c2583030dd6071414b8237a6ce00346bb83d5006e001c01f803d10ba39b473188130c3608443ef825d05a20cda0e2c6eb09ae00346bb847726ce1df43c3880b1056171a0dec0831cde012c193800d1aee02f49da8e63007a0a4c1ea87850fbe61e40de827b08b250aa0dec0831cde012c19393b51cc600346bb8293007a0f543c287df30f239e49b386b30dd20a74024c2fd0091020e31c91b90501012e734804b0106399431c83d0810700346bb828f010639cc734804b00d607140068d77017a06f473182cb1cce45843df916504ce08dc738809b01d60c5c18a8e791cd6136c8944237837a398c1658e671cd207148b087bf22ca099c11b80831ce6012c035800d1aee02f424484d5225239ac18a80eb11ca18ac318868f1cf219b44734267841e0c140488237010639cc734804b001a35dc02e80e909a613bc27991291cee39c473c8e6b04ce09b48d142cb846e020c7398e69009601ac0068d77017a474c248951509de1ba47368e71007e11f491741bd810639cc734804b00d607140068d77017a06f211bc0831ce639a4025806b038a00346bb80bd05060a9414f8e631cca06f60de877d226a6244a2e8e671cf213cc8e941bd801a35dc01e85cb002602f48f091af090205cc1e98e74810739a405e804b09d606f40418e64837b0a7c18986392855020e02584eb00c239e405e806b23a6399c9ce84a9038a613c25d84c31ce239b4270866d081a123441091792885012e0e2800d1aee35bc7378083009601843828e79046e3994186852105120b2c17191a506c2398c141803d041606f413580c3226a39843be950085c712a4272800d1aee0c44733984f0976130c7388e6d0cda11cc24691d508ad0b2e207840b10be39c2144d07f0a4108de04180bd00d20a7c18997ac83b312e429041bd89ca4504b9e820f1cc621fc73340c3801a35dc23c85230bbe39d2025c0831cde07140068d77017a39cc2e5847709ae076473891c322be20a40618e670132474c8e68e65009606f437486fb0a1239e49c4830d046e54541448e628097019c72e800d1aee470c40a878708ee172c0258777061639ac1fe9487307d012e0e081cd0095030e15681d91ce239bc0068d771ce6) (q (ReplayFast.packedGroup 6 0x14c2640098002001c08a988f1ce50016108800701aa0a0c13d94550c6661b4737400180120004732800500170a0c08d8e5d000e03b406a800d1aee09fc8828e63052639a408a81110c7239cc7308e6f308e4ada002c11b1cba00346bb817300160012007c20d2439001600480011cca001400380ed001a35dc02e8077221d00166b78091011e399c72f821907764d749649568800300346bb811b1cba05cc004811b1cba001c076800d1aee003c1f880010efa1e0c00a87b11cc207048dd8a32800304a400380ed001a35dc03a800b0002001200ad1350f36046c72e8007001a35dc00981f7251a44dc097400f8012046c72e800f01860012005c11b025900160058e690252046c72e800701da035c0068d7700ba20f4407910f298e1df48bc80050aa201f413584510c3e0aca007c091011e618a005c11b1cba001c076800d1aee044473081c12369002608d8e5d000e03b406b800d1aee017473581cd001e39a408a81111ce639840b780091cca4a140058e628013046c72e800d1aee001c0078e69022239840b78e6b01da2234731803d002a42e403a800929c100560068d77111a398c01e800707a2046c72e81111cc205bc08a8e73039a03b402e82832326557c10d8e670c6e0c1c3c09198801f00346bb800f05260a340308e6304223992007c00701da00346bb805d0236397473581cd0092203c8bc9145107a1eb43be80d7009639b40318e65291e44943c78269002a187c037800f07aa50e473785512469018e0068d7700c601de01e8e630422001c06a829b04f1018e08d8e5d1cd607340068d7700ba001c076804922ad012e0068d77007e012a024ce6b0236397400380d1001a35dc0098091012600040048e671ce2012473182132eae39b4030804b0efa1e6c0b992a280c3001c06a800d1aee0a0c14682791cc9012e00380ed001a35dc00980bd00c601d49bf850c809339ac0068d77023639740b9800d1aee002408d8e5d039a001c076815d22465e4a00ac11b1cba073400380ed001a35dc02e8013017a39cc9bf81151cc239a48a883f70386397cc3b8a328017002c41e880f227e1df48bc8003001e5c2c03b82711cda11dc30f90931cdd002e00381151ce6046c72e80ed001a35dc04880091cce0574a8a90bb1cda1e0cb854007802602f40058e77039e39740b3800b000e39bc0248e77039e397423180148093001c737800d1aee0124732800b00c239740e68e6b017a01ac9bb8e6700961df489a928c80c301e4062404b80f2018473980071cde00346bb804b00923994146806324b901e60308e73000e39bc035800d1aee012c0248e65051a4d9c05e80791cd64ddc73380c10c3e458489a877d0192158473a818324810326096800a8183002c096801580c239cc00a80071cde0124732804b26ce00346bb85611cea39dc24085d7268605d473888290a0e03049c44079b0a6002e0308e73002a012c0248e6505fe00346bb828d26ce01e4736803f08fa018c3c9877d001644d41344079800e39bc20880791cce02640308e73000e39bc035804b017a0324233937701d61194735831d0d7903260038e6f09de39c4049810308d2187c0644103801a35dc02e804b26ce012473282ff000e39bc2778e71051a39dc9d787d900c239cc2798e790dd60cec1f880e9017a040c735811f0eae0fb208fc5510096012473282ff26ce00346bb805d002a001c73784ef1ce2024c3cc8801106e0a340308e7309e639e4375916b05a239dc07480791cce35bc9d586bb1cea19ac2ae855f2fb9040e02580491cca0bfc9b3800d1aee01740038e6f09de39c473b93af0fb2018473984f31cf21baca33407980c239cc00a80071cde012c0248e6505fe00346bb828d26ce017405e8091041e53149db880f0c3e1f3441a878100c639b420893432506119c7388e7901d219b43759111056e1aec1f883cb246639aa031c03f08fa4782030c061000e39bc275806b001a35dc02580491cca0a3405e810300f24ddc733806322b22082031c0071cde13ac08f861f08ce10240318e711cf202f4035810300f24ddc733866d002a35bc24684a902c74914290411f80c639c473c80071cde13ac05e806b020601e49bb8e670cda0124732801500960bfc0068d77051a45843df87c7103e200435c86e90a4212a4247410380c639c404980c90096012473282ff26ce018c7388093001a35dc02e80150f32208c73c8f650fb2001c73784eb051a047c05e861f212a119c7ad83351cda102473a803f0ac2443c72e816f04ce3982064c0150096012473282ff001a35dc1469367224901e6c298e6a80c7001c73793430c3e012405e80071cde01ac8a5804b064e39e403183251cd6106404d84eb002a399417f9367002635bc85790bf0aa2520c72e8563043e1dac01a803700c639ac0038e6f215e005402593670092399417f85512906397473b875903a2158473a841909d600346bb828d00ba01e4887946911d21fb48e34079801a060c6bb4063800e39bc20c84eb002a01ac0068d7700960124732828d26ce02f49bb8e67211e4d0c30f829d22c248547369135007e1df43fc847f1cea158409640159cee012c0248e6505fe4d9c0068d77051a046c00a83af1cd6001c737806b017a136427384df1ce639e473883232295005608d8e5d09a6001c737806b009600346bb80bd3126) (ReplayFast.packedGroup 6 0x5084473d2ad269923968ba8c3891af043c15548d3ab9e4d3244dc533234e4d343a292fd255a15bca1086cf2bcd222e1e590c291131c7438b8723078921fe3988c228d7717ec35d479582261e523d6d2070f5921de17f937090e713849bc435d8e720d72431c72b3059218624c8c7a90bf03ccbcd480d805e203226ec4dd27611f3e38987ce8867135c219485d812a2cb242cc69b2f7d20f61a89778906f1a44ba148358d3a5b22138c1b104e120ae3a29286904f1a44bde4823811a3a22410c52b2f951e36079878c902b138cb5f48138d225a9a0e1c73f2b0d03f607e81c290230c348ae480d80365ada401c01b2449200667e8cfe8fff5a14b4347fd8822106c2a647f980a643da3f2c1c102e207b23f0c14d02a2015499f41d989d2076208fc11f18ea11e423a84711c79047e08f87e108fe11ec72247e1a096120471c411f823e41323e8c5a10bc11f3e38c872104d91f3618f827e8f8f1f1c0f181e714ed1f1eae989cc8f87579c97e47bb8a5a566a3d9c4f70de51ec6b2390728f5b41fc25b47ababc61b823d4c71b28911e8e1aa9602890f507c21584868f431ac4436479f884a121a3cec5a10a951e66bc6925f0a951bc635190fe8a4b1d7429286f08f2f1a8c91e4235825e111a0adc2350f1505660ad8159225d1e56276800a8f2749f400591a68c6f18dc2a4478f8e7e43ca3c3c5ed0c45047e08f905e8eef14b4640923e8ee7110cc0384488ee3140c835476d8c161f942e546c98d92358c35a8d688d931aac3588d608d87359c6b686a91ad50586077803900ea1df43cd81cf0ab2058235ed2792dfd1aee36792bd0d1e1a5c84246b9893a16c429d814f00aa0134a0a46b38bda56c4bae94ce8d5b1aacad994228ce31a34343831d0dc9192e35880ca8c8f16044fb458b8b16281464f89f90b0633da322c5470819190e02a98288817102c4c08e7c8c7f14b49f0859b2542104cbc585672416179a31bc5e1212e178a2ecc1110409175e16282228b9f01542a390d102a5172e1b583828b8f065c55d45638556143618f82808a13076c1f645078c2e198a27dd665070d13be2129060856b1a4c15a44e5909e533a26fc23110821f8468c860a899f018438f9316891f1354257848e89633264653842b19b1124662f85b918c5123669185b91a9907ae0cb83ee83d307040f5416f82de07040f442e58a5a4c2a024c5f500c21a7c15a94150426013c172804888db5bf493e445b8c665dd222cc74308af1b643b1441d80d65aba207ce3d095e38ea1d7ce811e910ce619c83af1621103602a95cd0891102e04e89811e320b6479443fb93420e6c5e54043807201040218df487ef4a4c23243d3803a00bc0a743d181aa55521e4c1c1249d0ebe586833908522c2a1a0c145027e50ca19cd51d161902e608280b8866f1aacb2243358e861d9a199d22d0ecd0c660db804d03690c3e029804f03710c1e8ee974680bb017414682ff221d0c0615895e085c7049cae242df8b02114446b90f8859719c47ac83b0856747940c683bc853b1a7487f4299a5fe094c05e427b89623932138c105009a02d2137c37302d109b6949846884d72ef45e842678d2a52a211bca730c21083e01982c7059a0c74a7f41cd805e006c12e41c585be182a0dec6c50d85062e21e854c82fb0e7c4d441758d460be20aec32d07f6200c377412f8062007c0a6412d825a04e409d8a4a825b2a9c09b8bac825304a4764817b1b8d04a60b681731b55047e63a847d1c8d046e2fd85f50cbd040e34e86a30a41032e2f6940081935ea46f340c78a5a1cc4997854d0ae20316212981e818714acbea40c18d521bb205ec6a10c39029e38e871b029215341c58083884a5c4a03ec5ab0a9501e66938b8080ef0d24203406f8d2e0b043464063829632049924061893a0622025c25102960e2a024c0b301aa042486a82c8802b2aa42e08d0880271a5435184b680231a8cb4b400f8d5217c43e8400d9d9605dc0c1817c80170c8c9d140098d461342003c6dd0dca13c434640058ab23c02001c6952579000600680030002001c0028e69022e0c0c041400580123994000811b1cba001c00292591ccd00160078e6b00123994002811b1cba00346bb80031cc205bc00380ed002608640058e5f237a00dc01e8e6305320b84ba8400f800e045473980091cca001408d8e5d001a35dc0018e6102de000406580c701da0c3c8c08e7900ea1df400894ac80174ea4053935c8013000c000801306160c147358e670012397c0dd93a88013046c72e8001060a399c00382ff1cd200140068d77000639840b780ed237a00fc01e8e6d2a2a398a002c00d1aee0d04000800d1aee00147358301061e39a420e8e78800b0004065800a8007000400381111cd20bf473383031cf20bfcc438e648003001c00080050006623c9bf4005801239a40068d77051a001473240038002003400a8e711cc261cc737811b1cba35dc0078e6500061df43cd9135215e4d0c2a8861f3102218a00ac4df1ced000e730800f1cca046c72e800d1aee05bc0048007022e39a400098731cde03b403a804b000639b484a950b0c3e1544bd390bb10c5003e00098731cde001c06a8973023639740068d7702de0024734800701da035405e97930efa1e148be87df002a399c8a7800f1cd5005600098731cde18e483a4005801239a4000800d1aee)))) (q (q (ReplayFast.packedGroup 6 0x24f400b802302aa019c032894e927b15ac47f806700ca24f48b184070bbe252447b894f801a22c42e0889c929315ac49e88ff080e177c396875529864cfa4a0d3f521fd24f62b593f52625236e34a9312918b0fbc1ff456ba12e15ac46288db124a4f8446f9733126a01a40329313263a0aac11288dc91b7425c46f88db1249238e035806700ca5374b36904d1e9d236e2b588c511fe01a40328023002e236c2b885e903f6053498982ab0c32238c49ac9350b32160445949359156161449a48e3a4424a24a52865e91b715ac46288ff0046005c46d8225223217840a6859b2626093c46ec9071d3e245c11b90830856247c34a890a91b701a403282aa918b15ac84b806900ca238c462893d0a56236c46e82ab004e005c012854d2f32186c378844691bb23741cc88a091b7237c46d838d004e005c12784471282241a46dc8ff01be0344b6188da9283019c03288a702524274a49493d91c615ac2d5973712273a441c448c591c615ac49e891300ce019446281290a0613f44a88a451281238e492856b2e6623fc06f80d10292236e10084068ad7425c035806900ca236c2b588f71226168ca4b811f1eba0aac47148f791fe008c00b88f68ad7236c47f8023002e15ac47bd163029d15ae48388db11ee01ac03380650b5a047c7ae83870e4615aa47bc023002e054a46dc8db212e01ac034806700ca16b400688a111560aac7ae811e91b7236c0338065129e22ac00689492e6223da4a7d09700d601a40338065223a047c006894f1141447647f9163129223348879115a97644467cb8754929f3d74155494980d6019c1c487230e3a15bc2d448db91fe25244a7916311b5443e035806529223be477984731b5541ce839806900ca3f741478e249e8f3d1c1c550f782923d1c97650bf82923a4497650bd9d3e1d3284ac8ff01c2034400b8025212a4c4a85dd35508053eae14a828f1f55425620382eb212a0d8285cc0e101a2005c3aa82eb06c24c6c94e494380d6019ca664259802e00944a18258a13b1a6c9894943802e009495f8942a12f24941d088a6a12b4c6c12e507380d201947d6c2971f593e762398f9ca0c3197400b80253046097282ec2b12ba1413623e8dc2a0974c1447f50478292153281dc6a92c313d1e391854c9e8705242a74e6d9cda3d0a0bac0b102e9246e1b7965e91ff23fc48d8f4691b7170446d50258b06114472381731ea13d1e492839f114d38e6293873b0bda10b488f49298bda11443049351299d246e4839025125223fc07180e100d6229ca4d865d0cb6195437289231e8e246c9f786b11222160c2288e390b424192812d0a5293a197432d8655120e246c4538f4727de168448884511c713d1e453890701c6037c068852329260814a394e39920e245c035806700ca009c00b8449121e10b471c81731e8d40262d097369fef245ca11891e9f5b0a2c7044f659c3e53047134f49851637c2798c6691e5b1e3c33141a9835235e2788c06700ca37067888dc11e5305c46f04f198d3a4c4a780c2670e3e4c2a149c2931c153b767368f409d971c8c73382c507853a9e02a961c9d3f1cd44884e918e46152a746c29b30113a26343868d063a5e8a741c31b11113a060748e728cdf585437741a58d5219bc37641a1834206940d18edc834300040d08e9c9cfb025caba4e7989b6444273bc10b080d39d63eb96e09ce71d8c1f74e719eaa0c247964303860640941848ff686070bf418190089cdf02340498e9087d7036499583ea90ff1cd443f4091812202340498ea6902b023c40a4e6d9cda15642aa90389cdb40ec2ab90469cd70fd41fc8f309cd31c94733c53b0a7200d2732cc3715de0e745ea4e63945a294c1ce8a66875f3a041d78e83096a3d4a730cf451e763cac4438f3c89ab135c26d84d520b9397e35590489cbb56bc07486c89c9b1d9c2f187950bc101be03784f125bd38ee2dd85c314b9379e28d87069ab7034c06a83e50ed134be69d8d2f0b8a356a6bbc5ab149920264048dcd038236ca15fc6970c060afc3444d6f82e605b46d14d6d9d8605ec6df4d6b8582486a6b4c2470719359e8e281ba9ac72e746a34d6189e25cea693c08f237d34660ed83b92909325664a8cd5085a33b2684c705022a49cc276828899ff03bcaa24cfd9f5a3a7c16a8fb68cdf12ac3374cf7a1f24b44af04cb18b8616fc54045698a6615a258cc5c313d1266eaff85c1163125ae096896b027a266a64cc71f0cf616da640c1dd03aa100c8cf46c9822a148a2bfc55120e232ec2bf89e48d871b2436144dd89ba4754ba34c7588025c3c2034c638e4614bc298964d25d92ef6194822d03892eb68388a0d1962165469545538aa6155479d44c9899a53dc2644b918bda507a597c4f1094d000e24e8002965b5f5438f9314961b0e444ae4b0b8d9e4af255dc1d724f92ade0eb833294df1b4c95e48fb91f628ea528ca6f14a12aa63ef944c847708ec124803494df29bc5294a7781de4f42539ce8d03fe178a538c59b11a64f82537c3cb14d1292ea4290e9033928ce53785c10b7229c24c0c533130216c250dc76703b60cca502c29f2ad20bc24fcd7810a9927de19e834b29111f1e3e38c85156e078450a49cd942e273c0f2896a83cf257453581e715052606299934d255a159a2b5c71d0ad525cea1d85b0927714cc9a687450ece577c0ed948491d3) (q (ReplayFast.packedGroup 6 0x24e61c78b08926f0e441c78974926b32a434d931312632e541cc89d6924b2de4491c3991341247e3888762922341fc388983b02ea501c1098911122f0b3cbd9831b0ec9244683f87110d821d8a487c5fb2ded242e34a8b0a91c7238c9ee4907878e4b3a47fc393172923de35180b105ed21163bc88450ddd23ce1cf89e291db54c4116832911c739d442448df8736275a46ec0170ece0f7cb7f96492c052346b108c9e919f005c3a1942708b21d9c35383232b824be2466d58118d52306118813b0ed922fe00b96ff06aa31d245dce4d234d22de22089bb0a9922ce98597cf0e3e018624e80612f4216d2458cca919f23302457c0171cce5cac01a46818e3e1c642d886810ec522ae2178a728cff550cac2867f2a81229e1c98b96914b1cf42d088a09147005c82d48a1802e4f6c7268762913314e46b087628f23005cb30457f8afe2eb22b5d4490e221c6c1ed83350ed254ec2d88755128e1a6c3c8442f8b521d14207d34d2d9e50820acc73d01c75ad419940e18d9e509a06fc1d3035607fa068c4350a9101ae10997b880d3005c0a296a480cf53643a640659796016e5f8839f1341009e593839915b9009608a91cc8047103c6c44017802e01a403588ff00b61c9c012889900460e3427d83870b421c8493488f703f6009c32a95dd1a121792013c0651132016c01288ff004613ec2d0838d247a3e5c00b926903f622ec49c802702b1019601288ff00b6008c1c6889909f6168400b926903f6187c2f2802791fe016c0118025071a226427d85a111ee0e1c38e923d0e02005c934930d216a038c07080df01a210bc29040239132016c9f7889900b6009c38d8017004623fc2b597fb029a1e740338065001a22c4466873f00d6244445594810aea3bea2b5c74f00b5009e44c805b004a01a40328023002e43cc2d081530ad6009ca4388a5116622c488a88a7114622847d58daf070237f2451c05b004a23fc035806900ca0aac32a865b0692520445b88a304623f3a453c05b114a009447f806b00d2019c03294770556196c1a488b7114608c4b964027802e226402d80230b42054c39388ff004e07ec2ef88cd221e1124441c6170ea915ae44c805b0b4222aa27ccd192a2110bea468e7284b3140c0944025804a244402d93ef28dd009612c805b004a034406f8067085e019427c80c9001a05241009313110643ca27cc02509f2016a217c02500b610bc27cc5a128dd10be02d90f30e7e1c6c8528025044a152430d90610ad5096601288ff00b6008c00b9737201243cc27c871b03f605342a5402584b22264012842f1262229c47f402580b6009496b9060804b096402d8f5d117e1c9c07180d1002e0094467825d0512237c21788e311fe016c3938023002e07ec0a793132172443c351907302da230427f88ae919f016c464c619247922fe47f80df054a458c47b8389116b1c8c282d2a50b6509662a8850500b601ac03380650046005cb9b8153115622d446682590e7e13e445f800d29023bea45fc05b0e4e177c888910e916b016c47f8017247a07ec8b1919d28e24d6a12cc05b1eba43cc00b802302a61c9c07180d1004a2334887894f04b2412c32d828904c122ae00b802302a65cdc47f88ab1262521c453c1fb11a122762398fea913351bc02d45058a0a15c449b805a8a0b23fc282805b0ae2008c27c81fb002e43cc38e8389029e4c4c441c71b0a92530c3e8477b8be256222b5c8ff1176232445b94051181141647f857109f207ec02d90f30e364cc403380650046005c0a6879d001a22c44598575115513e647f842f221a51da217c8ff080e0a9484a416f807a05ba213c03b02dd089e0b88dca80b723fc02d80d1044e1cac21381fb0eaa5cd40a496c31ace0e32213c8a70ad6038c47f893d06ae1b24113892500b6019c0328907073223cca4981490251089e2b588ff127a0d5c071806b00ce019411386c90b5a109c00694b90eaa3e5c08f8906884f089c2d689250b2215ac07188ff127a0d5c364806b00ca22ac45a811f1aea4442113c8a700b623fc0fd856b127a0d5c0118017290e52e40a987551f2e3c4407180d1120e243c0ac842d0a4251ec48b41599e2201ac032947311c611bc23e982680b7016c01180172e6a24f447f8159029e14ac2b5835700d6019c2b7871d0e8e06a61f4865e82b3250c1c4405b8352019c00b802300b605340ac80650b5200320d4c52d00b6005c011814d0e561d542a6947f0b610566492805b2e62229202dc56b127a016c152838c80b7249402d889d126a15ac47f893d06ae230419390bd11021de40ac86ee830b0c3467f41598d4e15ac47f893d06ae230419385c3115e236c45f93870d522324a1388ba80b7249474f8023002e053c49e88ff01a215ac1a480b306ae0c9c46789111246161402d806700ca06140bf81a880b74c4c48885850ad623fc49e835712460d2447688991d3e0c9c02d89070e9a21ec44088410ef21bcc37784ff0a0a13e448588db28f6247c7fb891711ba1abc213842f044e05620c2c135120e1d344a488830ef606124a4c06b00ce1d3444087790de613dc23b88e30a8e3d424a0c4bb0b6124f684b88de91a31704468456b8ad623fc49e894922c625042d649498ad624f44a4894f81be03442ef82009293101c47f493d929224f447f91632e6d252649e8023002e25240a6932e9293) (ReplayFast.packedGroup 6 0x24cc0ac8149269e1d9a499c159305605241c487230e3a251c4998762928f05242a6982b2cba10f4664838892671d841918d74923f039c37048df87a60e2a236c82b08d91ea63d489470b6122ae3a2944891330354290415982b215ac48f8c6b1156226432e88df160d23fe2f6809f177922ae48f8c6b195223fc44c872d24c658240ac8899123e24cc4a48a390d8e22aa658ccb11921005e00b8eca9cfb005c73e4e69802e39a2733c0171ccd1fe600b87f898c7005c631423b802e08ea4fbc01713ed1e4e00b87928f2b005c3ca46bd802e1af21a2c01706890a6600b829885c7005c171505b802e4be2829c0172865413600b950c8683005c1a0504b802e439a0dec017037911b600b846ca013005c8a54ff7802e4dba7e7c0172ead046600b81188017005c0054faf802e414a7d5c01725fd3e5e00b96fe9ebb005ca7a4f11802e5eb2784c0172c913c1600b96fc9def005cb874eef802e5c0a3b7c0170edd1b2e00b86ca8783005c1e04193802e064a762c0171f5d3a9e00b96cc9ae7005cb544d71802e49aa6b0c0172d31332600b96a29983005cb4e49d9802e276265ac01725f52eae00b8baa993f005cb264377802e0dda5d1c017174531d600b91ea98e7005ca0d4b99802e4e2a5cac01727492d6e00b8f08964f005c9774b0d802e3c12559c01725ed292e00b9236947b005c87249bf802e422a4ddc017211903ae00b80ea806b005c01a494f802e41e248fc91f129e1c9c44c8159137626fa48fc5c1123d24f67778ef70ab23b1248fc93d02b222644a7891f0e4e26eea5f93451259253e49e8b9a9293005cb9f8a39199124f644c81590e5a498c65689398e5a52fc637892c913322645f1491f961a28f244cc899132522ee00b873d0b3e22ea467c6012c55226644c81590cfe1c9c45388ce91db10c44ea48cfaa86578cb3d4899913226fc44c8bf10b82330244cc8992726056244cc899171e22645cc88992c1226ec2b98159002616e465d81970e6a58ec467892d196e02c4c0f81b7084a57e4ac948cf919e4c5c7538539089122664c9801702b2226445387170e225a6c1f18ab313b255e2453d07f240e24b244cc1592e7e065c9849543113254fa0acc8ed02b2229c48f8f1127e24f6c5d386c10e7a4a1c393894f0ece1b1c49c8934923f247c4768a81114e056441b893d1221247e4768159114e247c5c7893d8e7a4a1c39387670d8e24e449e89349273076c0ce853b149524d62d996790b69247e41b815891db2f8c0ac88a711da2ebc3818e4d27e123b65db8159114e247c4dd85b9304631b45ad8935196e23b432e8b0891db23b43288cb4926b31bc32e8938923f005c39e928727b620dc3b38cc9181e076cb5a92f9127a16d429c95ea914f229c0ac8935164d24462de8c9e914f05645938949171e005c4538159164e1a6c84487552d161c449438911254211b43638499268614640fb80a921f6548c32181ba92232c9c0ac869b0eaa247c488931312922edc2b985a3137616e465b8b5b172e0ac41188d732da635c2453c159164e229c5c786c706b236bc2d448a7964e056434d9313172a35842dc88a718d92e56639957a964f05645938c91196231d45ca4f118d8e36ba74fd0af0c9131d63819608923f1b0448f93448e07005c9ed911918ea1d54381851b0a265bf48c74daf8e8a23a2656c5c10b7e29fa639c01727b614cc3a28c7298eb005c9ed87150e2231ceb5a8cc898e314cc93e96b5235131be3969344906f1b043b1868123ea1c6c41b935f0b6505660ac8be2919f1a5424e954921a905666d788cf02b231d4460d3db129d05664608159171f17042dc8a8282b3233c4608b8f02b22e662dc8cac82b314cc0ac4b8f919e23042a893f0951317b439d90ea9183230454488cf0e7a36bc4f18c73181e31c41c88b9896a312742da48c19182264a4dfc5c114d5264e2e08a5491832edc4678daf17d21cf46078c710e4e2e9c353873d0ece0f1c83f8993137e2d446378b8f0bda230273ac2310ed9264e73a8993130e08c419696192a3621a429ec53d09bd39d61c88b7898e3005c3b393db1cea4c4a637cb51171e31bc1b597d318e217bc748c2b1059539d619980e703b64be425d85b49b5f36bcb044e4d8a66558c1ef8ba70e7a59f4950923d02ca19e4af3856e9b5f36bc4678be30e7a1d9c1ef93db174e17042df8a7f1bfb005c88c811922c536be467873d2c124f6c6078daf192235d46584daf981e4f6c39e85c10b7e29fc6bac3331acf005c073978f25f1233e4678bf09ac316e465d48cf919e2fba479c8f318e52a262e08a88919f233c6574cffa8061012657cbe318eb16e45f348cf802e2fa463a93db119e1c2c5858d610a1e33fcb7f96fd10d221ac38d872f0e8a1da442a887d261616c4353874d091258946574d61885e178267fc0170e1613dc28786ed2dfa4fa2467c8cd119e15c42bb88a10e8a2f92467c5c119fe233c84d88a099ff1cbc39a833314aa2f9467cc5332d69233e2e0874d11021de44674cc1873e2572467d3db14aa233c2174c75964e2f8a5cacb9518d52eb638d9594972b56046544b278b7e2f82585c0170e861164b7f49bb8b7232ca4a8c2971c05253e00b873d181e558c38583df2dfe2764af185b522324a6a4a4c6c7085e0d624a1c0170e164464986850f2df924e649c8b96927b1cf4ab18ab718ed))) (q (ReplayFast.packedGroup 6 0x2fa45f98731124a0314b614bb780b601f40328caf14e307ec8b1930d25c24d540ed911918ee06dc18c933493272f9c2cbc597134124c624492a092571294343407d80fa2fc2466c27707dd01f603e8924814f4cb431f407d814e2edc466805b17d22684495807d0b2e29c45f3492b97de2fcc52a941910f6170c989885517c21a8c34a8b3b17da06561588336818f061ca8840a7919a2fa4c1581490e56016c5f989312832019443d8841014e24ac1e38993261a2f9c2dd852d018e2f840ca8bec932723340a4899292572fbc5f9892b17ce16ec649492b82925bcc49591189263052449889a097374e1c1698336932735a453549318ae24c6403e48cd97e223344988993119a24c4466893700b62fbc65485710b125fec5cd4ca98b7e16e45f38c93078e4c340ac4c93ab0656e488186a7192524de02d8bf2919b2fc446688f393262f8a466c8cd126e0192466c05b119a2fbc5f98be30e5a16fc2dc8be717c207ec86f920717d9233602d815911e62fccac191032b721a9c64985bf1199324e5f68beb00062f82584c6ab108924de2b897fb0b111dae2e08ca88e071b4436980ea82b305645e543c9807a0f220acd6b317e5016e02d870302b22ebc852876b0b4223e23b5c05b02b224dc3818baf0cba1dac83c421f843e0b323b5c1492d8642942a0876a95074a4c85b4937a1ca24dc381873d1926056454190e50e561ddc9698a5507f62c22872c05b0cba1c0a584c5bd161142f68398bcaa137558c7a3c1db2a2124de5e5893716f1324e0ac88a50e0529ce1ad90f08e071c0c5f849338b86326a381c05b0e0605645f38a4512651c0e381892502b229cc032470380b61c0c0324c6d80ae253a541c159053a016a526c5ab265d01f65f8858517c9016e0ac805b00fa2294526405b80b601f45418158965f0d541a180ea950729cc5bc892392462fc2539ca4d14aa170c989872b17c215ac29685b325fa4bcc59748bf8e8622fa535c9a107422b9251cd7b50ec9016e7a3807d1506016c53585bd147231b202dcf47214a016a51cca3914e52a0e541807d14d63d1c0ac909b192542e6295904c95073d1c85281591e8e01f485c8a8b21362a0a85cc39f12ba29fc84dc52d265e573c2d947e1a65e5f0c3f0508d8a86050c82987249e8f056403285a100fa2932649c5bd18d92a0e2de8cba94ff16f44ed4a4d94aa16f45f348f991f2170c2de8c9291f32a0c2dd8a7e915715347a385310a5e0944120803486970cf41a580ea897f1794bc783328263035c07381fe80fb23e403e8159026212fcab747ab80a24d6a25fc72b03f61eb4526413191f201f4bf5807d11f255bc47c807d03f622ac2d5407d82b201f425f814902625da43d5865520f32b9476589a09d9b4a7ca8844c189da132a25fc13102b21cac3aa84bf0376130497e4d8d87fa1d9a25fc15911f212fc03e413182b223e403e8d8d1d9a1cac3aa8131080d3c5e451868e82632e9c09892fd069e19e43524d8d80fa429447c81fb0a3a01f439e81590ea23c5caab915504e207dc2a393d520f23e5caf18be109570ebc0b98023804652dc25584b51b193c5e03e88f902b214b43b54ecb872a2de23b5c72b0eaa153425f81bb00a2567225fd57303ee04c639e8f972bc64bf203ec1590a5a426c78b815911f242340db876b00fa05240a3872b20fe48c425f91a718a21d9cb6783dd026215ba25fc1590e5623e43b58ecb0eaa566c25f92fca11b056447c876b00fa4a7c9a6908ca12f4f6c782508d82b21cac47c876b00fa4a7c76587552b3612fc2db4f1782b223e43b5807d1d9602540548f170e361d8c7cb86d90cbd3c5e3958755098e02a40a481412b3615243a287671e2e0f7c8934ecb8e561d540fd8b2f8bca12ec97e44c58dc21da203ec72b0eaa1314296854d00fa12fc95044578e8a115a262d6f3098a44623b5c1590e561d543b586a5165e0564296908d02b21dac39587550d4a425c2d5814921363b2a84bd32f0b561cac3aa8b2fa54219e48d3476ba136056484b90b90e561d5434b908d0a5a4f5485e92a1234e1dac59750bd82b214b485c908d0b563b2a78bc56f27024dec78b8f9700560de284bc1590e561d5434b908d212e4cba85cc1590e561d5434b908d02925dac84bc5ab2542469c278954ea11b23e40ac81fb0bca4bf4274852120c304548b148bf88b222fa5c9cf0922c524ae25e92fc91f32f2c0ac872b11f224ac3d6908d20c22e4a846c8f92b7e0562526ca4d27a524ae495908ca12b10d401a508d91f20564adf8b9a91f323e45e54195a6020652845c2b10d525784ae19618832b4c5c24e8695032a228c744507993b616ec4ea47ab974e303c3d592fc91f323e4839cb7920c30e444d04ecb8e56152c2a48147127f5df4223491f8e7a2e9c607891f066524ae452815891f323e40ac8149125524ce2dd8be092571cf4ab18947066523e60ac8933125624fcc1588f898d713dc266490b893a242a5cbca4d25f92e4e5cb85bb172524ce4998b9a919f07742b7476b828e0504395977d304a4a4cacd856f209a233c89380e501ce0774370876a926724cc0ac81492d860e241c680570e461c7420e854b18d615bc2d54d7581a64ee26b3c057253931aeb679116926724cc5cd4bbda41e6042583d05b164e477c075494981b2039407381db03ae359c82d84c5036d251e0ed95a29267) (q (ReplayFast.packedGroup 6 0x1d2c45f85ab26261a945d18c8d10c24872646c7672892016c91a88612c763e5c2328355080e044c085811f089209347554ba3a22a14c4068928282fb115c646817d0e9628de3a18aa30b5228ce1b7932b00c644a4af8905282fb12dc0be8735257e528a0bed071096e016c3a688810ef22e8c519817d0b7a16e42819077146d2e8e3a585ab06de4cac396852d00c64cbc99f814317454afe2de8a5aa57b1c8cb2e9282991b115c3a1874b191a4ae42d488a0a5731d0c50dc52d143616ca95bc4c703754abe2c08599134d323602d874b0b5632348c892ad255e16e4ade52b3865a2cfa957d4a32f9a3022956cc0b0b7230925c7d82b02922e3a646c72d27aa14b4997933f25fa44440a18ba30826332222bcc8d0e861d9c22b9449212e0d5420381f7255748d49a652a7a1e2327c1c64c8d991a0dbc8d3872d0a664f3a646cc8d0e5a4a9c93e91a923f24aa64a48754a54f1d0c3a585ad06a64a8eac5928da43a118490a523788c24782646c72d0a564a34995836f10c632342fe9236a51b4a3429581490a9a60ac90e929188264a82946c52b0e864d3447392350ade18c49545289946a16f45a1528590c24a0e1b890f10316332293fcc290b7a298a93bc5930b3226a2563cd210b822b1a935c6ab2c31499e59f85c1146949962f28ab7956e1d9a88ac7430a621cb41c383890e4a093488a45318e4614c4930c52f0f214236396838707120934846525f873e09d64ac85bd1351088e13a822286bb1aac1ae51fba3c20e1c1c4824d23f5497612288dea4b3116449a51d3829243dc2a6825723a54956352931286cf454c1748366a49f414c894524982d25ddc298854aa48300c42534cd999921e42111c2bd0445257e2df895e95471d0c4504a95954660bc54a4a999532336291dcbfb0b86297a55cc4ed1ce52a9e55c8aa70b7a341a55cc5b90b822ae28a1d27d25d6469a0ccc1990b693c6e78d8c40954320ac55050cbaade5f848659142954311b406981f717552a7e54f8aa0a3bf1d9c94383df1dee2eaa5aec73323bd2a865ae8aa0954760bc5515237a1e24c8a91acd1903b648ce0ab8388a45f26d4916c39f244b2f3c2df8bcca443584cb0b8bf8a43b468c126823d00d1485e13a946092b733e4299967d12b53206640856ea42b14d42b251fb85c615928f0c7230ac9468e1c3838d028a3322034ccc900d20e2266ec39317a12aae8f085bd23452a7666e8aab0b7e2a7266ec5c10b8633728fcd16b073e47d64d285c112b145ae52985c1179d0d4e8b58353181128be2de85bb145d2a7e2e08a9ea3d70e7c52951e9a852268a284c36f216a47a428490cea3d30dbc85a92d5077947961c38389039a5b6246fc37111bd478652b85bb14b92a465488bf50b8629625e0c2b11781477e39a8c1a9317262c17949738e3225ca8eecc0d23af170453051d5820a0bd28e9c245129d4746a178bdaa39b30048e3c5c314c91c26384966aa38b34643b351c387d2470621c837121e145d68ba8b88a1731cac85c51bfad0a2b8a8deca2d0b862b9a8ddccc9237343c41c451b595ae0e644b851af8a5616c28d1c5c317f1467e57685bd1459443e88784610ac9466e2de8c2499b333642e18aa6a333064419951818a6e26fa8bed6f907dd45d61cc89b0a2e717045324a998b8216fc54c48fb91f6294a8b5c5c1271d31c69c98c7099df10a4677516197aa0e7c4d5515d9a1e16e469d51599816170452f49738e3e25cc3b15157824a053a8a9c04f00a606ea8a8c2b12fe250d43394d0381ae02ca671c34922c5335666a8ce30b7e340a673cce71a0e16ec66c4ce78b72339a653c5b9194d17e62fb85f921e1453e0728b0581a60d824bac97509562c128a5c1f50bc9259e4b381e103ca284a4c5d59705e9146628c851101d5259694584ca813f25944f7809f13152a562df8a9499ab16e42dd8cd48c1f56ec3075149830e4d328a3c033228b007c12e5141803602da89fc52b0add44be9948999af0e54424bec94f0e49009e3a589990742009c4be4999affa2662894c72b0a5a1c92891c5390a76129cbaa85b498eb444463a51218e3e17f42a590f1829643c288ed1112a95445e97a80eaa22b050c829510f9042443a888d7c90a95443e2239288a21b47f49825107acfa58ca878c143006943ae2d497faa1cb16c4b829119093e128caf54cd38b72343a649c6db0db203aa648c5bb0b72334a52acc9314a924de991836f070e08f412697090e5a0b8c49b904d068217ec0a18cb094db5c14872493785c629b2492c93712492ede39897fb22c615c4193874d0f6722043bc87b3223124de5f78a81216a08945f489370e622edc5f685ef27ba58e441f83c710964b6415697c6976f2edc52a88db19252ede5408065264605245f18a6b176e16e45f3872d240e3242873c53520994396995836f070e433c0cc876f21bf07f485bc355080d41e643c907b10f6215419b962d269532c61b78387049a433c9918cad8246053a654ccad196132460fd916306aa065ca0b48d191a232425dbca81124a5c245354a87992e170c5434b8f98c6152a540c07d17e11dae3b58a8a92232a042e0891095032e3c540499383ae441c100407d932601f452a8bb70b8629145f04c938b862f825dbc5c117c518de295863694e3166c9444637a7c2166c31b499380fa01945db872b268a2fb402d8a711326) (ReplayFast.packedGroup 6 0x15342a584250b56474c9c18c1d284630648e2906b053a2d145228bfb095a19d4a9b8bc0983b2204428887b108230cc60e8b9124c62ffa8e9cc31284630ea25ec24f097941d617982f920ea5dea099c16902d604ac09951cd99822d743a6888110a21d2c0328d5f120647345eb8bd917a217c43bd85c30b7a0b7c8e88bcd17a61a9c34d85150a5a16ccb8285e50e0e074c1a251cd9abe2a941cf89a7135e26b42e1877b134642748e84d5fa3d625622fcd3152d6217e4a7142999abe0cb45b9404ba81e0a6405e87210095471661a8c3118661dec60c4c1d9876310c4908c1d0bda2a3c62351b988d2106c2a4478d80821e32898c723250529ce34d8a72924b1d2c492407d8e9601f2460c56b118112f625e9130a0df1c748375131b056474a741c5152c35318ec158c629cdf1d149c0480d80622032047c08f1cdd0ede1db8e82a22b14bcb2e405d81f20172875c323306907be07b81ee8edf4cac3b7478d85221e323bbc72b0eed3d76143976285334ffc14c4eabab323d723bdc73b0ef535ce6b991a2998305f45524aa380aa49a24f8d7772e2205a205acd6902965c241a489f1016912f6c158cc082fb05f412390b5097924de35180ab2fd121fe2d690ac897b05f4123864f0e96194c492887f1ad20d2444489f1048e35a41a4888927fa193c05a844324d2458c2d684bc911301340238a05055502d61a48d69048e4b4c0a58889140a44c405a487f82fa21fc49b80ae8f971d1c39087cb199102be35182471ad25c8c1b88ba324d202bc17bc2f915460bda5d1c8f702ea2a8e19e82ce93e3091c8ff9569111124de0be86f110ff21fc0be89372e461c7484a91f890ff21fc49b89f0897b5c8c39087231ad2091c90e8145097a22224f8c74b0b522a8a43fc9370e9616a4400817d0c9e110cb9187210e4635a43298925048e21fc3a691f92d16220490e81450ef212f4444832723a248bc91686f3270e13fc4f844bd8ca6281431c82a1084612f408f493782fa5c8c6b4864f048e4b4c0a5893717460dcc38e87230a9247842258eaa926f05f412392d30c9e1d2c3298925255e24da444d723048e0aac8c290a727f603544445095a542579c4ad508dabce44fa83cc7210e3a1c8c21195b50c9141de97e84a701ce055ca884aa395464882837c723238a16ca52bca57190f10b421589e8957749f48d48abb176f5e3c2f24ba38b362aaa5cdc0e7225d22163a188848db31b647cb417d8c9e05f2553cc632cba48720bec65302f9295e60585bf17f525f62168bf4926f48ec4be85c3126e2f324beca5b14c6295c2159820926f170c1cf89a280b302b402c47098bfe46e2041c0832d8505f60be874b12fa1c248e88c110b72170461590eb14c91c264be817d0e121d2c3a38b9b27b624dc5538c110b8229949869163243a4d542308535119d2a9e9ed8747154e487401984610b5a47ea4bed3db0a6205f44be81430292473443092830f2125f62988389071a0dcc989897d193d2e6e0be91d08e1305f438493db117e29e49ed872d222a0dc41b992a7146733643aa470982fa1c245198a790e962b1e2d48aa294f330ac2dc8c1094671d0c51992b894db050c927497dacba1a92442d05312f9201661587d38b7a2992384c74302fa1cb43e98a6d24fa1d5438490b5066625248fc470982fa1d2c49287d3100a29b4384874d10f621041128c35046e4f744424a6d8e861d2c2d692a3154d1f4e0be93ed0fa64b4c53647d38a5605f411e87d306e60e142a68fcf25411f4e9f6872d0fa6115c536d25f190e16f453c4a0ba6560dbc9918143217122162168d1c900b16342cc89fe8fa717f4b1543eb81b60faa3e5c4610c910b4e9e18533209905f65cd874b124a05f439682d30f964cac5058ac70fa62edc3aa8cb10d4a14c453647d390fe1d34442880510f61f4c5d18bd9135e2d24496906f03c2298a5d1c8810ef21aac83c8bd52c322d12563d07726561cb4b4185310eaa29b43524a0b86de4cac3a58571100216042cc8a0f140e282c2f786ab2eca27ac298838707121524888823d028642523e5c74b124a0a0c9578ba30b522b1c3e58bb7250a5c5a3e5d2af0f952b1e43f96832ff62b1c60a97cd18712e8e9578283211a1f2c9ed8531176e4a1453185c317fe21849418ba307114a16bad9582a11b21fc95793db0a62311c61c981f210610ac1128c05250a0e1a66cc8610d490b4e0be874b124a2e6c83885ab05a52e8e0a1879085a721fc3a6887b10aa21045d18cd923224ab49c38337284a420c1698b3e99b321fc3a6887b108233646a594251829352eb258d4a99b3344c2dc8d3e97474f6c29885492222152c0a192fd082633623e5d70d065f506443d88550e62560c355938711ca39fcb22832f21060cb415887ca97372e8c3a5892502fa18fc6468b9aa0ef30542e0892d14d12e6e83b908d251a50645db887b10822154b8b926722b22e6c9ee528d982a311c61c8bc9169e0ac4498958ca2430ac449892cca11b5a0ca0c887b10824584b8694252b7941de2c68599134918fe2cd852b0c7e1522755c72d083a41325d1c7470e962e8c2d68eab27b64a32755cba306a532369958936974714ac3a38ba330560524b61921d2cba1184b0f96cf0add2e8e9ea8ba306e20dcc8d792a709322aaa5d1c747070e4234431823d2241115eac5921c82fb115c0be874327b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x104c2d8485fa5de4bd40b68dbb10be36f2763c17b02e63b1a968c05500ae0e32901cead25a2480c0b98ec702514bd66cf885f1b414bbe6bc816d00013ade2d284fb214a22249774e9d9d3a3ab453b8075007e3ada26bc46f09ae59b4a268e40a5e74004810885f1b1d4bbe65882a5080e4bae4c984009d3b394471397191cb13a6e74e84771d3537366da91371b994b467568a772406000294cc11525314b3685090a702960e32436c6ab10d94b1e2a381a5886a0692695cd2b0b2a15ec5064d2b9432160c69552c38a6215242a58435028644c68988790a57f45fc8c1838ca57b1a7c87f52b98a3a047a957c0e92547035c86093f2a51b22348c98387288e0e328e2c72d23894a0e35284990b614716995836f26461c248e2526b8e42108a384c7210bfa1c2292fd39f174d0a261448360a49f17044b6523385ce4c4a917c22d11c548b627f8486a3ff316c1588b62999f1ce44784cc5998a333a558ca0d1a56078c558452589fe14928fdc2b116cd2b0e3548ac2a3f31b24adb8406a2df03a48b74207870e0e2402982069d030c5c3704d159a2a45a4690407b8a4601ec740511f885a149c88f51dd8c3647041c351d380aa190c018814ea3a302d40258668958b2b142e08d1ea39b4304adb404ba8fa151c02551c58a861c92665d47d04a62a8e551838c91130d246b49709048e22249344cc39986332a8b9c40708062c169aa831516094586018819c94632c3c2e18a30a2875e2415c42df8e6a0b7a890c3f30ddd411e60a85c114d140ee28b85e886430c843b24ce5967e16e45a14abf957e2df266bccd70b7e16e46724d5f8a664faa638c135189d2cd69529232814f029c5384b33966616e459a4c558b763152627c425265124c63a1906f0e4911363558e8485bf17c416f444186d21132025d3ff04a6012c99396dd088233222c6c43719910e7e34f94b0834b44c41c440c3ae1a06941cf80c3134a16344d040c3873e06942b889311abe030c4d18c71173f170c4ac4931873e267c0d285710e9626ac6af8c4f154a1ffc0be89ad24be29c49f68425136a24c45cf4d5f873e5a540d24c718ae2313ebb58aa4873f06942cc839f17952d1625b8c5893d710e42208b448b0327ac2c089d492c7258c2c0895c97834af41c44359908a0d62041c08325a506960d28bc12d0a267a5e0c1a52d0a06941d08ae2968b33241c3496b8be6218a320c6410add21f623088578b5a1592422d6c3305610e46b94821811246148bf963c8283051c0a08faa8c7f4414aaf92d886b34b4c0a48d672d8506960d2970c865f193c12586a120e906961ac832f10ae06944b58821154a05f41278b4510fa220431f8779108a499a5a2cb370bf245aa422d1dd2b7a40ec8b9482192d6069442b832f06b22a940be882110fa21ec44088410ef221148ee9267207650fc532482186b20cbc410885692d719644b54b3794a6170c5e6496b90ae0cbc1ac8aa502fa208443e887b1082211484e8a90904318dc8b541a5966e2a940be8359034a215c197882123ba357c2e0896b182120869ff8a71104210e46649722834b2cdc552817d10ae0cbc1ac81a510fa21ec42091f9108b29c42129423014e48ea0d2cbd517ae2f6c2f7873321f21aa4c0f887b1102211442a87790d4606945e64b37954a0cbc14e94311521215e197925f10ad21f687c8bc090af2f4c406c5bd14a50cbe1ac8aa502fa215c406832f049e313cb47887b110221e442a877920f64e4c43e9121166e2d14180832d208d2d165a78e7f2b050cbe42b880d06b22a940be8283065e31c4b47432fa72621f443d888110f2210442a877920f62d149ee8225189e448459b832f169e0c046205121a2c22f1243ecb3917b62f5c4e08bb4901b215c1ac8aa5101a4e440be828305a2091c627968f110221e43bc907b10fa5c2489085bf015e450a8b0cc3d18960f2c9d3514398022ee45fe967f180944866088c0d177659fc60a487d91fa24045ed8cf717bd215e98d8359154a203478c9143272205f4ade85bf2242215c43e90f9213a2ff2890c72d24c62cf45fd91211771450e9c98358a21f16fc4d1480d901a4234ade839f0b7226a2846cbd30b722f3a5e0c39f13592036552817d178210941ac982b029212f4553880d22c257bcc0f4b37966e49ac5e45047a70e310267bc6ab270e560c9b596550dd9335e66b85bb1a0927fe87095de92d724c4aeb412d92d604b44ff4c4f8e8a450c07390b50665307628180c0901b1d144068cf9254205948464b53989e0ac45a949c1856233da387c5bf138119d63a3852b0b36443a256d409095a03021acd70d183a2a940be8b5d0e9a2204428877906b219d498d904723a647441cf877b135919d660e8aa502fa19d438795bc86b32a940be8b5d0e9a2204428887b108219d43a585a9238a47ec8e695bd284a16fc5fd8359255947368e688f2a38b2d7449291c52f9a56f28fdc247069b1a741a69074a3a72fac59d903b17dd4736496807c9957016c6555047983e306c81d8b40968b30d45a2903b18611c3e1cf9723134e26b41b485270e1d33060d585b292bf17044af491b9236317260ed56d0cea1d3443d88412ada2a940be8bcf17a22f5c29385f110ea0da41c38225049e4d4c5ea4bc198c6411a33ac74b00ca2a948e68cc116ba1d344408851103221ec42a88410e561d2c6318149097a) (ReplayFast.packedGroup 6 0x489c1d187b50f0629dc751847d1d511e6e30d937a860b0c141868e1a83db20243f487eb0f361ebc0f68dcc855f1abc14782af244e03bc07b8e949fb322742034e17a4be45bc2354d8587ba3eba64ace1f1c4a38847158d85096a188464a4e0f85160a3c7074dd59baa0a5c70b4fd5994232ca702cfd51c1211d47024fd588f212047f74e239c460a2c1478e269c47382c14b8fde99e74dd470541619c4e3cdc81190291d5e0a3c0b04bed9c163fc423b8ff2958b03e4146833b235601d2479cfd708e63f6244ec701262501c603888f300e23fa49b8480f9a3e10a467946af913a388a038c071070e42d41c687231ce201c485a83870e461abc201407197da01c4127824d26d6203c56290f30e3a3f541c4480f97da0a9412782471962100412692350b5219543a790e9101d2fb67ed8fe909f619a4333807115460e1c85a838d19964da438e9269003e2fb408f846501d2035c6eb836108013fa67ed872d26ce428a7edcfdb070e42d41c687231fd241bc73891729fd33f6c1c683870e4642d46658663228a3f6c2d4838d24d2007c1c3871d0e421c8c85a872d1fd2364a7edc72d22b616a47ed874f254616948f286630e420dc412e801f2466100c20081fd06c249cc07481c2a4670dbc39087230b521cb46c9906f1d3d3f6e7ed872d24de10027edc5a904a23f6c1b797eb26460f641eb814f024648cca834fdba46a3f6c407c80f07114df64d784ab17fd4deeb2b8448a5472234882840080e31cb403892a3054e4dde1c3838d0e3a1c840239156a5474afc038525d8062007c0a74a7fa4d20e32038c0710e9616a49b5925d254605f4127931d07d24f6c934872300aa4ccc34f931906860d5452085e303ea5654075495d94fe25729bacfed08e63fc2951c07126d61d2c33385a919964dec1c6926926d2007c02a85e12546101c9bb8a6aa5474dbc2018315254611949ba521f81aa487a9bdc07126ce4daa9bac11f14d5487e0728200a26f1a7c21b93329ba30e8c91387e91b76487c6e847e58e5a4cac1b78e68855f363c1d187b50f061f94b3697f5055d1f963da87830fd61ebc3f4879b0fca44dc7ca97f51ebd4dae3a5865f02fa19a28edd1fd278d2836170950e919b13ac364407180e24dac9ba8387071a0da438e837124d216a440089f1008e23343279319140203241fe8d8d2f6a1b0c7ab81731cb128064f28a27141a2804510873b0a4e11442f886a923b523369ba838d24d201340238055003e27c403885a926d64f6c1c387210e3a42d432f8a81249e03249bb81f526f622fc15588cd08014dee32f829f26f2047c85784cb13354de608c908f0c914dde86091cd26ed4dd69b58071049a0a9c1238cb10b524dd44f8801503ea2cd4927800d2f82053a9bbc465023d4dd62d489f10192493e9278a00a6e30e3402391552efe44ca9b7c111040203941b0536b80e219a4a3d899aa6d30e1c38e8723071a17cc39692691996006400f8055211e0e7c94c840708021e54bf353678c324c4a9b2c635252642cc1fb534fb01e2802993c63525254c96334825328f64a62038c07125fd3e9614b8295051e3e9297fc3870e460e3485a9145070e1c8c68c85b2a5ef4a648e4c5df080d45f66fb8df908de37d28a2ce710805388e7118e089fd342d41c387210e461cb44988e9f864645f26c9d7e3038611648b7407180e2364c39f864d21e6169474f8407080207f47f48e4ba3ca1c841b783851c953fa674f84011fb64c8c1c49235101d3f6e1288fd5af86053a74fc0711b263a7c18b86290c9a1cb475b836123ca5bec39189309d3f459c39f90f30b4a19347ea84030222177c98982eb06c2479435283130e420e146b38e9f09953f563268315220a3adc794c36123ca035c3908371228a070a75bc2eb2625396ea0693dc9c47380c2378e049c1f388c715866d1c1d375e06e8dd69c97441439f929d27b6007c6eb800b0385375e8b786d9284d364e03888c90cc520566c98dcb1bae39547258e5b01ea20526c7c28f113b227423e84771fd1227644e8fee807300ec01c80009b1736246c7846f1b15385e7ea93f91fb5381e70c8e590cda393a6ffce1f08de3882662d1c9198937566ff8e069b0338246ea93271c2d35ee6c08d871af61f046c148f3854e0e34023926880e301c44794eb59ca205dc6e348899c260b5c6fa4071911232c403884fb21e60a9438d871d080e0e24738d29f0b6535fe0b994c91ea101c675b8889196201c42ef8403080e48d41528829870e203e39185b280e33adc86f92ff218e0fc4141837b00e21fac1d241c982e6142cb3640a59e5259b2038c3f10caa3adc97f83d30cb6437c3a790e900a64c6414f834313e2007c23497950032013401b888919620b3497b85d105060dec99284032f6a07d494f80eb2626072441184d30d4a12a4052878b02e601c4b36880f08fa39c23c5c3ab0f6a1e0c03a8a7701f63ae42398eb4814b208c414878b269e02946bf8d811eba361a9a7d0011baa3824993c7c11c654c9632a92ff0cb61d3c874801b0032007c3c88723111232c4357d2350b65142e23e82af88e63d3a052c0f5014a203c28582af0d5e386a0f6c0f103d94c662b18400a1d31cb40a78373024e43a297fc88919620e241c6872306e60a9420392fbaeaa16ca97cd2030f061ed41d58ec79d8e04a297bd2d10cb6112497ac41525df)) (q (ReplayFast.packedGroup 6 0x9dc1a8867a84ef00fc1208251013646ec20984070802075c13b467b85d6094c05a872d214648f42d544d78f1e19a21d5c547264644ba18ec4fd0a0627ca17dd2fd007d09de12882410e5a080406787091156253c1c285490e4a1cfc2d540b9a0e234aa01fc72d007e4ddc8ed803e80e335c486c868f0016101a01fc0710e5a4d1401f406b9e6e4314797403f8f1602e4038803f00d6237c5518f17056a197a035c0710172093c126823d048e017403588db1951061613b818302e63d447ab81851d0d09de0c181731e490176221844908261a54a7f80310c021a3418e805c80d701c405c878b007e0934123806b04ee0bec08f406ba15e11a4235939f0f9e00c4074868f029e01ac20042fb8f161cb42d484010e9e0bec70b846906de4a4a17dc72d0f1616a420380b9048e0934200875500e2169446d80bb047a1d3c0eb850d27b6437c3a5824f13e20a0c1f897950d5e1dac17d831b06460f5c1d58b350392208c6c588b5192a03ccb80867b22ae217c09487d90fbe1364693944d09ae3c1a3b5c72d0ed619ec33c9157264639ca1d5c3f106f60eac3f587dd05f60c6c19183d7166a202464a92f326c620523b5c72d01d613d433b86d522ae4c8c1f742778172093c01f865f01721f04038878b080e236c86f85210bbe2eb4879403f8f1602e403886550c9e16a401f8aa3070e42d41c682ab0e3a2a04934863904ee18cc026811f02c2243c34a84012f1e41bc1f741618d2e571a01fc0b90caa01c4327824d047a091c0b0803f124a1daa0b0c5fb088611242098695031200c4537805d858e053c991403f807e02e4123823d049a19542d480710f16047c85785fb0e5a18c431a868f22ae5d3c200403f8172091c11e824d00e217ec9ed864f0caa20042d4861f0f1627c43e088db21be02ec22185212f1e100438184d309d213ac347935d1266023c141829b19e600fc6bf8e471b92393c72c8e570ab2204201fc16105fe33d401f91e91b2100fe239803f1ed6418c0e5805c8f831e2c8e684068f1702e44f8828300e20fc41bd835706aa0d241a18d8111be2a8c1c390b5071a0ad438e872106e65b54934801f006e01346e98e530502197c3a584fb0b4a236c7b48f2908065d5465486af0f1607248be87c11eba18bc716478b8d5e1e2c6e84f299e52425c36a83df1ce53da62ef85212f1e2ae42014e53a7b60d5c32a85a91502047c14f937911b65e3a6e9d0af1ca61a3a6c0c2a5017135ee49289e48f8336046bd84b51ba6384c70187c11c593ca68b783ef0a42452a35dc27701d6100425086bb22dd3c5e32a93189d3b42bc318868e9c970ad476292049c93110c76281889c831484276900901ba3c5a6c9d39f0d1d35366a68e0908fe3faa6a6c48108f6380a691c7eb0f6a1f743c18e9c81734afc05c4cf59ed2494c7a64979a0da33d469196071a9902e6038872d268a25e405c80710cd22a8c15a49798172237c038872d09f60e1c85a838d15461d3c2d287230e4249a415a8019003e198c4bc81fd03ea29d43818a8b1b2642bc20096d50d1d2a2eaee97e7232610024bcc0b900e22a8c15a8663071a49a400f84fb070e1c84391874f216a1cb42018d930d9e29d48b940b9817201c41b7872d2646014c0a7812307865ce4c0b4933924a24cc5454953800e1a2245ace4129d63922317c97d17f50abe349931283db1a24345809b114502e605c82af0b5219a430c825704a60914038811b0cce07b439689f1100218bcbaf86888c5f18cc3178e2322ae00344a985c112f10abe05c81ed00e21cb420081d7055e43cc85287190e7e45bc1f790a324720c6c30c8688855f02e4396915b03da100403886630b4a07f453a8e4a83db01c4088939b03da0abc33441ed84a607b2157c1110e5a1d5453a888d0d2649cc33185fb2bba42bc34741eda4e65d1205cc40700e21cb49cd80b90b5219a4333880102364c9412982570c36186490297452dae0d84857862f01a6047c8ab816b1b5a268205cc72d017242948b98253214502e62018315246a27c43a5939b22ce01c41f8872d06f616943a785d1260e0d848d280d722e64a8c0f682570c361854326915708d63b0405c89a083db198c3678f2881730abc6c581ed074d01c603880b9116a3ea49828fd9a2aa0e327d4d2bf116b02e446f8071116a25361ab8653263122d605c90b5017222d427d88011fe2237c1668fd900e20e3489d889d1d421004bdb8e2315950a4e8c997b708090a36149894d1bf60a347dc42939fbe0a4c7d44fd180aa455a705cdfb1fa211dc7e64977a50e45ba41ec05508911b2e41e956b076e0e1a05cc071017244348c1469983fa1b2a05cc8b500e23fc47f688011fde3f64396837b13e2100486692450d321964329824d053632c491a93130d361bd405c8977001a382c54049778886053c0188469023e32a234cc72d00e23f6445a8ff11fda20047f78401248a27c498986990d361bd48f286650172110c391871d0e420dbc1c297e7220a2a0400690af1c4625e482889769fdb19747f64ff19e3201c245acfd900e216a42d2865d0cae07d478c88b523c93fbe44e80709fdb195c879871d23c93fa6beb90269fb33f640384fdb870e3a8e1b893189c170a0c1f88d290d36110c6e688091ba137366e68e0a9d2b3d6c993908e9c37014c85887250ff217dc12e4dcd9fda11f47f94809851e) (q (ReplayFast.packedGroup 6 0x2d401f820902360abc1c382b50e46197c2a4838706e20e340a593db23761c7439190b50b564c4c34b830505565b5474e84230cf21922182d0df053e1aec0fa8406855f00fc0be823d049a4f6c8dd8031115e02d2104c17d050602d401f83f106f61d2c32a976904120e1c85a838d09f627c49ed87230e420dc40a585a10a3a46ec78b8a75247a0a7c9ad96d505f60abc47c42fba15e364a157c4230d5e19e4404917d060a4934a924209807e02d4bb4817d0cb6195414183f1048e093411e829b054a4f6c05d894f080e10044f891bb0c0215243a5872d06f616843a7851d21821c94235836f070a264c86c805b0a16082497c816d1b4a04a20bec0b50e5a4d140be80b5071a00fc1578669303a477415a42af807e0e340a5838706e21c8438e8723216a1cb427d83ab0b42151c15a8a75247a198c9ed91bb055e42bc318868f058e5e5c90f8402855f1c8439184230cf257720bec0b50e5a4d140be41cba15e4e7c987417d816a05f4157866882fb05f401f80b503965ca2104c80923d2362a0e5d2a30bf61cfc3c7864d238a16848a392af03861b3c8b9899308020444939417d816a1a5c1298208816b00fc05a81cb070e0e349ed837102964c4c8dd817d086a4704352894d0969082e37a980482fb05f40e593db007e0e340a5838706e246ec25a90df08720aac1a1820b05f6452c24f80ea896b00fc0e5838d216a12d47668406896b4c4c38081cb070e41bc05a81cb216a45cc01f8ecd071910e60be81cb070e1c8c1b8871d216a0eac14f840708024c640fa831f0c6639ca1d5c72d251a5f8c200420b807e05f40e583870e4615242ef84f90805072e0be872d087249142f08439041605f401f872d0396498c98281f5049e0eaa0e5c17d007e10e4105824d21be43fc98281f527b608f48dd8531049e1cb4b608549070a16842ef86f50ca6072c02d8a810e921dbc39292932bee13d20e5c20b08720d5c396823d12d200fc05a93db0a6209340be90df01665b041c293050a92177c14d865321fe1bd42d082c9049e0a0c4f886e90ba20fc41bd82fb215e57dcbca86af0a161c943a4857f0ad6425c6c58305116a4a7c269808d039608e407a944d0eea1f7c88d84b5067647647fa420b816a4f6c21c803f0416015c3658a452cb1082e01f933f087205f405a803f2d820e140a193db0e5a16843dc92a309ce150c2d0820b1d061fa498d8e1b0cca18d417991bc8a1759b428587ba8fd31c0487f43a5874a25c22c0c5810b86258a035ce071d5a1fa4035881582e60e8a3f4c7e90fd644d43ee91d930023fe20e5c1cb039e36ca273d271239110e601f84e700ae4f6c36580b527b600fc2738057087220549619254902b015c21c872d214510e62a3838927b63324963931308721a92273c03f09ce4cfa3dcca6b17e10b2616482cd01aa0394074876e89cf00fc0be80b526ce1684b608543070a050c0a5872d0cd2197c11e93db23761c249b287550846126435242399b16395471292f31b8e139c0798aa88417459c8c3417d807e05f41c3838d06e24f6c0a591bb0416104c97e420b82fa0e1c01f820b016a42d41b882cd0e4608e42a443a589562b9a11cc03f071a052c1c38a4501760dc485a89f107e21cb41bd85ab0cba194432b923d248a09f438084070802385c4c9805b05e620246f78acf0b762b42105c03f02fa0e1c1b8838d029602d49ed91bb0416470421a9254841705f41c38723007e152401f817d070e0dc41c6814b016a4f6c8dd872d0b561d54105865b19b10296a6f88150149082e0be83870e461c8401f8371071a052c05a90b527b646ec2d5872d0eaa1ddc3a582cd13e20fc41bd92af11561a9405d86070c9a11ac13e88f90d5e20248be8d8b050e082c02182390f721ed41d248ab82fa00fc1c38371071a052c9ed8861237520560b887bba9b6370a3bbc51d23f212ec275842282fb00fc3dd817d260a25a43bb81d70402033c11e824d2376104c29885b08f7705f498d817d007e291405a9147200e1dde3bb87bb007d1dde0be865d02fa02d401f877721e6195c38d871d228e2ebc1c4814b2a95204664b84ab13c11dde0be80b50cae00fc3a7877690131abc2bfc1c910110ede127865e82fb05f4127824d047a0a941db44d79eb612ec21143b7807e02d4203840103ae080406791bb04ef336487f417d82fa00fc30c90fe82fb198c1db803f02fa09dc3c793db25862a6a1dbc03f04ee0edc02b84d7048a10e49ea91ba817302e42bf46cb848a19ee21c91ba876f00fc13b933e867f033c06d836085e71abc1458d8f1c4240842378e1e84ef00fc05a85ab0caa193439f8776816b00fc05a82770d960bcc19f84fb0ccd0cfe025866285e700fc13b86cb016a0bcc9a0867b10210bce01f8277071a1b2c1c380b505e61a843518811067e101c2008271076e0bc2408c4fb0cd10cfe13b838706e200fc05a9193069e0cfc1c6814b0e421c7436585ab0a8e0bec04d90af2376577436c90788f83363c8be42f3870e0dc438e8723216a1cb456d87c105e60edc1e287cfa43e0ffa3e0c387071a052c39086cb016a606c98a87970cd109de01f829d007e09dc12980b50cc51e2e1a8869d25c255ac0eb921f218208045ad811305ea1c1c90996a08ed733146614277807e0bec13b829d04a2090404d91bb0826253c2a4867b8b42474213bc2fb007e) (ReplayFast.packedGroup 6 0x51ac6ff4185807e100420381d7243e06141f78d5f0413482cb888164830b100420381d70402033c860917b243e2d6c01f872d06de4c8c85a9127030a26ec12797e50c360b2418282090f7211ec1458d4c841308244ba43059c460e92164c88f0ad9061685a8401080e075c991912700a6432c1b783ad040203b406790c122f6487c5ad83c70dd200fc2a883f10e5a0dec3148283191a5c2414d823d05c64d141648cb10dce433c0a1854918ea3fdc21290930e5e061447c8e05060a120423c818323d23ae2182d4d7060a0cec3ee87db0fd6207c2578177074512bebd58dc31b96221c6e243059c4a11d47104185860a12bc0c289dd13c2607c4f244af9b2239447278e47095e1372182cbed016e0bfc19d87dd0fb61e048b2894d060a21dc53b81731e5d0c161828ebc929b364443b8e1888f7253423d847f0902406223dce2508f6387a4a6cfe91c4d18a685a836f0c521a748f29659267d18a685a932300a600fc39687070cca18a43a38a0b22ad24ce63784b6921f151c9c248df81d2035c1b048c1a08611f481848ab8e5a577cb159180816b22ac05a847308fa40da455d02f1c5a11dc81545f38bf62022273c2450be620220d1ce8f1afa11cc0d3800109ce068c7674809ab4a439c01a47e9a92a3bcc2398ef88f77138c26c8e448eef11f423b90148d9736946d546bb9dfa5dc477844e79db211cc76d44d38e8e15ba174c2e909fa140c58942e9964213fc5874209841225fc2c9897a841316642ca8b2280a347f47ec403f807e01448ed838c807f014401f814522aa45fc85b90a680e342d41f74051807e01c4269820906ce16940fd9163261a014499184e70369014601f805100e2134c10483670b4a051435d930d22c60c5436582e9020e0a941b046cb807e01c410483670b4a458c986831527b207ec0db81db13b2179235dd30d22c607ec85a923d09ce06dc91585e489cf076c460935486cf60ac96396c2841300fc10484e722c607ec1c683672de5139e01f814509a601c410480510e5a139c8b182a522c607ec3aa82eb25ee1792273d30d22c64f640fd90b5247a4d6c0db81db26aa37f45d34209807e01c42d296c3108a490c10492fc89a701c401f872d0b5607ec9ec91630b520524b6181bb25a21d54963935a80e301c427d88c9007e01c4879871d07121c6c27d878f00a2198c1528cc1080d0696c1581490349105e221844b2486052485f8c6d0a9501c60388051007e5fec26984170c3610dc76891a2882f134c01f97fb00e24b4402886690cbe27c49ed92c3243a105420986bb048e139c3658417082a00c4019872d29fe39249e7836f041d139e0288669007e01c44f893db243a105420980c909ce003235dc66927b64b0cbfd86bb01924c4c34a86cba6d64d3a35dc38d09cf06ac2db44d380a200fc03884d30c2e4c4a269c669171e110a05bce27204e11dc811407180e251ec038803f28fa4f6c6b9801f006627c47a180b721da15cc028819f09a61ee412783e90c9e0ad499990b506d21c7498c935b09ce363406489e1136e277c50089e31382261a273c6dd0ed6396482b90691eae3afc0b9927a89a701c401f93db1ae602dc08f841b023e046e85785b0816f00fcbfd80510a3a51ec038c03f2ff600fc038872d0f5a3d0c989869500a219a49b589f127b62a0490e80b7023e42bc265811b08bf00344d9411b836203249a740b78cbe17f433491f90eee13ac276871b0e463a341c34071807e5fec028851d0e5a00fc3aa86690cbe0a0c4f893db243a007c08d829b054a091c20384010d4a07c40fb8703016e01c408f89251af606141058eb480e317f401990af08be01c208dc0510cbe19a401f93db243a17f401990b51502047c85786310c720aac1a496d50235082e6668c9b0a0232ea028c4e709a6014496b84e7007e134c028820b175e110a105d82b25a64b1c32e98232cb1014601f85a90b560524b79931b00a21aec223841104151aeec1592c684174c6cb28872d041652fcb2c420ba6360524b798051088e105c0fd965124860a4c976871d041643fa269c4e7007e4c6c35d8149217e134c2a546bba636139c84e844289cf139c01f96c30b4a22748b144e78e5a4d1401f97fb26263c6438084b708021aec27386511c2d139e35d90af007e5fec989870108021cb49a284e71e3212dc98d86cb0ca61dd6234841b0b611b2e33291470c6a25dc23246bba6261a6c3969245007e5b0cbfd8531823e5822273c72d268a00fc37483f121ee13ec400931b26263c6492287010dea1a6c87684b71502139c1c386531d45139e08f86650c3e18e41468dcd06723f1c71f90572036517418680f92365134e2978057096b291422344399e0a5c6a1d5c9e313aa14044ed411b8d1e1a9205ace2f08de38ca01fc03f016a4b3495f83551ced02d639680b5268a046a104d2d10136104c8dd411b807e0824968811b281e0e1c1b8817d9d8a4bf208dc03f016a05f410483ab08724f6c298854b04124b440be8247007e02d41d5824f27b608f48dd84130a62197c152811b0e5a0e149e7868f08024d742db4439823616ac2a388db2626437c1c68d6926464c742259785047a0a947e7865f117e10048b7807087570824968817d0cb600fc05a97692f02112c2989243063b3b142d841c7838e39e2182c48108ee3aea157c31d142e13fc4f6420982fa)))) (q (q (ReplayFast.packedGroup 6 0x12c625883a5085610b4281812913d1139e00486690cc6577493981f70375134e004803f2d864b440d29291088d00e6004803f27b6468c01c8419254111b669d842d1a0d118e2658a11095633821d2c42b085a334201cc3870e3a00fc1c687230072482c2b742399a76358c6308b6d20ba351a01cc403245215ba004c72d00724c6ca5f800908c61cb401c926325fe10041d2803f2cb229c411c43a58012118c20381f503fa00e49ed872d007e0e94123924508da18dc6588691037a34a2236c46d007d118e0048039007e0d5c1a8846303ea18dc98d91e5254a4d32231c0392636118a052c1c90149118e01c835100120d5c01f84f9080608e68f28d19269900e6004803f27de4bfc01c8247047106a60b98970807300fc01c840103524c8c95541a9801200e49ed92ff007e0e1402981a908c60914269867b14e1118e31b91e48353014c20381f5041200fc9f7824f047a0b8c32f8747035100e6273800908c600e41c48373264600fc2019755269900e697f93db001200fc1c2805309ce00e41fe84f923ca12bc9f7866689f3166c2f1403989ce237c004803f080604440fa876f0071139e15292fe89a7053c091934c88db4aac2004463862a0ff41b083b7822a17921d2d3db070e1c74391838d080e3f6c90581a988c615ba01cd29f2699002601c909d007e00243a0875100721cb40d4947b240e50c43318cb111d10e7e85d8406835300e4004803f0f2e193432a875123ca1c8c1b9836f0352558c1ef816509a618c45d341a9874a4bac8b940098072427400441219c1e3752004c0090242199c1db8fda82434f6c0d4803f08c20e7c1c6838906e604821cfc03f0352002401c8463073e014c1c2846d095f1cb4273446d8cd2118e396841d00a60e1411e862b1011107631c82aa801306a401c88cd27b600241c6838922ce0dcc0e384cb0832048664f89bf0cd1002601c841d035223349ed800926860484231916700a6132c208913908ce094c46f4463a6860e1c39185b082434d0c1a1834918f20484127824d2272132c9de886482434d0c1c384f9038e2592004c1a9083a00e401f872d0e8e118c364846d073e459c02983850242094c92d800882430e143a3812123c90e7e1c381c7073e19a2236c03f191a06a4230841d08d906a60d4909d007104861c2872d1376386c392812110fd06a69ed84af0352199a1a3c8df0d9106a620e93db095e06a401f871d068d13e689b865e895f00fc20e84f907120e1c02983d3095d13e601f8747068d12be3a382e310ad107620e8039095e427433344afa13a00fc2578669263e0e144b544af8bf219a220ec039213a10741db85f90cbd107601c93db007e218420e4039807200fc3a88a4086070c0c14a828f1f4d0e969b79172811f0bcc1d24039948200e404782c9a6864bf2047ca41011e0b2401f82a5216a0e1c38e88e7227d00e61648039007e4f6c230841d191a11b62d68980883b1c24431837306e24a9a01cc2c9011e00e401f8747054a0e1c1a3c72310ad00e6164808f054a0b249ed803f0e12218c1b98371254e007c3a391e10e5a023c1a1835500720e342a396eb053e01c436c92e320f10b261648a40860737e41438e08859300e433380390592023c01f80390296282c181838512d619a2181c669070e0dc401f830308c24f6c8784303870e1c8401f8747251a14ac2b286490a8e012c18b82b511be226c371408f948200fc0478303071a08f41c48373071a4ca47e791ae8607023c01c830306e20e1415583470a1a1f3c14043478072023c181814b27b6332438e803f08c21004914913e860b11cc7e543038286052c9ed803f07d242e432f408f8072023c164c38d0cd2186c994408f811e13e4200423984a619a2047c143029600fc01c93db2172199a01cc039007e1d0432b865d0ca21d44047835106b647949ed872306e60dbc23682c90472007c8a39478859345bc860840284730d4451e84671901023e01f80390e82195c32e8651080e1004860921f03ae0824047838d26460e241f7872306e215bc23391470ec61b043c5408f8072194401f87410cba101c90f840103ae43045ad86570e5a49143a882390e42023cc21915684730f4c200872d070e4794029878b0d3a31f417a91570d82462c875408f8802075c104803f0e4615ba01cc039148101c63a390530c9100e601c835b007e4f6c236834706ae023c07390c108064d54038932300a6282c98d8664838f4b4420e4185abce5b6c9a1408f80720d1c1ad93db01d6023c20181d32a21023e01c834706b64f6c7a380ea811b35346e64039830a16b4200840703ae080406790c122f6487c5ad86e9007e15441f8872d06f6082404692d1121e4c6c78c934526260e3499183892a9e596c5409399246a0fbc20e82830ca61d5cbca93b50dea023c01c92030f061ed440a40398072480c3be878510161f7c76381c71e4e3c8cb8c8f20838f071c23b8303158a3cca0e3cf4f1eaa4ecc7a9408f811e0dec11c82c91ba238347048dcf038e3802164c85f02da1f646d88d9f1b52207443942399b2a36f49b98d791b661f246dd408d807e100495584070802075c104803f030a16b410080ed218245ec90f8b5b0dd20fc4396837b21964c8c85a805314164c6c78c93450dce4ed496a866505061f0c52a86af0a1615fc6c594d7116a02343dd8239289a) (q (ReplayFast.packedGroup 6 0x2674157902f1d6212c404f44af806218040a7838926461c74231841923c1126eab38bca89270fcc4cf446d934616ec4d444638d22204c34342f9874608f412682f888bb559c4cf436381ca034c1b143efad9e48a41df43c5ad9e54421d9d1eb14cd068e1f381a314a202d217cc2f923750e8e1d1838d0d7229021d2c3632fed0e8e1c3838d06e20be4878430f9efe3e4c3758f8e85f711acb6582fa85f3129497e42e38e8a49e2165c72102423322151c86127b600d2128c6b11a8108562008403068607d407541c7953e2a6454a91691539062686f916306924c348b181fb0eaa4d540ed81b72c82505a0c2c7370f4104a630081ed21661b92090c49b0311023e15886b5059501ee300868e807f124c2114023a142429c023838c80130bc417c86970789001e0048007054601442034009800e0e348aa8407000e4a3c1c64007801200fc003930d22c64fbc39687552bf62524011807b268219a2011c009000e458c9868315007e4f6490e90df004600c429a80eb07d2059422e94ca80f71cb48b195fb261a0c541b081152231008e004800722c64c3418a803f27224f6490e90df006214d4075816508ba44642b789d920121c6422196ea800f002401f80071e32008c42282530d4251f49ff89bb070e468c208871d247a215a011d3db004501a604d8095115a12ac4974023801200fc03d90f5000e1cb483f84430e8201a401180330062007c29a8663209a414c230836f15165bac27888dd011e07c40fb800b1e121002047c7410806233c1cf407ba7b601ea034d1a304820944034407b800e19a4011c009007e48741239723069200cc29a92d30e3a11b2003c0232636008c9ed80091ae617dc00f8031007e26ec396800706de0fa487387250e82199a003c023000e01ec464838c811b140c600407b8046001c32d800928f600fc047803f001239348b94007800e00fc0048023108a4f6c6b989bb00d616b40f882090cce5db41f44007880e008c396800722b60e32003d3db0012008c6b980332daa17dc00f8031007e26ec42285ad000e01ac33382a507d244dc38e91e12bce4a82035c74710f9001e3498e4b2e8a5b5c1c284af1156001a011c02300f6100401f93db00122a8420381f112660fbc18f81f722de002c639820900d643d45d7865d0ca2110c28f87070d2204841c6929d228e013c0464121880e002401f808f83564d32046d49f08ce023c090406b8012008c03d840703e208240fb8401007e4f6c55083f10e5a0dec8b783ef150231cc005831f00d60e24391871d011a16242d688571c4600340e3909d248a06148fb81ad1a460e8a046c3890e3a1c8c0f8820927b61404b61406b8012101c0f882090dd20fc4396837b029206c42c485ad18de42749228e230886047c046818500d64df203dc02327b6002401f812907120e1c09f814500f612dc451830f028a1cb43a084070e4a06ac10a82e280f700240948389028a052409f838700464f6c01f872d061e1d0499884070802496c0f881f7036201ec91e83a514961fe433192a30aba01c436c87031d3d0e9629a944b0e4a132c30086a4861f1cb4334865f21ce4872094c46306e20dbc390871d06d21c8c01193db001200fc39685dd0cd2198c9988407080215c40f881f704120f1cbcb97e500f6375c84b800b0f962a2c00f814525a2113c8d18225009e18a409481211faa2f9c1878ca68243129c4ba812110210c3e027822509960c3c2448187074a4f7472d883f0d561fbc1d98c52874b16e46524129874a139c53c8503025216e4501976713f919ee2168c10874b0e948ae8b1d14222dac69c8d3f00e60cac3558e2a874b2efc1d284cb091219ec384842d0c221b0441f88471096206c24184850dd6589437347099a0a1dbc685467b9a0e351c5b682b12b1918a611297692c1219ec3848c91096218a2384c3a5163a2dac1958d3a874b0e94314c6112c8e18a22eec02327b6002401f921d080e07c410484f88a03071c2b744f98e46533420c85b089cf1c248ae44d3885a3022236cf170556215c31c865e88c71c749ed8009007e0524b6181a5038e587cb67913e8073140c2ee4023913a00e4004803f0e5a008c1c48145054a097433487410a6642c2011c03909a6223401f872106de0dc41c282a504ba0d1c6b3804f09ce11b4265846315024cc42b089750a022f845f384ab0046329c1d597d113b9118e26982a5068e0e146b3837104ba013c265888d0e42139c2278225064e00fc33493310ae2158427c8629102e206c42088710c22118c87e915c88db00e4446872106de0e1426982a5068e359c1b8825d009e139c9a1861f0912113c8a38225064e002401f86692a0a4cc42b885610376469c91e83fd08da1e0cbb496088f073f543c185b917c51e0e65b8cb9197a1dbe3558e5a8a031dbc5f08431196632fc4ee850102511dbe468812913ad11b633d869508da1b048ae8c250a063bcc7f58f4b017e38f2360c611108e206c241848514f2140c36086e72b1a504c5df82b116e11b9e58f8073142911b6373846d184a1c2628181290b7227ea236ccd308d91b9e21686c10dce140c09489fd1312238c4dc46e79a3a246c4718b648d832d145b088e31a0919ee27c8629102e206c42088710c22309487e8c348c53120c24282af00e60ba227cc4b1192213e22bfccef1a1d13e6680842919c1) (ReplayFast.packedGroup 6 0x5a432a8ec1133a218411281c6821b05f41c48373071a08f41268035009616a408684f9071105f6396803f02fa17943aa84bb10c216c4be1836287472cd42d9417d82fa19740be865b0e5a58d402583d3007e1794bc797c3115e2cd400f85b306c71c8c3c842a38bda18245c8897c82fb012c003817d049e0e1c55187210c3a0ad434f820682fb012c8e98007009616a41f3817d11ce236c0618e7b0a02493a0bec007009605f4103c0c3133505f6025817d0b521cb49a2800707a64d34091819d115e442c1b1978f049a079a0bec5a9021b5b3c9a6404b82fa5c8c6b4872306e243c4086817d2e460dcc3918007007e168403292fb000e0a742d08d690b365ddc025972306e243c41f39307018639ec2808a25143a28a451385ef0d565d9443089f482fb05f4489817d02860a8c2a4820723862e5a0c1c183063b3d040b98e34830705dc0c18dbe85f3410c71a847720710a8e391926084ef4d1406181e583ca25b2103c435226105f60be838d07125b0411e824d0e460dcc18e417d8286150c97d817c83cf01941f382ab0cbe421431c80b5133a39fc0e48dee82fb00fc2d0859b02fa001c396934501860f9cbbb8e7b0a0225b493181e58b8627d20bec03f02fa093c2fc85e52f1e068e59a951082fb050c0d18c9f04ee050c0d1817d193d068e0a5872d070e3324519814b199205f62a1972a815f5e3c29080e9058e390201fc007040600fc067932b07d6008c010c0212782025404b8ec1133a3a2c44f409f933a177201fc09f007e5c8c1b782f9015e290201fc09f2e461c8c1b88d6921e200fc086c6e701a22e5a059c71d246d00fe04f8d692e460dc487882470e460dbc38e800909ce001c1b982030096151c059859d02d21b043439723048e1c8c1b7871d0012139c390851d007e1a8c35c907481675c8c1b78007040616ac032865f2862118428e88e70961027e17c80b3196202cc17c809f021a0e341c482a7000e030c0d1871d000e43cc061858902fa0792086c505000e030c08681a38cba00520bec3e7040639ec71a817f1f21043600383e70186080c39680bb0192267400a865b0caa1b7427d824d029e438409287410b163e44824896f0f8e1aac4e640bb87a6001c1039777224e1c741c291e101a605f204fc0b305f204341c68389054e09341b9823d054616b432d83a30b4a001c1f384430176068c04f89108347147400383e704065b3c2b0816503465be40ac86551d161dac0f38f92821b02cc0868505808e0a9c934410d81660be4086824d0e5a16b432d814f0b4a1d048ab865521c1043600383a30b5a043448885a50e82080c1c38aa324d21c8c00f804d148214142b7928b119a1072282c0070caa14d20bec0e506c610741d2410d87a6001c1039127070a03940698655074902ce00382f90186080c086817d06de4c8c28483ef01aa4b34059865d01921b62059c00726460dbc28490b5049a035405992cd07de030c101872d0a8e1974922961b0f86141436cc96d0b7a2862282c0a500c905f60be932f0296050c003810d02fa197417c86d9047a327c4a780d10a091b66086817d05f2052c00380c3070e1c8c664865d01a22a6a0bec007021a0be4061817d047a09348dd86d9222a197454d46d982fa08f412691bb00621b6415180ba8db30434396924502fa08f412691bb000e043417c80c3054e151c018800704061b6434386c08db3151cb0d81690c531d4454d417d800e043417c80c3071a151c32e862900464614087817c8d1f3cfc0b88f8e8c530e1c32e838d0a8e0dc40a580070e5a49143148c7901660aac06a93e68c53030c0bed61b1535043617c8007021a42d49918509047a093c12690f101aa03a44a780b30a4605f4068966882fb151c0be84992cd105f62659668821b0434153817c8a0b030c54d417d821a08f412691bb0a0a00c411e824d129e05f42a44505821a08f412691bb0062253c282831d26511416003810d049e08f412683c50d8246ec4a782f904061cb42a385050e3218a432f859d0eaa1a9426b84b10a6a340c23546298e7e2eca282c10d070a08f412691bb0e5a1edc97e410d800e0f9c17c80c304061cb41c68387281e052c391871d06e24a9c10f85050dce1b643148023021a5bec34790f30cbd1a3e8c280070caa1a3c05c8ea12ace2d62314c62901911b9e39191c10a911b6687981e5933a030c512898f12da289c5148a1913a21aac0f2815c8c535ddc893856501ca034c23083a48a0b0e1c31480230e46034c282468f85421f2a314c38d0a8e0e1c17c8371281e4a9c39080070c524c5432d851d0b56239c03282030f8612c2314c38d000e18a434786c187ce080c0ac850112b91a3e003838d070e18a42a3837104061a3c15586b90cbe0a042ce80d501d2148c23584b08d730e1c3908723000e1cb420e8423096259c428e468f800e1c8c31485470e421a3c01fc51d119a00fc364468f8a8e080c343c4b10ccf106497e462991ce5dda2fbd76d08d117764608e348a6b132c9a184b08a3f14741f381590a0227544eb83ab13ba10c481745018a0205fc0b88dbe8a033c3c0b98dde89cf091c329834c80131cb40119185021a035400442f9a60e0be21d1c65d0b590be617c83a3049a139c1658389029e049c091931685970dbc664820f0595139e17c8a4089630f9c05a80a51339027e28e82031d82))) (q (ReplayFast.packedGroup 6 0x60c02e407f800e00841e9976b040a1cb42c4851d00ca0be41538023071a0e1c06780d500fe5bec09f87230e3a1c841b8921d058e0364724842285f3001c1f3872d023e0be422190d125a2184c222960b082a39ec12780c3070e1c7406c43d3800e0084ac5921d07a6091c96985ac87a700c401085ad0b560524b618c630712532c1d9c1c702ca35d40dd4205840a008404d921d006618f4a45824709e20ecc36e90990d2e41d21d9c655040a008404d921d006618f4a4597230e3a104c12396c3083e001c2d68009063b4ae403242058042026c90e84132d8600cc278800707ce1cb41e9831d070e1edc1d985a507d6197432a86e52132035407282050b16014424d43eb8e92124c21a86bf0a3909ae1358c2287671cb4a1d80210136487418e87b7070e104cb61800707d61d1c2d683b325e2124e03282a7023d10d60618ce887d7104c0be431d8042026c90e871d063a478401983d308265b0c278800707ce162c02880650cba19545e586e52132563cab3405180a21be428e43d38d0a0b32028c007023e461402882a9054e559c7508b388767129436e431d8042026c90e84132d86169438e895b004109de6928d1b1a4105f63a0964e821b04340be8d10846f345468e420794a217040f3cc15179e0f2c5dd41e58dba1dac59d8fc11ffe0b5c75941e1894a14e421141a3a0623ff4407810d23fe05f6214842d19e10436215842d19b5036615a86931d8a3a2205dd3d52e564a9a05bc80302d102ce51289bd144e263c9ac8a28807f078c0f08c8880430084011807f007e0a9c53f404b9006059201fc021007e0a9c85a403f8042008c06981a2804300fc003802106de42d4991823d049e093402586550166197405b814f02464d241df81d70bc502de879871b06de4c8c1f790b5044a4cac878854901a2109405b805d092626c44d689ab2b4e26d205bc0c9026246b42f040b380420dbc99190b5049a00fc02585a1029e048cb9183c3219e1cb43a781250cfa48f202ec9b1135a26ac8b489b4809700841b79323216a0934b91803f000e1cb4025805d029e048c8679349077e075c2f3934511665e3a02ec04b00420dbcb91803f000e1cb402e93450a120f44b18405d80424c8c0a1932b216a1cb411e836f007e012c126894f0a923fdc39790f1084a0344127822500ba197c33a81e50b0208dc4d5405d804242d4126932b047a253c025932321e20344127836f2e46001c0a1872d007e15247fb8411084a0fbc0648131235a019406483d1213e1cbc112865f0cea01740598583184102ce05b8b4d17ba0cb4624405d8b3208dc91d404b80420dbc99190b5049a093c11e972326561cb4025814f0b52048c86785f3268a197a025c0070e5a02cc025926304ed012e01090b5049a08f41b79723000e0364010836f2e46001c0259667007e1cb42f2875500ba0432025c021216a093c0598d7b2646151c01f859b02860dbc1f7824d047a5c8c99580070e5a012c05d8755115e4bf425d86a4817702d4152899f134e124c1fa8f868167008401f836f216a093411e9723000e1cb405980d9248a1792059c0070176599c936800700ca02ec010932306de0fbc00396672646151c1b7872d009602cc05283c30eaa076c086c3ed01d252d497e40bb80420dbc85a824d047a5c8c00380d90176019206cd32302864cac1e888af0a1102ee010836f077a4c8c1f780b3a646151c0a1932b216a08f4878824d06de5c8c396804b014a1d5497e849f115e12eca9e852080bb1cb4072978f240e1422025d323265642d411e866721e1008600383e70096033c06c81ff0041012e00383e70e5a012c086805d2e46091c6b48ccb154613ec03280b30176079c0be9031135641fc64341e7863a05f6bb68800817739ec96480c281675b3c9a6977680bb043405d83890e3a43cc05d8389071a0934664824f047a043402580070e5a05f4221805d24c6030c059800d249d05f600380bb071a093c0328389049a332438e823d021a012c1f3872d02fa498c0f3800d133a15a44008a572061079e1c68a8d07120dcc1f396cf038e05a425780c31cf63a2c1d9896c82fb001c127806507ce02cc006899d2eda200481889ab085a2692059c37302d202cc32f409f80ca0f9c08f865f08c205a4400800d013d02ee086804b000e0f9c92e817d0cb6093c1c38aa30cb21c8c38e864f056a02ec2fb80c30dba159473d86c3100241220bec04b24ba043441e817d09f65f0c64f417d800e012c92e810d07ce1cb40be81e70262071c0898755040e200437f8521240e030c73d831d249d081e3968206874740fc7fe866d2091081ebb690ad0ada1e44ad2928a83cf04342f1803e82fb001c032804b24ba043408f817d0262071caa8800722760f44396865f213e18ac31a81e7049a455a0bec10d0bd200fa086c04b021a5c8c6b487231ce235a41239269003e2a8cb91872309ce001c01f817d27de1954bbb8469286232a4258978f074505f6003872d28621d5434b8206821b04340be83890e460dcc97d436387ce082605a850b133a05cc0b686ca83ab05b44ce41c783aa08220bec10d009605f432d91d307a6001c1e8803f0caa0a0432d85df22761cb45489263240e132c84f95f7055609343a7915682fb043494f804b269a16a2086c007009600fc0be838d071208f4127824d06e600d408693ef0cba) (q (ReplayFast.packedGroup 6 0xf9c0618e7b188a312472f8c4c83db0dc4390871d22ee01ec34b82c72daa0354011841c834b0dcc0ad8169005a195432787210e3a001c01d8021034a35a41c682a71d1a07b40619255154e16a422f41ed86e605a400f802d00ca1c8c36886d305962c9c0dd933525de0d8a0d2c37302b605a400386550c9e0194390871d07ce00840a488010b52069432482a103da030c73d90391c6a060c23b8473144a26ac51386ad145107b6a7f8443094a107a0d2c65502b600840a485a906e605a400383e7034a030cb7d8e7b1366008c0c141a5870a00840a4801f005a193c1b983710e421c8c36886d32d6a1294075841f1c92110c49b82c682b70084396815b070e0e24126813f05a5056e010874701eb1c8c038d68b2542487420c895a8077008401d932b06de4874b9184b700d7065c29c84a50b6d017607495d480a3032422e403b8042001c22b92f50076014434d872d248a5aea028c0210076139c003805100d6030c02e86590cba019432983e70e5a01c4208844302924b4c92283892c3e0a9c1b48187011e03d46ae8d550d6a356207ac0f501065d6441f40f598ca31a2047d03d208a11dc71b407181865b0c674406b803e00c401994ff0d2210d40f684a1058e5b5406a8c6680bb001c32e8e7b01861a44300892a808317b431193510c1500ee038802100660144a7f82a3041e001c1f3820500ba069421b827700a201c4a7f802100ba01ac0d28205000e0f9c020803b0b4a162c8244041847216e46b18b9d04a2352a01dc01f086e1cb400383e7082653fc1a6874124b6154420880330546083c1418fff208240f402082a5054e0e148098e371dda00ec07c8307084a53fc01982a3086e001c1f3820f1ffe01041128611108221a41538e37082240f404784770dda082a020c4a9033e0dec1418fc1041a4c4c26384c31d66411407a804101460b5c0ad408f800e0f9c01994ff0546083c7ff801f086e1cb41a6874124b60da4212808f0746089411b951b25662d4a1d1cfc12626131c2618eb3208a0b5c2818b608533347c8fd8c5e84ef457461285b918b6344c686935916c5017602e841b056a008211cc2772ac256b2047cd1d1a2e349462e8b650bde023a02ec00707ce0084b61803300e20144a7f82a3040a083c035834d0cb612a40188239083e0e1c11282a5054e0a6c1e98741242a0a641d18c25194202d49de917102ca140402e4299a06a40ac7fd902d20163f8c33686210532323a1e9c1690b4a0faa1d1c3e70aa25bac2f5860b07461dac81e84dd20810e8e4208869085a134c6088237183a303211cc49900e10816010807100a253fc0358007018639ec32d8205084a069420a8238840b001c010805100e253fc0618e7b02b2196c472806b2d8608140f3841b085a08e2151c247174508e60f388e51e3652bc41f884b0b7230bcc1991431909082e2dc8238840b001c010805100d601c4a7f834d0cb6239478d85ed02b25b0c0f3842d0932107c1c394af054e20fc41c85b9185e30ac35894cf0c9611dc721406b80e2193c010800700a253fc06183e70caa019473d806b00fe104423097152d8615cc2d1820f1a7a0e8c818842d1a3d01ae003802100a201c4a7f80c30caa39ec03283e70e5a08140d28413082a4c4c83f84c3041e123403585730b460e8c82185031a9101ae32a806a840b17f400f802d0066126410240718042014403884112d86105c00383d3069a196c20d844f041633ac6738cd519ae17c4a67975d2aed082e47281591e360a8c41f884b041633aa20bc411000e0f9c23086550a3a15cc2d1806507a6030c73d89792085082e8a18cd682fb079c135899d0af205f2038c3d300a200843968071069a196c1058443029235a4b1a420b8416107cb918416883f1c8c9354417804201441e98071069a196c92a434d800e030c1f38e7b0cbe1b0c25e85ad0b124122038c6550bfa0d34327844300e20a6c969420b8a3a014410586550cb6008420996c3083e0f4c00383e7082e5c8c1238d690e3a0024210858b0b4a047c0ac876b2091108628e8413093e33e489389f7055628140d884b10a3d105e105865b07a64952105c021082610841e98051000e030c73d83e70a3a0d34361903d208a40d4237820a87a7007c018802d006622ba038c01f006200b41a680710b56105a1a6c51d2d86001c3278065069a192415085ad023d0d3638e8747070e168c1a640518042001c22b802100a2106c15ac07f0b61026e12782b480ff026c20c921c80a3014484e807e82431804107812080ff01fc028872d240e1b741e9802100fe001cac5921d082a16c21e9c021000e562c90e8033003e17f4102ce67084501fe010809b243a1264028c0510cba01fa0bec8e503ce3c6c13585270bda183c29f407f80a2196c102802100fe110c63185b080ff014432a81290046147410280212d8601fc298412981aa035c372407f8dba1cb4b6185a500fe0e1c1c4823d049a04fc09493e502fa4872094c6dd11461a0c33b80db025101fe391872100fd0d36003851d082e124a03fc42327ca4872028c0512e46091c1b8807f29165bbc1a6407f80a25c8c38e8723048e0f4c01080092ed601fc18ed341088501fe003831c80a3001c01083d307ce014403f44358c02118a028c0072ed61cb437c86590b12110c032811f0926008c1c380d50e461c74bd1805087d7) (ReplayFast.packedGroup 6 0x41bc105838b0bc6093c01085a881ef036454d409b8cb658da01fd06f000e00fc04d865d214a1cf42d280b9956e12fa04dc03f013631bc32f409b849e026c9c2838a807f1cb401f80b90286052c07b873d038e056a05cc03f0a5a5cac1c59329049a111a01fc0d9000e196c12786590396026c1c5854702f2080c62480b90a3a2fc4836905f1f462ac401f845112cd088e29589f8841f14dc4ff41a7834e5ec400040e38e461c74071420d8502143419041e5841616cc2f281570dee0792105c131224624d42d892412ea9008601092fc840b421c131876483db16b42c48dac83d30f9451c40d9800e036498380c283030abc1d540d98302001c061981d0136036421b8d73000e0604061809b01b210fc12785f914fd03660c0824f216a03620f2c1db0ed103660c0824f000e030c04d981d13d6060412780070186026c00c960b21a203641c580551c963b1416386d7261d036600380c30302093c04d960b21a217d439687230e3a4b4406c41e1837a1a220e3c007106d06060c0800718de030a07bd3d501ed070606091012bad06fe2f68624834b13dc86a4181800e030c0c081a3a7b659f490e8033003e22ba0c0c0070032030c3a5872d02b6001c00c80c300c22a420bcd06f0bc622841c5871b1ce102ee29680190e8617ec894837106e602ea0bbc5ab0e8a50820adc6810a5a24c432f413f82ae4a7c5db40618d024c2c030894a822f31842dc8c5c820716fc62c4017ae7e065c00b872481ff5a846f340f7914644a201fc9d1007e29ea07ad4df1f2a11f47ce40dd98a2127433840b7abe61bba05ac6a71e0102ceb67934903ba0efa057c5ff0445028eb5a80ea813f0ef4c1c83ec812b5b3c0da408f9e7236fc2398f3a80ff25043aa407b804216c203ac9d711da2772038c07102f205c476140719dae05b4787406b830205dc78740698306177c28040659f160fe4806405f8bf629bc9cc868c80a32ee41e58bcc807b10fc2c6403baab61342010cb9b2a9d0066010801912721cb400c926300421cb400c9345007a093c123803b016e5b4c126800700be19741f380c31cf601440a496c3071258345de8369030e05f44de8a251452263c9e48a2080bf194c00c403b8e5a0064931800700764fbc01e824f00ca00843968019268a030c73d9391048e5b4c126823d07ce067c221810d1ff601ec1c493c319f2234c84a83c1269a4a84893855f0356127c8198f3920563e241a281cf00be138c0b8912b201500f600383e700421cb400c934501860e1c96987230e3a52fc931931b0cba087c73d803d00a3110c03285a91002068a01ec02100f60e1a00cc01906de42d411e80212e46171c00c806b004100b638789c28047008c0bf822680473e6c7d084731bd50066010803b005a4874ab981350056006404a8ea7278260ac06e80cf00fe001c06183e700a2119c011803d0cb64fbc91e8449016601c41518103016a01a2038c0db019e00ac1d286a5044a491c07a85df030500f69e086dd07ce39ec36180af118d00b603f872d00e2196c29c8755005a35a4941402d80fe01c432d8021029214e415a96b5006600f4b91824705461c7422180090a7200b420f849f06960aac50281af0b6500f6003805100fe01c432d803b27de1cb43aa81350042052405980310a725ad40b38409003e00cc36e80c307ce17440cf837b05060b3435284a909325c142db846b035e06ac048803d05520a8484882a7004603b403a809f011e03dc0f480a31ee103de3d787eb0751028e1878f7f1ef645b47c6409f9e8a41147ff8f9300be13547f081c1225901d634784d500ea023c04f848b100e20948558171061d027e0b88f8c811f3cf47958f0f081619b47358b5680eb027c7c9403da7de11ac32d86a5005a1b742e8819f0506140401e8387054a0a6c19289d9022e03aa01ec4a90dba1c841c2815b03ca00f47de8fbb08ee37ca01ec08f007a38447188ddf1c66361c184866d01fe486201ec03d01ee03bc74b403d807a01d43be877f100e1e2473080a307923a6a059c13f088202ca0becd6f1ad9056e26184d68167079c4728f1b04d638e40ac40af9e8a05cc71b40718066014403f86dd0042001c06183e70076174473d86c30cbe12f41278065070e1c8c38e80af059a02cc7ff82990b1e01c42d49048815f093c1c3871d0e463f041c6819f065e1a8400482f7053e38dc0d781b11fce3d9c7c981bf02fe52ca04fc17102fe3d1471b9185015d01fe028802100fe48f404f921d012e32649f2409f8042027c1c48149007601fc1c3824f247a1a5422193ef047a5c8c028860105f6078209fc1e711ca0564216817c80ff027c1c3824f00fd03d646188cb117a45a445c40afad9e071c0db409f80420dcc028872127ca487400f8371115d01fe028865e80f71c7407a4051804201441b79723125a0084028806ba65601ac90e4051804201ec1c4814902b65c8c1c383e9016e001c32a82a70b5201fc06180511206487203fc3e71cf6060c4d94051805a008401d800707ce01ec0ad9723070e0fa405b82a5054e19541c48149100216a402881f903e61cb4126813f047a4d94032870329fe02bc17c407b8e46008403d968b243901ee00f86550c9e0dcc1b887210e3a001c0ad8021034a01fc20886390c625b0c40085a9040a45dca7f807b03da1a5c9cc8385054e0354057809e840b))))) (q (q (q (ReplayFast.packedGroup 6 0x25a2131c22304c6181c3a583a9893a209c33240b5816a440a131c2230eae0d5c131849d25fa0d4a131d3db07521454160914b04c61b1446243c98a2a576a1e0c2c51d55006629693290b661c2c585801884ef145413b82c080df1a8c9f187550e2e1c4c03743b3a1024c2a1d5c6a3240e50549e6871101561af21d4d3cb0a2a31f41318c7686eb2484623427784ee1792160c51522964f7c34d8a730e0e132424a8a3c80df0b0496d806f26da35c2131c1f504c50c961ab92cf064a1d848ef435986d62f121a2d2432edd0c861ba832084470d64111834515ce0d641a2874b0b86398a18dccdd16fd078634880e5063607821d2c4df18e252821d1d5e924950e5e2f68a8e86d3257c58c896086cf27bc4fd842913b901d6643807486c71b3c8d34359868a0d560038298868b00241a28b9f13450d361cc858516fd0d161cc8a3b0683170c5bd433d821e1482197c35506864f6c0754325a7961a7463e8de70a263c143b442358a96444411a854885a7181c16943218c06175a187c009257d0c26004863e81a314bc0684307812e445a17dc1c724610be69ec894285ef0a6c50242eda2c257aa16fc6e12f6a13c48e7425191aa1d8a051d3d921ca028a03dc52d04a201ea16bc72b25910b4e218842b19550b369ed82cd05a616c427a871521c50b4e2518220859b28f46b8840085971d8c95885e482831c7c0a0854c858f07eca0b40f5af1e0672033d34101ea019c157d5ed073211b2151caed044f16ec5734189aca62e02033c22700ce4c6c06192dd261a458c18a81fb27b21ca4157818907be0a8c2f290df117e10e480482b5a39e2ae2157c2af018506260fd818922e50abe25b81fb032e06dc18c935b22c50a8e0fd85e52532458a150d80315d9019e03380f5053346d41d08397132109de0fa869884c707f40de4251825e41da127c3c72495019e548865900ce089c128824f00ce089c71d82518ae214b4aca933f28224bf2127cbf90b262f82033caab01ea019c1278ba5073227ca127d1c700cf193c3a5825101ea089c31b87490a5a5a3c440877904c6019c2129329025e41dca88933903360534023824f0ed612cc376424fad1e22043bc823709fe093c37942638c6e2ffc5f08bfd0d520b7c5fb4067ad1e22043bc881910f62154af785c300ce2a1c2568a8480cf019c27f8ac309062b042288aae84a308dc12893db117d09461138237002a14b42b585b3033a4bf400c802f003600c4aa795eb09e2035c2f28769214e0ff498c424f864e4c62126d3371719091e84b83fe847b09ac0ac84511e3508e624e82670ce204a427684c8846f03d455242278d264b72111c39d166d087e0048e630b82082a07ac00701e9082e574839d179d05de8e5817683cb3eac73441cba4222ad426541c780121cb491f41a389da1da20bcd6892d0a5ba20bbd0b1252d056e36b86d501d5052e003810c828b00241ac414380120a741ac413f86ce5daa086c0092d1203d607a839d2dcd03d600491be81b30f74b8f40b9801209f4a9397d8815f28bc518406384a60e1a00cc01502ad005e1ef819c802b039407383df098900260048655002a4d3400c80150e5a02e41b7853300125b3c3a18641234d005600480190e8602e41b7932b0e5a03d400a8341028a0f8cb2f8197002e39a41f0823d015e353c92c401581b2002400c874301ea018c00a8009146e02e2031c0b906de4cac004806314d903d699180b9803202e4003927d269a076c8d440b98012195400c80d9021a02e405dd815182502e69ea80b9021a02ec1239723281e0dc497e813f254d02ee0868a4d0e5a14b400487430176087c9ea80b9021a050c0a592fd01ea332409fc8611aed02ee05d8008821b002400c8ac7001200643a18007143503d600490530e861cb44428725047a485a05cc64f0011008601080a5133d008604d83f901e9002601080b9264642d41b7972326561cb400c873d0012433c09187910f6e31ea05cc0070042002400c865d123d026e810803f8eee37fa004c8db00110086010909d0011008632f9303001300241b79723216a008411e803f0b8d002600c803f0042001c04d82472e46139c391871d06e2002410682ab26260bb419e8a3907ca4e5cb78409b807e1cb404d80b881c7303c37040b981720364674813f01c6093c05c802102925b0c9658223021904fe05c802101b216acbb58ce881c702e406c802125a633a205cc72d00421d5401f80d9000e04fc12786a501c6052405c91a710561b3437b93db20b502e6b698443100202e42d49003053216fc60140e381c60e2209fc0070042038c1c3410d876605da01fc1a30043006401090b5049a08f401f873d12e61f9201fc03f004242d4126824f047a0dbcb919323027e043432e9668827f036451f8a66821b0dbc995872d0286253c45187250e7a0062010c0210031010622880408173043445840218172036432e899b004202e406c865d27da2a6a07bd2292ac502e605c8a410172008406c8628817300840038aba807f03644cd4021807e001c396802101ee196c32e90a50e7a02e42d2852d20ee4bf401995e30f6e08341c287550d4a00240ad82aa81ef04fc07b415b9d021d8a09fc021007e001c10585e30b52001c396852d2a2204fc0f287548043001c010865b0cba429439e80b90b4a4ca484d89988043036454d803f000e) (q (ReplayFast.packedGroup 6 0x5d9a0adc11501d6144c1b041219082137c5d094a081ff13944354099857a581203ed68b2e0a03aa03cc645037500660038011803201e4008916306920a62008c2af00f20a641a480190c0e02c4a0381750132084c112824901fe0934008807d0ae203446b0407d8e621d34841887b23122104308842528290046303801900f20a6407f824d0e620d240ba8225280e02642c8807d210600448c440ff869205d4a03821301321a8cbf090ff259e101c00896c480fb02c40db8349063654e203cc019053201e4986916321be0c540c6807d00f22afc00c8299261a458c18a90df0732271c2df818d134903163a282e31f2d01e603c807d2882579205ac71b21c901f600c807d148a02d498697fb05ca0f1c2b891752312560c17c824c816b01f417280b5049a45d43039189250a24942cc8593132d02d600c93db053203140f880b50242100205ac01900fa0a643d193db0169031600c807d05321e8c9ed8403016b0d34782407d803201f40fd8c77003201f4bfd857122c60c9c1599175049a1ecca0c407d803202d40f881f7053258442c880c50d360b344b49209078e3614126910300fa03fc35381e11ce501f600c824d0e620a6430384b7231201f4be686b50ca63032062d2e722ea16448c480c5250a0932062c019016a462425b85912c220a640fb81f1024210041ee8f0518a258ec22c81ad16ba03140de41219b1a2cbc38d9704816b0064303816f032a056c05a818f08060e7c090883d128d02d600c819502b605bc212824d22ea1644a0c887b108218242f5941911021de405a8267078e1a9c67f415ba7b6056a0cac16f084a065412691890b222da20cac01902de1094201840707be0a648c48591056a0cbcc0f82bb098e065419b875482df07b400c816f0d2a5bd40ad824d0e6216443a688810ef245d415083ff064e069437942a1803205bc34a96f502b609341e385910169056e34a840321b6056a0b7c16f03db4c14150416f82de09348ba85910e62506443c907b23124d2c35583c72e5d05be00c93db07e2067c3a586070806101c1ee859100b605bc0dd81b501523c141b0828318a24d842d1918503da26942168e3f1e9a3e642138ef482df181c02d85910032100c1ef840707e2067c3a58299056a16b4141832f05764614b1180c9005e269415c842d1c7e3d347cc816f1f8d0a8615085b913290d56847911881bb1a5406e434d8a5a5c1219bce6f29d90aee1ed83df07ba06ec0db81232dda06f215ad229012906f624a82b50995056e1ef81bd0152056c84b41bd837a06ea008c1f703e21a8c05883492b8e501c15d80eb092e5c540088eef29fe567a18dd18b280d0b3634d90da8583076c88342b9aaa646720dec1b702465bb4a0a418f8d2a436c928818f07b206f406b8baa837b0f6492886951ae206f4c05418fa68a1c5c20083bf06b6063c34a90db24a206f4c05904a85670be400c4277a7b207ec88c870b1616143c21c426383f631da0c9c3c10325087eb13965e831b14b4051406f8426245a00cc2230032030c03780612d050066003818d0446087c52287a90031056e34a815b301508e62de8b80803300640378c2f0b7a29a210fc01906a5063600c8079031a006411183530e5641fc111835300f201bc12682e52312087c84185bd251208c451d421f8e561cbc0ca8daf234e24ec1e2863b227d006603780190ad609320cac7352b960e644d3401980de06541ba821f0fc215c4111852d2e0a4f54395806f049a41fc3858f9704ee1cbc0628018843f47d41cc82159476081e2e08b7c832b088c030824c831b164c2cb40ff8d2a25a498283c707b20f5c88186a714e634a4288900918e61a2a037c23706aa088c07f806f27aa14b40cc860705ca29141f883ad031a49dc492418d8c0e0024398927f032a420c0c687d3306d066686f97051ae20852037c06f06a90636a0c88810ef221ec42a873121061aac9c383370dda0a44af9406f844603fc0378757040e181c0c68571057214cc950934d09325b3c2b3418d8012088c0c697170d464ba48ba406f84461d5c07f820706a612740cc869527c61d5403790df0e2608e43818266840f002434d930512d21d540eb83d70e2e4f6c28c88b31a52194c15996a109e60b3207fc22301fe030c17280ff0e96087c07f80c30eae088c3a595a1265a0c6c2bb8207016903fe00380ff0531065611186a32832220493f8b09100903fe303822301fe065400483b30de24b3c8ba82c1078e560cb8b419580120a0c1f880ff0446181c13182c1283221ec44088790ef241ec0c6819516922d2c47788eb19ed065642a8841074a2e245c3819516e90636a0c887b0e625c5c9339083031a08c45be42c18ae20b041a6969312490b06430898084c703fc111849d25fa088c99686070572098c93342b98c8e2492131c009283221ec0c68b7d073247d20c6c8410b8228ec29e94a081ff181c3a5822301fe030c0c680090751063607f80c3044621843a58607031a3c743a585bd11f5063624e869b0a2a216487f877281ff088c84e829904c6088c34d87570e96181c07f92cf25c2194c8b7818d0792264a07fc26301fe088c84e928906a614b42d884890ca6088c43082b910f650642b8898120e10ae64208855057208c49ee935318750ae65c282b9170d03fe1ab82230d361d5c28a82c10ca603fc2648495031a) (ReplayFast.packedGroup 6 0x2362081c1032ed24882081c20b04620b441a984b7022e335c08183a3a7ba0ac4471883f064e1fbc1d1411786a6082c16884b704621a6c08b919127ba21243f383b108d2303432a96bc88d316e4b408383027625ec32a8a12876329e410582310656238c230411784161a6c1a982d1096e4644105823126a620fc3f78469022e0dac15888e32e4a0ec2234c20b04624d4c41f884b060211865dd85b9177d0ece195922e8417118410583b3003202ea1d9cce526824ab2105d22104160ecc2dc84611825082e1d985b908c25684004820a876711841d986a326263c721d9c46116aa0ecc0a58393166511862308ce488c75f3c25b44618f2e488222fcc150b7230ba081c45f0206315a22fc5b918a91176bc0932888af15d42ad44538e5241fa05bd34b112a1de4abe9639016e21b21e2cb1d078a2c742dc86f1162d076625c81d90a3a490c2219781288a4d1a227c6450886131cb79444d8c36110a224c7371899109e0fa96c7080110761b7841c8157109c76e407d80c21a8c38a87110b661d8c3b381db064601f44ec80ab2aca179408882f484e7151cb76421b84e6086c04f44458a821122220c01d2f4910fe624801118690df608c85e486bb0dac56b42298452248c2224229887e08a4220425d8d4641d2114c22917ca4fbc3a88cae846726841ca8ae484532fbc21f89a1000e0e54482890915ca195432d8beb00b62fa45f982292aee0f1c967835d280908a635885ed0e76224444988951082213c3bc9353299e1894377837d045208cc229825d10ea14a43df4445887e11060038b78887f42f400483fb15c910c612984fa880b05245e043b59c165f6c24084751bed0ebe2c1960e86bb2de41188b3a85bb042cc1e42859b063a9423b8ea884c7391c2aa8dc284bb0bfc14294d0849f077c127917f00e109560dd81b70246322a127c089010e034c00d81648487116c5d3421f8d7605b41d7413f8e7a10c4ab140c38032030a063cfe3051e38b205fcfe31c5a02fc79c40a78426098400495128027029c62692e7002609dc616401382962e2c973892d178e0dac6228b4d056217bc0f285b9182614b4009825d10860c9c3f9824f0809029e0638c13014e31242dc82631859029e97380a6818f4b9c5228c49014f2d344968003978e311412a82431806000c60982b10d560eb43ab80a725fa2c0c244957f0ce639ec42d80070fee2e2c06397f080070eb42df85c11806299c10f8b8b000604fc5ee425585621aac5f88c2d2b9221a443387f110aa41ecbe3835d0e1a30848a483b484870ac412a848925fa090a12ad31110aa21a42268bf0848716fc609421f843e001c5ee421f80121ffa0f2c231045a2e2c0048af6827f04fc60981fb22324b9c63b84f7188a09dc6248bf1189a4c0c61b842d0d59000e5e3800307e20794448821f2d2231149968b0283cb0dacb3e89270fe221544458c9d030e0ab42d985b5099e1c5438d871f0e461224622962522a230dc5a6825511ee090c0f2421f97ba087c5e395ab2d2250dc581421fa7262c0c3ae83c7043d000e35386ab0d6231140018c3e8027004c89d9329098e43fa009d0ff027e1a7c00986950d4630dc5e38c45169a17bc16e8007171608c421f81b9026a1db221fc23106d617bc0c3852d2fe2210c3f942dd827e1a6c62486a3169a004c5e38bdd065a09740a28b8a84bb14b412e413f85ba07ec09f8bb085bb179495d82dd21fe1a7c34a86a3186e31144968b4d0bde2f1c22085df087e556c0dd44418a9e3d0c09a8e75171510fe4d9872b0bbe10fc09a8149171608c43b685ef240e311221fca710a9a58bc76042dd81622d3404e90ff0d3e1a5461b8c45125a2f1c15882dd027e2e2a12ec72b06d64af49038c37188a08c42f796e110861f52027c04f236e097221ec0d501a60f92218c1dd06650a2607380d301ca1c14144432988620ca44c2443783ae558a194c3310652263221ac0df2dc510c61958329139d109e2a98e6c884746c457c44218012557c04f831f25b1107e2c1826a883b027c18a92d886cb1764072836488370024410436582220d9220cc089021e5d2a20bc7cd2eea1e92080c46b08d2035c0804413857611a2208c9e714461144507440ba73e1d8a204c7590a010ffe08a90fa87c31a4c1f042f78536058417b40e381c62e9a0d0c1a71d1e11bc0d08f5f03423a4c769425f87fe097a1e0c3c10f810ffe45a847708fa413a1f5d1d513150fa62e283da87c729f43ba41c18e9a22043bc81c087c317d44a943db8e722514bae88f087a7109483543c9ae8a2e1a0a0c61302810f162dd8b1086b70d6c14382951bb50f0614386ae877f3b1426643b396de16e45b343a9b046198a1d2c3a50baa174c7ba43a59eee176c7e94337866e37640b98f0a86eb1c0491e432f859a0cba1adcf6d051e376219bc17102fe36da197cfa51e9237b218dca971f910b361488287052a380215dc12f0ff90ae63f486ca856b1254b8042b3846233f2157c69501ae125c28784c8808308c402041a5834a52ba150c6ab2ce61d720a3c42b0f622e42068c0d11ac210f40a3854e831f20fc420907b10d2063a0d2c1a5108d099e27f963e83db17b43b641e1846250120dec851109e2254435818e832b065460e41ad8b8a1aca0d2c82d0a7d063e358818e832b58543bd418fa24255da0c6cfc31f8a11dc8be416f8a06))) (q (ReplayFast.packedGroup 6 0x14b49738199000507c62e181dd8de2300a0d7cf5102e605c472391551f3d061e14c96d115ed05e65338399074228ec0048a2c82731704603412b95960e545984117827204dc5be410d853226ca07cce7301471c6c05140ef82da369a058c10d176102168c2825481030594095820e809b013409181af029900d601a80b1022e061c04084231fca05e471a80f901de021480740f9830e00d40408423016205e471a8f9102fe03e20bcc187006a020421180b1229a3e44127897081f302044b840ef81f20bfc905929f1e8247cc7b140818102045c711808582f20dd41af923d05d613ea040c04723da021408b8081229a03bc7bc81f11e4903be1458204810b02c408b80851c464534ab34085810a0e6c01a80b1022e061c4ce8fe5051e38d201ac0b125b242d4991952b2656084c0298123006a03bc50682e12fde0d7c37d96b881df4c8c85a805301620dbc08b954d030e07748078fdf061608b45718af92ace0f348a6920b2dca389c79b81730f8a03ec077902723c63aba116c0b103ba045c9918e23229a0204ab382059f0a3cdc0f8c171133d077699183ad06f602c408b818703ba07c41028ae31c460a2c0858081021e3de47928ff3258205c45ef890111fa1fec07e87eb09b6136483e83a6840b045c05881f123e23f920f8d32307e6559c7f2914d24160a2c0c1897083bb02c4991836f030e07741458ae3086a559a0eed323216a014c05881171fca0fcc08b8ae32266388a0e5cbdb0d622f5a0e3c5c115d102c60c3966707ce02c485a81c52646014c1b78117226610d491480c91c4625c20e2c455083902c60c396670112045c05883151c4652aa058c18707da1b7c0584117830e0714b3397b7063e071c1f6801d2266045a0e2c179039613ec0e5817903e20774aaf818715be08147df8acb21e61cfc22d827d20920afc0e29779165508160ee818708460814aaf9604840b05e43c7827c8397072c0bc41dd82f207c40ee8297052a072c7dc41f18f1e54ba0eec1dd0f1e09f413f801d24ad077671382911bf6072e3c79526838f0f9c88290b4830f42940bc411783ba02c60eb80c9015b55c44c840a9aaee5c943774097ad9e58bc2d9406f964e01663b183230ecd00969818025247a4224b7a97052d6a01bc02c81f701d60364330406fa1125ad4b7a9209022e2ea46c24059804a4c4cb7a806f01624224b8284072dea48241ff83611e0a59d2012d3030ea61a8c34d869504ee061c3d6871b0e3e1c8c102800704b601648a788df067e363401294611cd20c6486b81c7022a3e5a012c71b1b1a0c4c0124059880e016404b86a326061a540c3875304ee1eb4003825b0e36081429685330e461c7c0fb81f12c22169c2b980a928c20a3473487bd0b5e072a054c0a90eca324cbba40a99e0a11643e640598152036422c8059015a101c0fb81f11e2102b602c80a908b203640c3852d0d461a6c34a875304ee1eb400396110e36453c6c68025804a217458681c703750166054845901b2061c29686a30d361a543a982770f5a001cb0880972606096c38d82050a7214cc391871f28c2070c734882100b20cbc8a78d8d0232071c58640a9830e14b4351869b0d2a1d4c13b87ad000e5844981825b0e360814391871f082e518473480ad01524374b1d8f9681531c6c2d787630982038a04bc6a326061a540c3875304ee1eb4003825b0e360814391871f045a025c0c885af0ec60b440548f97192613b420b84cb28c202b473440a983ee02a4b8e84ca85a31a549818310845b061c38d90dd2c76001c29696111f2d071ea1e85af0995061e00393030d461a5413b8753261208b486e818703ee02a40dd813501aa0bd40e382d1062216c45d39563091212ec35383c7065a0d4c56a8ad3159a58947ac90c286a70d4c57d8afd04620e921a9d0c30fe61fd43f188530b9608c49eb8b24865b2b745c38ac915b217bc1ae8e9086232bdc0618aee838f096c8a9814b0e7a071a17ac27f0e86513a168c22d01aa02a4b4596b52e0a4c0c168811530fa132c24c82f5174e54141e0805a85eb1a6c981866885a3580c116d68b2e0a08b4b8296b52d163c1434d80eb2e3e4c0c330422d8e7a3e5a058c8f702ea1a8cb8a94a72b22420418896b5201101be981825b01621a8cb8a83ab2102482424a96b528923c2403782f484171ccc22441c58d621aac594414f82a2053c02990b4824f177c32e852309d24bf495085a4820705440a681270a9102ee390871d0a8e3f4204ec55f0aba2a0a02fc50307a5009e39387ac801f4884013820b05a20d4c231846108d20e7453c832d013a062400496bd06be0ec4956822d245e003c8c881030d2a1274485805f08be0f9c1e58fb0813b11a41c9838f01765af404e865b25590276234838f2d7a0e4c05d820b0462003c32a8102801f082c234839d14f20cb41a9922105a2118c23093530bda003c42081c5232221a404e8695093a31ac379439da44211a41d196bd175e0e7405d4469804e42321d1c0090312488434d83930745040e60685b9184d009e91093030206006495640118022009a081c103000e0622081c10307631ca490692208207040c95643a3a47a02ea081c10306a648f4674820b05a2004a158c36b04624f7415888e3107e0c9c3f797df0801045e94387652d6a32d2081c20b04620b441a9810319d2118c34a84910746) (q (ReplayFast.packedGroup 6 0x1ac44488893112a21044278779295e533c23786ec802b1524007400b832206ac1cf40059df200147644001802e000422c93db11761d0c393805900de41bc1fb94270db6002c075810b066a1e5401688a5002a010c93287270c9a4c8c3198655279e016c29c80612b3e0c7a030c2f3295501669ed800108b2509c36d800b01d622ec452872701c21d0c00a85e513b2043c4b989352d5a195402c906f05da57c40a783891d8202b202cc001284e002c9ed87430db617944ec845901c224d400a8197233100b608883b68017000419a81db0b6a10dc2f286c7155a5e3a000d3db00161794b9080170e7a558c60780010a363ebc0ed807a8003005c452800b181e17949ed95632e42038c03e89d9002a13dc03088bb00b203ac087972702121c9c39e96ad1d82198c0048b07259200b403f91e9000101fe4c8942d025a255403a8cde80fb076c5a8978e80b3002c2f297210e321a0402c40618016179405a84ed00161794be18091002a01fc41b806100fa03340a8814b2ac610f429040cd81ea544203ec0912f8601f4296814e80fb01fc340809120de01f4393873d0e4901f605a807f0b6219e498980910016018400a88370d025f0c03e814d116e197a05ac01500fe20dc5d387630ed21c6c2d9935f2e8a197a03fc00b0bca02d463b850f00b21c6c388807e80b301643708762816b024400585e5019a1d8c27680b5126903362f2871b0e7a16c40a5812f2bd502d6005876700b21d8c0ed83070dc1024600585e501221c6c388973f0b6213a403f9209016a033400585e50e3616c427496b527b61d84559889905bd033600a8d5b02c502d62f284e9002a20dc33c8d5b0a4102463b380150122076c0cb83328123002c2f2876309da01643b3801500f60b2c33f843d0b6a1d8c00580590bca13b403d82cb093a4d5a03dc015106e31dc49a400ba7b6002c03d81ab0b6616d438d8a4900dd01ee005801700875f0c00a873d114a10dc0a783328017002c00b80318e4e438c5d3400b8016558c00b400b806201ec00a93db0eae17440eb800b01ae03b40fc81130216041421e906f2be2059400b87270e7a229445d8ba724be038c02d97950cd601843408d6b08861c9404d850b04be198c991828300860eec34285b48087073c02185af1046024405a87bb09b21fa475c900105aa255205ac8230b9a20c43f687a7019a0bf47b08285023a3b92048c1cf09c615642e6929510660bf48af9001086611dc7094043812241642e6883310621fb43c0881f019a0bfc17e86af050a4004bb9848f008640141ea8e148017075c00a93db016a002c19184f101f20f9203dc01527b6044403d939703ae2e5408c87632e7e07fa08cc1d7002a13c407cd54303fd01ee08887670ed21c6c18b85b109e201ea018d31b002a00c42da85b103a61c6c3b3833300b21d8c9af8197240a04c43704031806202d65d3801680634c6c39484f100624b92051d571065a2dda03dd3db1cfa002c5154031981e005e0588015a7b615ac03d801503f607d477b831303fa1e4cb8080eb2ac61d9c3b486cd0dae1c6c2d9929f2eaa00c425380170bc216a4990865e802f01ec00a81fb0ad607d4b8093db1dee1da40fe80eb0dae1d9c38d85b32eaa00c4253801b253e1cbc36695630f26025c18985df283a5e2c25d8801214e00344d889b3124207044d6401580f6005c2b585e30bca028c00a8ba7234e09443b483df212e06740ab870b005e0bb49ae974508ba16a200ac0a30bca01ec2b5801501a61c2c05a80e105da24d205ac0a30ad60054069970101aa01ec2f2851b0dc219e46d780070e16043c04b90ff02a23b041b44015802a01ec12340158146179403d93db0dfa045408c8b0b002a018429040a38bca02d48c787670ed20c5c08a80a2816b179403d9061212d01f62f285e32b9a16a421783632bd501ee2b580e901ae039c03d85e509d2068c27680f92e0101ee22c80e7002e15ac0fd82b52e0213c4af18a490ed2052c38d871125f61d541fe802f00361434854807b04464c641a9407b803600bc30c8260802f15ac9ed9341074a02d400b807d0b620d3c22c84a32b2a578c0a5807b085d0d3e2b583a5016a005c2d893db00fa0e9c96487110ece1d8c35e8ef70d0a0d3c2f28109243502d61d2856b27b644640c883a307ba2e4c05a8ab880fb15ac03e907e874f15ac1d280170b62129c018819d2eaa034c8a58b0b0871005e38d853b002e1d9a1d2c5b30b6a094438a8539210213c496484a68747463c0d18f0883cb07945a643a1803202c21cec42512510e4e35883972c2a1bb21c7c291046d0d86a0a852d2652013498b42ed85da4a6a1aec0b1000e043618c810c86a70cbc57b433faf5e2b5c565823115dd0cb61cd94aa863f0cbca5541e583ca30da110c31f093a1a6c3aa872d04410c7e2d8871524c50c2e4d9818781620c2c0c343198162061e0038186816f1aac05b431383fa07d406cc0d908b203aa188c3012b863072185c0091715062e8549155031504cebbb962f02650bd6abb975d0ef50b860048aec85a32bd40048b88857f2f3c1cd8ae885333b2c5724291803215f2146c24d189909de5c6839515f1023627e808c849f2f7c1c8839b171a002457c422d979a0e441cd8b7b00122b9a107cb7f00122baa102c00f0e5616f42dd80b102f2300c61b907f0025000e49385c31806) (ReplayFast.packedGroup 6 0xe60b1842500aa062409e90f30e5e1c6c3c790a52662196c61380391a5a354c6ab8be90b8a140c2dd967719da4c2c6a8403980725284a118b730b764c2c5af4039807208c45a3403990921f9c423883b107e41ec48e85cb0452246460d8c41187a140c3af85c50b9258fc07e803882c7109402a90f30e5e1e3c85293310316197432d8077259e077c1e381a902c635146a182a114ea35020b1d0f300aa062c32e81cf266242943c78077259e0f1c0c8813d0e3607540e185031dfe15ec2c381628387331c0e18be483ab34cc0e18d64839f1e5c28e41c38b721d7c2e288971076070c9978d168387077c01c854b194500e62bd8038835334dc6968d531aae2fa43af85c50af6225c41d80388323062c03b92cf078e0d2432d865d084a01540c4837b21e61cbc38d878f214a4cc43939155081a1bc492192c9263208940d481c3198206420e1cd451a8634dcb1c8d40835334d46968d31054234ca0c8ca930c2220fc83d875f1485062e9a0878f0751002e0cb800a80ab06241bd90f30e365fec0c880550de24d0411a4055835243cc38d81910f3a152402a97fb03120dec3c79331029a00bcbcc81c30cb6598c11a85e30316073c6188b4704620ed411441cf832243cc38d81c32ff606241bd865b046a072695d8548838743cc38d81910a9206a43c787270a0e1d520d4d0f30e360644bfd818906f6195c5d78234834719740af808903fa101a0c8d7fb0f1e475c3c78c0c8313001c3c78b8482c7152c67d408b81160b74203414b8f9a052a0acc42d1251052ea978400827b06240ac814b027a04ec4ac414b8312058c0a5418982c65fec0074163826a4cea0acd0f3026a1c6c2a590f30e3a04d41c48b7d0b8205620a5c14b14b10566879871d071228ecbfd8188829f195c5d78b791706051c5bd414ba1e61c7409a8389040e43cc38e81350712045c09e89a4827f0aec2324131933a107c0ac412d934626ac4cf88ff130500860008020818730f42288c1e807b0cac59c4021800e04fc004802112e2003c00488e10b7a28b42dd84050459008609f814b0042193402d80090186001c07c8503029e0c3c01e8e5d06be3adc181403d8186052c0108007025a0c3c0a7813f0c9a016c00480f90a0604c4166803d00e60e6c0b68bd50b7a294c007814903220a2c6ce403d82960084003814f061e0b3409f864d00b6002406180f9025a058c01e89c9001e04fc0a580210c9a016c2818007029e0c3c06181911f5a0ca4a18851c8323052c09f80210c9a016c2818c4f2c7d00f62818009066200f4454851d0b7216f44d2840512b1058e09f85b90b7a26940a4895882af10b40824131826202ba0a7c157029504c600494f31cba0d946e38f1502fe25c414a828f1e3e223479140f995ea02ee4d8839b17b5008606180090042198a057c0af05160a3c6de40af9b720a5c790406382464a7c0d5814e807b38947ee8f35051e06a2010c021108a003a010c007025a052c00484170262030c3968021061e018c8ad8009065e0d7c9ff947d071a00f448740638e420c3c10180090e5a25c476083850176187434f80ae8043052c0038009082e04c4061873d00c60d7c07c85a50816058c85a838b0bf245fc2a3851d065e0084572416382961cf4396824504ae185439293d5129d03e60a580f90261055e0048242827f04fc0038bd2827f0b841cd89a8826342940a5412d829604fc07b9322823b0afc4d24021827e080c01041198c5e0b4c2148c0a820b03ec70f828f1fad03ee14589508187052c5d386f5262500fe4d4865b007d02de57683951351024e00c8c2d0caa024c6138c2b0bda4d4c41f87ef01862d0c9678349280a0f1c61790a52fd615c45df8be70eda492c05b82ad14ba501c5fc89a902f648b2061c019185a1954613809318564d4c423881b107e212c2f68915280a30bc39e90a52fd615c45df8be706021db461480b714ba1e8cbb48f9717f20b8c215968d182d02de09b89a88127006432e8c2c811f0fc40618c2d18520dec3039837045e2bb432a865d259e309c61583c70e6e02da01fc39515d900a69f7802908f643cc39f8f5b256a3d92014d3ef00121d3c014803f011e3ecc7db84730bbe3ed47b7919502fe0cbc4b8408fa7de0024047809b01263f74147897102fe05ec0b98f831dd2555c79a40938c72549a047d3ef0bbe023c0bf817b02e63b54bbb8f0c811f001c00489a712e20a3c0499147039a423c0b488f306124414121899d011e40342ac901081270024122864d04fa3d6c479403f8e9e00a49f780091c4a37c42ef8ddd1c5223248a381cd211e05a4b4f8dbd02e2269a014d3ef000e002401f8029012637c471580fb0c9a18e431591470386116402e8e291c3a1d64081c24f136903ee003872d081609b4235838506e60dbc02e8da102d238740ea8dbc81270024396847d01f63ecc049826d2a4e0e147eb8ee7051e05ec4b840938052407c857901709c2024c00380090c3e193431c862b228e07347eb81c302d20c34147845900ba4074962912481f3167400740f5a68215f2076c00912e1038e081854e81c310ac13340cd802e55da05ac001001d024620a844480df039c037407f8e960e82008c0112bf901f60048b0080f701b40e4406f81d22ae2030c0570f350166125845300cd010e5f4802d805a0a0c119402d8452196457240178bda)))) (q (q (ReplayFast.packedGroup 6 0x16742cf80f31702078c6cc40efabb2100a057c29902360e5408680a3007e01cc0c690c1170202bc2ce80f301de56dc5c485031b5503be08680a3007e046c1ca8073031a4304057859d01e6487c328827f029e36741a8828b1b4102be0398395021a028cc338b7f027e04bc328835102962e1423580af08a203ba0c6c1631475053e1ca8a3b021a028c01f814f02c71684103414f80e6046c1ca88f5021a028c01f921f218204fc2ce80f31b3a0a1c1458d9b1b42096c6cb8657025d04fe0398395021a619c5bf812f0ca2195c5c2833f04b611442358df6825f0e545c095b704b22e2208dc10d014600fc22081510a8e046c3a885a1025e487c8608ecb2dbe09e409f832f07821c141a3412f821a608c1148151021a168490f90c1088209e49a0886f30461e5c28e859d027e151c8a683c1021a05442ce85a1218204fc2a3914d24161e5cc11934105d21474437813b00f638f40a7812e823745fc22085a102c6063408d8ae4831b0e6c1ca8b8114762ddc0f1923d0526101c175835a8237058c8bf859d2eee16842a185470f2e608c28e811b0149058e2ce977722fe11042d096df066e058c1ca8b8114760cfc0f1864d04fa0d6a0b1c5a1233d053ebf69510825f52ac112859d22fe151c09785a1029e29d4200840703ae487c860820116b604fc08988350f2e362c1748ae7094e09ea0a7d4ab0b3a16842a3917f0802101c0eb90c12276080409f81130136362c16c812a827b1a741a883eb25c104ee0c6917d08fa0c1204cc099096d038e1c78b4c808f153c02380e2822f03548d040fd96f62fec0f68bb881e7603408b8a59027628ea061c61b2719022eb67912702ca45040d9403f800e002c9988b7f007e001c32e800b15ae00fc00386570cba002c4c8808b1702608c0d1825b16f25ebc1d7408b807e001c005814f0071010e2de8a3a807f001c00a800b007242949988b7f171a1ac401f8b830cb62de456b80432b620f6c4498895170e20bc3bc84572c522df416b8b308087002c9988b7f214a2e3401c8b79149e2e042288ad70f1e0f8c4c88419012e01cc131403f802a002c8528b8d00724cc45bf803f17022de4afa8392807f002c8528b8d00724cc45bf8a4f16f100560038b890017010c879871b0a9200fc00a9331018600fc00a808b17de196c021837b027a002cbfd815101fa30d2005c03f002a022c5f7865b00860dec09e90f30e36429499880f31a5e002c07ec67b1de903ce09e90f30e364294781800b82a2002c2d9408b802a00fc04540c3983e26c42bc8c10802b010c879871b2662005406185490b15030e00a80c301e608bc32b865d00860dec09e90f30e365fec2a498230346054412d8edf1b3611fc1194015818603cc11786570cba010c1bd813d21e61c6c00a97fb0a92608c0a8825b1dc503ce02190f30e36005432e8971266204f40218ae521e61c6c079865706f65fec2a4982302a2096c19f8ee281e7163c2c185491629030e32b865d15de195c1ca89aa80ab306461c8c2507d230ca021c0550cae010c5f493310f1e598c32e8039304630641bd845104b60cfc4d585831f990156021803f186a196c0454043884a00fc01c813d21e61cbc3c790a526620fc42f680551896010c5a584df046252843b6884d10921f9c1c1836d0116528442487d70462307c2f6828317de030c0208ccf0c4e1adc13487bf22f245943ee82b72c860b6c079833a80874cc401f8055183e429462580390bda181c212813d21e61cbc38c878f01fa010c5f782250186183441f884910721f9c66787870b96310c35392df178903f601f805501172bd41ca89b080ab608c998878f2cc61974045860706f61c9c12d833f02960dd41978ae5248a0ed2021c797069201dc879871b0f1e110c921931922aa152a01fc16300aa109401c803f008657d43254043a6621e3c02a9663007204f402180fd135630642c184511df6025c0d740fda66204f401c80550f1e598c01f80430cb6185c30d945921fe5fec1bd815101fa11446d38efb1dc2160c14a8970807f073c303805502c600e401f81c2839f058c02a842500724cc4054403f8086293c01f8c2483874cc421280390e4e2f9460b85030c96220c60c41a994b6293c52e40a98d62062ca57883f108241ec43480a88317010c60c8a4f1849058e0b190a50cb60dec13b89b482c74cc48528c2300aa109401c8c390bda1824423881b17e6058c617857b0ee1058e01c90a5187217b402a84250c1220fc41c90f30e5e4cc46118bf308a2189c13287870d4e1dec62386e90e4e428c423881b0352058c27b818b20d506a601c9331214a308c228806d090a062e2c189b482c7429461c8163044a08c41558349169d058e86f97fb214a2fcc998878f2cc600e461c85ed06f604f487987190e3a1db41da8bc9054a4b7c2038401068a0abc0eb83d717310156879871b214a058c02a8c2f2ff6152482341638dd208a401c90f302c6293c0c581a921e61c6c00a85492ff64c0c54841a98e363094bfd854922b106462e08c0a831700e435886e921e61cbc3938607019a24a402090a3078e10b4967933f167d058e374803926621c9c0b190a3183203341e392cf031307845a04163a662196c07ecaeb072a269a02ac5d1002900e6879871b00aa005401c865d0f1e2bc40c4878f072a26b201cc78f0072141c02a90ff001d) (q (ReplayFast.packedGroup 6 0x10452d401b805a00641c8801b0086197432d8229008a30bc5e98c2b184a024c0668907306d011601680430cba08a432d801b0c3e00641c8804517b62f545ef81cb0a06293c0658bd109de003a022c65d0cb6011411480470e4e003c2dd875100922d2c5e28c01186a0ac49038c428093293c0c4818a808f312c5e48b4f0622311c2dd97691809011632e82290e4e4b3c1e3907f008a16ec6024045811a16ec0c28c00808700b43938019012a028c57080430cae2bbc022982302550116158934515e5010e04a8aed0c3e16ec0078ae7257a198a00dc02d0e4e025400d8ae115da010c83f822680870064051802d012a04ac113976926062bcc1588aee803700b485285710032197432d82290036297c52e8a650b7229643a88aab14b61e5c2968195146a0484531881700be0d8200dc02d0cba08a400c83910036551c5ed800f0b761d441168bd105ca06545ec401b805a1974393801b259e0d2403b907f07ba14740228043054e42a48c282f1003a05841674045922a16ec48640438c3e00b4393873d214a196c83f8043259e0f7c03b87a30cba08a446e9381008a0ae40b6850b30ce03140404045805a197411480770c3e1c9c39e90a50cb641fc0219381008a0d2404d95e3026a03dc0d884ab05ee362c07e878d0d5d01160bd807b24160ae2021c07706925e04907977d0086112c11d401b805a1e8c32e82290cb6429439e87270c3e00649ed87671f2e0f7caf1938100de006c3aa8045080e0aa4023977d0c864ada023c0a5224e0122022d3db0ece1e8c7cb806f008a44ec32284ca808b4f6c3b387a31f2e01bc9c083df008a132c8c28048808b4f6c6c687a31f2e483cbbe8043069a567a021c2ab26320074048821c803700b439e93db0ece1e8c7cb806f2702578c1ef865d0452196c852861f0032010c6c6804700360d14921920f2631006e1148049054e42a4022801d00364364900821f17f62cf45fc808d0565012615c838102da04ec025850a808f00b432d90a5003204d489d85cf218e03dc2558bfb167a08c407e40438f46101c04582a9014a3b042a38442805b00641cc8043005a4c0c60180010b7630b2016c019073204340218659189202c49a08b4d051a00b40bc85bd008d000e2e08002805b00641cc8049178e0434021865918920a34358820b26822d3401680591892249c30f8c2d001e0c4452785bb028201b4622404980320e6408680430cb2312414686b1041602c49a0802d124e187c024817900b230b400784b7149e16ec0a0806d9842037460140598162458c981930d064e300c1e385248093249c2e185bd0b82300c6168c130a5a0662023c5c1185a000e0018c1280870434058861f00320e6461b85ed0cbe010cb288179026e016402480470b8608846014049821a02c41ab8c37124e0c94bf0804880b302c44b4810c809307943b68bc6808f0434058916f22122f1cb288357186e4c142138c73008e04f40f2876c808f1a6c8c6404380320e6401dc2051859006604a8ad700762e1400c8b7880771954327838f030d006600c803b1476010c5c0804702c600fa023c03b1476025456b8187071e166432c8b890b822df41a087330d3e10ec0e08049170d010e01d8042803300ec51d82390076025456b80b116ee41cc32a8b85042a00642d093ef24922dfc20990248077025456b804701622ddc32e86550cb641cc1688b85170600ec036804701622ddc04a8ad70cba0b4432a8b850e4e16ec5bd8797114e2cc45ba908b0b722e1c1728b7c808f025456b83f1008e1d2c32e86550cb60b445bc8b85170601645c680cd0e6e1ac4a0283c71eba4c3420081bf17020c9c427850310d61bca02cc72700b241fc67195ec80b35fac5ba8b3100b22dec2dd806d80022e0202cd769170e0c4417c8b80808f025456b8187071e016432c864f16f22e245c2859921f222043bc8047049a4c0c5bd806709fe3a14152823f01821a9cbf0840121b20f22023d5b920aa0f1c281930d1701006604a8ad700da0aa41538019008e02bc0c3838f2606019a057cad7055201b4393865d0caa196c8c2803f05a22de45c28b830ae21d3c3d184070bda48b486394d3214e2dec00e801b003e5da4453812706f206e430284cb0b5e1c92023cad701622ddc393865d0caa196c83982d1170a2e0c2f6803b214a15c49168b7b02ea229c5988b7521162e1c17280b4807717b45c6818f019a18241e5842d16ea54dc5be4019812a2b5c00c80b116ee197432a865b05a22e145c185ed042a00ec8528b8d031e18242128046807728ec2d08238803328ec04a8ad7054e02bc0c38019071e088c07a869f227a17045be94e3087600ea057ca3b012a2b5c154803f080e10040b19760812b0a0c05180952a06057c203409585060a641ca8283014602bc04a81fb1702043401f857100e603bc91e811b16f604bc5c18487085617bc9fb8b8714ea04aa097c2830c9a195c30c814b0a3a0c0a08dc283014602bc04a81fb021a1c9c1ca87ad16ea4c0c5c1839505060434bb48b870e4e2ebc83f8b89076604aa04ac0af012a0a640868727014602bc203811b1a12045405180af021a101c393803f0512100c18a874f1ce64024aa1411b80e6100c914839528ea03bc88c8b8081df140c27e8b89175e2dea04ac0951d8102be1ca810d014600fc51d811b015e3b04765807301de) (ReplayFast.packedGroup 6 0x1c081401180260114008828301f20104007814300920e6c4064025934e0e6c5e84013808e1d2c0128012808b0114023c28306b90046141835d001e011400880410c9a011c001839b00422f7c5eb8a4f17a20b245234047808a0104008864d001e0a0c05689ad004226d45278751134d01163a58025000e004a008c283008a001c0018011004a2642022c283008a5804732807f0615011602282830082140c0238003073601cc5ea85b9057e16f452980830f3e5b0a023c5030506267c05689ab066216e437989a510d221042de808312b1011637482830ae23cb2020c9a907362f4a012c041008e0a0c012864d072a012c4528044809726a42dd9303134501262de8958804b0e544d582832ae2011c02d90a505061c9c1ca80250ca226b402485a10ea202dc4d3814724c6268a024c651008900961418663008e0a0cab183df214a0e541bd88a9009226942d080b70b7a16ec4ac89a301b243fc01281f7002d01262dc80011351011e02380430ba20e544d0800f072a195c4d580430ca226b43a889a7028e2ebc4d1404780860e5411489b51362011c32689ab045e05bc4d785bb2ed2268a023c22900860e544d889b5008e00fc3a789ad149e103c4d34047850655c2021c2832ae20e544da89a9072a00fc2d089a500861e5c8874043872a00fc4d085a10506260c1158043008b26942df89a3175e4c0c331404393062694328864d136226ac19585bf2a6a268c3559769135d01061ca89b28077168401f403982d60394911402d8716468c952402785ce029a011c4eb013a3a5200dc00313650066394915a802f131c0db81bb024609ca00ac0090005004e00189908017001c001400586de1082001c095000a000c005801315da19546134013800600641c8800500261c9c2de85bb002a196c32a8c3114c22ff445397690f2e2f0c61d82b1168d00562dd85bd000600641c880050026002c393809515e228b4573864d2ed21eb43cb8aef15e62b84158812a8017001400180190722004c04a801515e2194400540158cba002e000800a802755c432a8bd680171c9c01c85a1001617042df80130caa28b45739163261a1e5c4538b04802729845fe916303f64c3445382c126a9002e57486551819000e0028019073202c461f800b00265fec0bc80030b82170c0ee8c12802700641cc810d000a30fc327803a801700641cc810d000a30fc327803b003204341cc8005187e193c005859b002605e40f8800381620434329864f087e249c0718003117e3132009c0b119c6458c0fd813303ca0aa4152833680170e643278c370b5a304c05885c10b7e05e46018ce300250016016801b00320e440168005008a005c021802d003200141c88045002e067c55580150016181c00c8391005a0014022861f0046024c112983706920972011c5bd002d005600585ed0c0e00641c8802d000a01140118017026e02545708aed0ea22bac0a38ae70f2e0cfc3b6400b80320e440168005008a005c005865b2335002e00c8391005a00140228017012a009a002c023002e067c0168019012a054400d800f038e0e4432e865b002a196c0c88391033e011c00593ef026e187c2f685c1180e2eec3b6822504622cfc967834900ee576470b90750bbe001435184ff17e9008e00c8391005a008c0228017033e025400d804700161d3ca2481c7072201149f7865d0cb60644a1f8139033e1cec82385c115221e5c3588041167d011e8b58045a7de1684452803f21e62f7cab88bd10e36197432d854904522f6c1ce8bd48047006400b8023008716f4aa340238032005c01680950036003c01180278b7a2bb2011c75100161d3ca2483ad0cba196c01382e500aa008c2de808f0125008e6258c23185e0654623401b853219741144017803200b400b801b004602543938a2d0f5a0a8a011c7270cba08a4011800b0e9e512401387ad14ba299453481a90b721d4452c40278cba196c0078751004e30d40c58c38804f08a40138043185e2fe460b842b1251010e1148027011a010c602839317ed010e21581470152308a013cc2b183e051c60040238cba08a432d83912a8e294c5ea802317a2009c3a892248047051c013822c8037005c016872700320e449f7801b0cba196c114802314a62f6c5ea8bd1114e160c5e6842b1722591cb464023805a006c32e82290cb64fbc00b801900161d3c2d094490046297c5328a6914b6056452c4023805a006400585a10cba08a432d93ef0e4e458c0fd930d27b21d541a182a907b257642278ec106fa3704ae68355014a008c4ec862f023210ac358857e803700b49f780170e4e187c04a80a3145a2bacbf5875522c64c3457c8701078e2b9457a866305ea1a4c5794017805a1c9c30f8019012a006c9f7801701462384516916303f64c34099831529e6385c3aa8ae50e02198c28389492682056c05240178cb6005c02180011871010e1c8865d04524fbc0218bb517be2f441b588a51c722f3a021c65d04524fbc00585a100022f246118c1506d638e200ad3ef17b6005461a8359183e16842f6873b0089005e32e82290cb64fbc39383910eae1cdc02185ed002e2f6c00a8359183e1684022d11f1821010e5ea8a5f03f64c34954839e802f1ac439b93ef019a005c1e3875b03a2010c5da88fd12022f441e7839700820e4c889866e80874fbc967930d146a))) (q (ReplayFast.packedGroup 6 0x6400283e68033008c00c801500464fbc004805f006a0e241378058806b005402f8039004609049f780092eee00d42d0830f0a0201a4a18827100ae00440244039802a008c9f78009039a05a4020803900b305f49ca80708083004400a8023001243bc1098053228e3aac9f781cd02d200844b880350b42190c187806d03be4a7c020808b00930ce471681731e71010600a93ef004600540048af5042e08443a786630b6a42bc32486a700820574565404180122b8a01ac009006a060c8a6806a804742d40108009000e019400a93ef004605a4bbb83730715008e18790b50042001c1f38009002225c4036817d253e20a200fc005000e00840048064802706ac1014005800a4c8c1b783ee800b4c8c0038005006a0dbc1c3805300220084004830f01da032402d8063018a007c03795bf03a6037c30d80a52cce029c0434005802a4c8c1b783870022001c010874f013602cc18780ed003e370400a800700120044571836f070e4c8c3a7809b061e03b400f800502fe05c41fc83f51b7a004c280401f802a001c01080632b7e4cf41014005802a1d3c008836f070e089400380210092093c00280411bc601fca82801f1bd601742048de8800b005400380051bb60dbc010800906f637940118de300b22bc431080cd1bd6083c37c812909da167c2914059802a0024326865115de0304022976700b22ba457982e515cd012602480db02e63c4c0118f148137151c04d40e3809a003a061c02d01b2559a054d0f3002902969a080150b42029487980150b421c6c3788234814b005400490f308621cfc1d440a18356544200dc01b001d021e0a292d91669021632a8060809b1d4400a4037810e0aaa00dc009003600dc0048003007647d201bc0e30cb60024001865d0076000414183f10ba20544ae6883d033e07ec052808522c64c343d18077054a0a7c05480c30d4a462c091804d0cd6054c01b80a100eb01d41b340a1814236247098de11c0622240789196814307bc7be8f7301423a62071c1fb036a4c340ed9163068600040f540e1acce017429140ddac0a064c15e86a4808311bc02040db88e6010206cc471008103362288040819715ec0204035801200d2063c2190435031601096e280270024009400580420012061c0a5058d03060048af4817b000c4d840758c0e01d205dc503008102e60c794ae816f0104135823d03ce539447240b18e7a0052018c031002902be32e803c815b1c0403b4067810e083200dc06700350056033801481531a6c0fd93d9261a458c4a485e5062a2762052cce300c1005600a89b280c7001c1b7932300c65b8a051c11f0081015e221805723de1a8c1df407da0160fe47c44043938a004403e8002803f010c00f40238086008a04ec043127d026e02180c2812b010c0bb409380860bea048c043114d023e0218e88811b010c3d6408b8086498a044c0430249021e021821c8103010ca27407f80864a4a03dc043274101be0088aec802b005418c4067808601bc906806f0032019a03bc0430ea901be037823680e7010c63f82fa80df001c148406d92e2108c28040658022108a030c0070079017e004803880b7165402040598856010202ac4ff00810146021907e809f11e4020404b88fe0102024c47d0081011e23b8040808b10b402040438e5a000c3948727071e26ca020c01115ca002400189a0807b00440018970807300444b8402d80ca0fcc1fa8f8080532824001800900222c6a013c723269100960088aff0012000c4e1401f813a1192009c02107ce599c0e240118026004400383fa802300442e880410eae007c00180470086264200fc28306ba001c396801105064fbc012801f00524c8c85a80270092186c2d095bf21e600d439f8583214626b44ac829d213a04b2013c011005a009c99e91f4804f00b400f8029216a4c8c02983090082001c3ab8283029248f408e8619004e26ac20e8156805b007c01490b526460dbc1f78041000e00449f780250eae0a0c1cd8583006a1d3c2d0811d007248f4b728619005900e685a932300a60dbc1f780070e5a455c65686152dc600b65ea842d1b81007e00893ef000e0a0c90880892a0649d4a2c808722fe460ca788ab501a6007c20d802d034225641cd8a528053001c020875707ce004414180450b42047401c8029007a50c41c38721063a02f402580c7133a01cc6fa82871c0500f601c8029065e001c141837506bd00a6003801127de00e414180450b42047439682250092013c02883e3007a00a2028c2250ca200a2027c041000e0114c1180bb04a6089401c82830022168408e875707ce0124a18804b018e03ec47280e100a1012e214862e807b4a04008931b020a0bcc21684290a2a2fea014c00701760a0c1af8029066200f201cc011050601143a7872d00821d5c05c862d0072012c39183872e9a084402980db1cd1012e0208011008a1d3c141872d289e03a43ab85a10172194401c804b01aa48f42f294b50b61012e03185b280734fbc3a785a1017218e43268039000e0f9c396951f07120dc4a27838d0092012c02781bb0bbe0822025c3d11d8247d2022c00700821d5c1f3801127de009414190f30e361cfc02285492492152cb318035026202aa022c01121e61c7400393ef004a0a0c022811c80930184a18844c8083010400940458aea00d41c440418042) (q (ReplayFast.packedGroup 6 0x4405e40238022026427b80050bd2002200ec04b0085001600280110166026403f806b003a00fc009800b000602f44d58045136a26b405c806e800b0304002401d800a007400f8040803b001427b85e10181004e0068c19008a00ea006c0430052307c60c94af031e308a005c025182900160528005001e004c2f04005802600142f08088800b01ac002804903f21c6c997854901be16dc03d8c82800b002c05980f101ea004c03f846b00d60264c33801d000a044408582810556028c00680530a8a16c406780d12f023b1200ec0f51cfa5442005c013013202cc00e85e100160314030400b8166032c02080110016034401b400b801658141618b26803b004c06d8088802702648d680a90e36072403f809909ee01ac0088013000602f402f89ac8027004400189aa801b02cc00680d90156269a005c033005600740314005800a043c02080130bd20c3c004c003017a264405d80b4800b0024002800b013200f2005c00b01660312005c033003a00ac00483770016084c1de400b8012002c0178663004602cc06382aa805f002403580050079008e00480d70066002c2338115020e028c011983100d64c6c30d861712ae01b2011c0ad01ae00cc0058467022a028c011850700ed008e08a80130bd2035c00480d300560a9414f834b064212dc004800501390026019801b00d602640118059002640ec00d806b0132008c06980d5001600bc015801d001202c4028808a8013034c009801b00d60264011804d005e059c00480d50126035c019800b08ce4bf401c8041019202f406c80bb012900e600d809900d6005400d806b01324cfc011c0d70066002c233802f3062028c011805b011a1472011c0d70066002c23380a30212034c06a809300460024009802f003a06740aa8039016603b2005c07100fe002c79840138066035c00980a508c9004e089810b0146004cc1893032c15004e04081130216028c009861b165a4c6c089810b014602cc06b80d5265e544497e929f28160b141f040138102044c08580a3002600cc00e84b50cc50206089810b014602cc00980d701aa00cc017802b003a026c005807120a660c4223852d0102029c97386e2811703bc296869511461274047401381160024009809d88824cba04ac0ab182d004e04581f901521c6c2a580132a21022e089810b01ae00cc0359831014601fc233405b80d660c4019801d000202a404d809d015e016c04a80b70046022c2f481f9214d022e00e80a90002016c04a806b306200cc04d80af013a02dc011809f005e0264045833c813f035c853405b81521c74000805b013e597c00080c500ba31cc2f1405b800202a438e80e50586016cb0240afa5161782045c08d011607cc2f1408b8e3a01fc035808d0a2e00cc945808b005603ac05782c3032e0f0a057c09d00fe01ac0009831003a025405b90a700450236019807f251601ac0459831277a148c06a810f011a024c01180a90162027405b408b89d601fc27680af01ce035c074803300560074c1880f702ca429c045856d004602dc06e807681ef143c00740e18a461b2446b4007800e038205bc007016d03d6003958e802b076400a40c7800e031a078c0072d5503be00381e880bb001c02e409f800e027a06fc00701bd03b60038a5081b71f4400a40d9800e2672065c0072789031600396668183001ca2940b5800e551a059d0a5002902be5d38014814f577400a40a5a6620052050c59f002902763a0801481371cfc00a40998cba0052021c0070085025600383e68127001c1f2408b800e0fb2044c0070405021e00389c8810b001c4e94083800e272a03fc655002901c6326801480df001c4cf406d800e0d7a035c65b002901a60038bde80cb168400a406383260262009c007002501860039066804f001c1f381970bca16cc0f9802680b7001cb3783e680b314b488e404b800e032c5e94041802a004401e865d002a004400c803d017a01644d58655135a017c02689a7019a0104852804b2492016c4da4041800e0054008803d0caa00644c889ad017a01644d5805f009a269c06685a10e9e551c0d689b524be16f44ac85bb134614b43cb9301012601047e5405f934a011432580b51369016e82f8f4f0aaa434a02cc0150022196c01e405784e6191400a874f0c26022200fc0e701ae03a400f404b809a598c8dc4049aa660052012c007004a30446068c0b019a17b40de94ce807f4fbc00a403b802a4fbc6034039834e3a3c06d8d7c806f000c0c040358e6e1ce40144007800e006a010c93d07020c6a00dc0110079002e3288014800f006c0038003002a00ec0058274803f402497e400b80c2005401f874f0f46002c29692fd2d16578c7cb400b80164ca405084032a6e00d4a88400b802a48f400a8007015e005430b8085007e1d3c2a38541000e141c3d194d300162644010801f069200dc6c680390083260c11889aa807326d44d589b1280a26b201bc1bb002e1eaa010c015007e151c30b80850e9e1504003807304920bbc53a86f1259e02740dc83b90129007e01b93188033000c008c01901c600240088971000e004400f8019004200240378aeb15f216e43af82bf112216f44208a2d010621141e28144806b076c94f839e8033007c00380188047008c01a8e2f009640e201ac0d901b638d2011d0311c5a013c81540198042) (ReplayFast.packedGroup 5 0xa000405080e28003025c00192dd0006000498d869f0022147400640038002003c00d80990032004400080030eae004c00d800b001202f40208117000e036400b852d2a224bf400f819b002a1534220814d0502014c07040178032000c3ab8013002200040058009017a001c04880d8800f013401a818510da0b9450f4003800600c40008011001a000400180310a3a005c00340038022000c4da40178002006c01880b1002614b400f806701c20144039401380fe006a006c0090081002e28e81810081001e00780018022000403f803c800300040028065002203cc008803d00d602640054001800a019401f80010022006c03f80070026598c035809900ae60c422180512ede005c2ef8041248e0084006801c804301745ca8562803b00440be8991003a011c6f983811b45007677583811f75005e00d800500ca004c03584430022005c03b4013803601fc01f801d00263d6c2f2401380360264035801d00fe00fc002800700ca000400880231d822644012805100ee06ec03a82ef0042004a012c01d000e008c760801b00d626ac0028011003a001c0118ec11322006c04c85e509ee01940128983134a01bc0228cde8047006c03f806b013204d4005c00500ca00fc00085710022002a00ec01b00fe0014032803f000215c4008806b0132007409a800b8006004c00589ab0a4e01140d289ac803b006c03f803f07c6006c04c806b003a00142ef800700fe019401f80010022000c0098991001626ac2938045127a00841bf83810536009c54480be803b00142ef8041003600040088099001b000c05e80d900aa02444d14007803601fc0028065007e000400891850202000c4c890c900d602644d5801300160114003825522aa0082003c005230a00449078078800b006c052800700fe00440028003010500160118041013200cc003804300fe3d6c01580cd001a1ac40148005021e148c276801d20c900a604c8023008200cc01b400d8166001c0344005800e010c0158023000a01ac03f80b30192020c0438085019a17b435880ff0dd9001e04c80b3001a008c0208033000d0036052802300820014035807f013202cc7ad802f0186559c0168029157a479c03e80390aae003201cce6b07e63c3201bd3bd0f32003a014c005005e559c01580292492178c2c54029800a559c011804100fe3d6c016804f018601ac05980c9082200a42ab8e6b1b6900a6014864b140d00be154802b00460104002807f013202cc0088033277a05ac0648991016a00bc4da85c5134d00ce00285e2805f26d486989ac8057004404c80bc804b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39944 : (runProg 6 (evenMask 217) (s39944,get4 s39944 0) p39944).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h27 h28 h46 h64 h76 h91 h94 h100 h109 h111 h116 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s39944 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,Z7662,(R u1 Z4 1)⟩,⟨(R Z806 u76 76),(R Z4866 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z5461 u27 27) u91 91),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u121 Z2550 121),Z6807,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R Z188 u76 76),Z3862,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z969 u91 91),(R Z4992 u100 100),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1836,Z5615,Z1836,Z1836⟩,⟨Z2757,Z6909,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4319 u27 27) u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1137 7),Z5118,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2044,Z5768,Z2044,Z2044⟩,⟨(R u116 Z2917 116),(R Z7164 u111 111),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u28 Z565 28),(R Z4768 u76 76),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 Z1302 28),(R (R Z5320 u27 27) u91 91),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2250,Z6718,Z2250,Z2250⟩,⟨Z3353,Z7437,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3665,Z7713,(R u65 Z24 65)⟩,⟨(R u65 Z856 65),(R Z4896 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1704 65),(R (R Z5479 u27 27) u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,Z6832,Z2632,Z2632⟩⟩,⟨⟨Z268,(R Z3978 u76 76),Z268,Z268⟩,⟨(R u116 Z1006 116),Z5015,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1909,(R Z5666 u100 100),Z1909,Z1909⟩,⟨(R u126 Z2816 126),Z6955,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4356 u27 27) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1174 71),Z5175,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2079 u100 100),Z5785,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u121 Z2962 121),Z7216,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z653,(R (R (R (R Z4801 u27 27) u76 76) u91 91) u100 100),Z653,Z653⟩,⟨(R u28 Z1414 28),Z5367,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2280,Z6737,Z2280,Z2280⟩,⟨Z3428,Z7473,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3776,Z7786,(R u1 Z41 1)⟩,⟨Z895,Z4942,Z895,Z895⟩,⟨Z1758,(R (R Z5502 u27 27) u91 91),Z1758,Z1758⟩,⟨Z2656,(R Z6860 u111 111),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z306 7),(R Z4038 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1058,Z5047,Z1058,Z1058⟩,⟨Z1960,(R Z5696 u100 100),Z1960,Z1960⟩,⟨Z2853,Z7038,Z2853,Z2853⟩⟩,⟨⟨Z473,Z4546,Z473,Z473⟩,⟨Z1212,(R (R Z5213 u27 27) u91 91),Z1212,Z1212⟩,⟨Z2164,Z5843,Z2164,Z2164⟩,⟨(R u121 Z3047 121),Z7261,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4827 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5425 u27 27) u91 91),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6756,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3501,Z7538,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3823,(R Z7824 u111 111),(R u7 (R u1 Z100 1) 7)⟩,⟨Z915,(R (R Z4961 u27 27) u91 91),Z915,Z915⟩,⟨Z1805,Z5569,Z1805,Z1805⟩,⟨(R u116 Z2714 116),Z6886,(R u116 Z2714 116),(R u116 Z2714 116)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4132 u27 27) u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1103,(R (R Z5088 u27 27) u91 91),Z1103,Z1103⟩,⟨(R u7 Z1993 7),Z5732,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2874,Z7088,Z2874,Z2874⟩⟩,⟨⟨(R Z518 u27 27),(R Z4741 u76 76),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1231,Z5270,Z1231,Z1231⟩,⟨Z2224,Z5864,Z2224,Z2224⟩,⟨Z3255,Z7336,Z3255,Z3255⟩⟩,⟨⟨Z770,(R (R Z4845 u76 76) u100 100),Z770,Z770⟩,⟨Z1594,(R (R (R Z5443 u27 27) u91 91) u100 100),Z1594,Z1594⟩,⟨(R (R (R Z2501 u110 110) u111 111) u128 128),Z6785,(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128)⟩,⟨Z3564,Z7587,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3635,Z7672,(R u1 Z12 1)⟩,⟨Z811,(R Z4871 u76 76),Z811,Z811⟩,⟨Z1659,(R (R Z5466 u27 27) u91 91),Z1659,Z1659⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6813,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3868,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z973,(R Z4999 u100 100),Z973,Z973⟩,⟨Z1871,Z5636,Z1871,Z1871⟩,⟨(R Z2767 u125 125),Z6920,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4323 u27 27) u91 91) u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1145 7),(R Z5131 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2053,Z5772,Z2053,Z2053⟩,⟨(R u57 Z2939 57),(R Z7185 u111 111),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z621 u45 45),(R Z4774 u76 76),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5324 u27 27) u91 91),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2254,Z6723,Z2254,Z2254⟩,⟨Z3373,Z7453,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3691,(R Z7727 u111 111),(R u65 Z28 65)⟩,⟨Z873,(R Z4903 u76 76),Z873,Z873⟩,⟨Z1723,(R (R Z5490 u27 27) u91 91),Z1723,Z1723⟩,⟨(R u116 Z2640 116),(R Z6836 u111 111),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z288,(R (R (R Z3992 u27 27) u76 76) u91 91),Z288,Z288⟩,⟨(R u116 Z1015 116),Z5019,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z1924,(R Z5670 u100 100),Z1924,Z1924⟩,⟨Z2826,Z6977,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4366 u27 27) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1193,Z5183,Z1193,Z1193⟩,⟨(R u57 Z2099 57),Z5796,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7227,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u46 Z667 46),(R (R (R Z4806 u27 27) u76 76) u91 91),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u28 (R Z1418 u27 27) 28),Z5376,(R u28 (R Z1418 u27 27) 28),(R u28 (R Z1418 u27 27) 28)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6742,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3445,Z7497,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3783,Z7793,(R u65 Z64 65)⟩,⟨Z902,Z4948,Z902,Z902⟩,⟨(R Z1762 u100 100),(R (R Z5506 u27 27) u91 91),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2665,(R Z6866 u111 111),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z315 7),(R Z4046 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1072,Z5057,Z1072,Z1072⟩,⟨(R Z1971 u110 110),(R Z5702 u100 100),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2858,Z7048,Z2858,Z2858⟩⟩,⟨⟨Z485,Z4582,Z485,Z485⟩,⟨Z1219,(R (R Z5218 u27 27) u91 91),Z1219,Z1219⟩,⟨(R Z2183 u110 110),Z5848,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z3069 u91 91),Z7266,(R Z3069 u91 91),(R Z3069 u91 91)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4832 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1556,(R (R Z5430 u27 27) u91 91),Z1556,Z1556⟩,⟨Z2409,Z6760,Z2409,Z2409⟩,⟨Z3517,(R Z7543 u111 111),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3827,Z7845,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z938 u27 27),(R (R Z4965 u27 27) u91 91),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1815 u100 100),Z5586,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 (R Z2718 u100 100) 116),Z6890,(R u116 (R Z2718 u100 100) 116),(R u116 (R Z2718 u100 100) 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4187,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1114,(R (R Z5092 u27 27) u91 91),Z1114,Z1114⟩,⟨(R u71 Z2007 71),Z5736,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2878,Z7123,Z2878,Z2878⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z4747 u76 76),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨Z1235,Z5276,Z1235,Z1235⟩,⟨(R Z2238 u111 111),Z5869,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),Z7373,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z779,(R Z4849 u76 76),Z779,Z779⟩,⟨(R Z1602 u91 91),(R (R (R Z5448 u27 27) u91 91) u100 100),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z6790 u111 111),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3581,Z7605,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3647,(R Z7702 u111 111),(R u1 Z16 1)⟩,⟨(R u65 Z840 65),(R Z4883 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),(R (R Z5470 u27 27) u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6820,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3882,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z981 28),Z5005,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z1897 u45 45),(R Z5653 u100 100),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u126 Z2800 126),Z6926,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4334 u27 27) u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1158 71),Z5142,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2059,Z5777,Z2059,Z2059⟩,⟨(R u121 Z2949 121),Z7194,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u109 Z629 109),(R (R (R Z4784 u27 27) u76 76) u91 91),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u28 Z1406 28),Z5342,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2258,Z6727,Z2258,Z2258⟩,⟨Z3384,Z7457,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3752,Z7772,(R u65 Z32 65)⟩,⟨Z882,Z4914,Z882,Z882⟩,⟨Z1729,(R (R Z5494 u27 27) u91 91),Z1729,Z1729⟩,⟨(R u116 Z2645 116),Z6850,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z293,(R Z4010 u76 76),Z293,Z293⟩,⟨Z1032,Z5027,Z1032,Z1032⟩,⟨Z1931,(R Z5678 u100 100),Z1931,Z1931⟩,⟨Z2830,Z7004,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z431 65),(R Z4474 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1200,(R (R Z5193 u27 27) u91 91),Z1200,Z1200⟩,⟨(R u121 Z2119 121),Z5807,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3019 57),Z7239,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z689,(R (R (R Z4810 u27 27) u76 76) u91 91),Z689,Z689⟩,⟨(R (R Z1469 u30 30) u61 61),Z5401,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R (R u109 Z2342 109) u110 110) u111 111) u125 125),Z6747,(R (R (R (R u109 Z2342 109) u110 110) u111 111) u125 125),(R (R (R (R u109 Z2342 109) u110 110) u111 111) u125 125)⟩,⟨Z3472,Z7513,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3789,Z7804,(R u65 Z68 65)⟩,⟨Z907,(R (R Z4952 u27 27) u91 91),Z907,Z907⟩,⟨Z1773,Z5518,Z1773,Z1773⟩,⟨(R u116 Z2697 116),Z6874,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4074 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1076,Z5066,Z1076,Z1076⟩,⟨(R Z1976 u110 110),Z5710,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2863,Z7061,Z2863,Z2863⟩⟩,⟨⟨(R Z489 u76 76),Z4722,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1223,(R Z5235 u100 100),Z1223,Z1223⟩,⟨Z2189,Z5853,Z2189,Z2189⟩,⟨(R (R Z3120 u92 92) u128 128),Z7274,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4836 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1574 u27 27),(R (R Z5434 u27 27) u91 91),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2454,Z6767,Z2454,Z2454⟩,⟨Z3527,Z7557,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z159,Z3831,Z159,Z159⟩,⟨(R Z943 u27 27),Z4984,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1820,(R Z5594 u100 100),Z1820,Z1820⟩,⟨(R (R Z2741 u54 54) u61 61),Z6895,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),Z4214,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1123 u94 94),(R (R Z5097 u27 27) u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2019 71),Z5741,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7146,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u28 Z552 28),(R (R (R Z4753 u27 27) u76 76) u91 91),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u121 Z1270 121),Z5297,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2242,Z6386,Z2242,Z2242⟩,⟨Z3321,Z7402,Z3321,Z3321⟩⟩,⟨⟨Z787,(R Z4855 u76 76),Z787,Z787⟩,⟨Z1606,(R (R (R Z5452 u27 27) u91 91) u100 100),Z1606,Z1606⟩,⟨(R u57 Z2518 57),Z6795,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3591,Z7614,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3656,Z7707,(R u65 Z20 65)⟩,⟨(R u65 Z849 65),(R Z4887 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),(R (R Z5475 u27 27) u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2599 116),Z6825,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z3915 u27 27) u91 91),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z997,Z5009,Z997,Z997⟩,⟨(R u109 Z1902 109),(R Z5660 u100 100),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u126 Z2809 126),Z6938,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z387,(R (R Z4349 u27 27) u91 91),Z387,Z387⟩,⟨(R u71 Z1167 71),Z5155,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2072,Z5781,Z2072,Z2072⟩,⟨(R u121 Z2955 121),Z7203,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u109 Z641 109),(R Z4793 u76 76),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u28 Z1410 28),(R Z5360 u100 100),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2262,Z6733,Z2262,Z2262⟩,⟨Z3390,Z7464,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3757,Z7778,(R u1 Z36 1)⟩,⟨Z888,Z4935,Z888,Z888⟩,⟨Z1746,(R (R Z5498 u27 27) u91 91),Z1746,Z1746⟩,⟨(R u116 Z2649 116),Z6856,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z297,(R Z4028 u76 76),Z297,Z297⟩,⟨Z1051,Z5039,Z1051,Z1051⟩,⟨Z1951,(R Z5690 u100 100),Z1951,Z1951⟩,⟨Z2848,Z7017,Z2848,Z2848⟩⟩,⟨⟨Z453,(R Z4494 u100 100),Z453,Z453⟩,⟨Z1206,(R (R Z5209 u27 27) u91 91),Z1206,Z1206⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5839,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z3030 57),Z7257,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4816 u76 76),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1485,(R (R Z5420 u27 27) u91 91),Z1485,Z1485⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6751,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3493,Z7518,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z87,Z3806,Z7818,Z87⟩,⟨Z911,(R (R Z4956 u27 27) u91 91),Z911,Z911⟩,⟨Z1790,Z5544,Z1790,Z1790⟩,⟨(R u116 Z2705 116),Z6880,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨(R u71 Z324 71),Z4106,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1088,Z5074,Z1088,Z1088⟩,⟨(R u7 Z1986 7),Z5714,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2868,Z7074,Z2868,Z2868⟩⟩,⟨⟨Z497,(R (R (R Z4736 u27 27) u76 76) u91 91),Z497,Z497⟩,⟨Z1227,Z5245,Z1227,Z1227⟩,⟨Z2207,Z5858,Z2207,Z2207⟩,⟨Z3231,Z7298,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4840 u76 76) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1582,(R (R Z5439 u27 27) u91 91),Z1582,Z1582⟩,⟨Z2463,Z6779,Z2463,Z2463⟩,⟨Z3545,Z7581,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z164,Z3858,Z164,Z164⟩,⟨(R Z964 u91 91),Z4988,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1827,Z5601,Z1827,Z1827⟩,⟨Z2748,Z6900,Z2748,Z2748⟩⟩,⟨⟨(R u7 Z340 7),(R Z4268 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1128 u94 94),(R (R Z5101 u27 27) u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2036,Z5755,Z2036,Z2036⟩,⟨(R u116 Z2910 116),Z7153,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u28 Z558 28),(R Z4758 u76 76),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1282 u91 91),(R (R (R Z5315 u27 27) u91 91) u100 100),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2246,Z6714,Z2246,Z2246⟩,⟨Z3335,Z7419,Z3335,Z3335⟩⟩,⟨⟨Z799,(R Z4861 u76 76),Z799,Z799⟩,⟨(R u28 Z1623 28),(R (R Z5457 u27 27) u91 91),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u121 Z2542 121),Z6801,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3606,Z7639,Z3606,Z3606⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3617,Z7663,(R u1 Z5 1)⟩,⟨(R Z807 u76 76),(R Z4867 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z5462 u27 27) u91 91),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u121 Z2551 121),Z6810,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3863,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z970,(R Z4995 u100 100),Z970,Z970⟩,⟨(R Z1839 u52 52),Z5616,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2758,Z6911,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4320 u27 27) u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1139 7),Z5126,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2047,Z5769,Z2047,Z2047⟩,⟨Z2920,(R Z7167 u111 111),Z2920,Z2920⟩⟩,⟨⟨(R u28 Z566 28),(R (R (R Z4769 u27 27) u76 76) u91 91),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5321 u27 27) u91 91),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2251,Z6719,Z2251,Z2251⟩,⟨Z3355,Z7439,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3670,Z7714,(R u65 Z25 65)⟩,⟨Z859,(R Z4897 u76 76),Z859,Z859⟩,⟨Z1706,(R (R Z5480 u27 27) u91 91),Z1706,Z1706⟩,⟨(R Z2634 u52 52),Z6833,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z269,(R Z3982 u76 76),Z269,Z269⟩,⟨Z1008,Z5016,Z1008,Z1008⟩,⟨(R u109 Z1911 109),(R Z5667 u100 100),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R u126 Z2818 126),Z6974,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4358 u27 27) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1175 71),Z5176,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2081 u100 100),Z5786,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2963 121),Z7222,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z654,(R (R (R Z4802 u27 27) u76 76) u91 91),Z654,Z654⟩,⟨(R u28 (R Z1415 u27 27) 28),Z5369,(R u28 (R Z1415 u27 27) 28),(R u28 (R Z1415 u27 27) 28)⟩,⟨(R Z2289 u100 100),Z6739,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3430,Z7479,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3778,Z7787,(R u1 Z42 1)⟩,⟨Z897,Z4945,Z897,Z897⟩,⟨(R Z1759 u100 100),(R (R Z5503 u27 27) u91 91),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2657,Z6862,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z309 7),(R Z4040 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1060,Z5050,Z1060,Z1060⟩,⟨Z1962,(R Z5698 u100 100),Z1962,Z1962⟩,⟨Z2854,Z7044,Z2854,Z2854⟩⟩,⟨⟨Z476,Z4562,Z476,Z476⟩,⟨Z1213,(R (R Z5215 u27 27) u91 91),Z1213,Z1213⟩,⟨Z2166,Z5844,Z2166,Z2166⟩,⟨(R u121 Z3055 121),(R Z7262 u111 111),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4828 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5426 u27 27) u91 91),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6757,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3503,Z7539,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3824,(R Z7827 u111 111),(R u7 (R u1 Z101 1) 7)⟩,⟨Z916,(R (R Z4962 u27 27) u91 91),Z916,Z916⟩,⟨Z1808,Z5570,Z1808,Z1808⟩,⟨(R u116 (R Z2715 u100 100) 116),Z6887,(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4150,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1106,(R (R Z5089 u27 27) u91 91),Z1106,Z1106⟩,⟨(R u7 Z1995 7),Z5733,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2875,Z7091,Z2875,Z2875⟩⟩,⟨⟨(R Z519 u27 27),(R Z4742 u76 76),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1232,Z5271,Z1232,Z1232⟩,⟨Z2230,Z5866,Z2230,Z2230⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),Z7366,(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z771,(R (R Z4846 u76 76) u100 100),Z771,Z771⟩,⟨Z1595,(R (R (R Z5444 u27 27) u91 91) u100 100),Z1595,Z1595⟩,⟨(R (R (R Z2503 u110 110) u111 111) u128 128),Z6786,(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128)⟩,⟨Z3566,Z7597,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3642,Z7697,(R u1 Z13 1)⟩,⟨(R u1 Z814 1),(R Z4872 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),(R (R Z5467 u27 27) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6814,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3875,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u28 Z975 28),(R Z5000 u100 100),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1893 u45 45),Z5637,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R Z2769 u125 125),Z6923,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4326 u27 27) u91 91),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1146 7),(R Z5132 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2054,Z5773,Z2054,Z2054⟩,⟨(R u57 Z2941 57),Z7188,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z625 u45 45),(R Z4778 u76 76),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R Z1339 u94 94),(R (R Z5325 u27 27) u91 91),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2255,Z6724,Z2255,Z2255⟩,⟨Z3375,Z7454,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3696,Z7769,(R u65 Z29 65)⟩,⟨Z875,Z4905,Z875,Z875⟩,⟨Z1724,(R (R Z5491 u27 27) u91 91),Z1724,Z1724⟩,⟨(R u116 Z2642 116),Z6838,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z289,(R (R Z4002 u76 76) u100 100),Z289,Z289⟩,⟨(R Z1017 u92 92),Z5020,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1925,(R Z5671 u100 100),Z1925,Z1925⟩,⟨Z2827,Z6978,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z427 65),(R Z4424 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1195,Z5184,Z1195,Z1195⟩,⟨(R u121 Z2112 121),Z5800,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7229,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z679,(R (R (R Z4807 u27 27) u76 76) u91 91),Z679,Z679⟩,⟨(R u28 Z1420 28),Z5378,(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6743,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3449,(R Z7498 u111 111),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3784,Z7798,(R u65 Z65 65)⟩,⟨Z903,Z4949,Z903,Z903⟩,⟨Z1763,(R (R Z5507 u27 27) u91 91),Z1763,Z1763⟩,⟨(R u116 Z2693 116),Z6868,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4048 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1073,(R (R Z5058 u27 27) u91 91),Z1073,Z1073⟩,⟨(R Z1972 u110 110),(R Z5704 u100 100),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2859,Z7049,Z2859,Z2859⟩⟩,⟨⟨Z486,Z4586,Z486,Z486⟩,⟨Z1220,(R (R Z5219 u27 27) u91 91),Z1220,Z1220⟩,⟨(R Z2185 u110 110),Z5849,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3071,Z7267,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z720 7),(R Z4833 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1557,(R (R (R Z5431 u27 27) u91 91) u100 100),Z1557,Z1557⟩,⟨(R Z2423 u45 45),Z6763,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3519,Z7547,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3828,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z940,(R Z4979 u100 100),Z940,Z940⟩,⟨(R Z1816 u100 100),(R Z5588 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2719,Z6892,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4193 u27 27) u91 91),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1115,(R (R Z5093 u27 27) u91 91),Z1115,Z1115⟩,⟨(R u71 Z2010 71),Z5737,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2888,Z7138,Z2888,Z2888⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z4748 u76 76),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨(R u57 Z1242 57),Z5292,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2239,Z5871,Z2239,Z2239⟩,⟨(R (R Z3263 u111 111) u125 125),Z7379,(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨Z780,(R Z4850 u76 76),Z780,Z780⟩,⟨Z1603,(R (R (R Z5449 u27 27) u91 91) u100 100),Z1603,Z1603⟩,⟨Z2507,Z6792,Z2507,Z2507⟩,⟨Z3583,Z7607,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3649,Z7704,(R u1 Z17 1)⟩,⟨(R u65 Z843 65),(R Z4884 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),(R (R Z5471 u27 27) u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2589 116),Z6821,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3883,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z982,Z5006,Z982,Z982⟩,⟨Z1898,(R Z5656 u100 100),Z1898,Z1898⟩,⟨(R u126 Z2803 126),Z6927,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4342 u27 27) u91 91),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1161 71),Z5145,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2064,Z5778,Z2064,Z2064⟩,⟨(R u121 Z2951 121),Z7195,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z631,(R (R Z4787 u76 76) u100 100),Z631,Z631⟩,⟨(R u28 Z1407 28),(R Z5352 u100 100),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2259,Z6730,Z2259,Z2259⟩,⟨Z3385,Z7460,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3753,(R Z7773 u111 111),(R u65 Z33 65)⟩,⟨Z884,Z4921,Z884,Z884⟩,⟨Z1735,(R (R Z5495 u27 27) u91 91),Z1735,Z1735⟩,⟨(R u116 Z2646 116),Z6851,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z294,(R Z4014 u76 76),Z294,Z294⟩,⟨Z1044,Z5036,Z1044,Z1044⟩,⟨(R u46 Z1935 46),(R Z5687 u100 100),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2833,Z7008,Z2833,Z2833⟩⟩,⟨⟨Z436,(R Z4476 u100 100),Z436,Z436⟩,⟨Z1203,Z5198,Z1203,Z1203⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5808,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z3020 57),Z7241,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z699 u94 94),(R (R (R Z4811 u27 27) u76 76) u91 91),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5406,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R (R u109 Z2344 109) u110 110) u111 111) u125 125),Z6748,(R (R (R (R u109 Z2344 109) u110 110) u111 111) u125 125),(R (R (R (R u109 Z2344 109) u110 110) u111 111) u125 125)⟩,⟨Z3473,Z7514,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3801,Z7808,(R u65 Z69 65)⟩,⟨Z908,(R (R Z4953 u27 27) u91 91),Z908,Z908⟩,⟨Z1779,(R Z5531 u100 100),Z1779,Z1779⟩,⟨(R u116 Z2699 116),(R Z6875 u111 111),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4082,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1077,Z5067,Z1077,Z1077⟩,⟨Z1977,Z5711,Z1977,Z1977⟩,⟨Z2864,Z7063,Z2864,Z2864⟩⟩,⟨⟨(R Z490 u76 76),(R Z4733 u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1224,Z5237,Z1224,Z1224⟩,⟨Z2194,Z5854,Z2194,Z2194⟩,⟨(R u126 Z3204 126),Z7278,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4837 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1577,(R (R Z5436 u27 27) u91 91),Z1577,Z1577⟩,⟨(R u46 Z2456 46),Z6771,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3528,(R Z7558 u111 111),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z161,Z3833,Z161,Z161⟩,⟨Z944,Z4985,Z944,Z944⟩,⟨Z1822,(R Z5595 u100 100),Z1822,Z1822⟩,⟨(R (R Z2743 u54 54) u61 61),Z6896,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4254 u27 27) u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1124 u94 94),(R (R Z5098 u27 27) u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2022 71),Z5748,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7147,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u28 Z554 28),(R Z4754 u76 76),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u121 Z1271 121),Z5303,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2243,Z6478,Z2243,Z2243⟩,⟨Z3322,Z7403,Z3322,Z3322⟩⟩,⟨⟨Z788,(R Z4856 u76 76),Z788,Z788⟩,⟨(R u28 Z1611 28),(R (R (R Z5453 u27 27) u91 91) u100 100),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u121 Z2535 121),Z6797,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3593,Z7623,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3658,Z7708,(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R Z4888 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1700 65),(R (R Z5476 u27 27) u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2602 116),Z6828,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3927 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 Z1000 116),Z5010,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1903,(R Z5661 u100 100),Z1903,Z1903⟩,⟨(R u126 Z2812 126),Z6939,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4350 u27 27) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1169 71),Z5160,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2076,Z5782,Z2076,Z2076⟩,⟨(R u121 Z2956 121),Z7204,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4796 u76 76),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u28 Z1411 28),(R Z5361 u100 100),(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨Z2269,Z6734,Z2269,Z2269⟩,⟨Z3422,Z7467,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,(R Z7779 u111 111),(R u1 Z37 1)⟩,⟨Z891,(R (R Z4937 u27 27) u91 91),Z891,Z891⟩,⟨Z1755,(R (R Z5499 u27 27) u91 91),Z1755,Z1755⟩,⟨Z2651,Z6857,Z2651,Z2651⟩⟩,⟨⟨Z298,(R Z4030 u76 76),Z298,Z298⟩,⟨Z1053,Z5040,Z1053,Z1053⟩,⟨Z1953,(R Z5691 u100 100),Z1953,Z1953⟩,⟨Z2849,Z7018,Z2849,Z2849⟩⟩,⟨⟨Z456,(R Z4500 u100 100),Z456,Z456⟩,⟨Z1207,(R (R (R Z5210 u27 27) u91 91) u100 100),Z1207,Z1207⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5840,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z3032 57),Z7258,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4823 u76 76),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1487,(R (R Z5421 u27 27) u91 91),Z1487,Z1487⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6752,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3495,Z7532,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z88,Z3809,(R Z7820 u111 111),Z88⟩,⟨Z912,(R (R Z4957 u27 27) u91 91),Z912,Z912⟩,⟨Z1791,Z5545,Z1791,Z1791⟩,⟨(R u116 Z2707 116),(R Z6882 u111 111),(R u116 Z2707 116),(R u116 Z2707 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4114,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5078,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),Z5715,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2869,Z7075,Z2869,Z2869⟩⟩,⟨⟨Z500,(R Z4738 u76 76),Z500,Z500⟩,⟨Z1228,(R Z5251 u100 100),Z1228,Z1228⟩,⟨Z2210,Z5861,Z2210,Z2210⟩,⟨(R (R Z3232 u61 61) u64 64),Z7299,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4842 u76 76) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1583,(R (R Z5440 u27 27) u91 91),Z1583,Z1583⟩,⟨(R u46 Z2469 46),Z6780,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3546,Z7582,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z165,Z3859,Z165,Z165⟩,⟨Z966,Z4989,Z966,Z966⟩,⟨Z1829,Z5610,Z1829,Z1829⟩,⟨Z2751,Z6903,Z2751,Z2751⟩⟩,⟨⟨(R u7 Z341 7),Z4274,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1129,Z5108,Z1129,Z1129⟩,⟨Z2038,Z5756,Z2038,Z2038⟩,⟨(R u116 Z2911 116),Z7154,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u28 Z560 28),(R Z4761 u76 76),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1288,(R (R Z5316 u27 27) u91 91),Z1288,Z1288⟩,⟨Z2247,Z6715,Z2247,Z2247⟩,⟨Z3337,Z7425,Z3337,Z3337⟩⟩,⟨⟨Z800,(R Z4862 u76 76),Z800,Z800⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5458 u27 27) u91 91),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2544 121),Z6802,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3609,Z7652,Z3609,Z3609⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3619,Z7667,(R u1 Z6 1)⟩,⟨(R Z809 u76 76),(R Z4869 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5463 u27 27) u91 91),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2556,Z6811,Z2556,Z2556⟩⟩,⟨⟨(R Z190 u100 100),Z3864,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z971,(R Z4997 u100 100),Z971,Z971⟩,⟨(R Z1842 u52 52),Z5634,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2761,Z6912,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4321 u27 27) u91 91) u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1141 7),(R Z5127 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2049,Z5770,Z2049,Z2049⟩,⟨(R u116 Z2923 116),Z7179,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z568,(R Z4771 u76 76),Z568,Z568⟩,⟨Z1322,(R (R Z5322 u27 27) u91 91),Z1322,Z1322⟩,⟨Z2252,Z6720,Z2252,Z2252⟩,⟨Z3357,Z7440,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3689,Z7717,(R u65 Z26 65)⟩,⟨Z864,(R Z4899 u76 76),Z864,Z864⟩,⟨Z1712,(R (R Z5488 u27 27) u91 91),Z1712,Z1712⟩,⟨(R Z2635 u52 52),Z6834,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z270,(R Z3986 u76 76),Z270,Z270⟩,⟨(R u116 Z1009 116),Z5017,(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨(R u109 Z1914 109),(R Z5668 u100 100),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2821,Z6975,Z2821,Z2821⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4362 u27 27) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1177,Z5179,Z1177,Z1177⟩,⟨(R Z2082 u100 100),Z5787,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7223,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z657,(R (R (R Z4803 u27 27) u76 76) u91 91),Z657,Z657⟩,⟨(R u28 (R Z1416 u27 27) 28),Z5370,(R u28 (R Z1416 u27 27) 28),(R u28 (R Z1416 u27 27) 28)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6740,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3437,Z7490,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3780,Z7790,(R u65 Z62 65)⟩,⟨Z899,Z4946,Z899,Z899⟩,⟨(R Z1760 u100 100),(R (R Z5504 u27 27) u91 91),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2658,Z6864,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z312 7),(R Z4042 u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1067,Z5052,Z1067,Z1067⟩,⟨Z1966,(R Z5699 u100 100),Z1966,Z1966⟩,⟨Z2855,Z7045,Z2855,Z2855⟩⟩,⟨⟨Z483,Z4566,Z483,Z483⟩,⟨Z1215,(R (R Z5216 u27 27) u91 91),Z1215,Z1215⟩,⟨Z2171,Z5846,Z2171,Z2171⟩,⟨(R u121 Z3056 121),Z7264,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4829 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1499 u125 125),(R (R Z5428 u27 27) u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2407,Z6758,Z2407,Z2407⟩,⟨Z3505,Z7541,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3825,Z7829,(R u71 (R u65 Z115 65) 71)⟩,⟨Z917,(R (R Z4963 u27 27) u91 91),Z917,Z917⟩,⟨(R Z1813 u100 100),Z5579,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 (R Z2716 u100 100) 116),Z6888,(R u116 (R Z2716 u100 100) 116),(R u116 (R Z2716 u100 100) 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4172,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1108,(R (R (R Z5090 u27 27) u91 91) u100 100),Z1108,Z1108⟩,⟨(R u7 Z1996 7),Z5734,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2876,Z7111,Z2876,Z2876⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4745 u76 76),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1233,Z5274,Z1233,Z1233⟩,⟨(R Z2236 u111 111),Z5867,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7367 u111 111),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z774,(R (R Z4847 u76 76) u100 100),Z774,Z774⟩,⟨(R Z1600 u91 91),(R (R (R Z5445 u27 27) u91 91) u100 100),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R (R Z2504 u110 110) u111 111) u128 128),Z6788,(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128)⟩,⟨Z3568,Z7601,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3644,Z7698,(R u1 Z14 1)⟩,⟨(R u1 Z817 1),(R Z4874 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1666 1),(R (R Z5468 u27 27) u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6817,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3880,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z976,Z5002,Z976,Z976⟩,⟨Z1894,Z5641,Z1894,Z1894⟩,⟨(R Z2770 u125 125),Z6924,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4328 u27 27) u91 91),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1148 7),Z5138,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2055,Z5775,Z2055,Z2055⟩,⟨(R u57 Z2946 57),Z7191,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z626,(R Z4781 u76 76),Z626,Z626⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5326 u27 27) u91 91),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2256,Z6725,Z2256,Z2256⟩,⟨Z3378,Z7455,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3713,Z7770,(R u65 Z30 65)⟩,⟨Z877,(R (R Z4906 u27 27) u91 91),Z877,Z877⟩,⟨Z1726,(R (R Z5492 u27 27) u91 91),Z1726,Z1726⟩,⟨(R u116 Z2643 116),Z6848,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z291,(R (R Z4004 u76 76) u100 100),Z291,Z291⟩,⟨Z1023,Z5022,Z1023,Z1023⟩,⟨(R u46 Z1926 46),(R Z5673 u100 100),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2828,Z6987,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z428 65),Z4430,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1197,Z5187,Z1197,Z1197⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5802,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7233,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z680,(R (R (R Z4808 u27 27) u76 76) u91 91),Z680,Z680⟩,⟨Z1447,Z5379,Z1447,Z1447⟩,⟨(R (R Z2294 u76 76) u100 100),Z6744,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3469,Z7507,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3786,Z7799,(R u65 Z66 65)⟩,⟨Z904,Z4950,Z904,Z904⟩,⟨(R Z1764 u100 100),(R (R Z5508 u27 27) u91 91),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2694 116),Z6869,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4058,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1074,Z5059,Z1074,Z1074⟩,⟨(R Z1974 u110 110),(R Z5705 u100 100),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2860,Z7059,Z2860,Z2860⟩⟩,⟨⟨(R Z487 u76 76),Z4594,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1221,(R (R Z5220 u27 27) u91 91),Z1221,Z1221⟩,⟨(R Z2187 u110 110),Z5850,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7268,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4834 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1563,(R (R Z5432 u27 27) u91 91),Z1563,Z1563⟩,⟨(R Z2425 u45 45),Z6764,(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3524,Z7548,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z141,Z3829,Z141,Z141⟩,⟨(R Z941 u27 27),Z4980,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1817,(R Z5591 u100 100),Z1817,Z1817⟩,⟨Z2735,Z6893,Z2735,Z2735⟩⟩,⟨⟨Z334,(R (R Z4194 u27 27) u91 91),Z334,Z334⟩,⟨Z1118,(R (R Z5095 u27 27) u91 91),Z1118,Z1118⟩,⟨(R u71 Z2013 71),Z5738,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7144,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u28 Z549 28),(R Z4749 u76 76),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u57 Z1244 57),Z5295,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2240 u111 111),Z5872,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3318,Z7398,Z3318,Z3318⟩⟩,⟨⟨Z783,(R Z4852 u76 76),Z783,Z783⟩,⟨(R Z1604 u91 91),(R (R (R Z5450 u27 27) u91 91) u100 100),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u57 Z2509 57),Z6793,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3585,Z7608,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,Z7705,(R u1 Z18 1)⟩,⟨(R u65 Z845 65),(R Z4885 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),(R (R Z5472 u27 27) u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2590 116),Z6823,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3884,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 Z984 28),Z5007,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u109 Z1899 109),(R Z5658 u100 100),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u126 Z2806 126),Z6934,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4344 u27 27) u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1163 71),Z5148,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2070,Z5779,Z2070,Z2070⟩,⟨(R u121 Z2952 121),Z7197,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u109 Z632 109),(R Z4789 u76 76),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u28 Z1408 28),(R Z5353 u100 100),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2260,Z6731,Z2260,Z2260⟩,⟨Z3386,Z7461,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3754,Z7775,(R u65 Z34 65)⟩,⟨Z885,(R (R Z4922 u27 27) u91 91),Z885,Z885⟩,⟨Z1743,(R (R Z5496 u27 27) u91 91),Z1743,Z1743⟩,⟨(R u116 Z2647 116),Z6852,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z295,(R Z4022 u76 76),Z295,Z295⟩,⟨Z1046,Z5037,Z1046,Z1046⟩,⟨Z1937,(R Z5688 u100 100),Z1937,Z1937⟩,⟨Z2836,Z7011,Z2836,Z2836⟩⟩,⟨⟨Z440,(R Z4478 u100 100),Z440,Z440⟩,⟨Z1204,Z5201,Z1204,Z1204⟩,⟨(R u121 Z2123 121),Z5810,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3021 57),Z7243,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R (R Z4812 u27 27) u76 76) u91 91),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5418 u27 27) u91 91),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R (R u109 Z2345 109) u110 110) u111 111) u125 125),Z6749,(R (R (R (R u109 Z2345 109) u110 110) u111 111) u125 125),(R (R (R (R u109 Z2345 109) u110 110) u111 111) u125 125)⟩,⟨Z3489,Z7515,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3803,(R Z7809 u111 111),(R u65 Z70 65)⟩,⟨Z909,(R (R (R Z4954 u27 27) u91 91) u100 100),Z909,Z909⟩,⟨Z1787,Z5532,Z1787,Z1787⟩,⟨(R u116 Z2701 116),Z6877,(R u116 Z2701 116),(R u116 Z2701 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4094,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1079,Z5069,Z1079,Z1079⟩,⟨(R u7 Z1981 7),Z5712,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2865,Z7071,Z2865,Z2865⟩⟩,⟨⟨Z491,(R Z4734 u76 76),Z491,Z491⟩,⟨Z1225,Z5240,Z1225,Z1225⟩,⟨Z2196,Z5855,Z2196,Z2196⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z7286,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4838 u76 76) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1578 u27 27),(R (R Z5437 u27 27) u91 91),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u46 Z2458 46),Z6774,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3530,Z7567,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z162,Z3835,Z162,Z162⟩,⟨Z947,Z4986,Z947,Z947⟩,⟨Z1823,(R Z5596 u100 100),Z1823,Z1823⟩,⟨(R (R Z2744 u54 54) u61 61),Z6897,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4256 u27 27) u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1126 u94 94),(R (R Z5099 u27 27) u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2024 u111 111),Z5750,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u116 Z2905 116),Z7148,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z555,(R (R Z4756 u76 76) u100 100),Z555,Z555⟩,⟨(R u121 Z1279 121),(R (R Z5313 u27 27) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2244,Z6674,Z2244,Z2244⟩,⟨Z3326,Z7406,Z3326,Z3326⟩⟩,⟨⟨Z794,(R Z4857 u76 76),Z794,Z794⟩,⟨(R u28 Z1612 28),(R (R Z5454 u27 27) u91 91),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u121 Z2538 121),Z6798,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3594,Z7635,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,(R Z7709 u111 111),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),(R Z4892 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1701 65),(R (R Z5477 u27 27) u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2611,Z6830,Z2611,Z2611⟩⟩,⟨⟨Z247,(R Z3974 u76 76),Z247,Z247⟩,⟨Z1002,Z5011,Z1002,Z1002⟩,⟨(R u109 Z1905 109),(R Z5663 u100 100),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u126 Z2813 126),Z6941,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4351 u27 27) u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1171 71),Z5172,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2077 u100 100),Z5783,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u121 Z2957 121),Z7207,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z646,(R (R (R Z4799 u27 27) u76 76) u91 91),Z646,Z646⟩,⟨(R u28 Z1412 28),Z5363,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2271,Z6735,Z2271,Z2271⟩,⟨Z3425,Z7469,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,Z7781,(R u1 Z38 1)⟩,⟨Z892,(R Z4940 u100 100),Z892,Z892⟩,⟨Z1756,(R (R Z5500 u27 27) u91 91),Z1756,Z1756⟩,⟨Z2652,Z6858,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z304 7),(R Z4032 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1054,Z5041,Z1054,Z1054⟩,⟨Z1954,(R Z5692 u100 100),Z1954,Z1954⟩,⟨Z2850,Z7027,Z2850,Z2850⟩⟩,⟨⟨Z459,(R Z4506 u100 100),Z459,Z459⟩,⟨Z1209,(R (R Z5211 u27 27) u91 91),Z1209,Z1209⟩,⟨(R u46 Z2154 46),Z5841,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z3045 121),Z7259,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z705,(R Z4824 u76 76),Z705,Z705⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5422 u27 27) u91 91),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6753,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3498,Z7534,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3818,Z7822,(R u7 (R u1 Z89 1) 7)⟩,⟨Z913,(R (R Z4959 u27 27) u91 91),Z913,Z913⟩,⟨Z1802,Z5548,Z1802,Z1802⟩,⟨(R u116 Z2710 116),Z6884,(R u116 Z2710 116),(R u116 Z2710 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4126,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5082,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z5716,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2872,Z7077,Z2872,Z2872⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4739 u76 76) u100 100),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1229,Z5258,Z1229,Z1229⟩,⟨Z2217,Z5862,Z2217,Z2217⟩,⟨(R (R Z3233 u61 61) u64 64),Z7300,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4843 u76 76) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1588,(R (R Z5441 u27 27) u91 91),Z1588,Z1588⟩,⟨(R Z2479 u64 64),Z6782,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3547,Z7583,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z166,Z3860,Z166,Z166⟩,⟨(R Z967 u91 91),Z4990,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1831,Z5611,Z1831,Z1831⟩,⟨Z2752,Z6905,Z2752,Z2752⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4317 u27 27) u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1132 7),Z5109,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2041,Z5757,Z2041,Z2041⟩,⟨Z2914,Z7158,Z2914,Z2914⟩⟩,⟨⟨(R u28 Z562 28),(R Z4762 u76 76),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u28 Z1290 28),(R (R Z5317 u27 27) u91 91),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2248,Z6716,Z2248,Z2248⟩,⟨Z3351,Z7426,Z3351,Z3351⟩⟩,⟨⟨Z804,(R Z4864 u76 76),Z804,Z804⟩,⟨Z1640,(R (R Z5459 u27 27) u91 91),Z1640,Z1640⟩,⟨(R u121 Z2547 121),(R Z6803 u111 111),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3610,Z7656,Z3610,Z3610⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3620,Z7668,(R u1 Z7 1)⟩,⟨(R Z810 u76 76),(R Z4870 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R Z5464 u27 27) u91 91),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2560,Z6812,Z2560,Z2560⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3866,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u28 Z972 28),(R Z4998 u100 100),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z1844 u52 52),Z5635,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2766 u125 125),Z6913,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4322 u27 27) u91 91) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1143 7),(R Z5128 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2052,Z5771,Z2052,Z2052⟩,⟨(R Z2928 u128 128),Z7181,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z599,(R (R Z4772 u76 76) u100 100),Z599,Z599⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5323 u27 27) u91 91),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2253,Z6722,Z2253,Z2253⟩,⟨Z3359,(R Z7441 u111 111),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3690,Z7723,(R u65 Z27 65)⟩,⟨Z871,(R Z4901 u76 76),Z871,Z871⟩,⟨Z1715,(R (R Z5489 u27 27) u91 91),Z1715,Z1715⟩,⟨(R Z2637 u52 52),Z6835,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z287,(R (R (R Z3990 u27 27) u76 76) u91 91),Z287,Z287⟩,⟨(R u116 Z1012 116),Z5018,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z1920,(R Z5669 u100 100),Z1920,Z1920⟩,⟨Z2825,Z6976,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4364 u27 27) u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1182,Z5181,Z1182,Z1182⟩,⟨(R u57 Z2086 57),Z5788,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7226,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z663,(R (R (R Z4804 u27 27) u76 76) u91 91),Z663,Z663⟩,⟨(R u28 (R Z1417 u27 27) 28),Z5375,(R u28 (R Z1417 u27 27) 28),(R u28 (R Z1417 u27 27) 28)⟩,⟨(R Z2291 u76 76),Z6741,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3443,Z7496,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3782,(R Z7791 u111 111),(R u65 Z63 65)⟩,⟨Z901,Z4947,Z901,Z901⟩,⟨(R Z1761 u100 100),(R (R Z5505 u27 27) u91 91),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2659,Z6865,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z314 7),(R Z4044 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1070,Z5053,Z1070,Z1070⟩,⟨Z1969,(R Z5701 u100 100),Z1969,Z1969⟩,⟨Z2856,Z7046,Z2856,Z2856⟩⟩,⟨⟨Z484,Z4574,Z484,Z484⟩,⟨Z1217,(R (R Z5217 u27 27) u91 91),Z1217,Z1217⟩,⟨Z2177,Z5847,Z2177,Z2177⟩,⟨(R u121 Z3058 121),Z7265,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4831 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1553,(R (R Z5429 u27 27) u91 91),Z1553,Z1553⟩,⟨Z2408,Z6759,Z2408,Z2408⟩,⟨Z3506,Z7542,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3826,(R Z7834 u111 111),(R u71 (R u65 Z125 65) 71)⟩,⟨Z924,(R (R Z4964 u27 27) u91 91),Z924,Z924⟩,⟨(R Z1814 u100 100),Z5582,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 (R Z2717 u100 100) 116),Z6889,(R u116 (R Z2717 u100 100) 116),(R u116 (R Z2717 u100 100) 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4176,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1109,(R (R Z5091 u27 27) u91 91),Z1109,Z1109⟩,⟨(R u7 Z1997 7),Z5735,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2877,Z7120,Z2877,Z2877⟩⟩,⟨⟨(R Z541 u76 76),(R Z4746 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1234,Z5275,Z1234,Z1234⟩,⟨(R Z2237 u111 111),Z5868,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),Z7369,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z777,(R (R Z4848 u76 76) u100 100),Z777,Z777⟩,⟨(R Z1601 u91 91),(R (R (R Z5447 u27 27) u91 91) u100 100),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R (R Z2505 u111 111) u128 128),Z6789,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3570,Z7604,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3645,Z7701,(R u1 Z15 1)⟩,⟨(R u1 Z823 1),(R Z4875 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1672 1),(R (R Z5469 u27 27) u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6818,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3881,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z978 28),Z5003,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1895 u45 45),Z5643,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R Z2771 u125 125),Z6925,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4330 u27 27) u91 91),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1149 7),Z5141,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2058,Z5776,Z2058,Z2058⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7193,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z628,(R Z4782 u76 76),Z628,Z628⟩,⟨(R u28 Z1405 28),(R Z5340 u100 100),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2257,Z6726,Z2257,Z2257⟩,⟨Z3382,Z7456,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,Z7771,(R u65 Z31 65)⟩,⟨Z879,Z4910,Z879,Z879⟩,⟨Z1728,(R (R Z5493 u27 27) u91 91),Z1728,Z1728⟩,⟨(R u116 Z2644 116),Z6849,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z292,(R Z4006 u76 76),Z292,Z292⟩,⟨Z1027,Z5025,Z1027,Z1027⟩,⟨Z1928,(R Z5676 u100 100),Z1928,Z1928⟩,⟨Z2829,Z6988,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z430 65),(R Z4472 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1198,Z5191,Z1198,Z1198⟩,⟨(R u121 Z2117 121),Z5804,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3018,Z7234,Z3018,Z3018⟩⟩,⟨⟨Z683,(R (R (R Z4809 u27 27) u76 76) u91 91),Z683,Z683⟩,⟨Z1461,Z5381,Z1461,Z1461⟩,⟨(R u109 Z2339 109),(R Z6745 u111 111),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3471,Z7508,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3787,(R Z7800 u111 111),(R u65 Z67 65)⟩,⟨Z905,Z4951,Z905,Z905⟩,⟨Z1765,Z5511,Z1765,Z1765⟩,⟨(R u116 Z2696 116),Z6870,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4062 u27 27) u91 91),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1075,Z5062,Z1075,Z1075⟩,⟨(R Z1975 u110 110),(R Z5706 u100 100),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2862,Z7060,Z2862,Z2862⟩⟩,⟨⟨(R Z488 u76 76),Z4666,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1222,(R (R Z5221 u27 27) u91 91),Z1222,Z1222⟩,⟨(R Z2188 u110 110),Z5851,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u116 Z3105 116),Z7273,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4835 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1568,(R (R Z5433 u27 27) u91 91),Z1568,Z1568⟩,⟨Z2426,Z6766,Z2426,Z2426⟩,⟨Z3525,(R Z7549 u111 111),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z156,Z3830,Z156,Z156⟩,⟨(R Z942 u27 27),Z4981,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1819,(R Z5593 u100 100),Z1819,Z1819⟩,⟨(R (R Z2740 u54 54) u61 61),Z6894,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4195 u27 27) u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1121,(R (R Z5096 u27 27) u91 91),Z1121,Z1121⟩,⟨(R u71 Z2016 71),Z5740,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7145,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z551,(R Z4750 u76 76),Z551,Z551⟩,⟨(R u121 Z1268 121),Z5296,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2241 u111 111),Z6030,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3319,Z7400,Z3319,Z3319⟩⟩,⟨⟨Z784,(R Z4853 u76 76),Z784,Z784⟩,⟨(R Z1605 u91 91),(R (R (R Z5451 u27 27) u91 91) u100 100),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u57 Z2512 57),Z6794,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3589,Z7613,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3653,Z7706,(R u65 Z19 65)⟩,⟨(R u65 Z847 65),(R Z4886 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1695 65),(R (R Z5474 u27 27) u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2598 116),Z6824,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3885,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z987 28),Z5008,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1900,(R Z5659 u100 100),Z1900,Z1900⟩,⟨(R u126 Z2807 126),Z6937,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z386,(R (R Z4346 u27 27) u91 91),Z386,Z386⟩,⟨(R u71 Z1165 71),Z5151,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2071,Z5780,Z2071,Z2071⟩,⟨(R u121 Z2953 121),Z7198,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u109 Z635 109),(R Z4792 u76 76),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u28 Z1409 28),(R Z5356 u100 100),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2261,Z6732,Z2261,Z2261⟩,⟨Z3388,Z7463,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z35,Z3756,Z7777,Z35⟩,⟨Z887,Z4927,Z887,Z887⟩,⟨Z1744,(R (R Z5497 u27 27) u91 91),Z1744,Z1744⟩,⟨(R u116 Z2648 116),Z6855,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z296,(R Z4026 u76 76),Z296,Z296⟩,⟨Z1049,Z5038,Z1049,Z1049⟩,⟨(R u46 Z1942 46),(R Z5689 u100 100),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2843,Z7012,Z2843,Z2843⟩⟩,⟨⟨Z452,(R Z4486 u100 100),Z452,Z452⟩,⟨Z1205,(R (R Z5208 u27 27) u91 91),Z1205,Z1205⟩,⟨(R u121 Z2125 121),Z5838,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3029 57),Z7244,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4814 u76 76) u100 100),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1484,(R (R (R Z5419 u27 27) u91 91) u100 100),Z1484,Z1484⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z6750,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨Z3491,Z7517,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3805,Z7814,(R u65 Z71 65)⟩,⟨Z910,(R (R Z4955 u27 27) u91 91),Z910,Z910⟩,⟨Z1788,Z5535,Z1788,Z1788⟩,⟨(R u116 Z2703 116),(R Z6878 u111 111),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4098,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1082,(R (R Z5073 u27 27) u91 91),Z1082,Z1082⟩,⟨(R u7 Z1984 7),Z5713,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2866,Z7073,Z2866,Z2866⟩⟩,⟨⟨(R Z492 u76 76),(R Z4735 u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1226,Z5243,Z1226,Z1226⟩,⟨Z2198,Z5856,Z2198,Z2198⟩,⟨Z3211,Z7289,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4839 u76 76) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1581,(R (R Z5438 u27 27) u91 91),Z1581,Z1581⟩,⟨Z2459,Z6778,Z2459,Z2459⟩,⟨Z3534,Z7580,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z163,Z3854,Z163,Z163⟩,⟨Z950,Z4987,Z950,Z950⟩,⟨Z1825,Z5598,Z1825,Z1825⟩,⟨Z2746,(R Z6898 u111 111),Z2746,Z2746⟩⟩,⟨⟨(R u7 Z339 7),(R Z4266 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1127 u94 94),(R (R Z5100 u27 27) u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2030,Z5754,Z2030,Z2030⟩,⟨Z2907,(R Z7149 u111 111),Z2907,Z2907⟩⟩,⟨⟨(R u28 Z556 28),(R Z4757 u76 76),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u121 Z1280 121),(R (R Z5314 u27 27) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2245,Z6713,Z2245,Z2245⟩,⟨Z3328,(R Z7408 u111 111),Z3328,Z3328⟩⟩,⟨⟨Z798,(R Z4859 u76 76),Z798,Z798⟩,⟨Z1614,(R (R Z5455 u27 27) u91 91),Z1614,Z1614⟩,⟨(R u121 Z2541 121),Z6799,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3596,Z7636,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3663,Z7711,(R u65 Z23 65)⟩,⟨(R u65 Z854 65),(R Z4894 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1703 65),(R (R Z5478 u27 27) u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,Z6831,Z2613,Z2613⟩⟩,⟨⟨Z267,(R Z3976 u76 76),Z267,Z267⟩,⟨(R u116 Z1003 116),Z5014,(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨(R u109 Z1908 109),(R Z5665 u100 100),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u126 Z2815 126),Z6954,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4354 u27 27) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1172 71),Z5174,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2078 u100 100),Z5784,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z2961 121),Z7210,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z652,(R (R (R Z4800 u27 27) u76 76) u91 91),Z652,Z652⟩,⟨(R u28 Z1413 28),Z5366,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2274,Z6736,Z2274,Z2274⟩,⟨Z3427,Z7470,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3775,Z7783,(R u1 Z39 1)⟩,⟨Z894,Z4941,Z894,Z894⟩,⟨Z1757,(R (R Z5501 u27 27) u91 91),Z1757,Z1757⟩,⟨Z2655,Z6859,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z305 7),(R Z4034 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1056,Z5045,Z1056,Z1056⟩,⟨Z1956,(R Z5695 u100 100),Z1956,Z1956⟩,⟨Z2852,Z7033,Z2852,Z2852⟩⟩,⟨⟨Z472,(R Z4508 u100 100),Z472,Z472⟩,⟨Z1210,(R (R Z5212 u27 27) u91 91),Z1210,Z1210⟩,⟨(R Z2160 u58 58),Z5842,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3046 121),Z7260,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4826 u76 76) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5424 u27 27) u91 91),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6755,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3500,Z7535,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3822,Z7823,(R u7 (R u1 Z99 1) 7)⟩,⟨Z914,(R (R Z4960 u27 27) u91 91),Z914,Z914⟩,⟨Z1803,Z5549,Z1803,Z1803⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6885,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4130 u27 27) u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5087,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),Z5718,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2873,Z7087,Z2873,Z2873⟩⟩,⟨⟨Z515,(R Z4740 u76 76),Z515,Z515⟩,⟨Z1230,Z5263,Z1230,Z1230⟩,⟨Z2223,Z5863,Z2223,Z2223⟩,⟨(R (R Z3234 u61 61) u64 64),Z7302,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z758,(R (R Z4844 u76 76) u100 100),Z758,Z758⟩,⟨Z1589,(R (R Z5442 u27 27) u91 91),Z1589,Z1589⟩,⟨Z2498,Z6784,Z2498,Z2498⟩,⟨Z3550,Z7584,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z179,Z3861,Z179,Z179⟩,⟨(R Z968 u91 91),(R Z4991 u100 100),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1833,Z5613,Z1833,Z1833⟩,⟨Z2755,Z6906,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4318 u27 27) u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1135 7),Z5117,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2042,Z5759,Z2042,Z2042⟩,⟨(R u116 Z2916 116),Z7163,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u28 Z563 28),(R Z4766 u76 76),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1291 28),(R (R Z5318 u27 27) u91 91),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2249,Z6717,Z2249,Z2249⟩,⟨Z3352,Z7435,Z3352,Z3352⟩⟩,⟨⟨(R Z805 u76 76),(R Z4865 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1653 u92 92) u94 94),(R (R Z5460 u27 27) u91 91),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R u121 Z2548 121),Z6806,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3611,Z7659,Z3611,Z3611⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39944 ok39944)
