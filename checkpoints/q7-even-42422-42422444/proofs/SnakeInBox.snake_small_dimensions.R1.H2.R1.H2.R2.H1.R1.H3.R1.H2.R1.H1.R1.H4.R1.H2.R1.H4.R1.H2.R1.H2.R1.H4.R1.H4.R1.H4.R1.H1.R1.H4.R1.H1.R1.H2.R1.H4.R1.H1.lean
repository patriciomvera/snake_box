import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s28978 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150548916650155622428) (lf 57349) (lf 57349)) (node (lf 128654404575394) (lf 1035947768579670106) (lf 128654404575394) (lf 128654404575394)) (node (lf 1495239061920104460) (lf 1103496269726875696) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 811091) (lf 828753597881057318) (lf 811091) (lf 811091))) (node (node (lf 139275) (lf 9150485879449511854132) (lf 139275) (lf 139275)) (node (lf 9002857885867424759956) (lf 1103512759717183496) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330671253) (lf 134705073340504) (lf 121510330671253) (lf 121510330671253)) (lf 8523735135)) (node (node (lf 3825475605) (lf 1053942376819408950) (lf 3825475605) (lf 3825475605)) (node (lf 1564859) (lf 1130493676490096662) (lf 1564859) (lf 1564859)) (node (lf 12913153249393756520526) (lf 5682263784414951669772) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3309867)) (node (node (lf 1843361) (lf 9150593979034708475980) (lf 1843361) (lf 1843361)) (node (lf 98531217821735768226848774) (lf 1103478676735262756) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454243941) (lf 7674728321559367811092) (lf 62129454243941) (lf 62129454243941)) (lf 3178857))) (node (node (node (lf 1597587) (lf 7822230229749414133804) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 1035953267077333092) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 1130525564609478712) (lf 5436465227) (lf 5436465227)) (node (lf 1859795) (lf 855785090176237624) (lf 1859795) (lf 1859795))) (node (node (lf 1204243) (lf 1008905281033994292) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 1103486371706159116) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951382) (lf 7305577260705321746440) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3285391)) (node (node (lf 10404224881745549475850) (lf 981886981804605498) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1597507) (lf 137998776336406) (lf 1597507) (lf 1597507)) (node (lf 123709958095056) (lf 675616915825278988) (lf 123709958095056) (lf 123709958095056)) (lf 3522869)) (node (node (lf 10773348927598900822020) (lf 9150548947436481200212) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 48933703852103) (lf 1103512761596231716) (lf 48933703852103) (lf 48933703852103)) (node (lf 1630363545429098570) (lf 6789140491931134230550) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3539315))) (node (node (node (lf 10000375941) (lf 954857686519414828) (lf 10000375941) (lf 10000375941)) (node (lf 7449468967) (lf 1103458883646619656) (lf 7449468967) (lf 7449468967)) (node (lf 101553901283135817486237712) (lf 1130514570298343492) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7986798647) (lf 891820484265033796) (lf 7986798647) (lf 7986798647))) (node (node (lf 5704491029) (lf 8264979114614571089974) (lf 5704491029) (lf 5704491029)) (node (lf 16711622837) (lf 1130485979774369812) (lf 16711622837) (lf 16711622837)) (node (lf 8120901717) (lf 6789140484234552836104) (lf 8120901717) (lf 8120901717)) (lf 3326221)) (node (node (lf 18143888187405) (lf 954873080621727816) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042054213) (lf 137999044771866) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772442787) (lf 7010591487311040937996) (lf 15772442787) (lf 15772442787)) (lf 3260743)) (node (node (lf 12282290339) (lf 9150621005030519259220) (lf 12282290339) (lf 12282290339)) (node (lf 114912455614661) (lf 1103503965637296166) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676941) (lf 828746999737548826) (lf 15906676941) (lf 15906676941)) (lf 136347495825419))) (node (node (node (lf 352267) (lf 1035922480751755308) (lf 352267) (lf 352267)) (node (lf 12148170899) (lf 1103483072902791176) (lf 12148170899) (lf 12148170899)) (node (lf 14698586323) (lf 1103496271471706186) (lf 14698586323) (lf 14698586323)) (lf 136905708437688)) (node (node (lf 5838921751) (lf 8486484158687564480566) (lf 5838921751) (lf 5838921751)) (node (lf 12685107381) (lf 1130511268542185492) (lf 12685107381) (lf 12685107381)) (node (lf 15101305051) (lf 8781478916191355863048) (lf 15101305051) (lf 15101305051)) (lf 3178785)) (node (node (lf 1319067) (lf 9150611991234194735176) (lf 1319067) (lf 1319067)) (node (lf 125907571875973) (lf 1130512368859136032) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029942616135) (lf 738671708655091732) (lf 61029942616135) (lf 61029942616135)) (lf 3539285)) (node (node (lf 96768164659336) (lf 1026938370301657174) (lf 96768164659336) (lf 96768164659336)) (node (lf 99740291179273090748661770) (lf 1130517867088445482) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1958122) (lf 792723701350400036) (lf 1958122) (lf 1958122)) (lf 8633895967397272535068)))) (node (node (node (node (lf 286727) (lf 8486529180390187106332) (lf 286727) (lf 286727)) (node (lf 1417261) (lf 1117012562409291866) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 134701986414640) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023669) (lf 828755795830571050) (lf 2023669) (lf 2023669))) (node (node (lf 647215) (lf 8412670159695316156468) (lf 647215) (lf 647215)) (node (lf 34638441930791) (lf 1130485979237498892) (lf 34638441930791) (lf 34638441930791)) (node (lf 9003002017000365523092) (lf 138004682096728) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 14093884494345342271550)) (node (node (lf 5973155861) (lf 9150485882748046737466) (lf 5973155861) (lf 5973155861)) (node (lf 12819308721) (lf 1103478675795738646) (lf 12819308721) (lf 12819308721)) (node (lf 15101321435) (lf 6272559594774731063308) (lf 15101321435) (lf 15101321435)) (lf 3522861)) (node (node (lf 2885984291) (lf 1035940071998275660) (lf 2885984291) (lf 2885984291)) (node (lf 127008023060679) (lf 1130507971080994852) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454243913) (lf 909808494495481876) (lf 62129454243913) (lf 62129454243913)) (lf 3342697))) (node (node (node (lf 872488965) (lf 8633895976193365557292) (lf 872488965) (lf 872488965)) (node (lf 8707655931444491223180) (lf 1117018059967430756) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5302214727) (lf 1130534360702631992) (lf 5302214727) (lf 5302214727)) (node (lf 2040053) (lf 891813888269008952) (lf 2040053) (lf 2040053))) (node (node (lf 10134659219) (lf 9150611980239078457396) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 1103490769752735756) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348821) (lf 6051207670890045292552) (lf 53332287348821) (lf 53332287348821)) (lf 3449251)) (node (node (lf 10537361555) (lf 1035930176393625658) (lf 10537361555) (lf 10537361555)) (node (lf 13356277955) (lf 1130534358420930582) (lf 13356277955) (lf 13356277955)) (node (lf 123709823778976) (lf 6789140486433576091660) (lf 123709823778976) (lf 123709823778976)) (lf 3391803)) (node (node (lf 125905692565667) (lf 981901275455766612) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166964745) (lf 1103483074916057126) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407546245291) (lf 7453250300183650320406) (lf 131407546245291) (lf 131407546245291)) (lf 3449251))) (node (node (node (lf 13221666949) (lf 8265105209906579554348) (lf 13221666949) (lf 13221666949)) (node (lf 11216124826914795126800) (lf 1130485978969063432) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123709085556937) (lf 134703328591940) (lf 123709085556937) (lf 123709085556937)) (node (lf 16712130743) (lf 107759119564868) (lf 16712130743) (lf 16712130743))) (node (node (lf 117110136283283) (lf 9150422830154240180278) (lf 117110136283283) (lf 117110136283283)) (node (lf 1414164371814629418) (lf 1103472078591655956) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1794139) (lf 747672310840082440) (lf 1794139) (lf 1794139)) (lf 3260687)) (node (node (lf 88521223397525) (lf 963880278936961096) (lf 88521223397525) (lf 88521223397525)) (node (lf 97926681115941660810297348) (lf 1103472079396962336) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1603338648727339076) (lf 882782499758440460) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3195211)) (node (node (lf 11879637157) (lf 1053958869493825620) (lf 11879637157) (lf 11879637157)) (node (lf 114362699792580) (lf 1103512761730449446) (lf 114362699792580) (lf 114362699792580)) (node (lf 1957999) (lf 6789149504627947126816) (lf 1957999) (lf 1957999)) (lf 7379472334386467536924))) (node (node (node (lf 42333143932933) (lf 1116987273641852972) (lf 42333143932933) (lf 42333143932933)) (node (lf 12550824099) (lf 1103489669972656136) (lf 12550824099) (lf 12550824099)) (node (lf 14430134467) (lf 1130525565817438282) (lf 14430134467) (lf 14430134467)) (lf 2056411)) (node (node (lf 117659959222418) (lf 8634085132875273601078) (lf 117659959222418) (lf 117659959222418)) (node (lf 1548461) (lf 1103496267847827476) (lf 1548461) (lf 1548461)) (node (lf 15101305045) (lf 882780299661443080) (lf 15101305045) (lf 15101305045)) (lf 3293473)) (node (node (lf 1269911) (lf 9150620998433449492552) (lf 1269911) (lf 1269911)) (node (lf 125908377182341) (lf 1130517866417356832) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029808136231) (lf 6789167512429386874900) (lf 61029808136231) (lf 61029808136231)) (lf 3359067)) (node (node (lf 1400875) (lf 1035945569556414550) (lf 1400875) (lf 1400875)) (node (lf 129206375243971) (lf 134701583761450) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129856913489) (lf 8191264186018032074788) (lf 62129856913489) (lf 62129856913489)) (lf 7379535384781250838556)))) (node (node (node (node (lf 286739) (lf 1035913683719208988) (lf 286739) (lf 286739)) (node (lf 26941055082509) (lf 1026943867859796064) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 1130507972423172152) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007219) (lf 7453340383171314171946) (lf 2007219) (lf 2007219))) (node (node (lf 3288473613) (lf 8043744285419708792884) (lf 3288473613) (lf 3288473613)) (node (lf 93694038668630720082395158) (lf 1130493675819008012) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 52232775720983) (lf 134706147213416) (lf 52232775720983) (lf 52232775720983)) (lf 991345)) (node (node (lf 5973155849) (lf 9150503897146556252218) (lf 5973155849) (lf 5973155849)) (node (lf 12685090977) (lf 1130507970141470742) (lf 12685090977) (lf 12685090977)) (node (lf 1843297) (lf 7231790286609372577804) (lf 1843297) (lf 1843297)) (lf 3260721)) (node (node (lf 12013838499) (lf 112158642667596) (lf 12013838499) (lf 12013838499)) (node (lf 1035945575462789314) (lf 1130512369127571492) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 66527500738633) (lf 81370840498196) (lf 66527500738633) (lf 66527500738633)) (lf 3457387))) (node (node (node (lf 2483134469) (lf 8043618180232095678508) (lf 2483134469) (lf 2483134469)) (node (lf 3288719403) (lf 9150639029324633423974) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 1103496270666399806) (lf 7449731143) (lf 7449731143)) (node (lf 8523817079) (lf 936849883469054008) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403111059) (lf 9150620987438333214772) (lf 10403111059) (lf 10403111059)) (node (lf 66524279136309) (lf 1103496267310956556) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510288983) (lf 7010438362724686807048) (lf 6510288983) (lf 6510288983)) (lf 3227913)) (node (node (lf 120407060603027) (lf 1053944575842664506) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161600707) (lf 1130496975293464602) (lf 14161600707) (lf 14161600707)) (node (lf 15504023779) (lf 738667311682322444) (lf 15504023779) (lf 15504023779)) (lf 3350935)) (node (node (lf 12148056197) (lf 9150593983432754987092) (lf 12148056197) (lf 12148056197)) (node (lf 44535120437257) (lf 1103489671985922086) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224444023324234498250) (lf 828744800714293270) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3416479))) (node (node (node (lf 319495) (lf 8412697176895033917484) (lf 319495) (lf 319495)) (node (lf 1450157) (lf 1103472077786349576) (lf 1450157) (lf 1450157)) (node (lf 15034097864) (lf 1103496271203270726) (lf 15034097864) (lf 15034097864)) (node (lf 2039929) (lf 114356189331536) (lf 2039929) (lf 2039929))) (node (node (lf 117110136283269) (lf 9150503894947532996662) (lf 117110136283269) (lf 117110136283269)) (node (lf 103916399583387) (lf 1130496974890811412) (lf 103916399583387) (lf 103916399583387)) (node (lf 1558297154224275482) (lf 7305676339897124077576) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3293463)) (node (node (lf 103914654638229) (lf 9150566955237920948296) (lf 103914654638229) (lf 103914654638229)) (node (lf 125907571876035) (lf 1130496975696117792) (lf 125907571876035) (lf 125907571876035)) (node (lf 125909316706469) (lf 6789077440436839301140) (lf 125909316706469) (lf 125909316706469)) (lf 3211601)) (node (node (lf 11879637129) (lf 8412697199984778100822) (lf 11879637129) (lf 11879637129)) (node (lf 114362699776136) (lf 1130504672948715562) (lf 114362699776136) (lf 114362699776136)) (node (lf 69826438324327) (lf 87967910264864) (lf 69826438324327) (lf 69826438324327)) (lf 9150359765465805717532))) (node (node (node (lf 81000834017446539126980612) (lf 8633895980591412068404) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1387139475112869924) (lf 1130514566271811592) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1744981) (lf 134704133767248) (lf 1744981) (lf 1744981)) (lf 2056381)) (node (node (lf 5972877333) (lf 1026920778115612726) (lf 5972877333) (lf 5972877333)) (node (lf 12684992669) (lf 134700107366420) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 891787499989942280) (lf 14832803997) (lf 14832803997)) (lf 3211559)) (node (node (lf 1826967) (lf 1053952272424058952) (lf 1826967) (lf 1826967)) (node (lf 8412670170696942895236) (lf 1130525562998865952) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143297191) (lf 792714904183635988) (lf 131407143297191) (lf 131407143297191)) (lf 3318163)) (node (node (lf 58827831861283) (lf 117656200806486) (lf 58827831861283) (lf 58827831861283)) (node (lf 128657491853515) (lf 1130504673351368752) (lf 128657491853515) (lf 128657491853515)) (node (lf 7584161873) (lf 6789194543922755797030) (lf 7584161873) (lf 7584161873)) (lf 837755301054070812)))) (node (node (node (node (lf 1204357) (lf 1053928083168247836) (lf 1204357) (lf 1204357)) (node (lf 97318390292645) (lf 123153758945376) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707800064226900869260) (lf 1130514569493037112) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023603) (lf 828759094365454384) (lf 2023603) (lf 2023603))) (node (node (lf 5435957257) (lf 8265123228703135580212) (lf 5435957257) (lf 5435957257)) (node (lf 93696104730989123407757334) (lf 1130496974353940492) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511405016791359471638) (lf 5682263782215928414216) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3195139)) (node (node (lf 1269787) (lf 9150548933142830039098) (lf 1269787) (lf 1269787)) (node (lf 104466222612640) (lf 1130514567211335702) (lf 104466222612640) (lf 104466222612640)) (node (lf 6510338081) (lf 666609716570521612) (lf 6510338081) (lf 6510338081)) (lf 3391797)) (node (node (lf 15235113123) (lf 8412679184486756958292) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453701) (lf 134701180977188) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282196226605860044872) (lf 6051252714582900473878) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3482023))) (node (node (node (lf 9463472261) (lf 7822320301741961707564) (lf 9463472261) (lf 9463472261)) (node (lf 3154468903) (lf 1117021358502314090) (lf 3154468903) (lf 3154468903)) (node (lf 62127843418185) (lf 134702925938750) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523800679) (lf 1071957873766629432) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161240211) (lf 98964503134260) (lf 14161240211) (lf 14161240211)) (node (lf 12416639157) (lf 134699570495500) (lf 12416639157) (lf 12416639157)) (node (lf 66526963769429) (lf 6051252706886319079432) (lf 66526963769429) (lf 66526963769429)) (lf 3195149)) (node (node (lf 1286173) (lf 9150503904843137646664) (lf 1286173) (lf 1286173)) (node (lf 8338874188302428700867) (lf 1130511268944838682) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772475619) (lf 6789194529629104635916) (lf 15772475619) (lf 15772475619)) (lf 3227973)) (node (node (lf 1368103) (lf 9150611997831264501844) (lf 1368103) (lf 1368103)) (node (lf 57730333810761) (lf 1130514568285077542) (lf 57730333810761) (lf 57730333810761)) (node (lf 9224444022773874507946) (lf 6789122479731647971354) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 1053944574500093959))) (node (node (node (lf 13490004101) (lf 9150611975841031946284) (lf 13490004101) (lf 13490004101)) (node (lf 3959873587) (lf 1103475376321282056) (lf 3959873587) (lf 3959873587)) (node (lf 6107619411) (lf 134703462809670) (lf 6107619411) (lf 6107619411)) (lf 66527500640313)) (node (node (lf 954862087049461892) (lf 9150548930943806783542) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9224227824150620029082) (lf 1130504671472320532) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610245001371) (lf 7010591485112017682440) (lf 122610245001371) (lf 122610245001371)) (lf 3195163)) (node (node (lf 8117414157133615939732) (lf 1008916276150272072) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125907840344261) (lf 1130504672277626912) (lf 125907840344261) (lf 125907840344261)) (node (lf 1099004218327990436) (lf 8781343814799604269076) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3391829)) (node (node (lf 12416491657) (lf 8412724221582542372950) (lf 12416491657) (lf 12416491657)) (node (lf 58829979623499) (lf 1103490771766001706) (lf 58829979623499) (lf 58829979623499)) (node (lf 110621361578709332299202606) (lf 765702103586127908) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 810733703289798684))) (node (node (node (lf 112160656171140) (lf 8633913994989921583156) (lf 112160656171140) (lf 112160656171140)) (node (lf 1387139475112755220) (lf 137997836812296) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1531272257522515988) (lf 134704133898320) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 1941725)) (node (node (lf 3825393673) (lf 1035927977370370102) (lf 3825393673) (lf 3825393673)) (node (lf 1432213954964701230) (lf 1130488178931875862) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 69825498701915) (lf 936823496263729160) (lf 69825498701915) (lf 69825498701915)) (lf 3326247)) (node (node (lf 6509830173) (lf 954875278705459276) (lf 6509830173) (lf 6509830173)) (node (lf 56630687899719) (lf 1103473179177041956) (lf 56630687899719) (lf 56630687899719)) (node (lf 1071983720075411622) (lf 828743701202665492) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3424613)) (node (node (lf 90068884532267569981440010) (lf 1008926171754922074) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921925) (lf 1103490772168654896) (lf 44535388921925) (lf 44535388921925)) (node (lf 13577312605488242360368) (lf 7453313359374526644262) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 8412670146501176623132))))) (node (node (node (node (node (lf 155653) (lf 8486484144393913319452) (lf 155653) (lf 155653)) (node (lf 128655344107691) (lf 1035947769519194202) (lf 128655344107691) (lf 128655344107691)) (node (lf 1495237412451287052) (lf 1130517867491098672) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 811059) (lf 8781478932684030279718) (lf 811059) (lf 811059))) (node (node (lf 139271) (lf 918833287546896436) (lf 139271) (lf 139271)) (node (lf 9002857884217955877012) (lf 1130534357481406472) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653364932) (lf 138003608223832) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 8523735103)) (node (node (lf 5972959253) (lf 1116992771199991862) (lf 5972959253) (lf 5972959253)) (node (lf 1564855) (lf 1103473178237517846) (lf 1564855) (lf 1564855)) (node (lf 12913288357932669026382) (lf 5903624713299868942348) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3440941)) (node (node (lf 15100813469) (lf 8486529206778466173004) (lf 15100813469) (lf 15100813469)) (node (lf 98531217821735768159698950) (lf 1130500274499485732) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500755045) (lf 882786897804951572) (lf 66527500755045) (lf 66527500755045)) (lf 3211625))) (node (node (node (lf 1597603) (lf 810742498443296812) (lf 1597603) (lf 1597603)) (node (lf 130304007577765) (lf 1053967664647323748) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465223) (lf 134702523285560) (lf 5436465223) (lf 5436465223)) (node (lf 1859763) (lf 855785091249979448) (lf 1859763) (lf 1859763))) (node (node (lf 1543675923) (lf 8486529193584326639668) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 1130507969470382092) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108003719927611542) (lf 666607517547266056) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3293443)) (node (node (lf 10404368996933625331722) (lf 1008908579568877626) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 4765294659) (lf 1130525562327777302) (lf 4765294659) (lf 4765294659)) (node (lf 123709958095008) (lf 6789095450437302304780) (lf 123709958095008) (lf 123709958095008)) (lf 3359031)) (node (node (lf 11611185315) (lf 963886876946251860) (lf 11611185315) (lf 11611185315)) (node (lf 57729796874311) (lf 1130534359360454692) (lf 57729796874311) (lf 57729796874311)) (node (lf 1630363545429098538) (lf 738672808166719510) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3252619))) (node (node (node (lf 11074117765) (lf 9150539918246993887276) (lf 11074117765) (lf 11074117765)) (node (lf 7449600047) (lf 1130480481410842632) (lf 7449600047) (lf 7449600047)) (node (lf 101553901350691461298487312) (lf 1103496271069052996) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7986667575) (lf 891820485338775620) (lf 7986667575) (lf 7986667575))) (node (node (lf 5704687637) (lf 8486340043499488362550) (lf 5704687637) (lf 5704687637)) (node (lf 16711622837) (lf 1130488178797658132) (lf 16711622837) (lf 16711622837)) (node (lf 6510288969) (lf 738665111585325064) (lf 6510288969) (lf 6510288969)) (lf 3162383)) (node (node (lf 1279039888305635348) (lf 8043744296414825070664) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 55531042086981) (lf 1130525562596212762) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 7674674273965792755724) (lf 1876069) (lf 1876069)) (lf 3293511)) (node (node (lf 15503515811) (lf 1035944470984310868) (lf 15503515811) (lf 15503515811)) (node (lf 110514274869385) (lf 1130525563401519142) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676909) (lf 828747000811290650) (lf 15906676909) (lf 15906676909)) (lf 8456634379))) (node (node (node (lf 614411) (lf 1053936878321745964) (lf 614411) (lf 614411)) (node (lf 12550856883) (lf 1130504670667014152) (lf 12550856883) (lf 12550856883)) (node (lf 14295916739) (lf 1130517869235929162) (lf 14295916739) (lf 14295916739)) (lf 136905708437688)) (node (node (lf 10256777044238822162438) (lf 8634058111277509328950) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12685107373) (lf 1103490770289606676) (lf 12685107373) (lf 12685107373)) (node (lf 14832853205) (lf 855758701897170952) (lf 14832853205) (lf 14832853205)) (lf 3211553)) (node (node (lf 1319063) (lf 1026930674659786824) (lf 1319063) (lf 1319063)) (node (lf 125908377247941) (lf 1103492970118201376) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029942616103) (lf 6789149498030877360148) (lf 61029942616103) (lf 61029942616103)) (lf 3359063)) (node (node (lf 101166211170440) (lf 9150611998930776129622) (lf 101166211170440) (lf 101166211170440)) (node (lf 99740291233317385855918090) (lf 134701583630378) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1958118) (lf 828752497295687716) (lf 1958118) (lf 1958118)) (lf 819740901605031964)))) (node (node (node (node (lf 548871) (lf 1026906484464451612) (lf 548871) (lf 548871)) (node (lf 26941055131685) (lf 119855224062042) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 138000521297968) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056437) (lf 8191183124523274141738) (lf 2056437) (lf 2056437))) (node (node (lf 9961593105863934033926) (lf 954862084565925940) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 34638441930775) (lf 1130488178260787212) (lf 34638441930775) (lf 34638441930775)) (node (lf 1098999269653250196) (lf 134705073422430) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 1040505)) (node (node (lf 3825475593) (lf 8043699252721969889338) (lf 3825475593) (lf 3825475593)) (node (lf 12819308705) (lf 1130500273559961622) (lf 12819308705) (lf 12819308705)) (node (lf 15101321431) (lf 6493920523659648335884) (lf 15101321431) (lf 15101321431)) (lf 3178801)) (node (node (lf 2886000675) (lf 9150621000632472748108) (lf 2886000675) (lf 2886000675)) (node (lf 127008023044291) (lf 1103489671851704356) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500755017) (lf 8191264177221939052564) (lf 66527500755017) (lf 66527500755017)) (lf 3359083))) (node (node (node (lf 1409359877) (lf 819749697698054188) (lf 1409359877) (lf 1409359877)) (node (lf 8707709976289488486540) (lf 125352782200932) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6375989323) (lf 1130511271360757822) (lf 6375989323) (lf 6375989323)) (node (lf 2007269) (lf 8781541992974418231352) (lf 2007269) (lf 2007269))) (node (node (lf 10403094675) (lf 1026919679543509044) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 1130512367516958732) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882133) (lf 6272568599774962565128) (lf 66526426882133) (lf 66526426882133)) (lf 3514795)) (node (node (lf 12550643867) (lf 1035930177333149754) (lf 12550643867) (lf 12550643867)) (node (lf 13624713411) (lf 1130491477735243802) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 7010501415318493364236) (lf 6913040483) (lf 6913040483)) (lf 3473723)) (node (node (lf 125906229436579) (lf 8412724220483030745172) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729259986953) (lf 1130504672680280102) (lf 57729259986953) (lf 57729259986953)) (node (lf 130307900137643) (lf 765694405930991638) (lf 130307900137643) (lf 130307900137643)) (lf 3539321))) (node (node (node (lf 13221798021) (lf 8412679162496524402732) (lf 13221798021) (lf 13221798021)) (node (lf 11216124826914795126800) (lf 1130488177992351752) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123159329734856) (lf 1103512763743715396) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577781975) (lf 936857580050448454) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516339626117) (lf 837769594705231926) (lf 99516339626117) (lf 99516339626117)) (node (lf 1414164371814629402) (lf 1130493676355878932) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 52232909840411) (lf 8781397851398063046664) (lf 52232909840411) (lf 52232909840411)) (lf 3293455)) (node (node (lf 88521223397517) (lf 9150548940839411433544) (lf 88521223397517) (lf 88521223397517)) (node (lf 97926681115943860034904068) (lf 1130493677161185312) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1603338648727339044) (lf 891789697939456012) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3260747)) (node (node (lf 12416508069) (lf 1117009263874408532) (lf 12416508069) (lf 12416508069)) (node (lf 936859236700815496) (lf 1130534359494672422) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129856929895) (lf 7010591498306157215776) (lf 62129856929895) (lf 62129856929895)) (lf 7822194192156302082076))) (node (node (node (lf 42334217805837) (lf 94566456623148) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550824083) (lf 1103490769484300296) (lf 12550824083) (lf 12550824083)) (node (lf 14430134419) (lf 134703731245130) (lf 14430134419) (lf 14430134419)) (lf 2056379)) (node (node (lf 2214780949) (lf 1008906379606097974) (lf 2214780949) (lf 2214780949)) (node (lf 1548445) (lf 1130517865612050452) (lf 1548445) (lf 1548445)) (node (lf 15101305037) (lf 882780300735184904) (lf 15101305037) (lf 15101305037)) (lf 3195173)) (node (node (lf 1564827) (lf 1035937873914544200) (lf 1564827) (lf 1564827)) (node (lf 8412670172896167502018) (lf 134700912541728) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407143526599) (lf 765693306419363860) (lf 131407143526599) (lf 131407143526599)) (lf 3391835)) (node (node (lf 32438747504683) (lf 9150621006130030886998) (lf 32438747504683) (lf 32438747504683)) (node (lf 129207314784459) (lf 138000118644778) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129856913457) (lf 90166933520420) (lf 62129856913457) (lf 62129856913457)) (lf 7527109337371195686940)))) (node (node (node (node (lf 548883) (lf 9150620974244193681436) (lf 548883) (lf 548883)) (node (lf 1351106279510458404) (lf 9150612004428334268512) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 121509793800333) (lf 1103489673193881656) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056439) (lf 8781541985277836836906) (lf 2056439) (lf 2056439))) (node (node (lf 5435957261) (lf 8265105214304626065460) (lf 5435957261) (lf 5435957261)) (node (lf 93696104730989123407855654) (lf 1103473177566429196) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106488855) (lf 138004682096744) (lf 48934106488855) (lf 48934106488855)) (lf 991329)) (node (node (lf 10330573028833030750228) (lf 918836587021303866) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 12685025441) (lf 1103489670912180246) (lf 12685025441) (lf 12685025441)) (node (lf 53332690018385) (lf 7305577262904345001996) (lf 53332690018385) (lf 53332690018385)) (lf 3309873)) (node (node (lf 15235063971) (lf 1117004866230616140) (lf 15235063971) (lf 15235063971)) (node (lf 126458200129735) (lf 1103492970386636836) (lf 126458200129735) (lf 126458200129735)) (node (lf 66528037642313) (lf 1071938082557329428) (lf 66528037642313) (lf 66528037642313)) (lf 3285391))) (node (node (node (lf 4630618117) (lf 8633913990591875072044) (lf 4630618117) (lf 4630618117)) (node (lf 3288719399) (lf 1117019159479058534) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 1130517868430622782) (lf 7449862223) (lf 7449862223)) (node (lf 8121147495) (lf 8781587028970692018232) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013723795) (lf 9150639001836842729524) (lf 12013723795) (lf 12013723795)) (node (lf 8120639543) (lf 1130517865075179532) (lf 8120639543) (lf 8120639543)) (node (lf 66526426882121) (lf 675614716802023432) (lf 66526426882121) (lf 66526426882121)) (lf 3293449)) (node (node (lf 120409073885339) (lf 1116994970223247418) (lf 120409073885339) (lf 120409073885339)) (node (lf 15235342531) (lf 1130500273828397082) (lf 15235342531) (lf 15235342531)) (node (lf 15772459235) (lf 6789149493632830849036) (lf 15772459235) (lf 15772459235)) (lf 3547567)) (node (node (lf 15369412773) (lf 1008922873220038740) (lf 15369412773) (lf 15369412773)) (node (lf 57730333745221) (lf 1130511269750145062) (lf 57730333745221) (lf 57730333745221)) (node (lf 9224444023324234498218) (lf 828744801788035094) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3359103))) (node (node (node (lf 581639) (lf 8634058105779951190060) (lf 581639) (lf 581639)) (node (lf 1466419) (lf 1130493675550572552) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 1130517868967493702) (lf 1728595) (lf 1728595)) (node (lf 8121147497) (lf 122052770775128) (lf 8121147497) (lf 8121147497))) (node (node (lf 810733704834072708) (lf 9150539923744552026166) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015911276715) (lf 1103478675661520916) (lf 105015911276715) (lf 105015911276715)) (node (lf 1558297154224209946) (lf 765686709349597192) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3408153)) (node (node (lf 121506840682645) (lf 981894678385999944) (lf 121506840682645) (lf 121506840682645)) (node (lf 117111747289283) (lf 1103478676466827296) (lf 117111747289283) (lf 117111747289283)) (node (lf 130307497435301) (lf 675621313871790100) (lf 130307497435301) (lf 130307497435301)) (lf 3244369)) (node (node (lf 12416508041) (lf 8634058128869695373398) (lf 12416508041) (lf 12416508041)) (node (lf 1663051) (lf 1130507971483648042) (lf 1663051) (lf 1663051)) (node (lf 69826438324303) (lf 6789149506826970382372) (lf 69826438324303) (lf 69826438324303)) (lf 8412526031313100505116))) (node (node (node (lf 112710479093893) (lf 819754095744565300) (lf 112710479093893) (lf 112710479093893)) (node (lf 1387139475112869908) (lf 1103496267042521096) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 48933972369477) (lf 138002668650576) (lf 48933972369477) (lf 48933972369477)) (lf 2007277)) (node (node (lf 2214780937) (lf 9150611981338590085174) (lf 2214780937) (lf 2214780937)) (node (lf 1564735) (lf 137998642249748) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 8781541966586139164680) (lf 14832738461) (lf 14832738461)) (lf 3227943)) (node (node (lf 1827007) (lf 1117002666804641864) (lf 1827007) (lf 1827007)) (node (lf 8412670172895966150788) (lf 134700912672800) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805189808295) (lf 8781442893991406600212) (lf 135805189808295) (lf 135805189808295)) (lf 3514795)) (node (node (lf 90067113590792198824411146) (lf 1117010363788755030) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1053962173263995074) (lf 1130507971886301232) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 7584161841) (lf 7010591501604692099110) (lf 7584161841) (lf 7584161841)) (lf 7527172387765978988572)))) (node (node (node (node (lf 1335429) (lf 1116978477548830748) (lf 1335429) (lf 1335429)) (node (lf 97318390292621) (lf 1117015861346893920) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132620) (lf 1103496270263746616) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056419) (lf 828759095439196208) (lf 2056419) (lf 2056419))) (node (node (lf 3288604689) (lf 981883682330198068) (lf 3288604689) (lf 3288604689)) (node (lf 105015777091751) (lf 1103478675124649996) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804653068487) (lf 5903624711100845686792) (lf 135804653068487) (lf 135804653068487)) (lf 3219847)) (node (node (lf 32437539397651) (lf 963872583295090746) (lf 32437539397651) (lf 32437539397651)) (node (lf 104466222547104) (lf 1103496267982045206) (lf 104466222547104) (lf 104466222547104)) (node (lf 53332287299617) (lf 8191020978444014092300) (lf 53332287299617) (lf 53332287299617)) (lf 3424565)) (node (node (lf 1351717) (lf 8486466160781729382484) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 1130525563267301412) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282196226605860028488) (lf 6789122477532624715798) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3359091))) (node (node (node (lf 10000343173) (lf 9150485875051465343020) (lf 10000343173) (lf 10000343173)) (node (lf 4228243499) (lf 128651317084266) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192781) (lf 138001460822078) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523800663) (lf 8781650079365475319864) (lf 8523800663) (lf 8523800663))) (node (node (lf 7748434236364146507923) (lf 1116991672091082804) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515703) (lf 1103512759985618956) (lf 1515703) (lf 1515703)) (node (lf 6510288981) (lf 6789122469836043321352) (lf 6510288981) (lf 6510288981)) (lf 3244301)) (node (node (lf 18143888236565) (lf 8265096218100487585864) (lf 18143888236565) (lf 18143888236565)) (node (lf 1613893) (lf 1130512368456482842) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 7010555458514021908492) (lf 15504007363) (lf 15504007363)) (lf 3162439)) (node (node (lf 10846928735012479320070) (lf 1026937271729553492) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933703852041) (lf 1103496269055787046) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726117) (lf 6789149501329412243482) (lf 15906726117) (lf 15906726117)) (lf 1053944574500093963))) (node (node (node (lf 13422895236) (lf 8634112148975479734316) (lf 13422895236) (lf 13422895236)) (node (lf 12282405043) (lf 1130496974085505032) (lf 12282405043) (lf 12282405043)) (node (lf 6107586627) (lf 138001997692998) (lf 6107586627) (lf 6107586627)) (lf 13872496543862660726840)) (node (node (lf 7822230220957683957892) (lf 963870384271835190) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9224227824150619963546) (lf 1103486372243030036) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029675210) (lf 7305739390291907379208) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3277083)) (node (node (lf 8117414157133615939724) (lf 8486529204579442917448) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 112713432342661) (lf 1130507970812559392) (lf 112713432342661) (lf 112713432342661)) (node (lf 9003074083391570215076) (lf 6789122476433113088020) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424597)) (node (node (lf 12416589961) (lf 1008923971792142422) (lf 12416589961) (lf 12416589961)) (node (lf 58829979639883) (lf 1130512369530224682) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040935654) (lf 7010555471708161441828) (lf 16040935654) (lf 16040935654)) (lf 7379517370382741323804))) (node (node (node (lf 112161729912964) (lf 837768494254080052) (lf 112161729912964) (lf 112161729912964)) (node (lf 99517816152213) (lf 1130525561388253192) (lf 99517816152213) (lf 99517816152213)) (node (lf 1531270608053633044) (lf 138002668781648) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 1941693)) (node (node (lf 5972877321) (lf 1035927978309894198) (lf 5972877321) (lf 5972877321)) (node (lf 1432213954964668462) (lf 1103469879702585366) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 69825498701911) (lf 74773770731528) (lf 69825498701911) (lf 69825498701911)) (lf 3162411)) (node (node (lf 1297089471455658000) (lf 9150539935839179931724) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 98530627489893313900199942) (lf 1130494776941264932) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108012517094375590) (lf 8191183112428646236180) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3457381)) (node (node (lf 129205167038635) (lf 8486529214475047567450) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388921869) (lf 1130512369932877872) (lf 44535388921869) (lf 44535388921869)) (node (lf 974947) (lf 7674674288259443916838) (lf 974947) (lf 974947)) (lf 954848890426392604))))) (node (node (node (node (node (lf 286725) (lf 981870489130188828) (lf 286725) (lf 286725)) (node (lf 1053944578930204834) (lf 1053962167089184858) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 114912724082885) (lf 134701986283568) (lf 114912724082885) (lf 114912724082885)) (node (lf 679987) (lf 792726998811541546) (lf 679987) (lf 679987))) (node (node (lf 385041) (lf 9150503893848021368884) (lf 385041) (lf 385041)) (node (lf 9002857885867424645268) (lf 1130484879725854732) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269653364884) (lf 16442523736) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 8523604031)) (node (node (lf 3825377289) (lf 100064014762038) (lf 3825377289) (lf 3825377289)) (node (lf 12819341497) (lf 1130494776001740822) (lf 12819341497) (lf 12819341497)) (node (lf 12913288357382577635406) (lf 6051198665889813790732) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3457325)) (node (node (lf 1335331) (lf 1026932872743518284) (lf 1335331) (lf 1335331)) (node (lf 118210990497987) (lf 1103483074781839396) (lf 118210990497987) (lf 118210990497987)) (node (lf 57731273498697) (lf 891794095985967124) (lf 57731273498697) (lf 57731273498697)) (lf 3228009))) (node (node (node (lf 106663500726404) (lf 9150395803058917769260) (lf 106663500726404) (lf 106663500726404)) (node (lf 6936768500368374268044) (lf 9150639028225121796196) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6376005711) (lf 138001058168888) (lf 6376005711) (lf 6376005711)) (node (lf 1728691) (lf 882806689014251576) (lf 1728691) (lf 1728691))) (node (node (lf 1812111379) (lf 8634103146174271488052) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925142) (lf 1103489670241091596) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553853078) (lf 5682272789415183171592) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3318163)) (node (node (lf 10404369013426366930954) (lf 8634103149472806371386) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 5033730115) (lf 134700241584150) (lf 5033730115) (lf 5033730115)) (node (lf 1013431976714698912) (lf 6789122472035066576908) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3408183)) (node (node (lf 12148056227) (lf 8265123246295321624660) (lf 12148056227) (lf 12148056227)) (node (lf 44535120453641) (lf 1130496976098770982) (lf 44535120453641) (lf 44535120453641)) (node (lf 1630363545428901930) (lf 6789149499130388987926) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3375481))) (node (node (node (lf 13221601413) (lf 954857687458938924) (lf 13221601413) (lf 13221601413)) (node (lf 1450033) (lf 1103463281693196296) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298454544) (lf 134703328460868) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16712130791) (lf 936856480538820676) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801187861) (lf 8633913996089433210934) (lf 46732801187861) (lf 46732801187861)) (node (lf 2039993) (lf 1103469879568367636) (lf 2039993) (lf 2039993)) (node (lf 8120967257) (lf 6789149491433807593480) (lf 8120967257) (lf 8120967257)) (lf 3211535)) (node (node (lf 1279038238836817932) (lf 8265105225299742343240) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 97926090784102505085681668) (lf 137999044902938) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731139264581) (lf 828739304229896204) (lf 57731139264581) (lf 57731139264581)) (lf 3342663)) (node (node (lf 15503646887) (lf 1053958868554301524) (lf 15503646887) (lf 15503646887)) (node (lf 114912455614601) (lf 134701315325990) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906480301) (lf 6789140497428692369440) (lf 15906480301) (lf 15906480301)) (lf 136347898544139))) (node (node (node (lf 1155085) (lf 9150638997438796218412) (lf 1155085) (lf 1155085)) (node (lf 12282388643) (lf 1103486371437723656) (lf 12282388643) (lf 12282388643)) (node (lf 14295916691) (lf 134703731114058) (lf 14295916691) (lf 14295916691)) (lf 16712106168)) (node (node (lf 118209782145171) (lf 981884781841825846) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685107357) (lf 1130512368053829652) (lf 12685107357) (lf 12685107357)) (node (lf 14832853197) (lf 7305793433487435923464) (lf 14832853197) (lf 14832853197)) (lf 3244321)) (node (node (lf 1564833) (lf 8634112164368642523208) (lf 1564833) (lf 1564833)) (node (lf 117111747289221) (lf 1130514567882424352) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731273252903) (lf 747678907909849108) (lf 57731273252903) (lf 57731273252903)) (lf 3408215)) (node (node (lf 101166882275464) (lf 1026938371241181270) (lf 101166882275464) (lf 101166882275464)) (node (lf 99740291233317385788735498) (lf 138000118513706) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040935654) (lf 828752498369429540) (lf 16040935654) (lf 16040935654)) (lf 9150404801462079504412)))) (node (node (node (node (lf 286731) (lf 9150611967044938924060) (lf 286731) (lf 286731)) (node (lf 26941055131661) (lf 1117012562812010586) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323589) (lf 1103512762401538096) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007267) (lf 828755796904312874) (lf 2007267) (lf 2007267))) (node (node (lf 1140957193) (lf 9150539922645040398388) (lf 1140957193) (lf 1140957193)) (node (lf 31339772698647) (lf 1130491476795719692) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 138003608305758) (lf 1761367) (lf 1761367)) (lf 1040497)) (node (node (lf 5972959241) (lf 8486421110491804434490) (lf 5972959241) (lf 5972959241)) (node (lf 12819243169) (lf 1103483073842315286) (lf 12819243169) (lf 12819243169)) (node (lf 14967070935) (lf 6789068428839538032652) (lf 14967070935) (lf 14967070935)) (lf 3211569)) (node (node (lf 11208532131) (lf 9150639015030982262860) (lf 11208532131) (lf 11208532131)) (node (lf 117661167575234) (lf 1130511269615927332) (lf 117661167575234) (lf 117661167575234)) (node (lf 66528037642341) (lf 936830092259754004) (lf 66528037642341) (lf 66528037642341)) (lf 3391851))) (node (node (node (lf 2483101701) (lf 9150404810258172526636) (lf 2483101701) (lf 2483101701)) (node (lf 8707709974640019669132) (lf 1117018060370149476) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449731147) (lf 1130512370872401982) (lf 7449731147) (lf 7449731147)) (node (lf 2007253) (lf 8191264197013148352568) (lf 2007253) (lf 2007253))) (node (node (lf 12013707411) (lf 8634112153373526245428) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 1103492968776024076) (lf 1515577) (lf 1515577)) (node (lf 5973401685) (lf 6493929528659879837704) (lf 5973401685) (lf 5973401685)) (lf 3178761)) (node (node (lf 14698127515) (lf 1053944574903140410) (lf 14698127515) (lf 14698127515)) (node (lf 14161584323) (lf 1130493676758532122) (lf 14161584323) (lf 14161584323)) (node (lf 7181475939) (lf 7453223273088327909388) (lf 7181475939) (lf 7181475939)) (lf 3244351)) (node (node (lf 12148121765) (lf 8486511196778003169364) (lf 12148121765) (lf 12148121765)) (node (lf 48933703852101) (lf 1103486373450989606) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407411765419) (lf 7305703369191469744150) (lf 131407411765419) (lf 131407411765419)) (lf 3187075))) (node (node (node (lf 73735) (lf 9150548925446248644652) (lf 73735) (lf 73735)) (node (lf 1369155862660497424) (lf 1103469878763061256) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 14027423944) (lf 1130534361507938372) (lf 14027423944) (lf 14027423944)) (node (lf 16577781943) (lf 936857581124190278) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108525670533) (lf 8043699250522946633782) (lf 117108525670533) (lf 117108525670533)) (node (lf 1414162721943142426) (lf 1103473178103300116) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 50033349713947) (lf 6494019600652427411464) (lf 50033349713947) (lf 50033349713947)) (lf 3227927)) (node (node (lf 86322065875085) (lf 963880279876485192) (lf 86322065875085) (lf 86322065875085)) (node (lf 112713432342723) (lf 1103473178908606496) (lf 112713432342723) (lf 112713432342723)) (node (lf 1603336999258325028) (lf 76972793987084) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457357)) (node (node (lf 11208532105) (lf 116556689178708) (lf 11208532105) (lf 11208532105)) (node (lf 110514207752328) (lf 1103478677137915946) (lf 110514207752328) (lf 110514207752328)) (node (lf 69826572574827) (lf 828750298272432160) (lf 69826572574827) (lf 69826572574827)) (lf 7895981168451274506268))) (node (node (node (lf 80999653353768227677749252) (lf 1116987274044571692) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1482805) (lf 1130512367248523272) (lf 1482805) (lf 1482805)) (node (lf 14698569923) (lf 138002266128458) (lf 14698569923) (lf 14698569923)) (lf 2056429)) (node (node (lf 1543675913) (lf 8486529194683838267446) (lf 1543675913) (lf 1543675913)) (node (lf 12685058221) (lf 134700107235348) (lf 12685058221) (lf 12685058221)) (node (lf 15101304989) (lf 7674737322161552801800) (lf 15101304989) (lf 15101304989)) (lf 3227941)) (node (node (lf 1826971) (lf 1053952271484534856) (lf 1826971) (lf 1826971)) (node (lf 7822338331541218279556) (lf 137999447425056) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 127008828350631) (lf 7453277320681902964756) (lf 127008828350631) (lf 127008828350631)) (lf 3440987)) (node (node (lf 58827831877675) (lf 1035945570495938646) (lf 58827831877675) (lf 58827831877675)) (node (lf 119860459299010) (lf 1130534359763107882) (lf 119860459299010) (lf 119860459299010)) (node (lf 7584210993) (lf 6789167522324991524902) (lf 7584210993) (lf 7584210993)) (lf 8043618171436002656284)))) (node (node (node (node (lf 548899) (lf 1035913684658733084) (lf 548899) (lf 548899)) (node (lf 1351104630041640972) (lf 1026943868799320160) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8707854109071898132676) (lf 1103490772705525816) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023651) (lf 93465468403754) (lf 2023651) (lf 2023651))) (node (node (lf 2214731785) (lf 963869283820683316) (lf 2214731785) (lf 2214731785)) (node (lf 93696104730989123407855638) (lf 1130494775330652172) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232641372183) (lf 5460866824533992112136) (lf 52232641372183) (lf 52232641372183)) (lf 925793)) (node (node (lf 10330573028832359645192) (lf 9150539925943575281722) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 12416589985) (lf 1130511268676403222) (lf 12416589985) (lf 12416589985)) (node (lf 53332690018337) (lf 7453151215494289850380) (lf 53332690018337) (lf 53332690018337)) (lf 3326257)) (node (node (lf 11476983971) (lf 8043744303011894837332) (lf 11476983971) (lf 11476983971)) (node (lf 126458200121538) (lf 1130514568150859812) (lf 126458200121538) (lf 126458200121538)) (node (lf 13282160193960349040712) (lf 1071938082557460500) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3309935))) (node (node (node (lf 4630683653) (lf 9150422824656682041388) (lf 4630683653) (lf 4630683653)) (node (lf 4228259887) (lf 126452293828710) (lf 4228259887) (lf 4228259887)) (node (lf 1712209) (lf 138001460691006) (lf 1712209) (lf 1712209)) (node (lf 8121147479) (lf 999900278654959672) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 1053941277307781172) (lf 14161207443) (lf 14161207443)) (node (lf 8120639541) (lf 134699570364428) (lf 8120639541) (lf 8120639541)) (node (lf 5973401673) (lf 675614717875765256) (lf 5973401673) (lf 5973401673)) (lf 3326217)) (node (node (lf 120409073868947) (lf 102263038017594) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161633475) (lf 1130504671874973722) (lf 14161633475) (lf 14161633475)) (node (lf 15369789635) (lf 765688908372852748) (lf 15369789635) (lf 15369789635)) (lf 3178821)) (node (node (lf 15369281669) (lf 8486529211176512684116) (lf 15369281669) (lf 15369281669)) (node (lf 48933166948361) (lf 1103490771497566246) (lf 48933166948361) (lf 48933166948361)) (node (lf 9224444023324234301610) (lf 891795195497594902) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3383707))) (node (node (node (lf 1122313) (lf 8486529189186280128556) (lf 1122313) (lf 1122313)) (node (lf 3691421747) (lf 1103473177297993736) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 134703462678598) (lf 5839167571) (lf 5839167571)) (node (lf 8121032793) (lf 130849266532440) (lf 8121032793) (lf 8121032793))) (node (node (lf 954848892909928580) (lf 954863185017077814) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015911211163) (lf 1130500273425743892) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558295504352788506) (lf 765686710423339016) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3490073)) (node (node (lf 6936696433977169445004) (lf 1008916275210747976) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 125908377182403) (lf 1130500274231050272) (lf 125908377182403) (lf 125908377182403)) (node (lf 1099008066820260036) (lf 6789095454835348815892) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3342673)) (node (node (lf 12416589989) (lf 9150566962934502342742) (lf 12416589989) (lf 12416589989)) (node (lf 50033081294923) (lf 1103489672254357546) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826438324271) (lf 7453250307880231714852) (lf 69826438324271) (lf 69826438324271)) (lf 810733702350274588))) (node (node (node (lf 112711552966797) (lf 9150404814656219037748) (lf 112711552966797) (lf 112711552966797)) (node (lf 11363446580124630417428) (lf 1130517864806744072) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 48933972254741) (lf 1103503968455868496) (lf 48933972254741) (lf 48933972254741)) (lf 2007261)) (node (node (lf 3825475607) (lf 1026920779055136822) (lf 3825475607) (lf 3825475607)) (node (lf 69823216705591) (lf 1103512760522489876) (lf 69823216705591) (lf 69823216705591)) (node (lf 1826911) (lf 909801897425715208) (lf 1826911) (lf 1826911)) (lf 3260711)) (node (node (lf 999903581619568790) (lf 109959619412040) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 8412670172896167501956) (lf 137999447556128) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1108016365720846534) (lf 7010591491709087449108) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3375461)) (node (node (lf 90068884478223274941366282) (lf 8412724223781565628506) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128657491845314) (lf 1103489672657010736) (lf 128657491845314) (lf 128657491845314)) (node (lf 62129454063665) (lf 7231952430489609371686) (lf 62129454063665) (lf 62129454063665)) (lf 8043681221830785957916)))) (node (node (node (node (lf 1597573) (lf 85770363600924) (lf 1597573) (lf 1597573)) (node (lf 103915460059301) (lf 1035953266137808996) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707854107422429315212) (lf 134702523154488) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056403) (lf 8781478938181588418608) (lf 2056403) (lf 2056403))) (node (node (lf 5436088337) (lf 981883683269722164) (lf 5436088337) (lf 5436088337)) (node (lf 101717107859607) (lf 1130500272888872972) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553951430) (lf 6789068426640514777096) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3227907)) (node (node (lf 50029725442067) (lf 8486484160886587736122) (lf 50029725442067) (lf 50029725442067)) (node (lf 104465954111648) (lf 1130517865746268182) (lf 104465954111648) (lf 104465954111648)) (node (lf 123710025113761) (lf 666609717644263436) (lf 123710025113761) (lf 123710025113761)) (lf 3473717)) (node (node (lf 55528894341157) (lf 8634040113371674230868) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729259987013) (lf 134701181108260) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925227) (lf 720658409657204758) (lf 1925227) (lf 1925227)) (lf 3391859))) (node (node (node (lf 11074084997) (lf 9150503889449974857772) (lf 11074084997) (lf 11074084997)) (node (lf 7449468971) (lf 1117021358905032810) (lf 7449468971) (lf 7449468971)) (node (lf 62128917192777) (lf 1130534361105285182) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523800631) (lf 1071957873766760504) (lf 8523800631) (lf 8523800631))) (node (node (lf 1220629) (lf 7896044233139708969014) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 1130534357749841932) (lf 16711622839) (lf 16711622839)) (node (lf 66526426865737) (lf 720650713075810312) (lf 66526426865737) (lf 66526426865737)) (lf 3260685)) (node (node (lf 18143888236557) (lf 8634031099575349706824) (lf 18143888236557) (lf 18143888236557)) (node (lf 46734412161093) (lf 1130514567479771162) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007331) (lf 792710506137124876) (lf 15504007331) (lf 15504007331)) (lf 3211591)) (node (node (lf 10847144907794593103878) (lf 8634112170965712289876) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874249) (lf 1130517866820010022) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726093) (lf 8781415875692177211418) (lf 15906726093) (lf 15906726093)) (lf 126451354222603))) (node (node (node (lf 106507) (lf 1035922479812231212) (lf 106507) (lf 106507)) (node (lf 12550840499) (lf 1103478674856214536) (lf 12550840499) (lf 12550840499)) (node (lf 6107586579) (lf 1103512763877933126) (lf 6107586579) (lf 6107586579)) (lf 16712122612)) (node (node (lf 954862087519248516) (lf 8265123229802647207990) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9224218816401005428890) (lf 1130507970007253012) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956933029675162) (lf 828737104132898824) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3440925)) (node (node (lf 8117414155484147122316) (lf 8634103157169387765832) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125908377215173) (lf 1103489671583268896) (lf 125908377215173) (lf 125908377215173)) (node (lf 1099008066820014244) (lf 7010483405318030360596) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3473749)) (node (node (lf 828759099600830600) (lf 9150593984532266614870) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 58829979607107) (lf 1130514568553513002) (lf 58829979607107) (lf 58829979607107)) (node (lf 16040935654) (lf 7453277329477995986980) (lf 16040935654) (lf 16040935654)) (lf 8043600157037493141532))) (node (node (node (lf 112161730035853) (lf 9150422829054728552500) (lf 112161730035853) (lf 112161730035853)) (node (lf 101716973625493) (lf 134699302060040) (lf 101716973625493) (lf 101716973625493)) (node (lf 1531272257522401300) (lf 1103512764549021776) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 1810621)) (node (node (lf 5973155863) (lf 1053942375879884854) (lf 5973155863) (lf 5973155863)) (node (lf 11732696719070832541742) (lf 1130491477466808342) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 69825364451415) (lf 1071931485487562760) (lf 69825364451415) (lf 69825364451415)) (lf 3195179)) (node (node (lf 1319069) (lf 9150548943038434689100) (lf 1319069) (lf 1319069)) (node (lf 98531217785703672605851654) (lf 1103475378200330276) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720617126) (lf 828743702276407316) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3506533)) (node (node (lf 129205167022243) (lf 1026940570264436826) (lf 129205167022243) (lf 129205167022243)) (node (lf 42336231399437) (lf 1103492971191943216) (lf 42336231399437) (lf 42336231399437)) (node (lf 974931) (lf 828753596807315494) (lf 974931) (lf 974931)) (lf 9150539909450900865052))))) (node (node (node (node (node (lf 548869) (lf 1008892086894460956) (lf 548869) (lf 548869)) (node (lf 128655344099490) (lf 1053962168028708954) (lf 128655344099490) (lf 128655344099490)) (node (lf 130306155323595) (lf 1130525564072607792) (lf 130306155323595) (lf 130306155323595)) (node (lf 1666396739890462770) (lf 792726999885283370) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 647175) (lf 918833288486420532) (lf 647175) (lf 647175)) (node (lf 1499191) (lf 1103464381473275916) (lf 1499191) (lf 1499191)) (node (lf 1098995421161226388) (lf 134706147213400) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 69826438225983)) (node (node (lf 5972860937) (lf 1116992771602710582) (lf 5972860937) (lf 5972860937)) (node (lf 12819341489) (lf 1130496975025029142) (lf 12819341489) (lf 12819341489)) (node (lf 123710025195735) (lf 6124985642184786214924) (lf 123710025195735) (lf 123710025195735)) (lf 3506477)) (node (node (lf 2617548835) (lf 9150611993433217990732) (lf 2617548835) (lf 2617548835)) (node (lf 127007083520195) (lf 1130504672546062372) (lf 127007083520195) (lf 127007083520195)) (node (lf 66528037642343) (lf 7674755343157132083220) (lf 66528037642343) (lf 66528037642343)) (lf 3309929))) (node (node (node (lf 1089541) (lf 810742499382820908) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488486564) (lf 1053967665586847844) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449747535) (lf 1103512762938409016) (lf 7449747535) (lf 7449747535)) (node (lf 9224480056518695862450) (lf 891813887195267128) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1812127763) (lf 1026919678603984948) (lf 1812127763) (lf 1812127763)) (node (lf 9076626847213796245654) (lf 1130511268005314572) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 5903633718300100444168) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326211)) (node (node (lf 10404369013426299748362) (lf 8634112156672061128762) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 5033746499) (lf 137998776467478) (lf 5033746499) (lf 5033746499)) (node (lf 123709957996704) (lf 7010483400919983849484) (lf 123709957996704) (lf 123709957996704)) (lf 3359035)) (node (node (lf 15369281699) (lf 9150566961834990714964) (lf 15369281699) (lf 15369281699)) (node (lf 57730333745223) (lf 1130500274633703462) (lf 57730333745223) (lf 57730333745223)) (node (lf 1630361895557480490) (lf 747680007421476886) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3408249))) (node (node (node (lf 11074183301) (lf 8043744281021662281772) (lf 11074183301) (lf 11074183301)) (node (lf 1369121227842879504) (lf 1103464381204840456) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 101553901350691461164236816) (lf 1130525565414785092) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16712130775) (lf 936856481612562500) (lf 16712130775) (lf 16712130775))) (node (node (lf 117108525670547) (lf 837769593765707830) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638576050203) (lf 1130491477332590612) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120901705) (lf 7305658325498614562824) (lf 8120901705) (lf 8120901705)) (lf 3244303)) (node (node (lf 1279039888305586188) (lf 8634040106774604464200) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 97926681079912863791333380) (lf 1130534358689366042) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139018789) (lf 8781478918390379118604) (lf 57731139018789) (lf 57731139018789)) (lf 3162443)) (node (node (lf 126456052375714) (lf 9150639019429028773972) (lf 126456052375714) (lf 126456052375714)) (node (lf 114912455598217) (lf 137999850209318) (lf 114912455598217) (lf 114912455598217)) (node (lf 1067481769849749676) (lf 738678305724858400) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 6641602571436743295004))) (node (node (node (lf 42333143965709) (lf 1053936879261270060) (lf 42333143965709) (lf 42333143965709)) (node (lf 12282388627) (lf 1130507969201946632) (lf 12282388627) (lf 12282388627)) (node (lf 14698602707) (lf 138002265997386) (lf 14698602707) (lf 14698602707)) (lf 2056427)) (node (node (lf 14429905047) (lf 981884782781349942) (lf 14429905047) (lf 14429905047)) (node (lf 1548469) (lf 1103492969312894996) (lf 1548469) (lf 1548469)) (node (lf 14832853149) (lf 7674728314962298044424) (lf 14832853149) (lf 14832853149)) (lf 3277089)) (node (node (lf 1826977) (lf 1035937872975020104) (lf 1826977) (lf 1826977)) (node (lf 125907840311429) (lf 1103496268653133856) (lf 125907840311429) (lf 125907840311429)) (node (lf 56631493189671) (lf 6494019607249497178132) (lf 56631493189671) (lf 56631493189671)) (lf 3424599)) (node (node (lf 101166882259080) (lf 8634112172065223917654) (lf 101166882259080) (lf 101166882259080)) (node (lf 120410282221763) (lf 1130525563669954602) (lf 120410282221763) (lf 120410282221763)) (node (lf 7584211049) (lf 8781478931584518651940) (lf 7584211049) (lf 7584211049)) (lf 819740902544556060)))) (node (node (node (node (lf 548875) (lf 1026906485403975708) (lf 548875) (lf 548875)) (node (lf 24741897609229) (lf 8486529217773582450784) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 1130534360165761072) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007251) (lf 8781478934883053535274) (lf 2007251) (lf 2007251))) (node (node (lf 2214731789) (lf 954862085505450036) (lf 2214731789) (lf 2214731789)) (node (lf 34638307581975) (lf 1103472078054785036) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775721031) (lf 1130534363252768862) (lf 52232775721031) (lf 52232775721031)) (lf 1040481)) (node (node (lf 5973155873) (lf 8633995063081749282874) (lf 5973155873) (lf 5973155873)) (node (lf 12685090993) (lf 1130504671606538262) (lf 12685090993) (lf 12685090993)) (node (lf 123160269373654) (lf 7010429357724455305228) (lf 123160269373654) (lf 123160269373654)) (lf 3244337)) (node (node (lf 11476967587) (lf 1117004865827897420) (lf 11476967587) (lf 11476967587)) (node (lf 126457260597442) (lf 1103490771363348516) (lf 126457260597442) (lf 126457260597442)) (node (lf 62129454227529) (lf 999880487445659668) (lf 62129454227529) (lf 62129454227529)) (lf 3441003))) (node (node (node (lf 4630585349) (lf 819749698637578284) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488437388) (lf 1053968764158951526) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6375989319) (lf 1130514569895690302) (lf 6375989319) (lf 6375989319)) (node (lf 2007221) (lf 8781560007372927746104) (lf 2007221) (lf 2007221))) (node (node (lf 14161191059) (lf 1035926877858742324) (lf 14161191059) (lf 14161191059)) (node (lf 3825655861) (lf 1130514566540247052) (lf 3825655861) (lf 3825655861)) (node (lf 66526963769431) (lf 6789077433839769534472) (lf 66526963769431) (lf 66526963769431)) (lf 3211529)) (node (node (lf 102814874558611) (lf 9150639005135377612858) (lf 102814874558611) (lf 102814874558611)) (node (lf 13624729795) (lf 1130494776270176282) (lf 13624729795) (lf 13624729795)) (node (lf 7181492323) (lf 738667310608580620) (lf 7181492323) (lf 7181492323)) (lf 3277119)) (node (node (lf 15369347237) (lf 1008922872280514644) (lf 15369347237) (lf 15369347237)) (node (lf 57729796874309) (lf 1130507971215212582) (lf 57729796874309) (lf 57729796874309)) (node (lf 129207851638955) (lf 792716003695263766) (lf 129207851638955) (lf 129207851638955)) (lf 3219847))) (node (node (node (lf 188423) (lf 963864886713696300) (lf 188423) (lf 188423)) (node (lf 1369155862660481040) (lf 1130491476527284232) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 15034097868) (lf 1130514570432561222) (lf 15034097868) (lf 15034097868)) (node (lf 16577650871) (lf 108858631192646) (lf 16577650871) (lf 16577650871))) (node (node (lf 117110136348821) (lf 8486421108292781178934) (lf 117110136348821) (lf 117110136348821)) (node (lf 105016045559979) (lf 1103475377126588436) (lf 105016045559979) (lf 105016045559979)) (node (lf 1558297154224275530) (lf 6789167505832317108232) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3277079)) (node (node (lf 88521223348365) (lf 8265123239698251857992) (lf 88521223348365) (lf 88521223348365)) (node (lf 117111478853827) (lf 1130494776672829472) (lf 117111478853827) (lf 117111478853827)) (node (lf 1603338648727093284) (lf 5903633724897170210836) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3178833)) (node (node (lf 12416589991) (lf 1117009264277127252) (lf 12416589991) (lf 12416589991)) (node (lf 114362699792520) (lf 1130500274902138922) (lf 114362699792520) (lf 114362699792520)) (node (lf 69826572574823) (lf 828750299346173984) (lf 69826572574823) (lf 69826572574823)) (lf 8043555121041219354652))) (node (node (node (lf 81000833945388945089052676) (lf 8412535051706494795828) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 31339638464533) (lf 1103492968507588616) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698569875) (lf 1130534361910591562) (lf 14698569875) (lf 14698569875)) (lf 2056413)) (node (node (lf 3825393685) (lf 8634103147273783115830) (lf 3825393685) (lf 3825393685)) (node (lf 12685058205) (lf 1130525562193559572) (lf 12685058205) (lf 12685058205)) (node (lf 14832804045) (lf 891787498916200456) (lf 14832804045) (lf 14832804045)) (lf 3162407)) (node (node (lf 1564823) (lf 9150639012831959007304) (lf 1564823) (lf 1564823)) (node (lf 8412634141899923931268) (lf 1103503965234642976) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805726941383) (lf 7674638249566820237332) (lf 135805726941383) (lf 135805726941383)) (lf 3277151)) (node (node (lf 58827831894059) (lf 1117010363386036310) (lf 58827831894059) (lf 58827831894059)) (node (lf 128656552321218) (lf 1103483075587145776) (lf 128656552321218) (lf 128656552321218)) (node (lf 62129856716849) (lf 7453250308979743342630) (lf 62129856716849) (lf 62129856716849)) (lf 8633913981795782049820)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150638988642703196188) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351106279510409228) (lf 1117015860944175200) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8117504253868195217548) (lf 1130512370469748792) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023635) (lf 7674674293757002055728) (lf 2023635) (lf 2023635))) (node (node (lf 3288473609) (lf 963869284760207412) (lf 3288473609) (lf 3288473609)) (node (lf 93696104703966975552176150) (lf 1103475376589717516) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038939215151126) (lf 5534689829625983565832) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3187075)) (node (node (lf 10330573028833030733832) (lf 8043744288718243676218) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 104466222612656) (lf 1130512368188047382) (lf 104466222612656) (lf 104466222612656)) (node (lf 53332689952801) (lf 7674512144379207122956) (lf 53332689952801) (lf 53332689952801)) (lf 3375413)) (node (node (lf 12013887651) (lf 8265105231896812109908) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 1103496268921569316) (lf 1646665) (lf 1646665)) (node (lf 13282196222757368004680) (lf 693636811892932630) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3408241))) (node (node (node (lf 4630814725) (lf 837764097147093036) (lf 4630814725) (lf 4630814725)) (node (lf 7449485359) (lf 1117019159881777254) (lf 7449485359) (lf 7449485359)) (node (lf 53331750395977) (lf 1130525565012131902) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147447) (lf 101162049798200) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 1116991671688364084) (lf 12013756563) (lf 12013756563)) (node (lf 12416639157) (lf 1130525561656688652) (lf 12416639157) (lf 12416639157)) (node (lf 8120901719) (lf 693629115311538184) (lf 8120901719) (lf 8120901719)) (lf 3178765)) (node (node (lf 981886983818403986) (lf 1116994970625966138) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 15235375299) (lf 1130507970409906202) (lf 15235375299) (lf 15235375299)) (node (lf 15369789603) (lf 765688909446594572) (lf 15369789603) (lf 15369789603)) (lf 3195205)) (node (node (lf 8412526040113556504708) (lf 1026937270790029396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259970569) (lf 1130512369261789222) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224435015574619766954) (lf 82470352125974) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 981879282806915079))) (node (node (node (lf 9740205138888510980100) (lf 8634103141776224976940) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3959857203) (lf 1130494775062216712) (lf 3959857203) (lf 3959857203)) (node (lf 6107603027) (lf 1130525565549002822) (lf 6107603027) (lf 6107603027)) (lf 8121032761)) (node (node (lf 954862087519248530) (lf 8412679167994082541622) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9224227824150620029098) (lf 1103483073708097556) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610245066955) (lf 792708307113869320) (lf 122610245066955) (lf 122610245066955)) (lf 3162395)) (node (node (lf 8117288054694580748428) (lf 9150593976835685220424) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 117111747322053) (lf 1103483074513403936) (lf 117111747322053) (lf 117111747322053)) (node (lf 1099008066820260004) (lf 693635712381304852) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3375445)) (node (node (lf 11879620745) (lf 981902374967394390) (lf 11879620745) (lf 11879620745)) (node (lf 50032947060803) (lf 1130511270018580522) (lf 50032947060803) (lf 50032947060803)) (node (lf 110620845065368920025317422) (lf 765702102512386084) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 9150395794262824747036))) (node (node (node (lf 94568470126724) (lf 819754096684089396) (lf 94568470126724) (lf 94568470126724)) (node (lf 1387137825643986964) (lf 134699301928968) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1531272257522516036) (lf 1130525566220091472) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 2007229)) (node (node (lf 5972959255) (lf 8634112154473037873206) (lf 5972959255) (lf 5972959255)) (node (lf 1432179320012849198) (lf 1130534358286712852) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 53332690034775) (lf 936823495189987336) (lf 53332690034775) (lf 53332690034775)) (lf 3309863)) (node (node (lf 1318945) (lf 1117002667207360584) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 1130534359092019232) (lf 1630279) (lf 1630279)) (node (lf 1108016365720846502) (lf 7453313349478921994260) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3391845)) (node (node (lf 90068884532267570048622602) (lf 9150593986731289870426) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1679437) (lf 1130511270421233712) (lf 1679437) (lf 1679437)) (node (lf 7583965233) (lf 7305739406784581795878) (lf 7583965233) (lf 7583965233)) (lf 8633977032190565351452)))) (node (node (node (node (lf 1335443) (lf 1116978477951549468) (lf 1335443) (lf 1335443)) (node (lf 95119232770189) (lf 9150621013826612281444) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898083468) (lf 1103503966845255736) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056371) (lf 96764003287088) (lf 2056371) (lf 2056371))) (node (node (lf 5436219409) (lf 1008905280094470196) (lf 5436219409) (lf 5436219409)) (node (lf 135802505322663) (lf 1103483073171226636) (lf 135802505322663) (lf 135802505322663)) (node (lf 999917328870719638) (lf 7231790284410349322248) (lf 999917328870719638) (lf 999917328870719638)) (lf 3252619)) (node (node (lf 50031738724379) (lf 8634058113476532584506) (lf 50031738724379) (lf 50031738724379)) (node (lf 103366442483872) (lf 134700241453078) (lf 103366442483872) (lf 103366442483872)) (node (lf 123709890896033) (lf 8781316788803793485836) (lf 123709890896033) (lf 123709890896033)) (lf 3506485)) (node (node (lf 10773348923200854310916) (lf 963886876006727764) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 40136939708425) (lf 137999715991588) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076604459) (lf 720658410730946582) (lf 61030076604459) (lf 61030076604459)) (lf 3506547))) (node (node (node (lf 13221568645) (lf 7896161321232462676012) (lf 13221568645) (lf 13221568645)) (node (lf 4228243495) (lf 136347898544240) (lf 4228243495) (lf 4228243495)) (node (lf 101553310987325458780586000) (lf 1103490773510832196) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986798679) (lf 7674737355146901635140) (lf 7986798679) (lf 7986798679))) (node (node (lf 3557007381) (lf 8043618185729653817398) (lf 3557007381) (lf 3557007381)) (node (lf 1515701) (lf 1103464382010146836) (lf 1515701) (lf 1515701)) (node (lf 5973385289) (lf 720650714149552136) (lf 5973385289) (lf 5973385289)) (lf 3293453)) (node (node (lf 15944730714125) (lf 9150539933640156676168) (lf 15944730714125) (lf 15944730714125)) (node (lf 55530505183301) (lf 1130517866014703642) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772442819) (lf 792710507210866700) (lf 15772442819) (lf 15772442819)) (lf 3227975)) (node (node (lf 10847144912193109417990) (lf 1035944470044786772) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57730333745161) (lf 134701315194918) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726061) (lf 7010591495007622332442) (lf 15906726061) (lf 15906726061)) (lf 136347495825415))) (node (node (node (lf 221195) (lf 9150620983040286703660) (lf 221195) (lf 221195)) (node (lf 12148170915) (lf 1130500272620437512) (lf 12148170915) (lf 12148170915)) (node (lf 14430150867) (lf 1130534361642156102) (lf 14430150867) (lf 14430150867)) (lf 136905708437688)) (node (node (lf 1237015) (lf 8412697182392592056374) (lf 1237015) (lf 1237015)) (node (lf 1548475) (lf 1103489670777962516) (lf 1548475) (lf 1548475)) (node (lf 9224362949183415074970) (lf 828737105206640648) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3490077)) (node (node (lf 8117414157133615890572) (lf 1026930673720262728) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 117111478853765) (lf 1130511269347491872) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 720657310145576980) (lf 1892455) (lf 1892455)) (lf 3490133)) (node (node (lf 101166882275492) (lf 8486529212276024311894) (lf 101166882275492) (lf 101166882275492)) (node (lf 99739700883462732043010058) (lf 1103496269324222506) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040935654) (lf 792723700276658212) (lf 16040935654) (lf 16040935654)) (lf 8486322014807327686684))) (node (node (node (lf 918828892453707908) (lf 837768495193604148) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 9002857885867424759972) (lf 137997836943368) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 117112149942421) (lf 1130534362313244752) (lf 117112149942421) (lf 117112149942421)) (lf 1126034063100707004)) (node (node (lf 2214764553) (lf 9150639002936354357302) (lf 2214764553) (lf 2214764553)) (node (lf 12819325111) (lf 1103472078725873686) (lf 12819325111) (lf 12819325111)) (node (lf 69825364418639) (lf 5534689831825006821388) (lf 69825364418639) (lf 69825364418639)) (lf 3244331)) (node (node (lf 15100813469) (lf 981896877409255500) (lf 15100813469) (lf 15100813469)) (node (lf 98531217821732469624815622) (lf 1130496975964553252) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870067985174806694) (lf 8781478922788425629716) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539301)) (node (node (lf 102266125508770) (lf 8634112174264247173210) (lf 102266125508770) (lf 102266125508770)) (node (lf 44535388872717) (lf 1130514568956166192) (lf 44535388872717) (lf 44535388872717)) (node (lf 974899) (lf 8191183122324250886182) (lf 974899) (lf 974899)) (lf 954848891365916700))))))
set_option maxRecDepth 524288 in
private def p28978 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc9c26583e490bb17bc2f58c7a810f199c42e8ed710c5002e36b8edf001605940434ed78ba221aa043c671063e1edc76781cb03a605cc0b780871df23b5c5468a8901e6290a77ccb5514be3bde0798b0a9daf018410680910011021e3348667010e10b421984311dae3bd67468c569dbf002c3db8ecf1dbe1b5a779cb3b1d1a2cf2125c24b01153bc603682471ddf1ae4776c7af0e1920ae3358667118e20ac0f688fc8017002c0e58eeb8ce23ba60b2831e8d9b1b343d186c684971b2c12587138d4a1c4a004c2370cd2199c1238ec50e16002402780530d2e2c1c58b86fb1d1a07d4773c59f16313b9602f806116613b8e04f809714e92fc60a78ec0801705bc0b2800b16022d2c07a80f3170e074c5294083827204ec03b80411595002e0b2816f00162d5458580f314be03d40e98bf080171b5c39d800b1dbe062411e806102ca05ac0b781730ce219b411386690cce186c309820b0106214c14d81c7048e15d43858e8d0d2e1bec0fa859f1632013c76b48538ce20c7a041c6690cce020c04d809f10a62da47668b649dbf05940b5816f02e62f3c5988b0717ce2d4411b805f009e10cc04d808b0d861a5c3858237049a17ac5f54853847a01843348667085a167c42981f50dfa1a6c362808b01362cac2658b70801705ac011801b0ce219b439d82270dae19a433381c300f601dc0b9816f02ca0fdc09c83f5063e074c0058edf16162c0457c8b191646082c2cf84cb10a53b7e333804f1dae167c76f886710c6173c42d4edf8b3e19a43338edf04162cb45cd8b9f099617ac5024edf96aa03cc52f400b80162c1a5c6cb8d14a60e7c5c84ed7847a01845ff8b9516ca31a4105809b08663b12005cb51179e2cc45f38bdd013608dc02f80a70866132c005473b8cd6199c77046d78ce219b433586670e761b5c76b8edf044e3b860ca82069dbf094439d4edd87820dba76dc18900c2103c2048c4d18de00dc19280169db3157c1c14ed78e763b5c1288c0e9daf2f2c39d820902d62d1c02f8ed71daa026c0b28b769daf3afc0b98c8e9dab08cc0288ec48daf1b5c39d821f17da01841108c0f046205cc6478ebf02de2ca4027816516ee026c04586c30d2e1c2c769c209048d1f363e686ee9d933b1475f8ec89da31eb437746d78e761edc0b28b770ce219b436b822d02de2ca407981d71505211e3d786d88daf2af439d87b702ca2ddc047805d041219ac33486670432081c5d18023006205ac5a3813d00da1adc34b86d702e605bc1fa8c8f165231bc05384cb02451ede338866d0cd6199c115822f0e97063c103473b82ca1eda36dc7ad0e751a863d786c48017048c36c86db0d361a84362874b0116002c1ef47b78f6e30a45bb816f01ea2ca23dbc1650f6e0c2460747b79d9e2fb43db820b17462ddc0ec8a8302de1f3e0798b288f9b1eb435647b78f9a19a43db8ecf17da199c30e861302e605bc0b58165191e2ca45a380a70f9e31bc7468846909f0f1424e484798be129c24a88468f9b1f3433486670c3a184c0b9816f02d6323c5948b47099631bc7468c5f094e12544274ecf8cd6199c1014ecd88120fc2424c6a50ded1f36338866f0cd2199c30e861302e605bc0b58165191e2d1c5bb84fd09f2132c7618c6f1d1a0fc425387cd1092056c20485248f1b1ec43c64ecb8dee022c35286ca9d93059c6474ec7831606ea762c24701161c2c3d686c28f9f2d1c5bb8ec31d7e017c338866f0cd619a433384cb10a620c40f787cf0246056c0ac86d90db6010403d869b0d420fdc362874b07be022c192809d189a103c63f4ec3827204ec09e8af7157a3b0602080769d7f19a4333842f08563af662f8e8d18dd3aee4368eb98d1a21a275bc1b31d153ad6316835709de120a759ceb30e4d1c6608f81428cc31ec438c46498c5e096c14042bd8c9218a415e86608e471ed43914eb38f6a1c5a758c45708f13abe07082948eb71ea43ad46d58c52197a355c6ab0da93ab616286649d5719e429447698f6a1da2754c6290cb91aa63b384cf0d521db23b1c7b50ec53a9e33582d905b609a41004ea584e61b7636e871b8f521c6a751c45909a13a8632184b11d3f038424b4e658c3618347324e9d85d619fa74dc62b0aaa19e42414e99803200841b64e9785ba063c100421d831e08740ff4e958cfa3a4e0b283169d2309ec05680d29cef108c2fa8e769d1f0cbc1f64e8d865e0fd2745c62f057e0b9c13f49858152034a4c1c983130a16042c6898a930b263c2c189889307261c4c2858713053a267448cf7074633ba744ce8319f20e9c6764001800a000411981bd04921bbc743c7ad0e150b7633582dc9d0b0ba433f4e8387720e846784e81871e192c1c646cf8f261b3a0c9c2e104ba09fa0c8c1910326189a24fc64b071e127a73fc66707e939de003800107460dec73b84408cc7191433144438842110a73ec1671ce539ee05480d49cf313ac20f46658c52199273bc73b1ceb1eb43a744a5894a185c24f4e7394e2132c53d4e718942127c3258e6e9cd30cac7344e6f87820ca41c74e6d878a0e3a735c3c700b539a620283ec9ccf18743078e6585d6398e279867e9cc306540ff45a587b216923bbc7b10eed397e275867e9cbb0f6426a47b38f6a1eca72dce5b135e12ac4ed4e5b895e12e44cf4e5988c611940124e57832a071a4c0c459099d10f621c843d1301) (q (ReplayFast.packedGroup 6 0x20ac179867105ea3cbc79881cb03aa2cbc18d828f02c62be2798c2f30ce20c5c59a81c905122cba797c60b0c3e186c3368667165a3a2c45a8a27833a155c513482b85e6182c30f861b0cda199c41582f51e523a2c45a8f2d058a28f451d8557144e2e7e0ce858d173d3cb63388f2b82c20c62794c6670c16184c7948a3b0cbe1a4451e4f298ce20754791c161063520ae17981691e46082430f86131e520a94346882a9e5305a4791866705763c9e162868b11fd3c8e30f86130cce2404780c2bb05493bae0b482a482970824775814b02d6292c7808a8b041e083459681d716653c760ed81d91666082c5964f019e0205bc57c4f019e0a3c045618bf1165603dc5a04f018ce219bc05e816502b1052e1048b3714ce05a45888f1d15463c14780814b15ba03ac5ad4f1d841e08345c481d717e53bae7758b371e3a05845ad4f1d82d23c6e0798b109e0319a433580ab029a04da775c16b02de059457c80f316553b8e15d82bf10e13b5612c82f5059539ce207807a98b72cc42cf8b3c98a739cc5254c4182de0a9a5f5c61b0c26199c4f3c57b0bc926262f080808bdb10bc21585ec90c321844c48a8502762a2a4c4c141027a2b0a430cac7165604fc54647bd8f7a217633385e08f7b0914040469b8d363c8c54c47b781e62c5a366c6690cce2f747468bda8d6319a433383f1164e0fdc014806e8d3f1e8c379469b842208345bf46978f461ac22f6cbb91d1a2eda043c04f01161b34071408180161b5c33486670c36184c040816f0d3e021c5dc8b051e363a342bf8bb713ce2e940308431009e08dc5e385eb0ac21a6c12540879dd617b434f816f0dae0204005861b0c26021c0ec85770d2e2c6453880f302ca2d9234bc1d900a208dc33486671d1a262478c869710c21edc352885d146a1ef42e9824a8e4f1ed439346978cce19a47468f1913ce1a5c2f58f0303da2faa34bc69b14b62c1c0798f00810f17b434f808100161b5c338866d0c36184c2bb8087172a2e7c4f385eb0ac6089c5bf869b10c1021e30d860b0cda155c0f0867118821a5c4f38227010e17ac2e58beb04162182043c087041608445ed8a9917d615a401c8a1d00f6151c2058bd693cf19ac334866718a51a5e0c38051046e313c63689e7037a17ac37786970e160594124809b16c9310633486671d1a31b44f385eb0ac6021c50e87b70a8e00e462083c300b5279e104820b1d9e2f724c4c09701223b8c3528a428bdb1a7c0b7866b0cd2199c2f689891632314c58349898bda1a7c0b7808100161b5c33586690cce186c30989891d1a15fc4f38ba518a7081c01183f4945f0a3447b49e78cce19a4746866b0c3a184c0b983f5094e008c1038bdb17ce15a424a89e6931319ac3338bdd1772080c0b2820916ca05ac04d8b3d00be05cc76a843318d117b677580610d3e020400586d70cd2199c30d8613061615dc5178f27131231b404d85ed1d1a10c462d4b278cd2199c74683f1155610246294a2f8cd2199c5dc8bc71d1a17ac5db8561145d1a7e040800b0dae3c74775869f0b3e2c9c04d830b13112c9e36b8f1d085a018c2f680809313199c30d86130aee3c9c5ba45ed80a208dc04586c30d2e1c2c2f6824c8d3f2c9c7758f1d00a21b5c2168063010208dc4c48ecf1e5205945a8808b0d8e1a7c37980f314b607645f58b7f0ac6061c0de4f299d9e026c780c16516a126263db82091e3a1b5c21680630102002c33486670c36184c0b2816b1daa026c595857716ea17ac2b18a011e0228bc1ec807513112c9e78e86d7085a018c0b78081001619ac3338b27160e080c0b2820915fa026c76a4b278b3e199c30d86130aee2c9c793c5eb0ac628ba792c49113a53c8e1058a909e4300ec02d48fd8cce240447e85cf11ed3c7636b816f0102002c33386130c163c745d2859f1e422eac5e3865f0bd6195c51c4f2180163c841858b4e9e431b5c005808102de2c14027842d00c608dc04d808b0d861a5c3858bc71e3f17ac1264f1d960a013c2168063046e19ac3338203041205945a7809b049617ac5e34c4f977215a462746b98f5e1ae278dc09f01222ef43528a949e3315a42b18c5a9e2f19a43338b2f167a15a47468b3a9e2b2edc2b08bc69e271b0c0454f118d02281a787c04300ed3c360c1831e8d3719ac333869b145d2186333885b10c217340434f0b827a022c0378f098d861eb435b4f07812208441244f05807201da781c66b0cce24ac2e689269e0319ac3348a011252047c4084eff80b619c43378efd807200ec0ae4efb885a10c46274ecd8d8e022a601c7a30e7d2fde0288053176d2a760c2820690a7062c0de408182de0202352c6690cce3b3234dc1ed125102065858efb01022a7436b8ed700162e9c120861b0c2605cc0b58165180e2ccc5aa80a7013a02546018a5f10a607642bb8c0b0ac600e402886710cda19ac3338b83030e06f437886f70d361a9434c87431dfa008c1908207002e089c01b807b081e2fda77ec6690cce0fd47368bff17f60e0e193849507053bee36b8ed700162e9c12080510cd6199c0b58b3300be022c363869f0de6302c2b181bd030a062c1038bce9dbf15a41be4a9d8dae3b5c0058ba7048201443db8a9d1d9e2f3c76f818b04820144363869f0de606f477cc56318153b7e02e81650116023c5aa4ed78cd2199c216843117fe3a345fd4c7b8b3e) (ReplayFast.packedGroup 6 0x31a2764c04d047e0a3c04b885d1ece017c5ca8f61117a3b2434384331e393b26333866b1d923b8c10482029ecf08fc5ca86671eae1ee437987a30e5a0bec34385e1168d2e1e45e82c70e960c545e88871170d22f6334866b117a22fa7b1cf6302ca3d827b2c16702e62d6a3d8c38f072e015a3cec7b10f3a181a7b1c0fb18693d8606f805510cd3d7e61b816516e13d7633486671eba06fc37b87710d96022c1ed85d318d2323c7468bea9ebb199c2af85d10bca323a7adc0df00aa059c4334f59841207ca7abcb4302ce2caa45ec4f501be184c335861d119613f425088bc8bdb199c2f685e1179517b60798b4f02ce2f0c06f8165175e187c30982ab172a2cbc33486670cd6187434385ed174a0b1c465892109962ee40708e8d094e246a2f6c0f3169e059c5e180df02ca2ebc34382430bda187c30982ab172a2cbc02f804d0cd2199c33582070406008c10483f51772132c473828b17560c545d380971d893d561048ec09ea708ec16382f69ea31a5c38746fb8cce19ac0c2818b0df53d3e20780789e9b0ca41c64f4980523d227a5c55f0bc93d2609e806c9e8f17946074f45847608c45f94f438ae20e4a7a0c667085210b462b8c8f1e7f15c42f24f3d991e3cee2cf8c688bdb19a433385ec9e73090c5f64f3797a60a2c5e84b9580aa2e5260ccc2f051630625cac16102d2219a5c6c04d00aa19a43338b951d1a0fd45c88321065612545c6837a9db319a43338c2f1d1a0fd461680230642125476c81c69e6b125448d4f33987a2e8c14581cb18513cc60798b769e5f0e7c1be4f2d8a2e1112795c67106352a76333866b1d8e06ec54e8b509e5303cc5b84ac781da2b1a793c4331d7d3c8e5b28e8d16c13c7604582fb0d923c3e3c9872e9e1339d45444b838cd2199c215842f16323a3458b46a1802e022c35086988e97199c3358b830e962f3a771cee3168d21c60c788709dc70b1c5f64e8787ea2ffa39cc7a30e711d1639887449ceb199c335821b04052e7e784808a96db022c2228e750d8521c6333866b04320812433c87110cd2b563458a2a959723e417a8a3484df186c309866704dd2b0e1638120950b00a40158acb150a238c56a492f8d2e1aea496c2c703e5249622c84f709a1240627b8a1491df01840f948e982c2057a394c7b10e511b063aa87310d811c0638087710d7d238e1108f0e916b1a2c45a46a38e02005c3b886a290f32c8c3438b2890e321c457e810d149121c607d80f7149d219e5908b6d01e629e23b5c7b10ed5218e365808a8eb31ec43ac485b84ae09ca32fc2570595052e162865f1586052a414c3f5185d1bee1038bd28ddf1bec74382468297197c59b82c5029619c43778b2f062e0c6c15d88288ddf19c439d86ef10af0aec18b46ef966e19c433686ef044e20ce0e583168ddf199c33586ef106520a6334866702c6059c0c08af916860a3c48088e309f223a23dcc0510cce19ac76381bb153a2cc232fc2c502d61ef459942c582960b140b5814b058a0594595830902de23bc59a42c584a20b1459b865f0c16187c30d86130cda199c43382f510520aec43182a3039207145a2855710b6160442b42c58cbe187c309866702d23cb40e782ab058a0944377c86705ea20a2162cf2d1876199c30d860b03aa19b42ab8251058a218c42b858d10c9197e333866b04a220ca137c5e10aed052e137816b04de1bbc0a5865f10e205bc3dc48718ce2182c30f861b0cda199c33581c9165a09fc2ab8ee310f11ee657c8b350c3e184c333866b165e0a9c14688c48cbf059459581db02de197a137c6ef0296182c30f861b0cda199c33587b904de07545968557124a0674745887884df2cdc333866b041219c4305861f04062cc44388f31165a09fc107887904de2a2a438c667041219ac1018b310c3e184c462887103920a8a3dccf2d0c16186c33686670cd607542ab8925058a0afc4978879173e24b2377c6ef15861ee2771c19d12492b0e3388f228f731bbc338831716661bbc3dc8b368f77060c18d47b9846a19ac333814b0f761ee410482031662082c59681cb165e2d140c581f90dfe1e8c37988530abe158c2ee8b468ddf0824767816b16622ccc1068a8b0dde05940b78f1d1656197e32f8af88ddf2cd43388ac3063d052e0a5816b0ddd2b0e5f88ac302122d02513c691147523be07a8af88ddf052c377816f15f22cd40b280f516551bbe0a582091d9e05940b7816b16562be43778b3083d7095c138414b83d60824767814b17a522b60798b5a914b30bc2168c3c9057063c10246ef9e3a197e0798a4a83d70824333866b03d61bbc17a865f0cce0bcc104861f0cd63ca474588b50406182c30d866d0cce289c5bf46ef83d60bcc338882b1e561bba415c2bb0cce3c9c48046ef8412199c335865f84062cc20f5c2f3041207ac4158f2f10e2197c78e81cb03aa292c5978b451666013404b8ec7041a1bdc3778a8b0ee21eb402186b30e1609342fa8b3f00f6103c59c83b7005e015a32fc8710c16187c3098667166a22b40e482a30cbe2d1445288fe915b19c418b48a58cb22d02438c2090ce2182c30f861b0c2619b43338b2d041e2a2c477827f10e20a8c0e2865f168a155c13788a5115a160c459426f966a0824338826e90e32cd4338866710e209be18c826f17e22b0a477c60b0c3619b43338557057623bc0ce8ee29e5f))) (q (q (ReplayFast.packedGroup 6 0x3cfa1eec23b058e004c00a812707ba07e234dcb9509fe1cec7728009179e08ec026808b0d8e1e8c39f86690cce302c1d5869b06fa0c841938e868d37199c2af85611e8d002e24a86871235002633385e11d922e5427f873b1dca0134334866700162a740048f6516b62cdc61e8bd3186e058c58880a70dee1792004c4ff0e76002c54e8ec90ce23afc17b800906350bde21688dc8013059c0b18ec909fe002c39d8a9d1d7e2e54772804d01161b0c36487ad0f261c2c39780090d0e3d5c5f38b23058e0bdc1458c2103963b645cd4009972a13fc39d8ee500162a74026808b0d921e4c397816305f2002458382c715f100265ca84ff0e763b940058a9d009a022c36487930e5e0bec17c86c30f5a1c2c0b18ec91d7e19c4336828b00122f440e58227048e1a6c0768bf115a100265ca84ff0e763b94163814b03da002275fcb9509fe1cec772804d16ee2fb4771816302ce2ca46478ebf01161b0c36487ad0f261c2c39782f71e663b66105824691bb19a43338f23086610c40b388dc9d973a3463445e58bca022c36387a30e7e19a43338c2f1db23a341438c2d092a021a414c4ff0e762f4c5ca8ee5009a19a4333802d0312005c0fa83210b3e20a2764c67102ee13fc33385e100160c6a5d9cefb18be10a46374b87986e05c45884b838e1e0932585c6a5185d2a767a2823517a5214e0798b0689ff199c2f084fe8f6319a4333842b085e3bca365c1790a0517963348667085610bc6178e8d185913fe27f816f0bca1ac6358824104862eba358cbcb047e30f22f2c4ff02c617945bb810d1911179636584ff02de17945ca86690cce1ac45e18c3716861ec45f382c710a610b421888dd9dea31a2429c7b117ce062c5ca8b4300be0134334866701161b1436387af0f461bf439f81f90b3e31a474683f518ae0c8419585691e5e311a3d8cb951686017c02686690cce19ac1038023030a063c1fa8b9b18d200b4216872d0116157c2b486c318ae1eb43d846b189fe058c0b78671063610cc3658b95009a19a433386b102962cbc4298ee51662316c045859f1d1a0fd43638f1716760c8419587a316721cfc7974853972a0134333866b040e39d4011818515160174014808b0e5a1b0c2af85690f5a2cec3d8c6ad0f611ac621986cb09fe058c0b7804d0cce19ac02f808b0d8e1b243d187930e7e1bcc3b786b110a623745a78b5b16ca2d4434384cb040e141400f8a9d091a0a1c07448dd88661b2c026805f01161b1c3d1873f0d62214c36487930ede1b0c3d686b709fe05bc333866b16161a1c46e84cb17ba080c73a82091e922aba585c05f0cce19ac5e982031cea08247a48aa291bb13fc0b185030a2a2f945ca86710cde19a473a815b02f2201228cc6870996146428148bd8cd22f4c5ee86870996280a429c04d0cd2199c33583d307ea008c190832b040e2f5c5d28b0b0d991ac621986cb009a017c04586c90f261cbc36387a30de61cfc36187ad0d6e13fc0b1816f0cd2199c46e8e8d07e20fd41fb8321117a0cac21a86a517062e1c4298aab027a1ac25c3c05f17662a54017813d00dd214e026856910a52e0e0268b4f16c22d7c585c5691e5d22f6334866709fe05bc0b18433009a017c04586c90f261cbc46e83f506423a3436387a30e7e22f45a78b6916c20e9476f48bd89fe199c334816f0866013402f808b0d921e4c39788dd07e20fdc74686c30f5a1d3c45e8c33185a145c1d2843e91bb19a433388bd0dee30ba45ec687058e0be22f6c6690cce19ac2f68b5a8e97167c48f46cb89fe058c0b785e5172a19a4333866b012a025c046809916562d6c5b88b7716aa2a345b48e750d4a2d442f6cb65058e167c265891e89ff179427f8b95009a199c3358af9160a2c8c02f86cb170617b458382070046217459482410e961cb404b808d1e122c2a3a5c6130c3a157c2b48b1709420e52396cecb037917b627f86670e9613fc58282390bca2c8c5c18b9515f219a433385ed16321bde26586bf8b3e3c422f6c6cb009a19a43338e8d07ea2c5c190832b0ad22c541cf837d0e861dc437b81bc8bcb13fc0b88b050d962e5457c805f02e62c4411f816715fa025402686690cce1afc0de855f0e5a17945858b290ad22c5c7468b19085a022c36186c50f5a1ebc35b86fd0bda2c1c163859f03f11cb6338824506351b2e333866b030a062c1038b068d7f05cc0b38671063605c427f816715fa02545ca8af900be2c140b98b11047e013437b87710d96022c37987a30e5a1bfc35f86670bda2c1c0c582c705f207e42e9874b8bc22ca22f6cb9502e22be402f816715fa0254333866b040639d41048f49151113fe30f861301be03cc2f68f6305e60a3c1558f671d9213fc0468f5b05e6037c5ca81750e9603e478e474b814e0a3c11f804d0cce19ac45e82c711ba06ec0c28187040e1d2c5bf8a9902fa238a46ec6690dee1bcc3b887a30da21cb407182fb09f613f40c088dc89ff0a3c7b380a700be08fc17980df172a013407c8f5b02ea3c745c3818703761bdc37987710f461b2c368872d0116038c27f82fa9e4719a4333842d08623c8a78ec2f3172a05d46108315180d3b2607985ed1ec60a3c06f861f0c260bcc1558f67009a025c42e8ec91eb6323c02f823f0cd2199c3358f1d17ce0b1c45f88cb1eba231278ec6690cce19ac1038203004608241fa8ec5085a) (ReplayFast.packedGroup 6 0x1b143d786fd0db200241638121002207cc1048b7482f3020c5ca84ff0e763b94605804d10ba2f5c04586c30f5a1d3c334866717c22d441d28bfb17ce132c28b8bdd087e0fdc1f84003972a13fc39d8ee51816013442e8bd701161b143d786fd0db204e43e7800310c205e41638c47024e004405281f315c208241a2c04500ed05e65a8813b15a1000e3e7813901062e5427f873b1dca302c026885d17ae022c36287af0dfa1b640048179058e0d140938923002231340f9820900ee000c1d28ab282f304e40418b9509fe1cec7728c0b009a21745eb808b0d861eb43a78be116a20e9409e8a99008201e41fb8179087d1f3e09c8b9509fe1cec7728c0b009a21745eb808b0d8a1ebc37e8009048a047c1a289230f9e00140168a8516fe2a447aa81f28f9f020c33787cf0a4a05c456380830cde1f3c29281710a2213fc39d8b951dca21745eb8c0b009a022c36287af0dfa047c0048345124604e436187ad0e9e313476c80f316d22a341d2807907ee10fa3e7c4ff0e762e54772885d17ae302c026808b0d8a1ebc37e811f00120d1449181390f9e05c47438ac79dea2b1c57e4ef5827603cc5604e87972a13fc39d8ee51db203cc5468b511d0e2d2a76ccb0715122c04743cec115d706247ac4923827a2d445a58189041e07ca3e7c85d18162e5427f873b1dca01345eb808b0106047c08e81390d8a1ebc37e869905e619bc30586690cda199c30e81750f9e04ec09e8923015231345578e7b09060d4c1fa802508360614760801704120c9c0f98bdc924719ac5758af715de145c3438922955f19a433383f100f22abc2658ab6989b13fc39d885d17ae302c5ca8ee5009201046238aa68f9f13fc39d885d17ae0bcc6058b951dca19a43338b7716a22dc462385ed16be146619583f4868b072427f4083972a13fc39d8ee51816013442e8bd701161b243c9876f068a3b7c041851917d9020e42e83451dbe2e5427f873b1dca302c0268bd701161b143d786fd058e020c0f982091899020e3e7885d172a13fc39d8ee5181601345eb808b0d861eb43568009000a020c1d58056989b1f3c42e83451dbe0b1c27f800916eb000c1d58083839e30940858b7480072e5427f873b1dca302c026885d17ae022c36287af0db21b0c3d686ad0012072402b8003005200b40908b4b01062a42623c04d1d0d1f3e42e83451dbe0b1c5ca84ff0e763b94605804d17ae022c36387a30e7e1b143d787490dfa1b640b181670f9e31346238b23191e31a419280a70b3e04840fb83e1027208241fb806b00fa2ada626c04d1de61a1c6268c6f16520e7c192849506f51f3e0b3816310ba0d1476f82c7172a13fc39d8ee5181601345eb808b0d8a1ebc36c86990f9e009c024804b008a3b5c779868718de2ca45d18327014e062400b4ed796462bbc55b80a7027e04823e7c16702c621741a28edf058e2e5427f873b1dca302c0268bd701161b143d787490dfa1b643e7818503f23cf41638ed91de60c9c77a47cf82ce058c42e83451dbe0b1c76b8b9509fe1cec7728c0b009a2f5c04586c50f5e1b6401280a1024e1f3c77984cb1deb1a1c63747cf90ba0d1476f82c7172a13fc39d8ee5181601345eb808b0d8a1ebc36c8ed7004a028409081391e9e1d2437e87cf18d22adc1938ef49daf21741a28edf172a13fc39d8ee5181601345eb808b0d8a1ebc3a486fd0db20ddc30d86670cd6187400e832106723b5c1638ed90f9e3bdc0b38efa9def0b1c333866b1dee05c477dc8dd18d13bde16386670cd63bdc46e8b189def0b1c5ca84ff0e763b94026808b0d8a1ebc3a486fd0db2029c09081391e9e03cc5468b651deb167c0fb806b07c13b6616383770cd2184c335861d09ea3b640b184a71de61a1c5948c6f092a132c48b4ef38c3a13d43098377094e19a433589211236132c24a8b189dbf13fc39d8b9518b7052c62d8b469db30bcc76c81391e9e3b7c09e85ed16ed3b7e5578abd09960f962cf83e49db30b1c338866f0cd6049409084cb002231bc0f9868704121fc4739815a9daf0d145ca84ff0e763b94605804d10ba2f5c04586c90f261dbc5f68b310a332f747648b5117f614645f34bfb89fe1cec5fd48058cd21a1c26588049d93058c0b38b0717ce125434384cb0a092f5e11d8f38868b302c42e8b9509fe1cec772804d0cd2199c1f883f5080a1a941fb834517da2f5c1218e878e6a022a1a2c321003a0084605885d172a13fc39d8ee5009a08ec04583450e6a313459c8aa70d0e0b1c0148e871e16058c5af4e8789ea0ddc309866b0c3a129c79a8b148e6b1b0c3d686ad009a1cd21a2cb9509fe1cec7728c0b009a08ec04586c30f5a1ab41a28167188e1cd6017839f00ad0d165ca84ff0e763b94605804d0476022c36187ad0e6a1adc338866f02b63a1c5af8a8d005e0e7c1a2806f08e23afe06a88609d0f08ec6058b9509fe1cec772804d1d7e05c45a18c471d0e2ada75fc23b18162e5427f873b1dca01340798b1515122be4743c02f1e15302e42e8431085e1f3e647816702e21f3c5bb4bfb82e2214a5e8c16f16b32d6407c8afc979f3d947af4b0f81e62e1a54ec3090d37042c587400980121a6c5f9816502de3bdc5aa469b8012199c34d8ed70bc2303a34dc4ff0e7600245e78b9516660b1c33486670cd61a6c5fd8e8d17fe1bdc60788dd8b3e1a0c49846f78cce)) (q (ReplayFast.packedGroup 6 0xb1c4148921123e3a343438f3a80232ddc61e8ec3058e0824093801103e507de5e98b5117ce2fb434386ca823b000c0048b9509fe1cec772804d0cd2199c08e816302ca059c0bc823d0106175404586c90f261cbc42e81f71d1a0be428282c70a3231a434382fd039e306228cc2c70cce19ac46e45059646132c58c42f9991e132c28241f78e76020c1638c5f18ae2c5c34382fd0516073c60b411d800613fc334866705f205cc0b8823d023a0bdc74686f707b603cc0fb43db965210b458c42f782e2146211ec2f7047608f461686f718790bde39d8bd317b61bdc5eb411d823a0be40b8817300062e5427f873b1dca0134334866701161b143d786d90dfa0bdc74686f707aa0f6c0908011014e07e47738b2887b70be41ea817309ea0b1c5878b5a87ab13fc39d8bfb16a10bde58b8bdb185a029c561411d85f205c434d85e5023a07de17b8b76823b13fc39d80030d9a00245ca8ee5009a04f408e8427085a2c9c3db411d827a022408e811f0cce19ac2828ec3157a10841ed83d50412088463f890f03ee2e8c76d86ff0d3b1e8c34e46cd8d9a10b45f6469b85f205c40b984ff0e76179434d8bd70f9d1a6e17c81710bca047c09c800300122e5427f873b1dca0134334866701161b143d786d90dfa1d2434d88291d1a214c5bb8f6516ca0f742cf83e103ee0fdc035820900fa2a32429c11f027205c40048b9509fe1cec772813b027a03cc5608a8911c63b62414c13916c204ec09e8ae51556238c7608aeb17211a6e27f873b0d350be617c88291e522c8a414c2f90cd2199c26585191d1a2d943dbc0f31631146600185188bcb13fc00186f70a331edc5b042f989fe000c2ea873b01062e54772804d0cd2199c0b78179058e08ec04585190d8a1ebc36c86fd10ba048400881f905f2315c6478e8d1e750be65ca84ff0e763b94026808b0d921e4c397800305f11756334866710ba3c9c62b8f411d95146609c84ff0e76000c041816f02f208ec1638b951dca0134334866701161b1436487af0f261bf4397885d0a32315c6478b711d1a04ec09e8c6915de2adc2cf8ec1041207da28cc17904760b1c17cc4cb0a0a1a1c17c45058cd2199c75e41798cd2199c6168c371d1a132c61740838d9a132c5f34003972a13fc39d8ee5009a21746058003168e2cc40bc823d0115000e001885d09fe1cec33486670cd6141404185e5123e17540b98bd3187a146439fc59f185d175633485050106199c33585e5123e24842ea885d06ee2e5430d861302ea1b5c2e88575123917962ea80030bca05cc78d8f648bcb14142ea8c0b10ba2e5427f873b1dca01342f2873f011517962f285058baa000c42e837709fe1cec33486130cce18740bb816502ce2f3c5e98c3d0a322c442538495185e167c26589d28107020c2ea8003181621745ca84ff0e763b94026885310f2022c41483770cd2184c333861d094e05d428286d690f317540018009172a13fc39d8ee50d8a1ebc36c8123014e2c4454e8afc90a717540018c0b10ba2e5427f873b1dca01342f2808b0e7e20a60b987cf97a608f461e473f89fe1cec5ca81750e6b1b5c11e869b90a62d422f2c0030bca13d40b98b0f1ec917962ea8009172a05d41848b5901e6175433486671646132c58c83f50e6a0cac58a45d58006302c42e8b9509fe1cec772804d01be05bc5c38bd3187a08f404586c50f5e1d2428c8c7b185d14665ca84ff0e763b94605804d0006217461e8bd3047a022c334866707ea1cd41958c2a8107000c42e8377172a13fc39d8ee5009a19a430986670c3a047c08d808302ee058c0b28167179e2c442538bd3187a125411e89d30b3e1792282c23d160e2f9c24a89d30baa275a041c08302de002418480a596b203cc34d40838272000c605885d00122e5427f873b1dca01345e98c3d16b608f409d813d01162b7455186c511c63b043d78b8904121a6437e88288007302c42e8009172a13fc39d8ee5009a2f5c04586c50d8e1b243d787a30f261b6437e873f0ede020c0bc800302c6059c282851910f204843e78011014a029c0f98ac1041207245f88b01041e2a2243cc16702c613fc39d8b95009a19a43338ee3058e3b245f08b0717ce2f741d2849507ea0c841bd45059dca19a433585051242049c05388788a0b3b8c1638b0717ce1a1c24a85048a3304e45ca84ff0e763b94605804d10ba2f5c04581790006059c0b180830d8e1e8c39f86c50f5e1bf436c8009023e1f3c28c892303922a44553820903e62a140c48b00954f19bc334866d0cce01dc03e801d008a0fd420a4a918c3a184c1bb84a70cd63b5c55e800b1511248e30e861306ee129c3358065027e3b5c57b800b1581146627f8b950e763b940048c0b10ba2f5c026808b02f2000c0b181670f9e311c04186c70f461cfc36287af0dfa19bc334866d0cce07244918c4d1db22abc54282091d822a9c28c841a950b2e5427f873b1dca07cc0fb818917462e6c2cf8b8c924700a4041892307520e946394923972a13fc39d8ee51816013442e8bd710c3022c36187ad0d5a015a3e7c61d0c260ddc253866b17da2c1c0058be682f321745ca86690cce3b7c1fa873506562ce2001c083172a13fc39d8ee51816013442e8bd701161b243c9876f00062fb45f08b5102f22fec5f386870a2e140a001c003172a13fc39d8ee51816013442e8bd70116) (ReplayFast.packedGroup 6 0xbee333866b0db20b1c17d42fd8006296c16382fc8bbb17745f342f78cda19bc20d87cf05ee201437b828f0d362ef42f48bc6900b201447e85d10b96241217bcbcb051e19a463f82f705f20fec46647b780062a0c2168a5700a21eda402c6690cce238447b83d9119d1a8e309861b0afe000c3348a57150629b462986a314f51a7634e86ba8f9f19b4337841b0cd219ac2828b1d15120fec485897f05ea23323dbc00314ae29d45298a43047e00c41fd80930e972e7c038473f8dee17942f683150e7d1bde2658505051e2f0a146c28d11ed07ce333866b051e2c5c59486f703e50bf600186670cd6295c52482fd1505020e3348be701061d2634388e68db32fb430d861317b615fc36c868311f50a3614681db182107de09e8abc824f0b1c333866b024e167c498868703ed049e309861b0afe317c64784cb024d1cfe5e582891851049e334866b058e17b4093891c8e6b17a447c45dd97da186c3098bdb0afe1b6445e426f84de1772397c5ef08811bde37b8b288dff144c5a046f78b3e2c1a36ccbed0ad22e92366c6db0d591b2e5d781250cd2186c30986670afe30b42b489fe824f049c5e546bf8aee280a352c6690bde1a1c50546a38d0e15a4501469b8cd2199c5058a050ba228022f6c6690cd60b1c34389208bcb19a4333866b18ae2f9c6478e8d058e1d2c63445d584723b1a2e9c13d1009140e39e84ff8f5e1d221f2c04d01161b0c3d686ad00ae001439643e3974a39d454a43dd954639d45e943db8cd239fa1ebc66b1e0624a21eac66f0cda01941fd841b0cce19ac48789130ba2243217ec28f05f7167c46242f797da39d455e408780be021a11ec235047e2e9a043c0a7051e021a0fcc561124d07de5e18c8f0c36184c333866b18ae15fc0f9c569124d049e2b28c92824b1b5c61e411d8cce207440c85cb10290296637861b0c2619ac2bf8c4f1255004e34b86fe80171084026832700150046026800b874a0df2004c61b0c26199c39d89e68007199c5ca8003011a02640048a8b167e1a942f08ede8013000c04c808d0cd2199c335801102ca059c0048b27001621740528013186e31a464782c70e95004e052800b0006023404c8009164e00440b286690cce19ac08e891f1242004c343873e8027002c3358669023a217400881631652004c48b84911911047605280030132002442e800b011a2c9c008816702ca058c33486130cce18741638b11187a30bc2cf84a11e4a30d2052c4ff10ba002c008816702ca058c39d866917a62c1c5f38bed0d0e004c4eb849117c9004e008816702c6184c30e84a08017000c046809900122c9c008816702ca058c27f873b0c2619ac30e817901060294163885d05f2002c63486870942319c248891a801700440b38003011a02640b180a5099603ec64140098022059c0b281630006026404684ff0e7619a430986670cd618741bb84a710ba0024009811d058e247c48b8921024e167c343812500162c8a093cc8f092a2ca208ec61d0c260ddc25386690cce30dc5888c3d18662a8c24a86a50e7e274a009c61d0c260ddc253866917a62c1c5f38bed092a1a1c4eb400990ba187400881670c26058c1bb84a702ca000c04c808d012e13fc39d8013014a0474163800b024a132c0048c068017049c0058ab70d4a31da005c66b0015049e55e86a518fd04966378c690d0e3bca004c4ff0e76000c04680990022059c0098165023a0b1c0b180a5014e21740428b951dca0c9c2658c8f0b3e00240e48b9a823b30dc6198aa309962c2a052c50515121a9458e401397ce2a645f084cb0d4a2f72008c003012e02545aa801106122f42008c003012a0234546809916d21a945b284ff0e762d4442e8b770b3e19a4333866b16b600441638325123e2d7c1eb840f121d00460018095011a2a3404c8b690d4a2d9427f873b16a221745bb859f012e2d540428b951dca2d6c2f682c716e205c457e80a7001207245a54009809a00b40c486a303f1000e27f8b950cd2199c001800916763a3437b8ede8013000c0048b9509fe1cec772804d023a00440b1816502ce08f42ea808b0d8a1b243d787930db21bf43a4872f014a1bdc3338669014a3a34092801305fa029c09382c7186e1afc61740139652004c61e412597a62c1c5f38bed0d0e0bec18a8f36814b2c5c5ed8c2d0027029c1638126802304740018b9509fe1cec772804d0cd2199c335801302e605c411e80a500220bdc74683d5024a1b643d786c507b6022a092c123024a029c1638b1080230294009817102e6047400186690cce19ac0f9801103ee3a341edc3db114a0b1c490891f0ba63cc20fbcc5f16c22ecc213813d164d00460f980a509fe000c0098173047a05c408e8009172a1cec772804d0cd2199c04586c50f5e1b6437e8749002207dc74682fd014e049c16388ac85fb2c4458c83dd07c907de61682c7105107ce1ea8012814b13fc00986f705ed004e00184ff0e762174009823d02de1cd2009c85d09fe002400185d5023a2e5439d8ee5009a022c009830902de0292009c6c90f261dbc36287af0e921bf436c8ee50cd2199c0f981250246004c0fb82c7185a30f474683e5185d07de36487930ede2f4c5a88be717da1a1c281851517c907ce3348667027207dc00881f3185a2d6c746813b027a30bc56e8aa30b3e01041f183f700f107ce33486670cd6)))) (q (q (q (ReplayFast.packedGroup 6 0x8f4045800900060744525408b8012000c338808b14ce08f4001811c81170024338808b047a0bdc163808b037a002439d867105f220cc0018a5f0ce219a4336866b14a6089c0bc42f9800639f217bc0090e76022c001867114b608f60e9831683ef008c1b941bd8ce20c6c0048003023a022e00480030116217400481d10e76000c541851914b504760e88a66811707445384009823a059c00440838ac61cb2004c009165e014459e806301062cdc11e8b43037a07dc5a38b3d00c62ccc0a58b3f0d4a027c04585ef07b21b0c3d6874f0dfe110a0dec1f703790a360b184a083ef2cbc5998b430f622cdc0018a4b00a208f4338860b0c36184c336861d062e076417d8b2d1672156c17b8a8b0072016c5a08b45078a151c59d849d0af6159424789de837b2d0c3d88b37165e014411e8b330006292c3338b3f013e022c36387a30de606f40ec8b2d030e0a320decb2f166e2cd414487b88013020c0de8c2f023a059c0fb8167175e017c3388c370856132c18b800314ce182c30d866d0cce19ac0ec82f905f630ac2ad82fd0012081c1e2801b00b50bf65c48bf30ce219a43368bd3044e082c428854718750bee01f8e6a85f32fcc0018a6703b22e240c3823300a2199c619809f051b3d2c39641f7986e132c0928bf30c36184c2bb8c3b0bd61a6a0dec11d02ce2174041861b0c2606f45dc8bff18de31a4343857718da17ac2b18a34837b020c3388317023a217430d861303ee06f45e18577051906f60fb81bd0c36184c15d8577051a32342f5856315960f5a17bc21101223b12146c6690cce132c343869b140e07e62e58a0283ef000c30586690c36184c3368a831796323c0ec84cb057615dc2ab8c9303ee0a3c0b18b2883ef2384472858111bd06f66078c0709961a1c6078ba70cd2186c3098ef90d7d05e6105883082eb167c647412780a206f208ec0831e55022e04f842501150296364808a8107187c30986670cd618740418b37167a2cbc0318051047e217462d8b4710e239d4101842d165a2a2c1048031014a1d2c0478f57165613d4343816305562be45a084a1051e124446d40a58006292c1fb83fd07f62ce459f83c70899020e001861b0c26199c335805f014a020c5338baf00a21bec42e86b1024a22940938bd307ba081c0118577187639b42b1811d1865049e041885d024a2ebc617800314ce029430f861b0c26199c2cf812705562c442bb8c3b03b6158c5178c10824f04945d783770cd2186c309866702e205e42bb8c3b0ac627fa08ec0930e59020e05280030c3e186c30986670cd621740418a71177231bc08e82ab16320a3c0938bdd040e008c2bb8c6d1cda158c39a8c62824f31bc30d86130cce19ac16388cb118a17442bb88c2823b020c00181f914e1020e42e86b1014a19c4337861f0c36184c333866b03ee0aac041816702ea21c473a820702b6008c08e82f900be000c334866714ae29245418a4f14a6290c028828f085a00c409e808f0fc23c2c1ec87dc823b19ac3338175040e008c00f801b04060824338866f0106059c73a815b10e207a430f861303ee0aac42e80a500be182c30d866d0c3a1edc20d85770aae0e3c1e1865d09060a34402811d024e0a3c5de83d507c50476338866f02b60bd475f811c851b31fc55e8c9307f6260a0bac08302ce07dc42e861f0c260aac0f982fc8107187c30981f70556217405283770c36199c3358175010607a473a820700460a3417b82f98aee39b217bc0030cd2295c5248a8318a629ec1478748851b0ddc30d86130aee0bda041c083058e1cfc2e9408397da2e94583828f010507de42e80a506ee199c335816302e20a3417d83c51dfe016c00d8039040e19a43358383058e0be42f285ed0fda07dc5bb42f98cce19ac26582f916e22adc2cf813d0fdd174e33486670cd6231445f859f05f10e0e5f68a9916a2174c5f342fb800619c43378a8318a629ec52785ed14b639d40ad85d314850a360b8816310ba19c437b866f0a4a000c3348a8318a629ec53a8a4f0d0e145c4fc41278cd62bf458e8127151107e60b181f38ce21bda093c13d07f61faa052c05f17ee2fac5d986b1014a30bc5d78125185a1bec1938569024e2c4405381f30b3e2f4c1ee8871171200c400b86990f5e1b1439e808b0706023c5e741f3824e2c4430f861305562ebc5f58125185a15a40018a670c3615fc333828c824f2ebc5f58125185a15a4309861b0afe19c4337866901be058c5c38b5b09961b2c2cf8bd307ba39d409e815b100502963098beb0c3615fc30f8667024e2ee46378c4f0db22fac6378c4f0c26186c2bf86710cde19a40b1817118d21a1c0528a03058e047c5ee88151cea056a093cbeb0d62184c30d857f17662fdc02f86710cde187c333866b0d460aac09381670bba07cc0f488711cea080c103815b041206140fc82fb176e2c145a783e316f60c9c053813d0062023c00b869d00d90bee1478b1715fa2a242b4808f0e5907e60fc8f151e3207e6334866b1186238408f87de83e7184c30d857f0cce19ac17d81f3176e2e945e382c70b3e07e22eec6130c3615fc338866f0cd219ac5e58b2918be0a3c649856511862384771811f1cea056c3ef412797d6199c33581270bba094410146a397d619c40b181710d461bde0ed83188db30aac58c828f11ee23ec2e688f883e70a3c0f982c7160d) (ReplayFast.packedGroup 6 0x82c69d4a4b85e60c6a524cd2b041a376a521c52d0a9528be1ec85a0940f14b40f685a2940b0f642674a038c863aba500c455095a11e24ffc1ed07b238446d4828f1bdd169e1ec85a693f311e44f3c27313af1b0c3b0472b83da0b342d186a50e55274e014879f88521e7a498c9311b7d257e4af8d5d027e349a402c62f100925fe31b8259056209cc382c7050529257e09d813d1a1d191e32386d49263350409e8dca925b011403d4197832e0664313492b87de0fd427280dc92530864493c18f03fd248e01e805a923f1a2c48f49218b2216344b3491f8d2228d248ec5870b16160c4af491b8d22245e3458974921f14b42a6490d9ada35cc2cf8d669217346407d8cfe870314142de83ec8533108c1d2879907010a4614885ff053123f602380d891df24bc03640a38146029c680414b8462091c0a588ee83eb08c40c4820b03e910c6218856106f90b5616a81fe91f70bfc13182d691ef13cc03a815e91cf14ac2a548e589d2120a06ec46709b9035e06e801901ad2386310855491bf118475a48dd88c2120a467c32f071d233629181730631232e2a486d70f1d0b0e161866486eb14dc0d4855686d70dac00e8374918b1b0c13848c382ee148a45fc507089a148245ec6a3080522b62718461090922961f5878a90f31d643bb85490c0211da438c4610911214e1b1848890a3193c152483386ba117c243483186ba122a414c2e703660a1240cc1670a41205622f8484900b0b9c33f480385ce0a023f7c3630ab51fb6759885a8fd714cc22147e183060c623efc35d1d351f7629b80248eb71db43ad84788f9f14dc29a80248f730b8c33f47b7819e0a0a3dac1f30e551ec612b82cc8f5f094418b47ad8a5a169a26ac45709a91d0e028874318062124766800d024d1ea627284de8f47011403c47a18d721cf23cfc32707561e6e1be87998d9a015a3cac02f012e0edc02b47938a72110a3c8c03900f11e2e23384e10a0e136a3afc5bb0ebd038e24880e28a8300b402b426f8a8209ba2b5c021015a02bc1ca856b0ade189a199c3330662189a3c4c3130cfd1e1e22f84828f0b096c13f477b861e19fa3bcc047015209f406947738b7a16c23b8c5330aa91dbe295854c8ecf035406e80ad04fd1d7e29985b08eab14e42bd474d84ae0b223a5c3ff00dd1d262a9867e8e8f0ca41b64495892a038a39fc01f036d0b1603082c48e6f16c42998541036d1cd619483948e6713bc33f42298d2e015a112c2290cf60892398c0af1d691cb61ac85c11cca1552390c32906e11c262df822a8027004c02b47058e461c5a37fc2330553024401882110df50a86150861905511bf67878f52858b08c416246fb80ba3bc237bc05d0e951bce028872c893f127c25046ef80c224b2376c4251e591bae11a824c810f08fc04346e7813e39da008c42300211b7e1dd8e8280af013402b412180be04820ddc051037501c602e807083eb01840fa412380be048a1bfc05306fd0df6029837c80db017403643e180c60f821bdc05306f50e060298380837f01440df40e3809e038a1efc06307bd01be02e806e82f318a40bc46d98f521d9a36bc7a90ef11b2e3d187848d931e8c37646c78f5a3c4a362c7ad0e8d1b0e39987208d7f1ccc38446b18ee61d7a353c7730dbd1a963cc87908d471e643a6469d8f321dea2eac7b50ba91a6e3da878a8d331cc43c446638e621d5232ec7710f2919163b887868c3b1e4c3b7460b8f261b9a303c7af0e6d17b63d786ea8bcb1e8430345dd8f3e181a2eac79b0c0d005e35380168ba701442ea45b9808a3d3a2dbc6290cc516d60238e908aaf18ac2ab42838c5e0a0a2d9c6670b650b6633582d8890b18b424244dd8cd213722d8c6670b6d137e33484de89b719a426d45558c5615522aec62b0ab9156631585588ab718ac2ad448b8c5a122a243c62d090d120e3168482891318b424445198cce16d2282c6670b71110e33385b0850318bc14042858c5e0a1213fc62f04fd0b6e33582da85af19ac16b408387a6020a216c6451d51064e317819288570cbc1c6400380062a0a1f1c00314f10f760018a7087af000c53143d58006297a1c1c003149d0bf60018a4285f3000c52542f7800629fa162c6ef03e909be29f8024847b16f433f41f98e3a07ce3cc870482af170433f415582ae19f40aa41798c8e19720bac2350136091a0a5ceed0df9047633e8316810700240b58083001219a430d86130cce04740a58a070bc228142bb81790dad052e08e814b001205bc0b9830905e614142658f5f01ea308208ec00902e6199c0ba811d0bc2316a0bac0090cd2186c309866702e90476265885d023905d62f0817482f3173c4ff41758aee1b5c34d85cd03f1020e1288ece801300240b08082824b01740488211006201b2041cf2b0012046404182c503a2020c39d800314e2296c42e859f150504760ba8be6811700841b94083801205840048169023a04640a580030116299c6178baf16b6018c0eb8b891876061c0f981e907ba023c0bc86b1024a229404141f397a6167c42e8124811700240b4861f0c260aac0f9808a837b19c418c41798cce09ba08ec04f00a22c12045c119029605a4001866914ae29c45278a4900a208fc031828f10ba2a0c216859f14b63b3c4388e750412294c521808f00621d2c1ec816d11ce1a1c53d4009800619c4004808b1496)) (q (ReplayFast.packedGroup 6 0xc6a134c26905b109ae25b84c7128909a6134826b004935ce1fa841c9adb06d42ac4d678c5619ac13485370c4d357632681c50a6215da6adc1191cb92b761c6857a952305cc7534a238b822a424b6c62b0b822b724aecf0507951db633087648db31db436c8ea0918b23142c6859312b92316511859112d917fe2ff88c4979702fc5e54d5594be239a4e8c4f913a1237627188dc9aa70d8c2414d4189fa13e44ee4d3b84020b72695c4fd13b1349e12a80bf055e3a940a24cf18d161f62666c4e308c2120c456832b00920dba649c537034e155a647c33b09053236636890e9913011c24442d784020c0416b4c8388aa275263fc69314292b763358adc8d1f25dc347895698f7012c1b84879868621e25cfc1c5173d31de035814698e718243068574985f0ab43324ab7897e2ada4f3c9e708f91df6617877c8fbb095432085d486cf15742ab83670fb931be12a827098db297c13c4c698c9a0a9a633c4671519318e4f38b9a98bf195c2a54c5b8c960e2424e4c57808601fa629c255056209c225cc4ab09722762627c52f0ba21682626c68b115508560ce806b0429311e3498806917b01ac45e871c987b28b43478a1298770b7c13182ff05b12e7e3268b9e986f297c13b4c338efa1dfc36186b1186609da61ac1af044d30ce302847a985f1ac423e4aef95de1a3c34989ce985b19845e54c2b86560fba610ca130952278a60cc64b0ae9305e19783ee8f7319ac3dc4be785d22f9a5d3c02501a62e9a4e8c4fb13a130462c6858f12dd303e15d82a0981702ac0694c0797fe1a3434589ca97ff273434889ce97f73ab45f9cbf317ee1a343458a1697ef2fcc50c869114352fce34786950d2628fa5f6c89f0d1a22825f5c021003a03625f3c251045d11a6234802497cb192c24e4be19d661d32548c35915212f763d386610eb209cc302847897b71a3445d4bd7835e15724e2c251035e08ba4dec9c50b9e26f23c7c78f0e3609e24b3c5cd0ba2259a5e9c5cd0ba226fa4cac4f909f62652599c02504d611ac31346df96661b7a5e8c71b0ed92f3e304867e9387172c4e14a6d84ae29b24b2c96512d92f2e1588a56944f289c346868b1471289e5138a3c978f1a2c34888b8978722ec34688b6977b2d0c346869111752d3e5a7847c96df065c1034b518d1620725a1c8b90d1622da577c9b10d1626ca403c68b100d145e28b85130a362dba525c1771495145e5b585171901293e04c8aee8df7024437d4a49949e292214cc09905312d060188b5095832d045a149218c5a2b023a5c58312411bbe049874a847708ec37746ed813a1bb2375c09b0dd52ee62c088e690530afc4144bb78cd219ac09b80210cce0fd40b580088fd716ec3f54bb3808606da5d7c3f107de11845d3c32b09112e9626e862505b92e8e0ce8214973f098c1514b9b818628025cac33b11c92e4630b8ea8971b14cc2dd855687030e042d94b89841605d25c3c5ad0bbd2dfe1a1890e967713a4242463f8c7e18d431d8a368213042464b4a1f8b1e16242c98a1e92d725944b585cb12e125962e785cd12c92cce4b48e888dbf25a467c86df19f525a659d8b3292b716042c7858d12d124764b0891d12b52dee23084dc925716b44954b77806e0ebc2a3834696db08d404f85f516d92dd665180f91aa52dc625684b1096e26c25b4c4f302bd2d962778488859f0b3c10e4b619c7638b42cf8e0a96bf07542ab4b5b876e30fa5acc55516ab18842444b51842201c25a7c7610d8609e25a5c3a7076633925a3c3110a452d0e5a18e41077e390a5a1c3b5076e393a5a0c39f07560ea47244b3f833a09e459eca5f0a9d2cee1d483ab074a394259cccf1073633aa59bccef19d20e7467d4b3594ee0e9c53543dd841e3332041c08307b92cce59983bb077a393a599ce4b077e39322bec5310aad15e62be86150af12cc61d48e28965f03cc6a9485389de214a580c18716010f7e19383de965b06742a7479b802a00143cd47a18f4201ba595c69508812ca62e1867e964f3d441244b2388be128a58ecca701fa32ea58cc0f5192d2c5e0758cae962b2c5408580f301fe354258acb151ab603e46a74b1581da04146cd48f785e223da588c2df06352c3e273867e9617030c42d871f0d622802583c5310af52c162d685af0ae92c0611986f295fb0c8c1cd837a95f3061c120812695df10fc114875295d700e402d4ae588162b8619583ec95bb0b947314ad180920f3c1b7421b84362b2e0ca8200958f0da4023855a866f0cdc1f74aa382fe2a8a47dc6a50b41222634d87168ff30b7c47d45458e2e1b0c2ea87ab0a8a196a3e9c7d3017e030c3fc47d38fa603044444ac38cd60b7c33f4ac188be193c3134abd872a0f3255bc34108fa1d743b0869d0d861534301827495670d04557c52d0a912aae32784a0954f17f42ff89f8954713b429247bb8cf61eea54ec67b0cf22a660ad8159008201ea54ac21d0ebd2a462988554951b193c24e48cb8a5a232c2d04a8b8b9614bc2d04a8986a20d84012408b8032022a542c04500fd2a0e296854b118b23143bf4225835a089253fce0d1a8a083470d4a7b8eae1d8c24b4a7985ce09fa53ac4490a5111de2ee86b108ed29c60f68e0894db1ac42ee4a679ab6355409e8d0c94c7152c52fc69d0e39296e12a80bf04e5295e12a827294a713a440a45d98bb219744314a4f841e) (ReplayFast.packedGroup 6 0x329608680f7194932de65b80f31b2d32660bb8f8d028204f4274852302da32640868d56963304040bb8b15163222227c9c04b004a0d547b74f918aa23dba0a5c1890416052a7c7c50b0a453e3627481771f113e2e0b9831c9f130bec2944f878b8615527c2c03b01b13e0e19783949f03158c57c86f90d3216523a1c74306fa003c00a86f29eff0cdc26f8c2b0ab13d562dd8f549efb013c02882968f5f0ba43d74f7b95d607727bcc3eb0f513dde05480e89eeb031452b45ff8bf617fa593c097164e015a7b9c2550562318a7b8c04b03ee06da7b7c04b036d3db613f867b0aad0cde310833709bd3c4e312861909413a7e7898e9e9ed739642414f6986060c727b3c60109313d9617387849ec70b9c0d987849ec311ac25146498ae20f3215bc2b70c911e1615b878490c3012c795472f813e1cba00bc745002d013602688609ebf027c12484411ebb198c38a4f5b87f22dda57ec42f15f93d66214832706f5066610181ff0332110a7abc5bf0a6606bc2ab4f558a6616ca5bdc4e316f53d4e1ab892c9b4703cc6d14f51812e015a7a7c1190cbd3d2636e81428bbf16742ef4f4789e23a727a2c079045d2dd62e18b550ab5271617489c494eb13ac53a4b418b862f5a3f7c5c10fdd2c5e0488b408833138458b43758b860dd2170c2e116e9105e20c8679082d3d0627485289e7b0bb40d6827e9e7715546498a8886db01241b64f398e323cde36e885a9adb099c1328531070e2a246b689d49e6b04146bc8cdd01da36c259bcac1166d3cce072838f09453cc629a83550aa9274e04689d29e5f188c30a82a49e23016c0f149479e221a2c4a34dd18c623742702c17f09da38126a0c1710a4527de0af815b015623f24f6c04901b126966a089a513ed18fe31f89ec9c0b148c0b68154997707b41094b178a0e0372444cb1519762c5c64e47bd9112168a1eac7bd07a9377e1bc89f29bbb1b0c6ebc7ab0cb537561aa8463091134b66968ddd041a375269ecdd71c0a34f41078dde9baf375c10582111a69375e697820d1bad372e4ce8dca9e5b07b416446ef80661bba5bac25d050104165ba810501de32ca1edc15b02be0f6c055816b00920024795c32b00493c9e1f985350656156a6afceff1abe2cbc6514eff9d9232cc07f8d9c9d9303ac0768cbc87b7008c0b583db0011374631f8efe8253374467d80f31b6d02ee094815902c602ea641cf2710d9269e7648c83134d04b609684dc9e5319344ea86269c330ca4748426b898a09aa05ac2a7016a189a6f1ce191bc6082c7044f27947a07b449b4e9184be098401249d584ca2752739c0451ce52756133802492771304262893a934b13ec4ea4995932a2692705c4f7134526c67058e911361310662082a29e4b193c23582670c4d3c8e2788e59004a031c2424f1d8c4a0a8a4d2c99709fa2692056c0ad015e189a36cc1190db13c6e2df86670cfd18ee318863a9183095c12a88c093db18cc4f64f198d1624d25d2c2f103f63c6409984e7174a05cc16d4f1992da14cc2df81fb0b620fb419581af0ab53c5e31585bf0cce13b474249479e2e12fc4a34f17934612d44a04947895a2532259c9f1096625d249ec94712793c4678884bf095a252a78ac9cb095a27ba41cc4c1098e20e2789c4c1096e20fa781c8df1e0526763258576928f12fc2568946927b267425a893c9e23268425a893e9d3f210c256884c967b2cf41384877856621da354c64308b20f6427e86a91d3d3c3e251817109393c2e318863513e13c26318863712093c162c1858d115d3c0e276835708923ad4245846309da14a40a783f5082d04ae5fd817f17f613b409585229dff18e44f54efb87de137a77cc32907213bde29685a09deb079449181de8b0b16145194ef39cb22cea778c651144d3a7e27e8e9e9ddb1e9c32d4ee7857e0c62772c0e11b6111de29684769dc709547544edf88921e9276dcaef04fd3a7e22c8e9e9d970d0c7654ed9830604cc54e4ed790d2067445b4ecf830613b42944ecd92ee1a344b94a919d9a2832095c2e502562a42766c68d141118ee31d863d11b13b2e1a089389d93115c22c89a09d4313c424249d9896e2762437c2b5056621ba257c4af13312fde7568bf6986f067461b890e8f3b0e2c2ba47658c8613dc22c879d0eca3a822ffc5ff0a9511de31b84769d8f14f40e1857a9d8b0d4c2444ec383d2169a647ce5909092bbe0d281b100490e1e32681c50a760e1c2bd47a587120f222a2cead15dd11de12a82b10baa11dc2a287a504e2151c32d44d189a21c5a5b4c453191d1db612a82af18c5125e139876d092d2ade0618ab680e701cc5b44ec184aa0abc06182729d7f04640ac4ebd808e1cfa759c4f10f0d3abe29685a29d53067454149258cc21b4a36cc45909ee1b6449249f984aa115c4fc4ea582b2056c74dc04101b129ee22a8a7a9d23130c49f4e89816a03a2743c1b30ab113463b484d09d07393473fc04502b91b5630c86d49cfb0d842ac4c638186318a73bc5311cd5393e3258e4e9ceb0e241e74e718a621562735c3891831398e3268e4f871215ea5fbc68b17ed393603d815c9c87115c72e4e2d8036008c1b64e1b836a1572708c537034e156a705c4bb097e255a6f7c4c51365376e0b18e709b970e342bc4dbf825630ea44bc5e10ae92246448889d09ee225a448c4fb09f222426d4c31903aa))) (q (q (ReplayFast.packedGroup 6 0x33da4d8c9b11277131c49d49ad898226b2050c0a114cd20864108cbd1b9a03e46ce4821963a03ec0888d9a8f9703ec083810d1a9d1f1e41087cb01861f1a410c0bf01822082273c0e7155504b6273812c87f30fe46c383fd1a2d0fe61ff83f91a293dae6488c590ad22f12664c04b06e53176022862b0c5a317206dc04901b531761958cc883ef18ac316801b03ed2f2662a8bc315c52ed65da85630aca31725dacbc90ac22ed2360c6c1088132960228ca49633348c1d183bd14d52c5606180c10fb11d6e22b875b099d222640282eb01ad03be58a88891632326c0778ca6945f14bc5174f1d88aa12ac23c4f0586ba1e1a418c4e9106127162e189c4880710041d784028e0b190c07087049dff11643ee4e69820e3bfa0fcc1f91975046e08d86a099e715946794db98c4615626d7cd050a8e34426d6c4e109bd0d9e2e083669b57185430c8f6c9b4717042aa4b5589de0d8c5aa87ee84d311b43d44135804a04d41344d9783f60b8c03c822c835314dc0d487ee91d71a4c34888ea9a4729f46918c789aa718a4316862f116e030c4e54cd1874a0ec46684d258d1622e2668ccd118b1348e1d28c5891473c144518587114d338e04c80971801335e3018270826704cc61d4bc399ae030c5e14cd9813e091a5e1c6290c5e13045e14cd78c5218b46034cd58306148a668cc4900963292667c3b50776310a666c18718eb08cc09345158a2e2d9c28a851b18e933262058372879f0f342dc83ce996f0f046244cb1818a22123d0c0931eb20fec3d04cad8c5618a431788a9018a20324dfc28d137d32ae01f8720994b18ac3168720994328a43468a2c981718ac314862d1372272c2c7893e93ff18ac314862d101127ae15d82a2851b18243078167051926fe33a8f8e935b13144d54867898a26b2423c7fd01861f5a409c4c10fed20264dc89cb0b0227023fbc62b0c5a1fdc2c3858d13691fde315862d0feb26dc2c189be8fe7204c2c0881a89af193415542cd84ae07b41664335866a135c1fa47a98f521fa60b684da8fb706bc2e185568f9313bc6a94755846a0aa2388c58d10111ba62788f6a8dcb00e403d46e394a613a41eec04909050b2617a8259059102861ee80a1027e36e2370c21101221a7c38782468d7b17042ae460b89e212222d5c2890451136633b867502b10f760a080a0860b27ac25689c0845308fc0df42238c2e3c7210ec5ad04010646046805682f707140ef413d89de122a09dc5e10eaa178a050cd250276348a047c4e9011e05dc7ce408f9f1a32840bb886709d2148c09e85110c5a028410482e91d0a023c66182231f4504860bd860b0e21023e0478031032102867c68ca1024602840908cc28247335409180f701ea3372091ccd5195e043c65940a18246328427481770dca14a409e8f8d0a2218b40508031043a083c0bb88670092302c65b82e705be034c00f81ff19aa1362050c511011e3e3409e86e502ee13a42948ca1024600c410e820f0142219c23f804900ba18b475a834f06ba0f04114804f01e603dc07a817b19a6337437083090ef6338c2e381cf0b56332411f8f9a845308a46598cab021e32bc184830f057e034c00f80ab04d207fa10ec08f03231af40364123994204f47c6851107ba33440bb84e90a463e2c090c0a102ee3e343728ca110ce11fc024813d09d218b413e80d3003e02ac7b782bb03960d8c1ae85530fb61fcc09187c9158619fc10e84df0fd22a5418287f513fe1fda050c177011e3e343728ca110ce13a4294852308fe04f4288862d072e028437483291d020f740bd81210dc6064435c812519850f761ee810d01e636ba1eeccd71959064613e85b503223e443134121811e05ec37186b902ee219c024831f19aa0b9c16f80d3032e007c05683dd1f22330a050c39702ee219c024808f181632dc7ca82e705be034c0b6801f014232940bd86e3108e048466a81ff09b20b1c66c8cb101fa338a26ccccf01ea32aa091c177011e3e343728ca110ce13a42918529009204f428884051cd230ac26484d9199a32942dd880502f6034c37180a1108e048a374cdab072e05dc29485110dd219ec206831f1b2e33466688cc3998604346d14cd1811e049435ec6bd0c1605ea374c17710ce01240478ac3100a034c00f817b0dd21c4c0ff8f9719a136ae6d680f319af03dc66b4cd199a204340798daa9987330c07b8ca899ab043408580f31b6133466698cd1074e33527d2c01f01a536b66d78cad075236b26cbc04904fa154c6cb4fa382e60c6a7cec52300ca3e727d0c68b1f3f1a4440e4f9d82da2cba7cdccef19ea10a43634d41815a034a650c4e902ee35021eec031024a0f740364b2f85d6056a372cf8d02ee13a437281030a4605c46af46e5811e3e3409e8b2f194200a4288822982f608a43724ca182ee3e6a597ca53072e3d347c68b2f194204346c24b2f9f1a05dc5978f9b9f3205c47cd4b2f89d205dc29183a902e22cba7cdcca3192f03dc64b4f9989d2148a64cc4e919313e5e1068231048d065e0cb81fe9f2b0c1c6054ee782da148a6cbc36f0042034a65bc30f181719fc206844c827b05dc09e867b18163b9c2748177193305cc2914c0b9932012409c8f8d1816012465b42f987823d3209ec4e902ee32642918049027a3e340b682f9100a32de09e813901a602a4652cca5196d0df6193842906f9) (ReplayFast.packedGroup 6 0x2d941da83ad19d92d9671f83bb19c90cbe1978e40967b13a42904b2989d61704224835908292c761948edc96030bcc5014af984b2280a572c17306f52aae05e8ebe943f0d645eb4a1d838a303a50dc4ed19a91ee62e287b8916b12dc77247e18fc22392459c8b51d5a22ca4d1c07d00190cbe1978e4a932f170c17482511869256e062847c924b03140a1491d8a96297c3ef490b9416047c40e488b9c1e351c1068e1c8ba3222c51985d11471222e2e685cf1461219e51b8a3f0b9628f2431c4c1134521262f18442904313bc24147e98572035a3f0c5211bb6148a3efc25704ed1b566368bb885830b9c16086d504fd021e2dd80868eef06743bb866119ae152a3eac33b017a30da3e6c58f0b1a25da3dbc25716791e761ac86bc8f331fa409b477380922fac1b847558036007c06a4367803e008c716836706e11d3e13e88fc8e9703145a7415d808e010c0ae47458f323d62234c0af08d1028e0518c0e8e87010403c4113817e0abc089892514ad1d060b984a0845b16c4572822c8b0b269450d410f821e287c2c285910b1628722c2ca1f1452150c50f85848e171f3c2ac46f98b7e07ec171822c81630bfc61d80b11e011bce79d8c930f9e2a2470d46f19b723ada368c5590aba188c33d82828d9f0d0c2a4436586ca2d92363c5311cf9197617881588cb30e240e285788c3b14ec3ce45d79c4638341638dc28b5f131c71b45ad87122c1a2d5c1c5188115b61c484a48a37008400e80d28a1b143406080c30fa914363fd80bf111510fe5b8843f098213144cb45018982219a0dfc1bf1a7e34c41058d3689ff206c05f88b6899319ec18b443f96e210fc4ee4495889239e221fcb71097626821fcc2df06310fd679a80fd07ea35440838cae87eb03ec0788c9c87cb185c31282a486ff18ac594437b85d61f82197ca67076233ba177c05d04620834125412382462082166c257033a0b340f68ba3027e09da167c35702790b262e1855a856f185430b87de85470bbc3db4289971a3dfa11cc1ed059108761f587728213188c30a82a2820b170c0d7857c81fb041407e8111021105060a0875484330bac18d41bf837e381c1078de0837f08441068dd883770b9c15b410f923a1d2c4ad8972814b00bc1d8828a813b08c41674099880a1132044c02d0929021e299855a810b0eac21840638b5a0fd2030c28f037501462b685730c4d00361448c95001a0e5c0448d1700b600fc68883af1a39003668c80891a2e00342128d1b02e233fc0b380f71a0500360068d0306f6343c0b78cff01ee3462006c0891a2e018402885ab1a0e00340b08165192a3404687805f047e0f92030c099013a0872028c55f010e344c0448d170b56341c1448c95010a340c03183c31a3a344468c85630a36347c03080871a26022468b85ab1a0e01440878f83091a06fc05286c70c3a1d3c21f83f71d1e132428685011a3506fe0438d13065e16ac683823f0472343c684816b02e624aa087c0891a2e16ac68380511a2a0fe4192843f0ea61d443a7873909fe1b1c7ad83e1047208cc682859d1a12342c0c782190401018e0438d13024e0e3a030c06100c634245c38d14810f021c67f816f1a1e022468b842306f5021e68c80891a2e108c2d58d07092603dc681800d02c2059464a8d011a1e026404340898112342c1448c9503b634641448c95010a340c0878d0c824f007402d40899a3a0a2464a80851a0616ac68382330136049c1cb83c5078e34646898d110aca0c8c3a18089085e1be468d874502e20dfc2498cfe824f114422684eb0b56341c1198d1d0512325417d805b124636bc35e801b003a009c6828187037e049c37885ed033e08241058d09040216f420e85ad0b5e347c6e585eb143906fe2af85651cda344a044c0890b56341c2b2842f037e346c0b8817319fe0a3c68745ab8b56340c0428163121632522d5c289192a074c686810f1a3108766818085192906560ca821c8a2708dc78f437b9a320a2464a80851a0603dc0878cff1a1a05a40e981db1a02341c68e8d0b00be014404d837b0e1617cc37542899a32242c08681631a05090627484888147074418e408582c633fc00681d31a1a03f468c400d801a028c683400f8b3a3d2a006c00d1a3200fc68e805b05f60f0c68b800f1a25003668e8d071a3e158c1208d110a2634641d9828903ae07646858d0d0cb216643c08ed10b56049c042800d1a1d144e6888d1d1a0e158c2f58d0b03b6075c6868d051b5e2be437c86991a320ecc32c8596851334146d78f8081c70c947ad40a382ca343c0b1823f02ce058467f8d1b051e028c07186d1109206fc2af85e281c7038c68c40858136340c04281bf024e061c68281d91a1a0a240b28d0e892b1f3402b437b846a1b1a16ac7cd037d0b4e016828b8132015a007caab0846014c145800f02c633fc0b381651a36343c2898b6d1a16076c07e8d0c85172aac211828b06f6124c0b18cfe85172aac211874118061b3c3a9828b1a160b4c16a428b83b6059c0b28d0d02c6346c687816119fe028c145849485ab027c2fa844485a7144c0b38d1a859f082c124418b880a30aa006c5eb0ac600340b98d1b086608cc02886f310c62c0412581850316197468282091a12175c16782d503fe16741698d3a95570e8468c47ed8fda197a090c12102e9299e5338ce9074a3912533c399073e)) (q (ReplayFast.packedGroup 6 0x16442c98ad4815b02b406a4b078a622c1c1948adc8537079c14d81e0922f0d8c6d14337866e194448b8d509a330d746de4535836614d248bc691122d26ae2ac8db90905245e19b8d9b0ee234641ae8917066e366c3b88d190b763cc43338c93135628d26cdcd19066e19446cd8db719af335c5f94db786ba09b43288bf31062239428d8db70ab1370e1e98c4e9b7b23942ac8db988c636de2328d3a9b37245c6cd8a34969f0ad406184c1169d36be3288c069b3b13b474e4d9b866e361e2f08d5c9acf07b408f8dbc9a33194419b8d191aa33d8c5de4d198d2234626a7c25118fd34665fb865504da0ad434589cd01860aec4b18d18935f130426289ae9a7f220c45983d91135245e2c589169a7706d40d380249a6f178c7aa4d3186b2112459487711d1a0f22368c0af13d915662ac855d0c42343229ac5590da214d429b87cc935714c41b489aa9a5718ac33385331e49347e3278f329a37058461d48e199ba35e407f8dcc8f930d8c47087c8933312dc26089989337130425b899a9a2f0d3c7914a1589c219fa4faca1513e914660be83188333066428c46f188c2138c37880ab09bd344e4f68f8507a12bbe0ce87c6935718b472c8f2890c70d7c1e8803b091512be25789aa8f9b034468943dd87ba12121b7c6e306de2bf232cc4b710c50ae60e2864d04b60ae462043379a22160c2c68a350ca20cdc68885910cb21f3219bcd110b1a160c19b8a358d1628d219bcd110b2219443e682bb066e07143268651070e2bbc5de43379a22163419b868b13e10cde68885910ca21f345cf82bb04da345c09c864d1a2216345fb84b7056a02fc68d83371af21a2c68e89351216370268ec0ab026d346e15a84b7057609b468cc0d71af1345e688858d17ee335c5a84d1584c60bfc7758c3a8cb3343c32c85390bc1319e2838c6689a3134442d4d13819200921fcc2ff07f1237e27085090a450cde27086690c5a237c4568a67015602b429c83369a231a4456a4cd785d6060c15d8cd6973f0bfc15d8b9e95df096c0dd8aef01520a9a687c1c51cc5276e22a80c513b611e2577caef1ec9343633c848285c3097416f8e8b057e06c474b82e10156035262fc25d057e3cf25dcca5315fa02f44bf47e188be13a43f0497f8286023c0a249458a0e2ee2392c25901c2280c4bf8725017a317a27cc4fb09f213f44a24d0b85e201d4279815a9a1309447bd8be68433060c10c47cd8d161f32572c91b1d99258e5728a1a8f9b258c3e6897496e32dc41f74d0780d6047c69342ab817e0aaa151c62d1e8d033e06782a31675134608f84d09987146c1f744cb9986132c6e380fb1b31132e6618cb887bf132c1ef4497855e125a682ccfb01f236da580cb010635340e0878e369a0332bc0f142838eaa0a0a67fc9550d1d33be2268aa292ab1a444aa487990f23bb262fc7291e9e05623aec19d018a3ac43ae87610d3a1b0c13b82790c06317a563c065082d25861b48ac70911252e03f8a850086021a444c93f1d962582258c4b112951cc633d88888e030d4c410423b8e86053c069873101ad01b6018820f031201b4380823a99db32d40858d9e99cb03e407a8cbe84eb095413a4c7f85d63c32367c4c101821b3a24bc0e104aa125a438c4e310e1304631282808eeb0d743b846bf809239fa166c7750efe1c9c35f86c30599255634989548b67178c2d94b598b820d8c2778b58966713c424549098c5619ac6b38b32918b1a2c63f48999266163c4844893918a28946088a3891232244449889899af0c0c18c4cd58cee0c7a65ec06b001932be01f805a993b1a2c4b94c958d262842318c6350c6131b61ec875a86933964244403588ea00d41a4446f8d161a444c8446d88de11b40124445884e17bc2224819903214a261bc5331f0d12a672d8a1713de12a44e54c3580ae0644015800c8e130b8c0fd8708914319f4774811c9127228427e8892942b34ac50a494d89f213dc4a647338c5a1cca5ebc03f06e52ee623384a0975f207c346881a90cf27bc34689f290bf28dc51f85811459174642f88690b022162176c2ed035a0a12258c48d04d612c44ab45038ba2219a1efc3df0a063d62151c62508c6119457782a28d9f0d0c3be86ce929709ac4a584c313b92e8e30c86230aed0d1620d834508292dc628d8bae96df23942458b1588ca034a546c7c90c421fba155cddd10b502e658b8eef1e0d02de09b80b90042193c05b816902da2a340b582ab071d139e28584e68fff2c543ff80bf111d2db674c80da96cb15c42f14afd88be2392446c6a70e31211e42380c1017e223224fca170976272a155c6770ce2014415540dd8a0e1484224846701ba05a424f49d788fa275c3ef49db93ae09da46dc69113b51e6630c861f0c4a2dba378c79909bd02de05b81368c6318dc31888da8c8718ec321890687cf269450640b184ce02c211fc1b30de1018611f806084d30f9c134472f884e1cba1efc42907bd0b4e1de82d2943f171450f461d8c9618724ffc4ef1d891fde3fb89fe832300a40c8448f891e2bf231fc6510c7d1d0e0a787428ee316ec3b846e388be1b8a4a9c4e9091502d613380b487b719c41ed494f812e1e7a4a1c0f11d9118fe318863e86630ca4198848889f7250c4a984fb129d299e06980d700922372343c3070cfd176634385d8865f0cbc53383a907420e6c673432f865e) (ReplayFast.packedGroup 6 0x1eee0b78f128de306b402d81dc87df0fbc37847a580920dca112c1ad1b9a08923ccc1e70f321e441124783880623923a5c68b0cb11c9627588188e2317845d1436584be1f341b28e908a6b14a421f44c585ea2be2067c3890c963b1c0674497857e0b9c312846508c63b6a201c35f069e1f34779435b835e0a8e12881e684b3142c50d42538b8a0962065c6910195044e26289d8819f34a415f8e8b100606c470340cb97ee388c20180cb04a6044c34580cf1c7e28d2067c337019e194c34589f10806060c17586550d16195c78184f101c22c8415185c704a21eec1798301126a1c9445c42538806044c06584f106ba26aa065cbf71b5e0cdc70d82530806044c06582b3098219443458bbd1456030c12a818313ce29d41a1899084a736ac08940cb97ee032c08984030ca21a2c32a835b04a508fe328823f180d0d6e5de8a27180e1cb450d80c3132213d42838c6d1415094e3288c07066e08fe3458651177a27c47b989048197044c20188291d6e08fc06584968443088403d41138806044c129853504a6044c1ad84028a6b0d7429a435b90523adc11f875504c22a22129c68b04a60cdc48242538d16094c089840317ee0cdc15f835b0ca61b1e4f882b31169194e0748f7708ca2cea1adc2bf05ce294c3718afd01920d3c1ad45dd93c2160c4f44259857e0b9c31781ad04a2317c79e8799044d094e3458651103a301c3458337120a1a2c0608a3502261a2c32986550cae100c3638a2b0d1619444f88a0108aa1ac41298a270a5a1772129c2bf04a6096479e82e112691b1e15f864b071235e47638d291e1e3a2c0d88468892f0d44748435b9d223b6a089c113178d0cb63a585870e21044e348811317ee0cb42018d191601044e5fb8403065a0cdc784811309d2218c5b78357069e38fc711868b0caa2cf427a83ef14ce27c41a6881d017e125a1a6c9f108b2282a196c69116a236bc5fb81130a1a0cb42758e2305623dd438f86b10d16195475888110a42141c505432d8a1a035c1968e2305620954345865513ce0cec1a68b4100fa36da1a6c65113060d0c515432d8d22195420183970abe0cb42a185950f061ae45118337020a0d6c03f81130cae035c1a687fb0fc614346e3825513ce1bbc6c6434d81ae0414511835b00fe0d344bc88410a1a32f21adc1b50d8d0d3606b8a230d1604141a6833b1ce206d403f8db6869b164c12a8904865b1a4419687a508060d6c1a68bf7136e192c1c48ec7004a11ac2858c5a933f12dc260899e8f4b100c08987a5136f0cdc44bc68b120a20464e68f7313e111de40888f0865b044c201889708ee39d43258389065a2f5a44bc40302261e9423b4811936e3dcc4f0474b9022160c40545b9866e23c42c188f88227100c32888970b72044c3288bf31a32100a089c69102260cdc3288bf70d16195c32a8bbd180e21ac482881d13223dd4062806b0e3e1a9c35881451e3a3ac408c89f10832282a2dcc6910b721d2c201489788922fca2dcc5b90c5a044c328807d0b8e1a2c32a8bbd17e6289c4358a2b103a26442748ac3033a01ac49a8d2f03da20ac69a45b98226100c2dc874b88922fda2dcc6510d16195c32a8bbd180e21ac515881d13220d0c0ce874a822716e4348840317ee044c1748251112e2c063458a35946a160c51548978c960e2444b8be5094614740b7831a82271a4419b86550225299e2308dad115a02ac533411385d209443288bbd1c360ac412a868b13e220740708a5b02261c5c0bb8723160111de3488d250caa0cdc328868b180e289c70d8a2b13e2115423b45b9968216e44e24e63936e12ac4f04e5b84aa164a46bc6350c6e235a44bc6170c42225a463c255118d392e2a38f8093eb034c012834f069127464e889f4865b0cb4787472b8036068c7a244b98a5e1caa257c4b9095d281622b8a048a0314042c189ac92bb3e0c4ae4e4182d2305c2524e3f8c960e2422f8f0e9c0f11a47874d298c4a3c3a5b8c17302de12922ecc4330bb10a0e12f8282969f13a440c45ad8c9616b256ac19d00d634a24adc34312b51f262e087c88b2703144f3458b80fa32f2201c91b0b16164c51a84031235242e08c81448807100c0828ad488072fdc7038e2708052426298864b08be1b8c57e83551211100e7038b4f0c5a2fdc274890b1586171c6ed8593066e194470d868b0cae2ef4513881d132221ac52d806b0e3a349c351811916e2100c505490b97ee381c4858e27889a3b3a711c3371c371a2c482490b969e2b546ed8b4f0b262fdc70383370ca21a2c5de8905103a21ac4c8806b1a4e04645b8890b1269381e5a78ad51bc314c448b4873856a21ca6edc53510523adc43dc35504be1f32411c8b3104621ec11c88b89bb3389c1d58cdc9b9b2bac0f34d9b8a161f821b7c36f07163c3a201c3d908052dc6274846116e2137a5a7cd9b020a2d3c6d74dab857e258a5a7cb4f1b3606cc6cd8b4f057e39c4173853104fe0a146d580491c32225a6e5c11900ca2cba6e3c50d1b7b035c0064b4f8caa2d3a6dccecf1ce638125a7c91b1b72066c6cd85310ca2164c5de868b169e0cec19e8da3132136e648d8d9b1ce215f42e085931b7215f42e08e7106760cdc3288bbd0d162fcc32b890504aa279c05e892d1c0936e62c98b6d150a36de3288bbd0d1621ac4c8881d00d6031400649db84aa276a6cdc91b15ab))))) (q (q (q (ReplayFast.packedGroup 6 0x302176c2c10546014415f8a790a161eea170c8590b1e21a2161c36509d20972160c2bf05ce0a8c15cc18106310a8e15f8bf30c8e014214fca7903c6097c0e3426f857e079a12ec44d0a51065e3478eba8183065c06083bf07660ee4673425b966e2b045a587cc835b2b8442441978182065c1da83ad19f1065e67583bb1c8d03f641c84bf10850346010837080a30b0c02882bf12c62fca060c56f01820ebc1d88cfa818333dc1db8e50810725cc49c843b12ad01e6749831e80a30afc06082e70a760304173866500a21f940418a791c3201e474840c98efa38da041c6650182014417381a50fca0ae4194807986a6113436f8ae480a306b4332807901820b9c0418f6514f20a140f1862504be2b9406882b9038e014421583e9089a0cba041c0790cce0304173862f0362069404181e501fa279c0dd825b019209bc24b8627053e0c5a07ec08303ca06940d88079035a199406082e7092e0ae4028842b01f9014629c86670c5e0ce402885731e8609740cb850481fb0fa422680fc810701e404182e7018206940d882b908560fa4226832f0cca2b92041c1c9034a06c40d6807901820b9c24b82b90a7e0ce41c9853f0672343431787930b62020c12e81fe84a730ec17f822582d20a820d6c1ad0545064e0c0831e80f303041738225032613a403c8a79050a187c12f80d1100a0ae4160835310f6171a0d5c253120501e606082e70582012c0d582250182064c160804b09d20b9c0d28365057201e42e3832b100a0bf4004808f07aa0c341c142c18182064c24b88e483270b9c06082e114f2097c14280d1044a0ae430f819310f612041a985c71009064e11282e114f2097c0c982050c46189406082c11042120c243844b0cf2156c572832f0856078c2b78f3f13ba224c1db896a85c303041708665090e06cc1b3810f098633ec27c8ef912d10b8606082e70b6e06c40d2836705c20ae419486df19fd0b8606082250b6e121c1b384b1034a06c41f182e70c5e0bb413d81e5092e0b8415c83f100a20ce2258c1a503660f8c2db82e70c5e072410084fb04c20d9450085c70e220a0425884810f12048a258c8930c5e2564215808312d62b941db856e890f121c25841ab83560d5415c4225844a030227cc4b10bb639544b3896489872374261848713fd130e25884f90a1e394a1f8c8dd10420fc215cce910571121e13584c285db3044243428389d23a12060c2e70c5e030433382bf05060bb453c8a5b050910b6128831e85db248c1414111822237f407d8da48223044407c8da685070afc17389e91eca0a0c17682850ece00741c6842d1463071c0f1442d885a251c59b8ae493d30b0c0d882bf13d228c40c0845115ca1b7c1c6802101aa0fd2518c2bf13d2048a2b1ca310ac615947154a319bee1584701497192e2331c2b08cca93ab0c34091408381060e4a2b7ce491c8a0ef4674433380920dc2041c42b071a15bc041833292e3158c679493d9ba634cc1078dec81830b9c06082bf12462752060c0c1057e24f416189711461299e6728cec92e3032c4b840c185ce18bc06082bf12463a2c142861f14b71864311803b015903060608651128e032c15f8a3193d228066828e3693ff0e4c59b49dd99f639241d884511ca11b1e348868b0d8e24124a6cd3d0d1f1a44345886a81fb0cbc57240c185ce030415689dd01fa0a143b38947003a012401d8ae5071a2cda07ec1b31246277406082ad13d2048c07e804701aa00841b88181129a1a3a4f4c2e704c2096c13f49598bc215e24a6c451071a0cba27dc25b0c9a310227cc4f909f625344ac496b99a633f42cf8cf492cf25ac4b349e7838e07924eecc2f01812756142803b0ecd1f96024804b05091f365608b388efb2cc466f47558d1a264a378c9ef141213f451f453b9246016c06882848987130c25a89dc86cf112c1b2c4ef05ce125c410848506a603241b28eda830f061c1b38c7485c3188c29d853d05731f3414040c181820b0c4a340c185862b9415f80c084a71a3448340c181820b0c3f182e70de20ae41308db104a6163c4f180e111e5094e12989a101c2234a129c2e101c2094a170c7e50efa23ca129c8010efa278a060c2c3057e272c40d80c11af21d5412982e110d224cc1028a708efb03041a0877d1565259e4b38974886f10dc4c7427f84fe0a040238e7a8fc7140c3f1497192de28e417388930b12376c3788a3085db0bb4142496592ca25c24d5c669135524863e789d5124106a65aa836309de17046ea8d7300860d240d4807693b314c46d149b789c63c124d5c5c30c562c3a4bcc06b1a991526296854916d2175245ac36310e121063598713049d20a60b681589023118477d447388e62aba401c0cd018e1f3a3f1c5db1c710e1630c8d29070a3a421b7c64b08be0dba321cf2101770e7c66f40b381d202cc05d43658c4a0d92222c09f088918d631a86428e630e5c3f146e18ce21cc2368c8c5187911fe23f86d08cdf0abc52d426989ca09a21edc66f07b5046e23189fe80bf017c08d436784661b82177c09105dd048601f8f228037006c1b340a38576028a04dc09b02411f8e1de8cd08f5316fc6cb479989ca1ea2182c99b06091bc615f853103663a1c41482ed80921d9a130cf7701d20984401425398be094415f8f3d035a18bc1298798844b0afc17680d118be09443788ee10449) (q (ReplayFast.packedGroup 6 0xda406382a90f9e19b42ab422580be0894263895485530da41aa8920844b0aa402f8b8d010201442748d87044a1a5231fc2e905fe188e0c0831a8553188c02fc65100be335c04041bb86060dea0bdc18309da0bac54c405f82f6017a09bc68b0ca204da0bdcb8d1b0e020202fc05f04a219445f98b8d010201440bd8263037607f42c2863f0ca21a2c7cf8691055235420bdc08100a2161432886911aa2301c28682b50e21052e06b8e151bd635346c8820f0f8d04de3488bbd180e1df440e405f8102017c0dd817a80bf017c3288081026e2fca02fc05f171a02043ac85c305d208bc3c882270ed63b840a5476b8b860ba411782ff0576047418e87a30e862dd23acc65117e606ec02f8b8d010201442c282630c7e07f4348868b103a22e4154c935056a0aaa112c45f102a0f74112426394a61b8c22f82258a36347c069420385fe081a02fc05f17ed07f613182df05fe1fe4565822483770aec040414b8576077202fc08100be04de15d8c7e80bf2e34040805f0b8604dc101807d1299017e2ae80511d32017c17584ed030608640b58ea480bf017c2e186a880bf01445b68e2d171a02042c28a8500be04dc10281bf0ed504de17f82bb0991017e0fe8ef9150a01445b68e991c5a2e3404087591e4e06ec10281371a7a1f1c6b0800d1ad636146b88d891aae00c404881890462014c0a583270852017c154476b8f8e36423accb8d150a38b4315826105be08144a641fd950a38b45c680810b0a07f433d8759040a06fc347475984c60b5a0fecb8d0102176c542805116da38b432882bb05c608140fe8f270d161a44513868f08de14346e38a0b07b224341088d2c83fb138445f413585be0bfc3fc81fd02690c46188867e8df305f47b446a985d21e8c11742e383020fe2040c0510d520b8c04046a98df202041568962810302043488e1a810302045fb434d825e3a0a040c6f901023b3c2e383e90899020637c84ed0c560d342e186a90eb23c9c74280090bc209440404759869a3c5c37c46a98f260d3634887830df21d643cc818305d6161431b865b0f4e1e3439480510d521a2c3b5866109da28ec505899114ae02f45298159069a356a354cd3f1136220c45c88b31046313c35488af121222523acc6f90f32060c2c286370cb61e9c3b5875909da1e0c34882eb0ca236bc3458a2708de1e1450547838b0a014431b865b0f321be417581830f061e1c27687a70d221ca441187290cc2295c05e815902323c6476a87b1147607b443547998b761be431586671b391e4e37c82f113551e1e76c8bfa8f0b390c5558eb08f07060c3158d9d0c36156c49683da8efb0314388caa717ba196a1f7c51b07dd1be637c80510b0a1a4478487671b5e13043458711103a24143d380c518591d9e0288bc68e6736bc25e8ae48df31be41f48651098e2b9237cc58500a21a4437c47118d16196c48282b111711be678486510d162ef440e89050562196c3d386610cdd1b3e15a88768d2b1a4426384b712910b8e349869111d60ac444f422d85c607ec11640458f52011437c464387d621222e3c68b0982171a311c68b098e13044a045c78d2227322dbc6cf098217ec43c45598d16301c260855886df38fc1b74585971a032a2b9c97b00d6210a2b7c3431095156634889cd10f211ba29dc4b713e113ee2728156844301ac4c7415d82ba3932021c0430441112e2258e3089f31a5450944f7984226e2261c695145106a645a81a8897713a46ea44b1909a01ac4be44a787d62a5224bc771019512062f58cba88d3377c4bb443d8ed2260221dce290c863892201ccaf03c10fc64d089c106f224fa1f4c35d0ab109ee13d888887cf070405641938326263a1f1c4ad13710f56421897b00d61ff21c2c9b90976284a1c1c67d0a450d9e0128469015212821b2c05b05ed089611282d886a705cc428433f8382310219cc3eb0f310c7e478858711d90bf631986370d2223e212fc5bd04bd0bb64b7893907b22542173c049008209ba161c99f1e290b064f980e1120d0afe3c38486853f0a7c5e989bc853f27344e189c884ff272c2e689ce84f709ec13f89b8850b1fd44e542818fe2244c035883684ff0cf41a0898684f70cfc1a0897a810710f404141b18362217a137c4490b7a39e211ec667047909863348a1484bf199c39941bb84021fe20d8ca350b0e163451041a5920227f2056c1ff0b65014617382bf17f6014405681bb050a0a040d8838504c206941fa81d71dd106960c08da8819f0c5c0e482a0815b0afc5fd8963015a0b9c15f80cf03ae01e2067c0ad17f6069406782e7057e09ec13f81810245033e02884e90806125c24140ad97f60b9c02882bf0c5e3a2c312861f0c32188c12f8783058202b402c826f00a218bc745862317f6189412f82bf05ce1e143c186190c3e0b040568059019e09844ea82b8819f0b9c3c282bf00a2033c14f42c198fe09441bd818309da36740b5817302b62a742088524854705bc0b984a683670af45f941938686272a077ca6719be373c0798db281ab26942c283e709ee27ca028c05105ce0afc491805b00760a12028c051057e258c5fd405185460afc173819300a20afc15180d5061a05bc07740d585ce0ae2028c2ed008e0a8c15f81b305820c34161805106e2008406a40518546014415f82c1061a0b9c17e84eb11990bf63238ae5089a) (ReplayFast.packedGroup 6 0x96e0db818f0e6d09664978190849f0144066423f898237ba066c13d17ee093c066858d019618fc12c823e849f093c5fb80cd027a060c12c87011f3205b40bd424f97ee04f406685911236060c53a40cd8d5204f4175824f056618b412d85c517ee060c31f80cd1e060d9212dc13d04b6060c5fb425b856618b409e824f17ee096c767840d081e0f6c6ce425b85662fdc57e813d049e0bac12f8283019a13cc197825b023609041a4838d0c2e18842f0846e84b70acc5fb8afd027a093c175825f0506246c12d84630719096e175825f0506096a197c2b317ee2bf409e862d049e0bac12f8283123603341b28473023638141c88aeb08220cba1b2c3651b3911ce1278bf7056604f4175825f05062bf448d84630722096e790825a819b0334039446f838615fa19ac0ab13d90ace1598bf685cf184c5e742cd81523a92159c13d049e13cc15980750b8a060c17589f717cd0ace127813d0ca20acc76784490e650ace5e382b30f4e1ddc34742b38d16196c31b846f105d09a642d8aab0cbd093e3288bf3027a060c1348251049d09b60b9821884d304f40c184ed1dce05ea127c2191932156209ec0510d5204f206ec26909ca037209ec0510ca209b409e858d0b22032c159891b17e60ba410485bd0cce0fdc28884eb0c7e112433f80d70a1a2ba41288ad3013e093c7ae844685670acc09e858d0d161a4c50c42b384da04f406585bd0b2213ac159891b08920d5c24a886300ed0ace09e80cb0b1a1a2c40e82b3117221ac50589cd0caa1d72159c26d114a22e44358905139a1d2c4f8819d13b504f6028813c850711242758357167a23944a98529066a2fc420b413d8ca22fcc13682b309de18b409e859d0d160b342e282e905061ee413082e70d221522173cbb70fb221fc44e811f16890b365e3813d0d161a444828ee310d50ace6d78bc7027a1a2c7cf868b0566095431b852d1eea1df438e87170d3a11cc2ea413d8ca2289c166813d04da0ba412f42cd8ca2301c2608136827b2fdc1668bc71de209b4277862d0d1616f4561826d0d1e16f43bb819d08de1a443d389350cb61edc19d8afd027a12cc1738077092911be0ce85fe859b2f1c34787770d221e9c78485c70cb50ace46a84c10ef909b62a1805104da11ba158c2cd148509b613686570ca22fcc158854f04da16340a5819b0ca21a2c4828c6f0e3e1ac432a895b0566301a2a7c26d0b1a17ea136c68b0d9e09b225bc0470e7e034a136c68b178e09b45fb42c984ae231a136c2c90296066c328826c86870f740db42b18d160ac42c6881c856333c434582b119e21a2c1a18c470296066c3f3825504e2052c274819b0e3a1a742a7833b11ca122c232847b808e034a1a1c34305630ac43f343438296066c3f38c6f0d221c7434e854f06861fea23bc34308f50c7e29c8d0e85570cdc18f414b97ee052c7b282ab06df0ad45e342bf8f16233c63342ab8dc20afc0a582bb066e3d941b787af05fe366c5e3868b0d2227c425b82aa86df052c15d8f6500fa2f1c345869108de1a3c56a881c85573c2c49a82ab10390afe0a582bb066e3d9402f80d7057e1f4c6be42bf82963d9417e82bb066e0afc06b8de515de35f217ec2bb06061eba15fc14b066e3d94345888f110e16dc3ec414b80a2017c15f814b0dc20ace15980cb0c7e01f4329858d0caa1a2c4c889f1103a241443580e100d63482159c65106de0bf20a5c2bf00be052c159858d10dd052e0a5805f0e22313434884768e230afc0a587018b1a225c2c68d248297052c370c05f1a210bf634581b08297017c15f85911236163406580d70a1a2f1c17e85390c960e242bd814b0caa35e20a5c389039e06042858b710296148a17ec58d0ca2260c19685b9050a0d0c2608e5a857f017c15f82fd06de0144370869110de235c38089e10d8612dc6eb46e185fa0b263488051059218fc2fd868b0a9117ee0288d2485933494159868b059221ac38e86c3033a1a743d585fa85fb014435486e0857f1a4415f805100be0bf431f8d250d1628ac2a4c4e91e120b2451d89050e3a1c5c12a869d0a910bf62e380510d520bf2159c2b310e51c0640588a70cde23c217ec05105fa196c3d386610d161a44164c8b9103a2f2c48242bf8d8e1b8415f8d9b05910afe02f80510e020c540ed82bf1f32366c0b8853b02511c0602f805100fa1b843808d4d1c3e37ac108868e8e031c0429dc68b0d2214ea380c4e90ca2205457e80bd06761a443458bbd0d1e2cfc51542bf8b8e0afa370c05f0b8e014415fc559057d0086010801d174d1b1e02886a98d161b3a271c4e3102118d624686348bb319f4370446388c61c021a7c45f0e81090e12185d88477010411d4121869e048215fc68b057e26ea34ac68b0ffd155e21f8e3684db301c13683430a9e1dfc36185568ab319443488f090ab118fe31686670b7e0a0a2fdc54f0a960cec2fd8afd0a76196a2abc7ff04f114de2638ddc8593194c36342bf901e1df445542a9897a301a135c29d03cd020631088030c15017e040830300be020415d837b17ed052e33e831a80bf2fdc02f83e90b8e017c1f4814b04a201f42c2868b0d221a3c23789791039052e5c680810296170c174863f044e1aa41648537040d052e2c2805101022e3415d81df00fa2b2c0a54225838a16b202fc05f044a19447138081127613c413582bf102a))) (q (q (ReplayFast.packedGroup 6 0x84112426589d22cec4a9861708ca0d7c13289f487e30c0c15043db86620dd619b8e3686df143c71a8891018626544d48e0b13650cc628780d51c690cbe30b8472857f176c28780d50a0638ea114c2bb0f5d028e18180a282473e845d740a384520aec15f83190cfa148c0b880a302450afe0c08228856b007c00c81b684530af424382bb004a340c18182bb004a07146fe864d04ca2e7c2af82871c422874197822902d209440ff86f51b821bf4704402580a20092131c963087d089628185db1d762ebc13b8a271ace2a42004c2f3001102de315815681631a544234025816e089401285c31eae1bcc1ba87db0c2a02c2112c1b3016e0ab4012822509da081a112c0b7004a089415682038b860ba41288997138a1ebc39587a3186e080a112c1b3004a0ab405b84eb040f170c0d7862b132e342439d8e84804b009415e83db026902c64cb80b1040d081612886f8826b04d451440b786de02da0d6c4490e4904d615a88a6816f06cc15681ad0c8e258c10280b71a32084c1128135081a34c442380d7152201f40068baf0a063aec0358911023e0cc205bc9630c8e0cfc131884701ae02dc5d789a31d7601ac085c755131d02de4b1833f04c6035c32388470c5613ac2e08ac3057e042c28185db15ee19fc05b8d5915222ebc08f8276821713ac31585c1158614cc1f3810a840b06b4156864704090f9651183e486632214488898b107a263412b84b8835b06cc15681ad06620d4668c812f09de088615e884701ae0f94110886d103e162c4c9422187ca0af46e8822103fa1a344f788b71466272c49983511471088615e884701ae252c0068ebb0d1a08845d740cf98760bfc16f8169019d0f962248b290b820d644ae8e7887b71a341ed43618cce16ec6ce4205804a32820d6c1b3055a0cc415e833f035a258c06b8947108e0d841c98d8508d20fc4102894b001a3aec5728baf00d6118a1b0c5030bb6364a102c5c10a66190c42489a707a611e4346875713de2824378843c835b0ab40d981bb057a2ef40d982ad0662046c03e833f057a08144bb886d13e628dc40f899306f212d405f81ac863f18ac56185bb03f9081608d807d057a0cfc346897310d227bc40d84ff1466263c1bc84b5035b01ac006851b0722352a08dc2bd067e17041b181ad023638441c883610a06176c102831f0d1a25dc4f98a3719060de4709431f92e621a44f78a33126628e41bc831e86c317041b18e11035a14cc0564351973611542978a6c8663009415e88a914521a3419841ad89d218b456185bd03f902d63b8835d016904d63b88b8d1a560d4469d412f8c9a35b42d540b58c56199c3b88b8d0a6616ec1b08351034e1bcc09780ad0c9a071405a412f887e30ec09a812f03590f6e19888aa867f19346ae81c50bc2042c583877086630ad4516431f83da384a0abc4f302ad0b8e795841a85971b740a340f9908603143e840f581ea32e407c8d9882170c0c07382a081eb03d40858ca881bb146c198402583660ab40288411057a00940c18c7f06f60fe41c0824505e60bac2768183177a3aec13b819d04ae03743ef80bd1c0a05640328119042e1ed416540dd8e3a1c5c0f98727042e372c32f402583660ab406e80248563047c32f40dd84a20cca012c2bd055a0144208802503fa2ef406e8bbd1d76067451382b104ee1f7c0f6871d0e2e07cc352872719763abc3a685f30d0628fa13bc277126d0ac65de8ebb033a289c29682b1123a09de34689328427193c68a4025857a01442088bbd004a037627f868d017e207a012c051055a06cc15e8bbd08223aec0ce8543050e009406b8c0701ba19340e28b9f04260c7c13281ff04ee0b0c34684ad13e509de1cb80511ac235ac6b281b71766174c02c800d1da2328c356808d1869084e0ce8ae5068230cc5968899097e275a06ecc0700a22ef42088ebb033a0ab406e82ff0ff230ec16f83f903d2046418b8177048a084c38187070e361b5c3538277124a180c3f9854a81bb301c5de8ebb033a150c1ed81b10d1a24cc51987df04ae14ac31c871d0d86179434e845508ae15344f78a0901ba064a012c4e91b360b8c32681c50a7200946208625066a15ec19f8adc85c7366c02882e3177a3aec0ce854307b606c46e8868d126628cc3ef82570a561c7438b85d50d3a114c5ca854c87b72ef475d819d07b61a344998a330a5614621edc937086e28da1c3c1c500a20f6c47e8f8503c50e06174842c835b035c423850f01aa363a0ccc51b0721046e28d811a804b0e1c32682650966396401283db0909008618180510bc600842df8251023a3da40b183e51e5e110c0d683ed0a361222010c5e3060601440cc86790cf60c640b183e505423cbc0e08e610702008428241998bc606641f680230a7e02b228cc8b71dae247203dc25100f50ac64368a3d103e22ec158893689df0bac181851889670714326805906be31040f1862519110f6e13380a907b511ce3128c4085630674158446f916e160445844378a56247220ec42b1e9a1072041c083142e10dc4b9446988d228da231c97d06f2262a208c05106dd1036327841902d225121edc1c518d10d9602381b6867f16d419843359a02078c788803b04810cce0c08f68865f0c740b18a1c84cb099419f42b39a2e1ba2141ceb5162a0b3a039c371066601ca12fc07505e213cc47b833502b5) (ReplayFast.packedGroup 6 0x3bd200ac015075e380200acd33002a33141ff8033012601ec6e48289014a293c35a8663165500566998015007a00ec6e98d631c02151c1ff803301c61ce41a584751bf9038e03d8dc90d761bbc09f82a0802b34cc1ff80330126380407481d71ba6151c00a8e030bd2078c3a987390d960d2c2cd84c11bf9005603d8dc91c02016c07482891a66075c6e982bd0a8e01441ff8033086a2ea45d58167057e1b2439c8b7701c60d2c1908015064637e4238819f034237dc49e80c31256358c2b58d12857f0ffc04987530be2110215ec07b02c23722074ce0100a234cc03d8dc91be2077c07482a182c236ea074c5f507fe024c03d8dc901d21104144c42502ce37fa074c3ff0066024c3a987510e721ae43778071027204fc104820d1ac637b406b810908e2150c1a5407b854205a403d8d63020637f203dc289198a00ec02d805101523e1406984f102ee03a41ab816f063a01ec59740e981520a24662803b00a2034c7c284f11d6605bc074822309050ae602880d8854337f407b8da483c7109c0f14289821a37f2131caf315e219fa0fcc1f903d5094e15d833e848318ac2e18241035e1af417482510cfe104c11742418c361f6a116ca530faa2bf2112c62b06c1088615d8380842728cc3468a36840f18ac2ad866d0c4d081672b85b28407190431c890683f711bc45441e38bd211020eec903019a23c2073c30301ce0144333802081cf060415d87af063219ec07382bb0376303c7978a1d07cd06ee33380510576084c01041a58b7a0d1207cc0f91049066617f82df0576346c18c418792ea3ab464e408797c2216a022c5c30a662e940fd8087045a0874022415f83da1ef442d415b8d1621f417a887482af157c0c3413382be056c0558f8481ab0cdc127408381aa093c04189d113c9046e07b80fb197d04260c78051036d03462e68906819f249c3af40ad818a047c3ef8bd109a902860ce80a0814706743b740598c560162050c05110e9020e4e881a480ef357c3e580771286040c65340778f96325c64d40198032034202cc5c11cbd008601282bb004201641298077072e06cc68c80a301420cdc05680b503ae31fc04140b58f3a017a056c2bb004a3804315828703ca078c66f89291c1a174c76886ad03223514471804305d6055a051c2bb1a9e287c10140a185760d4203bc2bb004a01dc05080a312c6020a051c0a1004201dc02c80ad12460aec012805900ee0cdc0108253014213a4103833f015a380414381e519be24a470685d31da21ab405181bb00fa35140c880b512a6066421d40b589d218ac2a9808f0f12373a051c62b0b82028c48b40ad89d20e0c790862b0576077402f85c10fde028e34381088143009415d82bd00ee0cdc112408381ae0f7203bc2bb004201641978083004a0af4050807712460cd2050c94712c6035c4238d7881070af424382bd0576009419f808306620ce43f140778576008402c832f04a60af401280b509d2081c0f281e3036a0cfc0dd807702362ebc050851b01460e441f785db0a060fcc6708e031c7a351c7158e2f0aca274a050c4e90c560cbc01282410aa60282051c5330b7602b44b08fa481431a1c3c482a102d2028202cc021057607040e280a303a2073406780590f3a017c09981b318fe080c11041338f3a017c5c682bd0576009468c835d1cb222841a4870b057e02ac14440cf839a2e340e881c5057a0aec0128aeb138a07f456580cf128e38dc6f18337104a213441a8b0b1085033e15d8b8d138a07f415e802504ca176c2818e0f11163ae464140a380420af415d80250146033c1ad820501ae04cc19b89630aad04ce15d82bd04c604ca102cd190365033e0518021057a0aec01280cf128e035c4b1820502660cdc2ab41338576258c0e282bd004a0cc43f181330a6616ec1f340cf8576009401082bd019e0cdc112826503920cca132ca8d00bd08962438e36819f008415d80b503760aec01080b509d2081c18f8e61057a028c0e280cf03922e3408d83ef1a3a0892067c02104ca02d615e82bb004a121c3e480838106112a051c1c500420aec01280a306b60ae405a83371afa13bc01282bb057a0cdc2ab87c707ca017c0e480cf124e315c53f40b585760d4415e82bb004a10fc05a87e28573008415d80a303820d741898383036a072415c431386ba21c43b88d19038a0af415d8025057d0ae645083488147008415e82bb004a028c4a38d7906ea0af44a381c503820aec012884712c60dbc3f181330a6616ec10280ac8147070401080a309d20c4c15c838396aa017a189c2bb014606ec15d8021014613a4103831f1cc2071425d8391057a009418981c916b22e3403e85db0a06338471e8de71c56351c70783ab041e20ea189c2bb0042028c27481c103ce0ae60da8c8e81470af415d8025090e22b41ed402183660084181826505760a8415c817106260e0a010c02103660aec051896301ad028e15d83f90576028c0b783f487bb1a543a58d7881470f743a580a287bb0aec1bd81c5057a00944238d79060a3c546be858107c6278a132c2bb0665028e19b82bb06f6009409b4021857606cc05184e912c60994010832f07ba034c05483f080430aec0d9802107f3074419940218366028c18181c503820aec4b182650a361ebc1b28abd06be0d5c069814b015630ec730818111be30ec15d8963057a)) (q (ReplayFast.packedGroup 6 0x282c756869114190b26164820f04222f32164cb7d041a2e0215fcbc315ad0af633b831a85733a9406b41f58e9e09f475e41f181d214040fa81f08567211c19b815284e309c470e85f51c6509c62f485eb1c2d099e5f688c104cd080e1648270830f26644f141139036205c2e6881e81a712040af40af910a1f5c035882481572fcc023c27d01ae04440ec80af02260d8c2a8855301a602ac023411384fa035c274820281a709f406b811103b20d8c057811304fa035c0888ae48133026429440af84fa035c0888de1089a09f45a780d68157072c0014047808e09f406b84e9015e0cec0ec80d3015618b43bc819b08323a14570884901ae13a4055862d0a3602f4271818701960ae20c3c4e90c5a0ab410981870566162415cc3110235044e2268112856721a451c8b431412263c40d827907b222f20c3c187042625bc17688810b9614bc3c785a08007199c309861b05ee217406585770a06000a157c2af0d161a443e142af9d5a1f0434687c485572ba456985ef15e906160b48184854318b44d88c1c82f305e46cd8bf2851330940ec82f6850b0144094c12901a509c61388b4285070fb42d8426784e22fb20d9c3c31ec104a6072864f08d6128415d80e504ce0d4a08dc129023606ca121cad715b219fa0fec63b0c6a27ca0e0c84d049e212a0d9ccb5021a367a0c2c2df02de0b6a089c6df1df2030206ec0dd0719040675e81fc804301440104077820202f4028805d018602fc1428113030a2fcc27882eb02b205a44a98ecf05f601da089c0bd00a2017405f80c302020614142821300a2017408981b3145214ac0c184f1102a27bc12a8a170eca22b450441b3842616040c184f882270a1408984c30306284a089c2130b02240c142818303650406028805d0186061405f80bd065a13c440a810302021a44089415584a22152089c0d503063252081c1130b1a040c2dc411382260aac07089de8227160c2c382ab020703842ee4101817a043c028805d0186061419b80bf065a0554278810102060154734410381aa2054653810302263e244a94103821e0704462410180a201740618185017e043c05e8177020603ac08080ff0382090c196833709e22054456828301aa0bac1558a0f13be27ec36c815882ab13c440a81548487043c109828504860a0a0aac1691d12055432e8f530c150a0e27888151d422ccc74482828487084c087824316660a0e6598db103a60a0a121c10f09e205dc167824302d2055432e86e4850b1fcc4064243857633720e0c4e9102a2cec4a9835f1cb2090c19b81c104260a0c0b885270e6a178c17d8970850732cc6d383c30aca36d2121c4e90ca63e246594185830a0a14404824f0b0e26d2120c58d042504fe09f821283530d8c0d48a8d0407011c057848a83fb09f423d41bb837607f20f8c9ad070903f61cb80fc83df06bc120805e80d3117c52986e314362614250406787b2047c42d871d0e2e1c7c35287690e4e1a9c72e84d30f620514300845b08ba07bc0f8806900ce168421986a083d7095c0ce81eb0e3a1c5c3528727140e1a0c79641fb84a20ba417f885683eb160410941e384aa1c1452b41df896220020dbca7d18b20e7c62441a180ba030c0c2c3371011054e423813d827a1f4a0a8c029005e3522050c0a1105905261748f1a827f0094127412d86ba125a090c4eb0f7104461ae84e91062011c05740f18ae601ac65840a1814223ca059cf771d1202ca066c4f11e09029e53d8b9a8103245c1b180808127211c6de407b80a21044617807b055e22dc617841100f60abc5ed407b882230bc01281aa80db2bac0994045835e0112031c0250199008e02080ab029a034a00ec023003a06da02ec8a303f5004e04b81f5005a004a027c43f190900f66d08cc101e6371201dc633040500d61788f1a802f02a401d82b8802b01ec6e4803d002a37ec17d807b1b92005c28f804f006a122c01d8051015d00d602780151bf601ec6e480170a3a37fc6fe82fb1bea01741cb83c50cca38046fb8323091e1cf4303805101ae358c28680350b1a211a02ecdfd00f637247908062809f01ec6e4817f002f00546fd82fb00f637240368d631e4200ec1e280511bee024c05780171f0a02a403d8dc902ce37f42528665087d005e03d8dc9029236ec6fa832300a637f40278d3300660174159818502ce058c6ff8da5091e029c00b40af81ae034c0578482812701440a980d70506113a036c13f1b4a03c46fe4015802a013e03d8dc9009e2bac0288dfd0476018e6b180f102c63692027c07b1b9200f60b1803c802b04fc00a803d8222331200ac07b1b9205946f981671bfe05846dd813f1b4a013c01e80151bea34cc049805d007e075c02d8dfd1c0201446e98397078603c42488df70242358c23f806301ae0d5c5bd8ae11bf20fec1ef40638062024c09c812d0f4201b46fc8ded0656018a090ce030ac617a4121403d9be200546fa8d330126017403d8dc900a200f40f2803f1bfa380477a81df0bea0f0c6fb8053084604fc6d280f11ac611fc09080d301ae007c74a835d06860824125823502ca37ca090c07b1b9200546fa8dfd01e2358c1e18df70926108c0298e010bea01446998ba9175604e41778ded031e04845f5815117ae0fdc37380e282a3054c0a88748827f01ec0b18dc881d326bc24f40e381261b04037403d872e) (ReplayFast.packedGroup 6 0x6de339860d00e600542158443003a19d431586290c5a07440e48a8114fa294406581b7083a0dac13d8a68836f032c00e8073002a10ac537862b0c52329410d8a6914b2151c2cf8a24803b094400e801500e619cc2158675036e1074652841500ca0b8a0dbc62b0c5a00541b582cc803b0054165801d18b203061d48c84803b005416583bf0756315200cc015059601cc315860d0c1218b43178209003200740eb8c7b03922b741c881b68033082403980190182080412182f905c629a400a82cb14fa0bde1d98a7685c70054039824305f20b3616582b9854a0a9e1df83b518910a9662283b719090a8e017802d1715090e10080150596090c73981b7836e0a661348b5b14d509a61ce83ab14d1090e55c8aa907562902100c1d104021824306857b002a18ac314810f002a0b2c55c8c591ce6090a100c01500e605f6093838c81830064104801500e619d4339817d040203040e886e5053231e400a862b0c1a182431482688183080400c817d002a0b2c0608a73054331441d48c70840300640be8209002a0b2c1008b19018300541658ca50181080600a80730cea19cc3728201053310ac65284148403074400a862b0c1a1824314857b0402043c62c4201802a0b2c1d183a1190905f600a82cb00e619d4315862d0ce62ac40be8aa506d6107420d8aa906560e941b8803f148105f600a82cb075e2ae209dc3b7075e29ca00cc62b0c5a005433a80730ce60194104817d04020a6409d8019083a0dac16582a107660ebc63842a198860ee46224019859619d4315862d0ce631441d783bd187e0064535413b802a0b2c150813b187e0ecc62a42998402019414c8c590543005403986750ce6107422642998402019400a82cb00e619d4315862d0ce631e462c841d06d631241d68c84841f0eb453b4201802a0b2c1bb820107560e7c1d283a918e204ec624420186ee019400a82cb0402083c09d824398920e6c642420f802a0b2c33a862b0c5a19cc63c8a7d07320064624420180ca005416586750c5618b4339839d074608046218a7300330dac00c801b007e0b8a100c01505960e9c1ce8377188a04ee00a862b0c1a182433b862d0ce60dac00d840503fe080422184510602060418c81cf027505f60328015059601cc33a862b0c1a1824314862d0ce605f41b5841d04860a841d5820f03a209a62bd810e841f29641078a5082fb019400a82cb00e619d4339817d05321074134824285330054039862b0c1a18a4316867304f60a64121842b0b62032c150cb9d041e2fa214cc015059609a61cd8be3041e2e62121cb8f041e2f620becb8b041e2f5207fc4af09ed005631586290c5a18bc134801503b605f407f80d705662b14522810d15d903fe134801503b603fc526824302d20a62121c01503b603fc1348a4d09b2090c14cca4701ee29da07fc26901fe0a641218afb01f62daa14cc6750cee2b140ac80ed02d22bea07fc2690cea19dc07980ff053205640b48abe853309a408680f3163e090e33a86770c5a18bc0b482cc82fb19d433b862d0ce618bc5b98a7d02fa0c8a00ac26900f600545308b570cea19dc31686730c5e0a6407f8169048602a415c401580f6308c039860d0c12074400a82a1182a15942bd86290c5a084c4cd8c1c854319d4314862d078a14d460e426980f60c5403986750c121844307816502ce058c0b082a5183e1374188817f0105013e314862d009d03960ce8cac810718ac314808280e701ec304861100e60a844f58073061a0c2415180e50cea18b431782bf01ae3a6c13442a3854201cc05086090c220a9c18484d6854301cc0e280a085330c7c586417d81e6076c53e4073814218ac33b862d05420cb40e481cf170a2984611802d053205f41c5838908a20b2c2268181076e0c440398c1282fb0cb40e786090cee183c188817d05460c6214cca610abe123417b8c1b05960a641c48c14865b18340508e4f065a26fc314862d13623212196c2a101421834314862d1c9e0b2c4df8451136231c41de8a7685430284306862903a2076c7278f2106220a845758e04862319d431586770c5218b4339862f01ae0c42189c40506d50bde6118c1b077a2982050c2450c5618a431686730c5e0c4c109807b0142043c02e825100ee174419682790e3a1a740f9821700ca0bdc2c080a30676064c24a8bf285ef028418982f6865b18bc31586290142017418982510ba2067417bc6290c5628a434681b0814301ec18986750c5619dc314862d0ce618bc6118309062a30e45b9825105760bdc0e781db01422f1453e828f064703fc5928263015205a415c43218c52176c2818c90863f29840798b568627247c3158d110b06093c15d802518450c460a9824285ef2e740ea8c2285e32954535856915010b2e7568ae4855f12f42a242978ec61c8c12a8eff01c20a5c2b38498850b01ac16542038cb61e9c33086910ca2080a134c16b165d080e1018bc68087010c496855c8013198442d80bd09e61ca417580591c0a060c205800904d104a63288bf30d220cdc01281291e1614ec32d412985761a2c34881290982258c4e68a530dc60a12094c337004a1a2c348865b00a22f1c15789cd14a61b8c4b18128855f030c5534067855e019a026c2af0099092e157824a857f0afc60e40bb9c4a02ec71442ef8d1a0b3a133c69304cd0bb60d780b4859f)))) (q (q (q (ReplayFast.packedGroup 6 0x2340268bf9170200b43a2879f091a12a42c080fe809b023406d8b8f151e10a4014804d129e08dc2af85e31741036e0168f510d5a1abc36286b9162e2aa44a78429064e157c2b083e10bbe2aea04dc00f01820e5c019801501360fdc202840f17262ff407d8aac8137003c06083c101360f3c62e844f02fe04345b1409b8c5618b4045800f006603041e08397002a19dc31486730c5e08bc04d80db029603f40c5812717022a6c56983d5015e039407c41278066052c33980150cee08bc314862d0c5e024c00e8033029603041cb811b020e2b2208dc59d0c561824314862d0c5e004c10880f90ba22c1456740fd8ce6005433b822f0c5218b43178b9317fa2ab4573821101f1026e0468015027201cc5c98bfd155a1504497812480e719d431586770c5a0cac03987a50135003e01986750c5619dc316800f14de0cac62e840500e61e9407e809b91d21afa007c00f002a297406083c10cea046c1e78e73089e04e4104851102fe2934291809b02e6299208dc00f01820f04535803314a2005452e83970cee18a43168673045e290410880fd0272049435d8c031eb2123474f40fd94a2005452e8a41042219cc33b822f0c5618b404586290c5e036c0a580f91489003e06083c114d60c9c214803314a2005452e8397003a0fdc2078a41162e1aec35b8c030d8a10c41be83e1001e2a02060c44d0066005400e86290c56078408781c5059619dc31686730c5e03f42b882990ee6103c060822f02a636e422840fd803a18ac314810f059600cc00a860d0c1219dc33985750236302c07e84bf045e29dc65282a48237183433984c7019629dc2218405054903f6165801d00660054315862918160b8425f8b9914ee301410882a5081e2ad2060cae307562912050ca510a8e29a2048c01505922a6c547820b152d014e0198031802a078200ec01d02de059408d401d80662e7453e801d18b200b464280150062302461c8097046a02840aa813e806300741e68030809f0e5c00a862f00ae04340468b53020e08ec5694031803a00cc165804f190a0b2c01980150c5618b40608a5d14ca29ac11a8053073629a41b58405081e0fdc5378a41085200c404882110ded030616580150c5619dc314862d0ce60ed41d48c3f17f20dac207822f1552084407e404f94a22e3c1d48b98803b0304019801c809309fc4e3401d94fa321400e8cb70712013c5ce802d002a302404b839700ae1abc35c84490092049c28e8163191612445924127802a0af2024c0150cea19dc3398bc304c601243a1831a80932e7400a8c090c5619dc3168673045e2ae41088b170ade20fa00ec6750cee19cc16582a7003a01245e18262818303040198c8b187229f45ce802d002a302411a8097190a055462c8e6f054e178c0934155875210bc0264141802a025c046874317862b4a093c01514fa30245ce8c391916324404b802d046a10cc02640fb84b22c5a046c015012e023454d40c182ce00546048a7d00662e7404b80c1006e2dcc09386b30e2603ec0f0412780ae043415240fb802a302461c86110cee2e240ba8be9041239840b682d8806f0a8c534803714a103067378033173a30e462c8167014329f40168015181208d433a862b0cee18b43398b73014210a46358c5d0656101455c87a50282098a050ca7d002a302404b80c0806718343048673003200cc025801d00e6072c2bd884901410306060804c814300cc025801d0032072c31486090c1a15ec05082130bb603b65da8f6a8143006401981cb0c121834025801d0af601cc05080cb0bb631645e28c910ad2247a050c60d0ce62122019c033014102ce2b2821280f32b8c2b28acc806700cc093807900320054315862d14ee301462280970f2a1acc38980b315da072c0fa8bbf041208cc12340b3805e0e5c31586290c5a18bc03b82b30abe0e2405980ed163d02ce00a8c050cea19dc0e580b3177e0a1c00d4033824e006407d8a6900662f0c5224033802a2974315862d0c5e072c3a781f501ae29540548209027208cc52380f7149a053c52080330df503ee00a862b0c5a03ec0be81cb0e9e07d4054820916122c0c119815482fb043408380fb157e058c562415582aa1c3c34b879501f62c4a0aac097048d049e03c83970032005433a862b0cee18b433980a1196e29f4604802f012e049c13181cb178a08cc7a886b30e263b4c0fa413f82ce322a093cc85020e29f2050c3cd00f30b2c03c82b914f901e603c82cb076e0bda03cc2cb14d20a9c62240738c5618b4195840506e50076315862d07821c8200dc23305aa3d4200cc0150cee01e200ac01500e6007405082cb0032006c7a682f714d10286039801502fa006e00d860d0c1215ec050401b8032006c00e8015059601cc7a181d11669006600c801d03a229f200cc01d0032005416580730c5618a4093839314fa31640ed8c23004a09440e08379027e2152093c01d002a01cc306860915ba049c53e401b83ae007400a82cb0c5a05540e481d1039e06dc53e8a610532009400d8a3082ab075c00a80730726075c00a862b0c52043c10081db03ae0064315862918b232445e28c230ad204fc0aa4201803a183433982010436110c53e801d00e600542158a6b059618ac31683a304d20c4c539421b803a032c53e420183ae007400a80730c52084c1c982f083af1834304857718e6) (ReplayFast.packedGroup 6 0x2b4c5f781f517d6035c03a87a4802300541dd8c048017001c007801514e62eec6008b9719c602246664007800e003c00a80131802004415680370016082c0268bde80170054007800b19c6001c3158629002631e4087839700220ab401b85410d661c4c0e58c010cee18b4339862f006608bc1138e57053606846188ae902ea035c0a78b668023003c009801503ce306c01280108027002c0038013003a013c020804d8576395a020c2090122018c026862b0c5218b4317807715922fc402080d9169202a40798afe809b0234317862b0c520174316819d145217d4039829d03420132039c08d0c5218ac317805d033a28a42fa81c7003e005431586290c5a18bc03b8e9b15a5018e00a8c09173a082c5f4404f803a004c00a800f0016338c00386770ce60aec72b8227006630245ce8be9005a08c40c482c519b2167438786c9033e093c190404d802a18b45698b090fd2053c0798b52806718ac314808d0ba10076009801503cd004e0058007001e00540e58011004a2fbc0e5802518460234398818d002a338c2fa801d0412183433980130b66087c54f884103210076314862b145219d431686730c5e3dbc5d98c13083e064a009c6290bb6140c613401183960634003801513cd002e0038015001606340e58a61004a279a005c00714fa0234314862b002a29740078a730bea28a43df862f00ba027c33b867314a2028476b819d045e089c62e8e5714de0a6c2108a65046a092a003c00714fa005400780130022001c2af86770ce631e40268c910ae23164691801d0066072c005404d8c1a18242e48575009a2e740e5803380f6308a009c1c30022001c00786750c5619dc314862d0ce618bc01980130ae231e46488237084e17bc0268b9d0e62072c7b78bb306ca308c0a88c491572107c1318135164e0ffc071806301e101362f782370c5618b40268397076231241b58ca507ee02e455c404d805a18a431785ef168608dc3158b271ea2067435a8a290cc61a4c2224013802a003c0198ce303860044003855f0c5618bc63c8c5918e6348c00e84230b920cec7b7879b173a00b47a886ad0d5e1b6c2f6837d18d631740ca8be9037e004c465819e8067001c53e401d9a460f2c165400b845e2e7462e802d1ea231ac366800a8023001c00a8c08800f004400a8007039601ec5f74011802200540038a5d001e30041de855f17020b4c35981c50c8a013a008c015000e003c2f88c00800f157c007801d000e17ac2fa8c7d0ae2004403d8c1a80230ab40078c5107560b2c1e5801519c618ac33b8673039600dc01685410f3e1abc63086b906563174558822f162e04941fb813915a202146154007803a157c00781c500660e5c03d804d046e01cc0e5804f002a338c2af87810d321b6c35a80570a82001c01b8ba1002215c45c74073809a08dc2af801d001e00cc1cb807b038a306c0398c270f021a642b886db0d6a30541458007002101362af801d001e00cc0e2804c80e70e5c2af804e809b0e5c00a8ce3009a013e2cc824f0b2901363658b82806f2e5c0e58c1a806718ac31682cb02760eac1de8c5118861c842b8836b194a012c63e83f7156200cc5cb401d801e18ac3168a730bea0074165813b074629a4535836b194a1c842b883f71482012c5408a51006708dc05c401d801e29cc2fa8a77001e19d4314862d1cea2064254400f802a18ac314862d00660074060800f079a00dc52e8a7701420784026864907122a042f58e63145101360198015003a003c01b8a5d014207843158629011a28a42f585e3150100de00e80c1001e0f340198037002a18ac314804d180a2e045fa8547009e1acc32281e100e602345148629011a084c00a862b03622d942e78c0c80e70f341cb862b0c5a157c1c4809a809b00cc00a81e1009a03041cb8033001e00dc04b801d00ae1acc32283cd0c5618b4039855f0c920e2404a85eb1742312c2a3809b9332165a04ac55f072e16642ca81c5049d01ce06083970066003c01b8097003a015c35987130a26007404686290c560134060800f079a00cc316860f00e6025472b81f109ce0b0a04ac6290c5628a400a860d0cee18b4339862f044e21a476b809117162e840c98f3f081216c2046c60d0ce60cdc10280ca80e717cc00e40538b020902026c0c1072e00cc0078037012e007402b86b30c8a1c4c1e68b99188a151c0268c6500a601cc04685eb190e3cfc5c3859d00262f8a046c62b0c5228a404e83371cae2f8a039c3970abe19242ca85eb190d01360198b99003a003c622854701820e5c01b809700ae1abc3038325068e0fdc2278675009a0604291404d802a19dc0b38fa2801f03041cb801d00660f040078a7700e601346324073802a30145cc862b0cee18b4339832b18ba10140c580730f4a08bc55a80858296046a026c0c1072e003c53b8015180a00cc5cc802d1ea21ab436d83c118aa0074193894f010a157c2f18c86801f03041e08015001e026c02681f701b6023404a814116a5036e019801d01820f04315862d009a022c04d800f012e039401680db179218b431789ec81cb025c1e0862d0c5e2e3c06d802b13da2b2206dc397129e1d142af84ad0fed0236019801d00a603041cb801517f22e0401687450f3e124c2af8b0904d6071a026c09b001e00cc00e80c107820e5c00a862b0c5218b41fb8449081e)) (q (ReplayFast.packedGroup 6 0x3c0038001078a0f0c006801d002a18a431684750022272c5c085f5172d007600a800717ea310c2fa8d52802318ac314862d08ea151c4dc400d802a18ac3148c0500222e62005c00f000e006400080150c5618a400581d3180a2e64642800d078a0f0c008cc71188a17d42a38a28801b2efc642860d0c1218a462a857b0165002e00086750cee18a4316862f0016003406b81330022006e0bf843e8023000433a86770c5e18b406b828d0265003633980150cee002c117800f000e006400086750c561834314862d04c6003474f81d31c9e1742005c629000e003c00c80010c56183431681d30022006c00e800b1592151c4dc84ad030e393c2f1400b800200e400786750c1218a4316862f17d608ec7c2801f00160d9c291843e803b000400786750cee18b4339862f04c608ec00b8b7301ee2c92008c001001e19d430486770c5218b4339862f05f60044131823b1f0a005c0d9853480370004007862d0c5e2b7c11d801716ba03dc5894011800200640e9800f000e19d4315860d0c1218a4316862f05f60f0c2bd81f1042614a411d8078801b00545648ad304220032007c011000e006400080150cea19dc314862d0c5e0764575806d108e006c0e98403001d00460038019000219d433b86290c5a18bc0ec8f2100b62bac01f800f108e058477e400f8ce6005433b822f0cea18ac314826315922b4c56f800d0a8e084442c40078032000400a86750cee18b4339862f000e05dc0ec80110d1600740118f2115d608bc55c8c09173a098c108800e803b18b4156800100aa18ac317833701aa00744dd88ab11ea030c08b86d30cc23b02011c68b0022008c642862d0cea148411f40238c5a0004304860f078a321424e8658803b000433a862b0c1218b430780d5135a131c4cc8521109e0b2a008c167000d003e42280c3104d001e003800b802a05cc15e4007800e002c007862d000219d430486770c5218bc30781330022053400b84dd094210fc6428c81066e020a007c00b0c5a000433a86770c5e01b400586750cee02f40ac80070c5a18bc00e800f004631c428b854501862fb200ec0010c561824316860f078a12740158337049e05a42578b1f01d62daa005c00700021824307800b003600741e2849d004e00a4015cbc3190900a6316862b0c5e0cdc09e40278c5218b421f8aec803b006c00580070c5a18bc007801d004631c428b854517da031440340238c5a11d42a2401d8036004657686750c5619dc3168673135a0354131400f801e14540088bc315bd006e316862f01ad0046316854509560004304860f0786127446d400f802a18ac6028c710a2e32142fa8337049e2842005c0070c5a0b2c15780011e4218ac314862d0c5e32141598aec800f19d42914005800218ac3168caa8003001c002800f000200442fb801516ce0af40b780f31635001e0188001003a0044003800f0c5a18bc0118bbb00162ba406b80270272053c5cb86ff1561002e005800f004618ac314807718f1002e007800700462eec0188001003a0b2c008860d0c5218b42af8e4f0016009c574801b087e31c2013c01519c618ac316862f01ae07d409c814f041200dc558401b8c5618a4316862f0056006c143818302a5008e00885f7000b00cc002801519a9001601986290c5e2d0c00a800f0002338c00e8011000e18ac33b862d055a008c11982bb063609340ee82f30e1e095434b869f0a82015c002802b005e31d413a86410e2e1c8c14a80f316922b145ae8beb01ae07d412f8cc8804700546718bbb169a008c02b86b30d6a1c4c33186eb0dda2eb40b98bc0804718ac316862f004e00ac0178029005a2b345d88a9316f2036406b802303ea342c0454033802a003c0008ce3003a0044003862b0c5218bc01882bb061607740208bad046a093438786970322015c0158032808308cc126870f0d2e1a7c0c88057000a00ac0208adb051e058c55f40418c5a18bc06b8163029e2a1c0308aa0806718b43178a9300662b3201bc02911de0642018c015000e0792009c0c313990006000801d0596003c1e84001801e29cc00880010bea29f2000c0110026012c0188a41006e001c52a8233001e29cc04f801d0c5618b412487150cc601040d1800107ee0fec045886114dd000633b80150ce600c400e800f14e6004404f80131482012c01b800714aa08cc124870d0d721c54331804104563d7c038872f084200045408a6f0abe2e1a020c6290c5e18ac3168f7110d20fdc3498446806f18ac104820d02122962018ca7d0062003c5398c5d14de10840098011000e2954119809f003a18ac31685f51ebe09241fb870f1992300c1948a6b0aca0df2018cc5d0026012c31586730c5e082412d82b5001e29cc008862d0c5e23f45228a7d0bea032c6a9401d800e00540f083970c5618b400e803114d2003c5398c7b065229ac1d08a768063003c00e820f14e50076007801d0062333c6384033829e035a018c00f003a0e5c150862b0c5a003c0038bbb00220ca46528c7b071e2ac40ab8b96803b1cc4009c0070061004600780151802297467180110d5e1ae400a801315a6041c6024013802a18ac316862f17d6035c09c8013153600a4377806f17ea0fdc3d240138c5a18bc06b80151d36053c0548b5301e62c22008c0150c5618b431780a517ea00442a0819100ae2e0454d802b00f6) (ReplayFast.packedGroup 6 0x448340778002244203ac001106901ce000893280e30004464406f80022452036c0011175018e000882c80af000448140558002207a014c001109900967a48a56802b000447f80d11205004e000805100260944014850300922fcc00a8ca1033a01ec0618ab7007e0b2c38e871f144e1a74358890f14862dfc5cd833b0bce27bc76f898e802b0004024801504a201ec0124029800221a443285cd10d9009600085030b923574298804900a2004c5138023003239dc30e899d183207240e78acb0afa39c42e0836d1ad2305c2cf8d76804700043b681aa80330004433401580a2030c009c001117600645a140118afa14c40da81c911c615542bc841d0e8d00262308004800300040048057002636fc0088d1917f5004e004800100260664008401380ae000402880b502222fda004cbf700260b2c00482bb066e01ec2d7401380120aec4b180010056052c028802502223442004c0010022002468c80568013000401180110012015400980010eea02d4415812d00f6194478280cd136e20cc33c82b700fa02ac68e86f30d1635140548281069e175a009c07b0c6200040088055025a14ec32d87a70cc202d40cd805104cd0026012865105fa00a400480410da1002617e800102f218c4011805100f6052c0cd8009019614ec101400980020bf401280290ca218fc3684001800207bc02b400197ee1a2c00980cb000236bc02b876700f61a440308009120a3c240cd8c6f0d861eac00a4013800236bc02b876700f616ec2e38691002600c403080c509c224144fc800480271a44112881c80031a4402b80130012066c6d7876700f63c244828c530d861eac00080cb002b130432d400180ae24d44358013001206d40cd8daf0ece199c2dd80cf07a6089440e80c5015a001400a8001132201fc2ec8cbc80271d9c03d81290f4e198434889350026216a004c0b50011018615d81ba80bf0dec0b9816b154611240bd402985da00a202dc4eb0061015e0128d1080ab19443688025849e0bf4012404f85d613cc01c4025804a1a3a026c4db000900961278337004a04a43d387770ecd012e5bd8004808f0cf416540419436094413640338b8a13ac019403f833a09e2000c00104c100e6000823c806f00046ce403580021dea019c0011d0900c60008ac2805f00043c4402d800219fa015c02b17223ad2015c1ad17e5009e0008148803728fc49b88bb145a21b400d8a3c803b067436a401b8a5a216c38e81f304ae06740698ea8802b000429984fb043a129c168818f08da3de2008c01112460022008c001002a00243638051003a194401386670a662fdc01581b500223504023801a8023000400e80090046009c5fb84e900a2005401581af0b762b0c45680108057146c25d401b85963a0400d4029835e0022013c65117e613a4004801d034e06d406580150d8e0144328802715fa00a4023834880530b2c06e80ba804f000400486c701960a2400e81b5002a014432882cb0aa2009c52987e10156350424d801a804f0004004801d09d2154c56180510d8e032c0cd853b0c62080a011c7c90039005600e80270b76008c004805100520bac0158c9306d20d542788f93018e00540ae8131002100ae00e8771004d00a6000802709e200d2013c2cb00a21b1c00480cb033619443458691177a3c24482853718a5008e040801c8013007402f8a8d003a008c363805105960bac02f84f30b821614328868b0d222ef45f98c0712da02dc1738e651cce3c2425e89350c3e081c32d80090f4d008e00e8265003a16143638051059619441548136803f1394002401d849e344200dc0c91bb20e9c1df8cda8033173445940178b120b2a00ac2e5034e13c472c8dd50692214c1a68d3a802314cc2dd89270505003e21c82ca801b0d04165400b80020482003c2bb025e094a002c2ef1d5a282434582ce8003183c339862d0c5219dc30486750002001c002800f001a0f14639800b001e00040068007078a31cc00a807b000a18a431682c3060a03b40e98c2717de17ac611400d801e001400386750c1a18a4316862f0022035c0068e6b003614d2006c001000e005403d800d000a18ac3148017181a312c63e8c91184e17d440981d91452151c5d040178c5a0054002862b0c52005c07481f10031005e00286090c5a003c0008011002e183c00e84a1001a0f24317867501ae001c339860d0c5214a4283814f083e3a3c221850309820a7a00ec00d001e18b400883c90c5e2fac1ca4019981217bc63c40118002003c03d800d072e001400380150cea19dc3398bc3057e2bd456f82ab03b2074c5648acd1c96098a006c001001e001c1e18c73000a19d430486770c5218b4339860f001a002e2518bc3002e2bd457182631026002a006c001001e01ec00383c318e600541e380050c5218b4161830501da074c1388c22800b001400380010c56183430486290c5a321403d8017183a2bb40e9857700ed00160038001002a18ac30686090c5218bc6438c05001a321408785eb0aea15dc00281cd03a631145cc8c1d0a8e04d2006cb1f000e321c31586090c52183c642800d18aa128c63985610206084a006c001190a18ac1e183c5188a01ec60e81d9173200342a38d10801715841094007800200640ec800b178632140058007003218ac30686090c5200442bd80768023074c00040078016))) (q (q (ReplayFast.packedGroup 6 0xd40018ead007a010e3468056807b01ec055863d04aa295c38b8723052a0bcc17a831905be00de3468072806b0034016864b00a201a4001801104a23ab403d80ab00da021403c808117fe00d4179837b00fa024c0358054806b295c38f86b10e2e1c8c12a8295052217f455381b908ee03e42d680d0805b0604016402f82463ce405d402d800600b47cc8ead00a202ac50d8042805b000c006807b01563e64016838715b20082016c00300220944756805100be00d2001cead04a20044122805100f60aec0ea8309062a0c3c01780030cf200b42f085a9171a034401b8522806b01f401a4037815613d40b680ed01b60b6c5de807104e61c7438b8197024602ec0f98769033a047c75180c5042d00b600681cf062a000c33c802f03b607541288ead00a215e429181711d560be473881070995000e01781db1d5a073c001830f057609440088051006e00b403e84e9006b014c04980c50046032a017c30f03b607540e78011001a09440288ead00f602ac6cd850b005e14e45c68e4f06d6113467780b501ae360c64f80fb1b0100be05585e1133a2e8c29e853105ae006a008c4eb03023e3c0c0802f00220aec18181bd004100be0c084eb04a20b7c18080391dce3a9a008cead005e0604275800d04a201ec055801100720c3c1838035007a00ac2248c07034a149429a83d301e213d43ad403d80a2034403d804f1eee12dc79080ef021200f2027cd751afa03d4056808305ea015a021c07b01ae251c6bc403580a201ec6f089d907ca035c4a38caf11c1004602884eb0bc2006c6f085c107ca0042017c25100a23ab403d80ab05d6013c0958963039e076c00180590037034400d8bbd144e065c0f580ba802f01ac03b400d84a23ab403d800d005e022400b80530086065a00bc0c309d600d400b879d06b2125439688e280873ab40608251005e022400680431d5a014403d805d013219ac01b809300d6048a04cc251011200347568c9300f6030c05581ff1a6e289c054852f01290226756805100f600340618251015616ec51380a90a5e02240cb8bbd012b057c05d40899d5a09440cb8ead01860944030803b005e014403d800d00ba17042dd8a270a5e02245de80c304a2018401d80b7018616ec513852f0152170433c80ab14ae095438e87170baa1a9422985a107a602540268457145e026a04ac5bb0cda02e2044c0511d5a01ec0558b43180e015c52b82550eda1c5c2ea80a1014a115c075405d8186094402880ab09d2346400b8b430112020c31c80350b76170451380a9012a14bc0af807300c2015c52b82550e3a1c5c2ea86a508a6168451783d301da013201ac251011201445a180c3015600c4649807303fe34dc51380a90a5e057a017c00d1d5a017427485e3006a00bc0544035806a1704274807b1c7a075418a83e904b900d6274807b016200d471e402f8cce1dd42dd87710fd600bc04c405d801a014403d80ab00ba08942dd853301ae2d7c6be405d801a3ab403d85db0152017433680b18c362d7c614405d9d5a02a42ed8251144e030c006805300f6017405881970173030c513852f015202ac0af80bb0186289c054825101560b7c03080590182033c52b871d0d4a28bc07640b78d1a01e202eca270a5e094402e40b18a5e014c128824500a23ab403d80ab0f2e065c0af80bb05be016405285f9086a2a8c06b8d94814b0944756819700a2286c04a812300fa01ac049405d8cc21e342d1805d014702ac42d82510d1a02ec52b806100ad017605580a514ae018403c40539d5a00760288bbc801b3ab40618251048a014403d80d1001a2ef412880511d5a01ec055801d00a61c7401f819680a71a74473868d0171003600680d1018602ac066805d0362043c029819d007e028c0158d9b0e3a1c5c19d809511ca02840f9876908a6002410b84fd07fa133a006c0d1018602ac00680b1019a01740d88053033a00fc05180b70e3a0cec22481f30d4a085c032826f082e370c51340b181562ef40688197033a355401f401d810a0074041400d81a2043c058800d180d02c60688bbd167e065a055cead017a014405580b0817f039402640bd943602f40c184ed05d620a2055c0bd12a603640288ead01561a3403680bf00a9042607a80b8820f03445de8103833a065a051c03f14be028a00fc0f1003e03cc0b6804c820301f404940ff8012013207ec39f059503ee1de82ca81f312fc16540f7896a0b2a07ac58f0595001626e800481e7137c00240f187d60012076c509000903ae283800481d3138400240e588ce0012071c669000900f607a803c81bb09f408040db808205ea06cc0411b71029e25680a681ab00ac165858f122e0342069c64f00d102361e9840080df2ffc04682f500dd01c612b825500e101262968ec28003000402440d18002328200dc0010035033e00081aa819b00042e840af800202ba065c00107a903260008112818f00040fe40c58002077a049c0010125030e00082128183000408540bb800209da05cc0011dad02de0008192816b000413d40b380020b02056c001113102ae00084fe8153000428140a58002320a050c00113dd027e00088d8813b000448c409b800225ea04bc00111a10256000898e8123000440d408d8002234a045c001108502260008868810b00044364083800228fa040c001132501fe00089f280f3) (ReplayFast.packedGroup 6 0xfdc756801d0c7e289c2748051177a01041748001000601ec055871d0e2e1c7c35287230d4e001c05d866b06fe034400483d9001e3bdc17982ff002a1f8412a801e801313a400080510156012c0048119009a25fc6618488800f1c7c35387170e4e001c02581190fda292c0a1400b9d5a01445de8003004e00740288ead177a01ec055885b14ae09cc005807100ee00c415d803300563c841eb401d80a23ab45de8041000601ec05580d7003a00b442d8a5704e600c4005c00b03f6025a018c051177a02ac038807705762b64019402d80a22ef4013c71f0d4e1c5c39382e901560304019800b01c6001c05d401d9d5a000c000804100a2035c5de82e900f602ac01382bb0452088456c81770062003438f802d0d4e03a40a1837f02320344002845300390036028800d177900c60288bbd0e2e0032013cead00a22ef403d80ab004e1c5c018402787ee3ab4001800100a22ef4174807b015600c401680e301d2009c1bf80d1003a301c229860518c601340028e41003100c652b80ce805b1a6c39382e90e3e1a9c00380bb005a0344023801c805b265c022810503d2289c05485a4803b1c7c3588477180d003e174831b02ee051c0a180650232271438482db01a2012451340078562292c38c40019d5a01445de8ead003a030475680510006001c15d800f019e095417480ab000203ac01687170e46007c1798622805b01ec52b40019d5a01ec00382bb019e02ac52b8ead001e014403d800705760074067802d144e0f64020825505d213d4055871d0e2e1a943b48723140a134c26781190c0217f42d385a11efa07a40648001132e019c05d818505b60b74179830b0c32007c7a08b2315fa1b8c58e402d80f602ac31f802701d2295c38f86b1180e115c23b8f5701a100a60ce8a63007d008e04f802900fe08e404e400f9d5a01445de8ead003a00dc06081231d5a00b401b807b0006001c15d801d019e02ac52b87170f66003c0118b1105e6065c391825514061da438e86a500d600f475680510b76252c01884e9012500f617984f5144e178402a80570105008e03d8a570e3e1a9c0bb80c1032e31dc091401f80f6007c501807e801f01ec0558a570e3a1a8c38b82bb0182065c09180bb00d6341c69380e901d6046401e808300fe008c6038d190012003c04680f2806f00b400e80070576000c756807b009e033c12a8219044a178451382f309ea01440558a57006e1c7438b86a50f661da439180550106020402bc07f01d60f645028a8b180e242406140558c7a1a243468293015202840dc85311339013e10c82f300f602ac0f180ce805b05cc01680511d5a034400e800300f602ac10c8b1102ee2ef4060819702460a1401f402d9d5a034400e80070576000c028807b015600dc016804f02b601b2027c0350e3a1c7c0608197024602ec0f986a700d608541638144805b3ab4028807b0006001c15d801d006e03440558bbd006a00b438e871f0182065c09181f30d4e01ac10a814702e605dc03e895f096e292201bc0ab04320bcc06d8119177a00b63f680ba803b000c1368ead000e0aec067801d1d5a001c15d800300a201ec055803705d2002c5de802d006a0c6c38f81770246223405d403780a23ab400e8007057613d403d80ab006e016c5de8035005e1c5c393807b0156048c05d84d1023e115c22c8d271daa301c03f808f15f900de0288ead177a3ab42de8a270b82034429680510cf60074001807b0156095452b81030e2e065c5418043010618f401b85d5045a011e22b8c06808703d42f885f30056112406b8d6e803b3ab400382bb09ea000c028807b01c603ac01980c7003a19ec2e085bd01a2289c021806d010a020c03c80b300fe09540538ea917fe00ac07a4043944e038c01980eb177a010c01bc52d00f602ac00f82f3063605dc28e8a57006e1c7434183d311f500de52b81030e3e048c64686a7028e0cec563401f80f61a345de81e30141007600382bb01d613d40288ead0156016c00e8bbd019e01ec01a8717003e00f401b401f818e02cc03f80a7180e002400f403d8e46131434680a0803b3ab40288bbd000e0aec02d8ead00a2038c01980eb015601c4275807b008e006a003c00300a23ab403d80ab18fe001c27581730f5e0c74264831702ee147402d8671068a007401e80eb01e2008400d8071008f06a46038c63003100f6055802e806b01c4139402d89d600cc0138988801b02ac52b801105fe033a003cead00f6000c0b98c7f00a202ac3d7831d023a132403e81770a3a00c4003800d0246005e0cb806b0181004e00b8074802302ac42d80ba801b34e46a185f7012201cc79b8146800f2d0c0578d390bee350a001c0511d5a2ef4756800709ea000c1288011001a091403d80ab0026295c38b87690302142c0b6817301da036c18c807d02460b7c49880bb023e0bd4751807e8027065c0678b9f01ce02ec51385e103f235740ce80d0800f000c756825100220034028807b015600b43258069000e060c186807d01ae024c6bd8d75032e048c342806b0101001e006802d0c9601440348ead180e004475680c101563ab4006802d0c9601440348007006a037c2b6803d0ec21b0c03d8bbd0156295c0518078800f0944028807b01562e7c0738007032e289c0098bbd01a214b404a403580a23ab401a8bbc807b03e4023847c806b)) (q (ReplayFast.packedGroup 5 0x2c440bb80cf0156295c38f86a7002e051a007c05300323ab4006800b000e0004001807b0156009c00f801100521c5c38f87230d4e006c16f8b1102ee051c0a1800f0232095450182d9018a058c789401180f60184008401f80a63ab400a8007000202ac074802b00c2007c05d402b8032003400580071d5a005c00c8007001a014c756800b00a2000401081191a4e033a013c0531d5a005400c8a27001a002c0038001004e018401580291d5a0064006800b00a2001c00080ab0e3e1a9c00b890b004100ae01480c107b21c7c353871d0d4602ac00b8401028e10d40bb8526805319bc067402780a63ab4006800b00f600440298019002a00340058051000e3ab400080ab01d2007c009816b0043012c080401f81c6289c03d885b04ae1fb40438717023207b4393804b000a022c0728c630042008a00dc0531d5a0034005807b0023004438b8727056202ea00ccead00a22ef400084eb1d5a0054513800d00160144003807b0156007c0678a5704aa1c5c3938027032e006402d801b017637844ec8a230055006600c800109d6101c29040198032001c756800d002a289c000805100f602ac00f80cf14ae1c743528197001613ac0138003005a1704068852d020600a477b87ad008617240f480830d0237a45b080dd1b1500660038ead001a0054513800100a201ec055801f019e295c0cb800b09d6009c38f86a70e2e095400183d3005a1704068852d0052010c041863d0baa114c0268459003100b6513805100f602ac0678a57032e1c5c393825509d6016c1a2801b017611246f089d900573cb4037833b01f2164a013c0ab14ae1c5c51380c30a5e1f74229871f0d4e1c7435280a90b420f4c0268eff0033115c26680191772301a00fc4eb1d5a0054513800d00160144003800100f602ac15d801d0152176c6bf8c2901ae034c010401d838a018415d80ab032e004405d871703da1c9c04387b105e6046408f8223000900560288ead177a005407384eb00720b7c00680071d5a000403d80ab006a01c438e87170e3e1a7439187630d56033c00f80c7003a030c29c801918c60384501806f0056378407b80d1022a040c0cb80bb05ea020c06a8b2d0a9603f47b3401d803a006200fc07b015613ac01c82df003e230c017401f81e202fa00ec03b0e4601c46318a0300de00ac07b801d01e203fa00ec459052d00560738ead019e3ab4003800d00fa014c005807b0156295c38f86a7002e051c0bb80511d5a00340008f990125003e031806b012d00360008a1a80173ab40914007800e3ab40208122800f01447568bbd00f602ac003800b006a0034114400b94ae07ec06740078016) (ReplayFast.packedGroup 3 0x7568bf301560144756807b00060004003800d0016005400c8053001e0bcc0098011000a2c440bb80170042046401280ce800b3ab40018001000e003400580150032014c00782f3002600440748a2700f602ac01a87170e3e1c9c35386b1001201bc5cd802301ca013472080048027289c03d82bb023a01f400e80a90bb6005c6a34011801e0bcc0298ead003200340058007000601ec0558011006a1c7c353801302ee0c7400080ab1d5a001c006800b003201ec0018053001e004401a871f0d4e004c0bb82f3063619f45a340138e32004c0a3401185e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28978 : (runProg 6 (evenMask 217) (s28978,get4 s28978 0) p28978).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h64 h79 h84 h96 h108 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u76 := (R u12 Z546 12)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28978 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5027,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1072 u69 69) u87 87),(R Z5829 u120 120),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6514,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),(R Z7595 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z302 7),Z5361,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1337,Z6026,Z1337,Z1337⟩,⟨Z2180,(R Z6690 u108 108),Z2180,Z2180⟩,(R u64 Z3219 64)⟩,⟨⟨(R u12 Z558 12),(R Z5505 u127 127),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R u96 (R u79 Z1582 79) 96),Z6180,(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R Z2423 u15 15),Z6885,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3524⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z5736,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1790,Z6358,Z1790,Z1790⟩,⟨Z2667,Z7147,Z2667,Z2667⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5198,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,(R Z5856 u127 127),Z1114,Z1114⟩,⟨(R u7 Z1981 7),Z6560,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2961 121),(R Z7737 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z387,(R Z5402 u127 127),Z387,Z387⟩,⟨Z1388,Z6066,Z1388,Z1388⟩,⟨(R Z2238 u108 108),Z6741,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3324⟩,⟨⟨(R Z620 u15 15),(R Z5565 u127 127),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1659,(R Z6220 u108 108),Z1659,Z1659⟩,⟨(R (R Z2501 u108 108) u128 128),(R Z6913 u108 108),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,Z3570⟩,⟨⟨(R Z888 u20 20),Z5759,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1823,Z6398,Z1823,Z1823⟩,⟨(R (R Z2740 u54 54) u61 61),Z7205,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5274 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1148 7),Z5954,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2053,Z6608,Z2053,Z2053⟩,⟨(R u57 Z3033 57),(R Z7799 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z453 12),Z5424,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u96 Z1433 96),Z6104,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u12 Z2258 12),Z6796,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3380⟩,⟨⟨Z663,(R Z5671 u127 127),Z663,Z663⟩,⟨Z1726,(R Z6280 u108 108),Z1726,Z1726⟩,⟨(R u121 Z2551 121),Z6992,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3647⟩,⟨⟨(R u84 Z945 84),Z5781,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1845,Z6438,Z1845,Z1845⟩,⟨(R u126 Z2815 126),(R Z7358 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4723 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5306 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1271 121),Z5990,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2115 121),Z6654,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R Z3120 u108 108) u128 128)⟩,⟨⟨(R u12 Z503 12),Z5483,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u126 Z1533 126),Z6140,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2377 126),Z6847,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3469⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5696,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1754,Z6324,Z1754,Z1754⟩,⟨Z2619,(R Z7091 u108 108),Z2619,Z2619⟩,Z3715⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z5804 u120 120),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1894,Z6476,Z1894,Z1894⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u120 120) u127 127),(R Z7520 u116 116),(R (R (R (R Z2875 u87 87) u103 103) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u120 120) u127 127)⟩,Z4962⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5042,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1076,(R Z5835 u120 120),Z1076,Z1076⟩,⟨Z1954,(R Z6526 u116 116),Z1954,Z1954⟩,⟨(R u121 Z2949 121),(R Z7648 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z316 7),Z5376,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1346,Z6036,Z1346,Z1346⟩,⟨Z2187,(R Z6700 u108 108),Z2187,Z2187⟩,(R Z3237 u61 61)⟩,⟨⟨(R u12 Z562 12),Z5530,(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R u96 Z1637 96),Z6190,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u79 Z2431 79),Z6889,(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3534⟩,⟨⟨(R u1 Z817 1),(R Z5744 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1799,Z6368,Z1799,Z1799⟩,⟨Z2672,(R Z7159 u108 108),Z2672,Z2672⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5218,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1125,(R Z5860 u120 120),Z1125,Z1125⟩,⟨(R u7 Z1990 7),Z6568,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7752 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z5406,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1392,Z6074,Z1392,Z1392⟩,⟨Z2243,Z6750,Z2243,Z2243⟩,Z3333⟩,⟨⟨(R u79 Z626 79),(R Z5578 u120 120),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R u65 Z1689 65),Z6232,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2506 u108 108) u128 128),Z6949,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,Z3591⟩,⟨⟨Z897,(R Z5767 u127 127),Z897,Z897⟩,⟨Z1827,Z6410,Z1827,Z1827⟩,⟨Z2749,Z7232,Z2749,Z2749⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5278,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1205 u20 20),Z5964,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2067,(R Z6622 u116 116),Z2067,Z2067⟩,⟨(R u121 Z3048 121),(R (R Z7813 u108 108) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z476,Z5429,Z476,Z476⟩,⟨(R (R Z1469 u30 30) u61 61),Z6114,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2295,(R Z6814 u108 108),Z2295,Z2295⟩,Z3386⟩,⟨⟨Z679,(R Z5677 u120 120),Z679,Z679⟩,⟨Z1736,Z6294,Z1736,Z1736⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7014 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3663⟩,⟨⟨(R u84 Z997 84),(R Z5785 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1865 u108 108) u116 116),Z6446,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2825,Z7413,Z2825,Z2825⟩,Z4925⟩⟩,⟨⟨⟨Z265,(R Z5310 u120 120),Z265,Z265⟩,⟨(R u121 Z1279 121),Z5998,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2123 121),Z6664,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z5490,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z6150,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u126 Z2386 126),(R Z6859 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3473⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5700,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1758,Z6332,Z1758,Z1758⟩,⟨Z2632,Z7108,Z2632,Z2632⟩,Z3733⟩,⟨⟨Z1023,(R Z5808 u120 120),Z1023,Z1023⟩,⟨Z1903,(R Z6486 u116 116),Z1903,Z1903⟩,⟨Z2884,Z7554,Z2884,Z2884⟩,Z4967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5048 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1088,(R Z5840 u120 120),Z1088,Z1088⟩,⟨Z1966,Z6536,Z1966,Z1966⟩,⟨(R u121 Z2953 121),Z7654,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z337 7),Z5382,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1362,Z6048,Z1362,Z1362⟩,⟨Z2196,(R Z6710 u116 116),Z2196,Z2196⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u12 Z566 12),Z5540,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u96 Z1644 96),Z6200,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2454,Z6893,Z2454,Z2454⟩,Z3548⟩,⟨⟨(R u65 Z845 65),(R (R Z5751 u120 120) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1815 u67 67),Z6376,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2680,(R (R Z7168 u108 108) u116 116),Z2680,Z2680⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5227,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1132 7),Z5864,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),Z6582,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3019 57),(R Z7759 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z424 65),Z5410,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1398,Z6082,Z1398,Z1398⟩,⟨(R u12 Z2249 12),Z6755,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3353⟩,⟨⟨Z632,(R Z5583 u127 127),Z632,Z632⟩,⟨(R u65 Z1700 65),Z6248,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2535 121),(R Z6957 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3613⟩,⟨⟨(R u84 Z904 84),Z5772,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1831,Z6418,Z1831,Z1831⟩,⟨Z2766,(R Z7253 u108 108),Z2766,Z2766⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5286,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u96 (R u84 Z1219 84) 96),Z5974,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6634,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z3071,(R (R Z7844 u108 108) u116 116),Z3071,Z3071⟩⟩,⟨⟨Z486,Z5462,Z486,Z486⟩,⟨Z1481,Z6124,Z1481,Z1481⟩,⟨(R (R Z2318 u46 46) u61 61),Z6822,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3428⟩,⟨⟨Z690,Z5685,Z690,Z690⟩,⟨Z1741,Z6304,Z1741,Z1741⟩,⟨Z2596,Z7043,Z2596,Z2596⟩,Z3690⟩,⟨⟨(R u84 Z1002 84),Z5790,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1870 u108 108) u116 116),Z6456,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2836,(R (R Z7484 u108 108) u116 116),Z2836,Z2836⟩,Z4935⟩⟩,⟨⟨⟨Z270,Z5323,Z270,Z270⟩,⟨(R (R Z1310 u30 30) u58 58),Z6008,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2136,(R Z6674 u108 108),Z2136,Z2136⟩,(R u126 Z3199 126)⟩,⟨⟨(R u12 Z550 12),(R Z5496 u120 120),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u126 Z1546 126),(R Z6162 u116 116),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2393 126),(R Z6867 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3500⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z5704 u127 127),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1762,Z6340,Z1762,Z1762⟩,⟨Z2658,(R Z7124 u108 108),Z2658,Z2658⟩,Z3756⟩,⟨⟨Z1041,(R (R Z5815 u120 120) u127 127),Z1041,Z1041⟩,⟨(R (R Z1921 u69 69) u103 103),Z6496,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u64 Z2895 64),Z7578,(R u64 Z2895 64),(R u64 Z2895 64)⟩,(R Z4978 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5053 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1103,(R (R Z5851 u120 120) u127 127),Z1103,Z1103⟩,⟨Z1973,Z6548,Z1973,Z1973⟩,⟨(R u121 Z2957 121),(R Z7693 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z341 7),Z5390,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1366,Z6056,Z1366,Z1366⟩,⟨Z2213,Z6732,Z2213,Z2213⟩,Z3319⟩,⟨⟨Z599,Z5557,Z599,Z599⟩,⟨(R (R u96 Z1655 96) u128 128),Z6212,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u64 Z2464 64),(R Z6897 u108 108),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3564⟩,⟨⟨(R u65 Z856 65),Z5755,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1819,(R Z6386 u108 108),Z1819,Z1819⟩,⟨(R Z2691 u20 20),Z7188,(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5248,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1141 7),(R Z5869 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2042,(R Z6594 u116 116),Z2042,Z2042⟩,⟨(R u57 Z3029 57),(R Z7765 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5416 u120 120) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1422 84),(R Z6094 u116 116),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2254,Z6779,Z2254,Z2254⟩,Z3373⟩,⟨⟨Z652,Z5661,Z652,Z652⟩,⟨Z1706,Z6264,Z1706,Z1706⟩,⟨(R u121 Z2544 121),Z6982,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3635⟩,⟨⟨Z917,Z5777,Z917,Z917⟩,⟨Z1835,Z6428,Z1835,Z1835⟩,⟨Z2771,Z7297,Z2771,Z2771⟩,Z4405⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5301,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u57 Z1248 57),Z5982,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2095 57),(R Z6646 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3091⟩,⟨⟨(R Z490 u76 76),Z5479,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1496,Z6132,Z1496,Z1496⟩,⟨Z2336,Z6839,Z2336,Z2336⟩,Z3443⟩,⟨⟨Z701,(R Z5692 u127 127),Z701,Z701⟩,⟨Z1750,Z6312,Z1750,Z1750⟩,⟨(R Z2610 u116 116),Z7067,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3708⟩,⟨⟨(R u84 Z1010 84),Z5796,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1879,Z6466,Z1879,Z1879⟩,⟨Z2850,(R Z7510 u116 116),Z2850,Z2850⟩,(R Z4951 u127 127)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5336,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z6016 u108 108),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6682 u116 116),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u12 Z554 12),(R Z5500 u120 120),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R (R Z1577 u15 15) u32 32),Z6172,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2404,(R Z6876 u116 116),Z2404,Z2404⟩,Z3506⟩,⟨⟨(R u12 Z771 12),(R Z5714 u120 120),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1773,Z6350,Z1773,Z1773⟩,⟨(R Z2662 u116 116),(R Z7133 u108 108),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3778⟩,⟨⟨Z1049,(R Z5822 u127 127),Z1049,Z1049⟩,⟨Z1925,Z6506,Z1925,Z1925⟩,⟨(R Z2901 u54 54),Z7591,(R Z2901 u54 54),(R Z2901 u54 54)⟩,Z5015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5031,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1073 u69 69) u87 87),(R Z5831 u127 127),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6516,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2946 57),Z7596,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z303 7),(R Z5370 u120 120),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1339,Z6028,Z1339,Z1339⟩,⟨(R Z2183 u108 108),(R Z6692 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u64 Z3220 64)⟩,⟨⟨(R u12 Z559 12),(R Z5506 u120 120),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u96 (R u79 Z1585 79) 96),Z6182,(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨(R Z2425 u15 15),Z6886,(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3530⟩,⟨⟨(R u96 Z800 96),Z5738,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1791,Z6360,Z1791,Z1791⟩,⟨Z2668,(R Z7150 u116 116),Z2668,Z2668⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5205 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1115,(R Z5857 u120 120),Z1115,Z1115⟩,⟨(R u7 Z1984 7),(R Z6562 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2962 121),(R Z7739 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z389 1),Z5403,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1389,Z6068,Z1389,Z1389⟩,⟨(R Z2239 u108 108),(R Z6744 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3325⟩,⟨⟨(R Z621 u15 15),(R Z5571 u127 127),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u1 Z1663 1),Z6224,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2503 u108 108) u128 128),Z6922,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3572⟩,⟨⟨(R u84 Z891 84),(R Z5760 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1824,Z6400,Z1824,Z1824⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7211 u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5275,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1149 7),Z5956,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2054,Z6610,Z2054,Z2054⟩,⟨(R u57 Z3034 57),(R Z7801 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u12 Z456 12),Z5426,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u84 Z1435 84),Z6108,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u12 Z2260 12),(R Z6802 u108 108),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3382⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5672,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1729,Z6284,Z1729,Z1729⟩,⟨Z2560,Z6996,Z2560,Z2560⟩,Z3649⟩,⟨⟨(R u84 Z947 84),(R Z5782 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1848,Z6440,Z1848,Z1848⟩,⟨(R u126 Z2816 126),(R Z7360 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4727 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5307 u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1274 121),Z5992,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2117 121),Z6656,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z3121 u108 108) u116 116)⟩,⟨⟨(R Z519 u15 15),Z5484,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u126 Z1535 126),Z6142,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2380 126),(R Z6852 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3470⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z5697 u127 127),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1755,Z6326,Z1755,Z1755⟩,⟨Z2620,Z7097,Z2620,Z2620⟩,Z3716⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z5805,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1895,(R Z6478 u108 108),Z1895,Z1895⟩,⟨(R (R (R (R Z2876 u87 87) u103 103) u120 120) u127 127),(R Z7527 u108 108),(R (R (R (R Z2876 u87 87) u103 103) u120 120) u127 127),(R (R (R (R Z2876 u87 87) u103 103) u120 120) u127 127)⟩,(R Z4963 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5044 u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1077,(R (R Z5836 u120 120) u127 127),Z1077,Z1077⟩,⟨Z1957,(R Z6528 u116 116),Z1957,Z1957⟩,⟨(R u121 Z2950 121),Z7649,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z5379 u120 120),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1347,Z6040,Z1347,Z1347⟩,⟨(R Z2188 u108 108),(R Z6702 u116 116),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R u12 Z563 12),Z5534,(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R u96 Z1638 96),Z6192,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u79 Z2434 79),Z6890,(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3545⟩,⟨⟨(R u1 Z823 1),Z5745,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1805,Z6370,Z1805,Z1805⟩,⟨Z2674,Z7160,Z2674,Z2674⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5219 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1126,(R (R Z5861 u120 120) u127 127),Z1126,Z1126⟩,⟨(R u7 Z1992 7),Z6572,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7753,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z5407 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1393,Z6076,Z1393,Z1393⟩,⟨Z2245,Z6752,Z2245,Z2245⟩,Z3337⟩,⟨⟨(R u79 Z628 79),(R Z5580 u127 127),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R u65 Z1692 65),Z6236,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),Z6950,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3594⟩,⟨⟨Z899,Z5768,Z899,Z899⟩,⟨Z1828,Z6412,Z1828,Z1828⟩,⟨Z2755,(R Z7234 u108 108),Z2755,Z2755⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5279,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1206 u32 32),Z5968,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6626,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u121 Z3058 121),(R Z7823 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z483,(R Z5430 u127 127),Z483,Z483⟩,⟨(R (R Z1470 u30 30) u61 61),Z6116,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2310,Z6817,Z2310,Z2310⟩,Z3388⟩,⟨⟨Z680,Z5678,Z680,Z680⟩,⟨Z1738,Z6296,Z1738,Z1738⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7018 u108 108),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3666⟩,⟨⟨(R u84 Z998 84),(R Z5786 u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1867 u116 116),Z6448,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2826,Z7444,Z2826,Z2826⟩,Z4927⟩⟩,⟨⟨⟨Z267,(R (R Z5311 u120 120) u127 127),Z267,Z267⟩,⟨(R u121 Z1280 121),Z6002,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2125 121),(R Z6666 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u12 Z547 12),(R Z5491 u120 120),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u126 (R u96 Z1542 96) 126),Z6152,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R u126 Z2388 126),(R Z6861 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3489⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z5701 u127 127),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1759,(R Z6334 u108 108),Z1759,Z1759⟩,⟨Z2651,(R Z7114 u108 108),Z2651,Z2651⟩,Z3735⟩,⟨⟨Z1025,Z5809,Z1025,Z1025⟩,⟨Z1905,(R Z6488 u116 116),Z1905,Z1905⟩,⟨Z2885,(R (R Z7562 u108 108) u116 116),Z2885,Z2885⟩,Z4968⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5049,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5841,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1968,Z6538,Z1968,Z1968⟩,⟨(R u121 Z2954 121),Z7672,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z338 7),Z5383,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1363,Z6050,Z1363,Z1363⟩,⟨Z2198,(R Z6712 u116 116),Z2198,Z2198⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u12 Z569 12),(R Z5541 u127 127),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u96 Z1646 96),Z6202,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2459,Z6894,Z2459,Z2459⟩,Z3550⟩,⟨⟨(R u65 Z847 65),(R Z5752 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1816 u67 67) u103 103),Z6378,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨Z2683,(R Z7169 u108 108),Z2683,Z2683⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5231,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1135 7),(R Z5866 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),Z6584,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3020 57),Z7762,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z427 65),Z5413,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u12 Z1404 12),Z6084,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2250,(R Z6760 u108 108),Z2250,Z2250⟩,Z3357⟩,⟨⟨Z635,(R Z5584 u120 120),Z635,Z635⟩,⟨(R u65 Z1701 65),Z6252,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2538 121),Z6961,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3620⟩,⟨⟨(R u84 Z905 84),(R Z5773 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1832,Z6420,Z1832,Z1832⟩,⟨Z2767,(R Z7255 u116 116),Z2767,Z2767⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5288,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1235,Z5976,Z1235,Z1235⟩,⟨Z2083,Z6636,Z2083,Z2083⟩,⟨(R u64 Z3076 64),(R (R Z7849 u108 108) u116 116),(R u64 Z3076 64),(R u64 Z3076 64)⟩⟩,⟨⟨(R Z487 u76 76),Z5471,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1484,Z6126,Z1484,Z1484⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6825 u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3433⟩,⟨⟨Z691,(R Z5686 u127 127),Z691,Z691⟩,⟨Z1743,Z6306,Z1743,Z1743⟩,⟨Z2605,(R Z7049 u108 108),Z2605,Z2605⟩,Z3691⟩,⟨⟨(R u84 Z1004 84),Z5792,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1871,Z6460,Z1871,Z1871⟩,⟨Z2839,Z7491,Z2839,Z2839⟩,Z4946⟩⟩,⟨⟨⟨Z291,(R Z5324 u120 120),Z291,Z291⟩,⟨(R (R Z1311 u30 30) u58 58),Z6010,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2138,(R Z6676 u108 108),Z2138,Z2138⟩,(R u126 Z3204 126)⟩,⟨⟨(R u12 Z551 12),Z5497,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1553,(R Z6164 u116 116),Z1553,Z1553⟩,⟨(R u126 Z2394 126),Z6868,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3501⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5705 u120 120),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1763,(R Z6342 u116 116),Z1763,Z1763⟩,⟨Z2659,Z7127,Z2659,Z2659⟩,Z3763⟩,⟨⟨Z1044,(R Z5816 u127 127),Z1044,Z1044⟩,⟨(R Z1922 u69 69),Z6500,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u64 Z2896 64),Z7588,(R u64 Z2896 64),(R u64 Z2896 64)⟩,Z4991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5054 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1105,(R Z5852 u127 127),Z1105,Z1105⟩,⟨Z1974,Z6550,Z1974,Z1974⟩,⟨(R u121 Z2958 121),(R Z7695 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z5394 u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1372,Z6058,Z1372,Z1372⟩,⟨Z2232,Z6733,Z2232,Z2232⟩,Z3320⟩,⟨⟨Z605,(R Z5558 u127 127),Z605,Z605⟩,⟨(R (R u96 Z1656 96) u128 128),Z6214,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2472,Z6898,Z2472,Z2472⟩,Z3566⟩,⟨⟨Z864,Z5756,Z864,Z864⟩,⟨Z1820,Z6392,Z1820,Z1820⟩,⟨(R Z2692 u20 20),Z7192,(R Z2692 u20 20),(R Z2692 u20 20)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5256,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1143 7),(R (R Z5870 u120 120) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2044,(R Z6596 u116 116),Z2044,Z2044⟩,⟨(R u57 Z3030 57),Z7767,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z436,(R Z5417 u127 127),Z436,Z436⟩,⟨(R u96 (R u84 Z1425 84) 96),Z6098,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R u12 Z2255 12),Z6783,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3375⟩,⟨⟨Z653,Z5665,Z653,Z653⟩,⟨Z1712,Z6268,Z1712,Z1712⟩,⟨(R u121 Z2547 121),Z6983,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3642⟩,⟨⟨(R Z938 u20 20),(R Z5778 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1836,Z6430,Z1836,Z1836⟩,⟨(R u126 Z2803 126),Z7322,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4407⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),Z5303,(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R u121 Z1265 121),Z5984,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2100 57),(R Z6648 u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R Z3095 u58 58)⟩,⟨⟨Z491,(R Z5480 u127 127),Z491,Z491⟩,⟨Z1497,Z6134,Z1497,Z1497⟩,⟨Z2342,Z6841,Z2342,Z2342⟩,Z3446⟩,⟨⟨Z702,Z5693,Z702,Z702⟩,⟨Z1751,Z6316,Z1751,Z1751⟩,⟨Z2611,Z7072,Z2611,Z2611⟩,Z3710⟩,⟨⟨(R u84 Z1013 84),(R Z5799 u120 120),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1885,Z6468,Z1885,Z1885⟩,⟨(R (R (R Z2872 u103 103) u120 120) u127 127),Z7513,(R (R (R Z2872 u103 103) u120 120) u127 127),(R (R (R Z2872 u103 103) u120 120) u127 127)⟩,Z4954⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5337 u120 120),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1322,Z6020,Z1322,Z1322⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6684 u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u12 Z555 12),(R Z5502 u127 127),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R Z1578 u15 15) u32 32),Z6174,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2407,(R (R Z6879 u108 108) u116 116),Z2407,Z2407⟩,Z3517⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z5715,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1787,Z6352,Z1787,Z1787⟩,⟨(R Z2663 u116 116),Z7134,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3780⟩,⟨⟨Z1058,Z5823,Z1058,Z1058⟩,⟨Z1928,Z6508,Z1928,Z1928⟩,⟨(R u57 Z2939 57),Z7592,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z5018 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5035 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1074 u69 69),(R Z5832 u120 120),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1951,(R Z6518 u108 108),Z1951,Z1951⟩,⟨(R u57 Z2947 57),(R Z7639 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z305 7),Z5371,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1340,Z6032,Z1340,Z1340⟩,⟨(R Z2185 u108 108),(R (R Z6694 u108 108) u116 116),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u64 Z3221 64)⟩,⟨⟨(R u12 Z560 12),(R (R Z5507 u120 120) u127 127),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u96 Z1633 96),Z6184,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R Z2427 u15 15),Z6887,(R Z2427 u15 15),(R Z2427 u15 15)⟩,Z3531⟩,⟨⟨Z811,(R Z5740 u120 120),Z811,Z811⟩,⟨Z1793,Z6362,Z1793,Z1793⟩,⟨Z2669,(R Z7154 u108 108),Z2669,Z2669⟩,Z3795⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5206,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1123,Z5858,Z1123,Z1123⟩,⟨(R u7 Z1986 7),(R Z6564 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2963 121),(R Z7746 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z392 1),Z5404,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1390,Z6070,Z1390,Z1390⟩,⟨(R Z2240 u108 108),Z6748,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3326⟩,⟨⟨(R Z623 u15 15),Z5573,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u1 Z1666 1),(R Z6226 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2504 u128 128),Z6936,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3574⟩,⟨⟨(R u84 Z892 84),Z5761,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1825,Z6404,Z1825,Z1825⟩,⟨(R (R Z2743 u54 54) u61 61),Z7217,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5276 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1182,Z5958,Z1182,Z1182⟩,⟨Z2055,(R Z6614 u108 108),Z2055,Z2055⟩,⟨(R u121 Z3046 121),(R Z7808 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z459,Z5427,Z459,Z459⟩,⟨(R u96 (R u84 Z1438 84) 96),Z6110,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R u12 Z2261 12),Z6808,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3384⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5673,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1734,(R Z6288 u116 116),Z1734,Z1734⟩,⟨Z2563,(R Z6999 u116 116),Z2563,Z2563⟩,Z3651⟩,⟨⟨(R u84 Z952 84),(R Z5783 u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1851,(R Z6442 u116 116),Z1851,Z1851⟩,⟨(R u126 Z2818 126),Z7401,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4731 u127 127)⟩⟩,⟨⟨⟨Z247,Z5308,Z247,Z247⟩,⟨(R u121 Z1276 121),Z5994,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2119 121),(R Z6658 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R (R Z3123 u108 108) u116 116) u128 128)⟩,⟨⟨Z535,(R Z5485 u120 120),Z535,Z535⟩,⟨(R u126 Z1536 126),Z6144,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2382 126),Z6856,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3471⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5698,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1756,Z6328,Z1756,Z1756⟩,⟨Z2623,(R Z7103 u108 108),Z2623,Z2623⟩,Z3718⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R Z5806 u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1897,(R Z6480 u108 108),Z1897,Z1897⟩,⟨(R (R (R Z2877 u87 87) u103 103) u127 127),(R Z7529 u116 116),(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z2877 u87 87) u103 103) u127 127)⟩,Z4964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5045,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1079,(R Z5837 u127 127),Z1079,Z1079⟩,⟨Z1962,Z6530,Z1962,Z1962⟩,⟨(R u121 Z2951 121),(R Z7650 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z335 7),Z5380,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1349,Z6044,Z1349,Z1349⟩,⟨Z2189,(R Z6704 u116 116),Z2189,Z2189⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨(R u12 Z564 12),Z5537,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u96 Z1640 96),Z6194,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u79 Z2440 79),Z6891,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3546⟩,⟨⟨(R u65 Z840 65),Z5748,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1813 u67 67) u103 103),Z6372,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨Z2677,(R Z7163 u108 108),Z2677,Z2677⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5220,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1127,(R Z5862 u127 127),Z1127,Z1127⟩,⟨(R u7 Z1993 7),Z6576,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7756,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z5408,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1394,Z6078,Z1394,Z1394⟩,⟨(R u12 Z2246 12),Z6753,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3351⟩,⟨⟨(R u79 Z629 79),(R Z5581 u120 120),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u65 Z1694 65),Z6240,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2512 57),Z6953,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3609⟩,⟨⟨(R u84 Z901 84),Z5769,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1829,Z6414,Z1829,Z1829⟩,⟨Z2761,Z7241,Z2761,Z2761⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5283,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5970,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6628,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u121 Z3059 121),(R Z7825 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z484,Z5456,Z484,Z484⟩,⟨(R (R Z1472 u30 30) u61 61),Z6118,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2313,Z6818,Z2313,Z2313⟩,Z3425⟩,⟨⟨Z683,(R Z5679 u127 127),Z683,Z683⟩,⟨Z1739,Z6298,Z1739,Z1739⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z7032 u108 108) u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3675⟩,⟨⟨(R u84 Z999 84),(R (R Z5787 u120 120) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1868 u108 108) u116 116),Z6450,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2827,(R Z7449 u108 108),Z2827,Z2827⟩,Z4928⟩⟩,⟨⟨⟨Z268,(R Z5312 u127 127),Z268,Z268⟩,⟨Z1288,Z6004,Z1288,Z1288⟩,⟨(R u121 Z2126 121),(R Z6668 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u12 Z548 12),Z5494,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u126 Z1544 126),(R Z6154 u108 108),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2390 126),Z6864,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3491⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z5702 u120 120),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1760,(R Z6336 u108 108),Z1760,Z1760⟩,⟨Z2655,Z7122,Z2655,Z2655⟩,Z3737⟩,⟨⟨Z1032,(R Z5810 u127 127),Z1032,Z1032⟩,⟨(R (R Z1919 u69 69) u103 103),Z6492,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u64 Z2887 64),Z7568,(R u64 Z2887 64),(R u64 Z2887 64)⟩,Z4971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5050 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5842 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1971,Z6542,Z1971,Z1971⟩,⟨(R u121 Z2955 121),(R (R Z7683 u108 108) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z5387 u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1364,Z6052,Z1364,Z1364⟩,⟨Z2207,Z6713,Z2207,Z2207⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R u12 Z570 12),Z5549,(R u12 Z570 12),(R u12 Z570 12)⟩,⟨(R u96 Z1649 96),Z6204,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2461,Z6895,Z2461,Z2461⟩,Z3551⟩,⟨⟨(R u65 Z849 65),Z5753,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1817 u67 67) u103 103),Z6380,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R Z2689 u20 20),(R Z7172 u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5233,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1137 7),(R (R Z5867 u120 120) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2030,(R Z6588 u108 108),Z2030,Z2030⟩,⟨(R u57 Z3021 57),(R Z7763 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z5414 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u12 Z1410 12),(R Z6086 u108 108),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u12 Z2251 12),(R Z6762 u116 116),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3359⟩,⟨⟨Z644,(R (R Z5585 u120 120) u127 127),Z644,Z644⟩,⟨(R u65 Z1703 65),Z6256,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2541 121),(R Z6978 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3632⟩,⟨⟨(R u84 Z906 84),Z5774,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1833,Z6422,Z1833,Z1833⟩,⟨Z2769,(R Z7274 u108 108),Z2769,Z2769⟩,Z3881⟩⟩,⟨⟨⟨Z141,Z5298,Z141,Z141⟩,⟨(R u57 Z1239 57),Z5978,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2086 57),(R Z6638 u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 Z3088 64),(R (R Z7851 u108 108) u116 116),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R Z488 u76 76),(R Z5472 u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1487,Z6128,Z1487,Z1487⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6827 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3437⟩,⟨⟨Z699,(R Z5690 u120 120),Z699,Z699⟩,⟨Z1746,Z6308,Z1746,Z1746⟩,⟨(R Z2607 u116 116),Z7058,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3696⟩,⟨⟨(R u84 Z1007 84),Z5794,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1873,Z6462,Z1873,Z1873⟩,⟨Z2840,Z7506,Z2840,Z2840⟩,(R Z4949 u120 120)⟩⟩,⟨⟨⟨Z293,Z5325,Z293,Z293⟩,⟨(R Z1312 u58 58),Z6012,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2151,Z6678,Z2151,Z2151⟩,(R u126 Z3205 126)⟩,⟨⟨(R u12 Z552 12),(R Z5498 u127 127),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1566,Z6166,Z1566,Z1566⟩,⟨Z2401,(R Z6870 u108 108),Z2401,Z2401⟩,Z3503⟩,⟨⟨(R u79 Z754 79),(R (R Z5706 u120 120) u127 127),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1764,(R Z6344 u116 116),Z1764,Z1764⟩,⟨(R Z2660 u116 116),Z7128,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3775⟩,⟨⟨Z1046,Z5817,Z1046,Z1046⟩,⟨(R (R Z1923 u69 69) u103 103),Z6502,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨Z2897,Z7589,Z2897,Z2897⟩,Z4994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5055 u120 120) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1107,(R Z5854 u120 120),Z1107,Z1107⟩,⟨Z1975,(R Z6554 u108 108),Z1975,Z1975⟩,⟨(R u121 Z2959 121),Z7696,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z5396 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1375,Z6060,Z1375,Z1375⟩,⟨(R Z2236 u108 108),Z6738,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3321⟩,⟨⟨Z606,Z5561,Z606,Z606⟩,⟨(R (R u96 Z1657 96) u128 128),Z6216,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2489,(R Z6899 u116 116),Z2489,Z2489⟩,Z3568⟩,⟨⟨Z882,Z5757,Z882,Z882⟩,⟨Z1821,(R Z6394 u116 116),Z1821,Z1821⟩,⟨Z2719,(R Z7198 u108 108),Z2719,Z2719⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5266,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1145 7),(R Z5871 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2047,Z6600,Z2047,Z2047⟩,⟨(R u57 Z3031 57),(R Z7768 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z440,Z5422,Z440,Z440⟩,⟨(R u96 Z1427 96),Z6100,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2256,(R Z6789 u108 108),Z2256,Z2256⟩,Z3376⟩,⟨⟨Z654,Z5668,Z654,Z654⟩,⟨Z1723,Z6272,Z1723,Z1723⟩,⟨(R u121 Z2548 121),(R Z6988 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3644⟩,⟨⟨(R Z940 u20 20),Z5779,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1837,Z6432,Z1837,Z1837⟩,⟨(R u126 Z2806 126),Z7342,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4699 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5304 u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1268 121),Z5986,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2102 57),Z6650,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R (R (R Z3118 u108 108) u116 116) u128 128)⟩,⟨⟨(R Z492 u76 76),Z5481,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1498,Z6136,Z1498,Z1498⟩,⟨Z2344,(R Z6844 u108 108),Z2344,Z2344⟩,Z3454⟩,⟨⟨Z703,Z5694,Z703,Z703⟩,⟨Z1752,Z6318,Z1752,Z1752⟩,⟨(R Z2612 u116 116),Z7073,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3712⟩,⟨⟨(R u84 Z1017 84),Z5800,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1888,Z6472,Z1888,Z1888⟩,⟨(R (R (R Z2873 u87 87) u120 120) u127 127),Z7516,(R (R (R Z2873 u87 87) u120 120) u127 127),(R (R (R Z2873 u87 87) u120 120) u127 127)⟩,Z4958⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z5338,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1328,(R Z6022 u116 116),Z1328,Z1328⟩,⟨(R (R Z2162 u46 46) u58 58),Z6686,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u12 Z556 12),(R Z5503 u120 120),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R Z1579 u15 15),Z6176,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2413,(R Z6880 u108 108),Z2413,Z2413⟩,Z3519⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z5723,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1788,Z6354,Z1788,Z1788⟩,⟨(R Z2664 u116 116),(R Z7135 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3782⟩,⟨⟨Z1067,(R Z5827 u127 127),Z1067,Z1067⟩,⟨Z1931,Z6510,Z1931,Z1931⟩,⟨(R u57 Z2940 57),(R Z7593 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z5019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5041 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1075 u69 69) u87 87),(R Z5834 u127 127),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z1953,Z6524,Z1953,Z1953⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7641 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z313 7),(R Z5372 u127 127),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨Z1341,Z6034,Z1341,Z1341⟩,⟨(R Z2186 u108 108),(R Z6698 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3231⟩,⟨⟨(R u12 Z561 12),(R Z5508 u127 127),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u96 Z1634 96),Z6188,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2428,Z6888,Z2428,Z2428⟩,Z3533⟩,⟨⟨(R u1 Z814 1),Z5741,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1794,Z6364,Z1794,Z1794⟩,⟨Z2671,Z7158,Z2671,Z2671⟩,Z3799⟩⟩,⟨⟨⟨Z35,(R Z5207 u127 127),Z35,Z35⟩,⟨Z1124,(R Z5859 u127 127),Z1124,Z1124⟩,⟨(R u7 Z1987 7),Z6566,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2964 121),(R Z7750 u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5405 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1391,Z6072,Z1391,Z1391⟩,⟨Z2241,Z6749,Z2241,Z2241⟩,Z3327⟩,⟨⟨(R Z625 u15 15),Z5577,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u1 Z1672 1),(R Z6228 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2505 u108 108) u128 128),Z6937,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3589⟩,⟨⟨(R u84 Z894 84),Z5766,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1826,Z6408,Z1826,Z1826⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7223 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5277,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5962,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2056,Z6620,Z2056,Z2056⟩,⟨(R u121 Z3047 121),(R Z7810 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z473,(R Z5428 u120 120),Z473,Z473⟩,⟨Z1461,Z6112,Z1461,Z1461⟩,⟨(R u12 Z2262 12),Z6811,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3385⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5676,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1735,Z6292,Z1735,Z1735⟩,⟨Z2576,Z7000,Z2576,Z2576⟩,Z3661⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5784,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1857,(R Z6444 u116 116),Z1857,Z1857⟩,⟨(R Z2821 u120 120),(R Z7407 u108 108),(R Z2821 u120 120),(R Z2821 u120 120)⟩,Z4921⟩⟩,⟨⟨⟨Z262,(R Z5309 u127 127),Z262,Z262⟩,⟨(R u121 Z1277 121),Z5996,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2121 121),(R Z6660 u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u79 Z538 79),(R Z5487 u127 127),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u126 (R u96 Z1539 96) 126),Z6146,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R u126 Z2384 126),Z6858,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3472⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5699 u120 120),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1757,Z6330,Z1757,Z1757⟩,⟨Z2629,Z7107,Z2629,Z2629⟩,Z3719⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z5807,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1902,Z6484,Z1902,Z1902⟩,⟨(R u64 Z2883 64),Z7530,(R u64 Z2883 64),(R u64 Z2883 64)⟩,(R Z4965 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5046 u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1082,Z5838,Z1082,Z1082⟩,⟨Z1963,Z6532,Z1963,Z1963⟩,⟨(R u121 Z2952 121),Z7651,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z5381 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1358,Z6046,Z1358,Z1358⟩,⟨Z2194,Z6708,Z2194,Z2194⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨(R u12 Z565 12),Z5538,(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R u96 Z1643 96),Z6196,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2448 u103 103) u127 127),Z6892,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,Z3547⟩,⟨⟨(R u65 Z843 65),(R Z5750 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1814 u67 67) u103 103),Z6374,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2678,(R Z7167 u108 108),Z2678,Z2678⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5221 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1128,(R Z5863 u120 120),Z1128,Z1128⟩,⟨(R u7 Z1995 7),Z6580,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7758,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z5409 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u12 Z1397 12),Z6080,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2248,Z6754,Z2248,Z2248⟩,Z3352⟩,⟨⟨Z631,Z5582,Z631,Z631⟩,⟨(R u65 Z1698 65),Z6244,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2518 57),(R Z6955 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3610⟩,⟨⟨(R u84 Z903 84),(R Z5771 u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1830,Z6416,Z1830,Z1830⟩,⟨Z2764,(R Z7244 u108 108),Z2764,Z2764⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5284 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1208 u20 20) u32 32),Z5972,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6632,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u121 Z3060 121),(R (R Z7828 u108 108) u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z485,Z5459,Z485,Z485⟩,⟨Z1475,Z6122,Z1475,Z1475⟩,⟨(R (R Z2316 u46 46) u61 61),Z6819,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3427⟩,⟨⟨Z689,Z5680,Z689,Z689⟩,⟨Z1740,Z6300,Z1740,Z1740⟩,⟨(R (R Z2586 u54 54) u58 58),Z7038,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3689⟩,⟨⟨(R u84 Z1001 84),(R Z5788 u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1869 u108 108) u116 116),Z6452,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2830,(R Z7451 u116 116),Z2830,Z2830⟩,Z4929⟩⟩,⟨⟨⟨Z269,Z5321,Z269,Z269⟩,⟨Z1302,Z6006,Z1302,Z1302⟩,⟨(R u121 Z2128 121),Z6672,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u12 Z549 12),Z5495,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R u126 Z1545 126),Z6160,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2391 126),(R Z6865 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3498⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5703,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1761,Z6338,Z1761,Z1761⟩,⟨Z2656,Z7123,Z2656,Z2656⟩,Z3754⟩,⟨⟨Z1038,(R Z5814 u120 120),Z1038,Z1038⟩,⟨(R (R Z1920 u69 69) u103 103),Z6494,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨Z2888,Z7572,Z2888,Z2888⟩,Z4975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5052,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5850 u120 120),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1972,Z6544,Z1972,Z1972⟩,⟨(R u121 Z2956 121),Z7692,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z5389 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1365,Z6054,Z1365,Z1365⟩,⟨Z2212,Z6731,Z2212,Z2212⟩,Z3318⟩,⟨⟨(R u12 Z572 12),Z5551,(R u12 Z572 12),(R u12 Z572 12)⟩,⟨(R (R u96 Z1654 96) u128 128),Z6208,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2463,Z6896,Z2463,Z2463⟩,Z3563⟩,⟨⟨(R u65 Z854 65),Z5754,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,Z6382,Z1818,Z1818⟩,⟨(R Z2690 u20 20),(R Z7184 u108 108),(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5234 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1139 7),(R Z5868 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2041,Z6592,Z2041,Z2041⟩,⟨(R u57 Z3022 57),(R (R Z7764 u108 108) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5415 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1421 96),Z6092,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u12 Z2252 12),(R Z6775 u108 108),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3372⟩,⟨⟨(R Z650 u69 69),(R Z5586 u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u65 Z1704 65),Z6260,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2542 121),(R Z6980 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3633⟩,⟨⟨Z915,(R Z5776 u120 120),Z915,Z915⟩,⟨Z1834,Z6424,Z1834,Z1834⟩,⟨Z2770,(R (R Z7288 u108 108) u116 116),Z2770,Z2770⟩,Z4221⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5299,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u57 Z1242 57),Z5980,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2089 57),Z6644,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u64 Z3089 64)⟩,⟨⟨(R Z489 u76 76),Z5475,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1495,Z6130,Z1495,Z1495⟩,⟨Z2332,(R Z6835 u108 108),Z2332,Z2332⟩,Z3441⟩,⟨⟨Z700,Z5691,Z700,Z700⟩,⟨Z1749,Z6310,Z1749,Z1749⟩,⟨(R Z2608 u116 116),(R Z7064 u108 108),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3707⟩,⟨⟨(R u84 Z1008 84),(R Z5795 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1876,Z6464,Z1876,Z1876⟩,⟨Z2848,(R Z7508 u108 108),Z2848,Z2848⟩,Z4950⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5326 u127 127),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z6014 u108 108),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6680,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u12 Z553 12),Z5499,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R Z1574 u15 15) u32 32),Z6168,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2402,(R Z6874 u108 108),Z2402,Z2402⟩,Z3505⟩,⟨⟨Z758,(R Z5707 u127 127),Z758,Z758⟩,⟨Z1765,Z6348,Z1765,Z1765⟩,⟨(R Z2661 u116 116),Z7131,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3776⟩,⟨⟨Z1047,Z5821,Z1047,Z1047⟩,⟨Z1924,Z6504,Z1924,Z1924⟩,⟨(R u64 Z2898 64),Z7590,(R u64 Z2898 64),(R u64 Z2898 64)⟩,Z4998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5056 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1108,Z5855,Z1108,Z1108⟩,⟨Z1976,Z6558,Z1976,Z1976⟩,⟨(R u121 Z2960 121),(R (R Z7728 u108 108) u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z5400 u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1385,Z6062,Z1385,Z1385⟩,⟨(R Z2237 u108 108),Z6740,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3322⟩,⟨⟨Z609,Z5562,Z609,Z609⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z6218 u108 108),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2495,Z6900,Z2495,Z2495⟩,Z3569⟩,⟨⟨(R Z887 u20 20),(R Z5758 u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1822,(R Z6396 u116 116),Z1822,Z1822⟩,⟨Z2735,(R Z7200 u116 116),Z2735,Z2735⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5268,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1146 7),(R (R Z5872 u120 120) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2052,Z6602,Z2052,Z2052⟩,⟨(R u57 Z3032 57),Z7798,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z452 12),Z5423,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u96 (R u84 Z1431 84) 96),Z6102,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R u12 Z2257 12),(R Z6791 u116 116),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3378⟩,⟨⟨Z657,Z5670,Z657,Z657⟩,⟨Z1724,Z6276,Z1724,Z1724⟩,⟨(R u121 Z2550 121),(R Z6990 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3645⟩,⟨⟨(R Z942 u20 20),(R Z5780 u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1838,(R Z6434 u108 108),Z1838,Z1838⟩,⟨(R u126 Z2807 126),Z7353,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4721 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5305,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1270 121),Z5988,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2112 121),Z6652,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨Z493,Z5482,Z493,Z493⟩,⟨(R u126 (R u96 Z1530 96) 126),Z6138,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2346,(R Z6846 u116 116),Z2346,Z2346⟩,Z3456⟩,⟨⟨Z704,(R Z5695 u120 120),Z704,Z704⟩,⟨Z1753,Z6320,Z1753,Z1753⟩,⟨Z2613,(R Z7078 u108 108),Z2613,Z2613⟩,Z3713⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z5802,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1893,Z6474,Z1893,Z1893⟩,⟨(R (R (R Z2874 u87 87) u103 103) u120 120),(R Z7518 u108 108),(R (R (R Z2874 u87 87) u103 103) u120 120),(R (R (R Z2874 u87 87) u103 103) u120 120)⟩,Z4961⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5339 u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1336,(R Z6024 u116 116),Z1336,Z1336⟩,⟨Z2171,Z6688,Z2171,Z2171⟩,(R (R u126 Z3210 126) u128 128)⟩,⟨⟨(R u12 Z557 12),Z5504,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u96 Z1580 96),Z6178,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2418,Z6884,Z2418,Z2418⟩,Z3521⟩,⟨⟨(R u79 Z788 79),(R Z5731 u127 127),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1789,Z6356,Z1789,Z1789⟩,⟨Z2665,Z7136,Z2665,Z2665⟩,Z3783⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z5828,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z1937,Z6512,Z1937,Z1937⟩,⟨(R u57 Z2941 57),Z7594,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z5020 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28978 ok28978)
