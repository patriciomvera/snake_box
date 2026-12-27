import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s22839 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8633913996089433210934) (lf 155653) (lf 155653)) (node (lf 1351104630041640972) (lf 134701181108260) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 15369789635) (lf 8781478923887937257494) (lf 15369789635) (lf 15369789635)) (lf 3514795)) (node (node (lf 614411) (lf 5100863552) (lf 614411) (lf 614411)) (node (lf 101716973740197) (lf 134703731245130) (lf 101716973740197) (lf 101716973740197)) (node (lf 1957999) (lf 7010555475006696325162) (lf 1957999) (lf 1957999)) (lf 981883684142137396)) (node (node (lf 1515671) (lf 126451891093580) (lf 1515671) (lf 1515671)) (node (lf 1564735) (lf 8781397851398063046664) (lf 1564735) (lf 1564735)) (lf 2007277) (lf 126450683002891)) (node (node (lf 55528894341157) (lf 1103489670241091596) (lf 55528894341157) (lf 55528894341157)) (node (lf 126457193447558) (lf 891789696731185164) (lf 126457193447558) (lf 126457193447558)) (lf 3326247) (lf 94563771875372))) (node (node (node (lf 1335431) (lf 1144014369366573110) (lf 1335431) (lf 1335431)) (node (lf 3288719399) (lf 1130504672948715562) (lf 3288719399) (lf 3288719399)) (node (lf 1099008066820260036) (lf 7305676349792728727578) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3162479)) (node (node (lf 94568470126730) (lf 139646433067072) (lf 94568470126730) (lf 94568470126730)) (node (lf 93696104730989123407855638) (lf 6789032397843495747592) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1941681) (lf 7453376411968333201450) (lf 1941681) (lf 1941681)) (lf 1053944576715079738)) (node (node (lf 981870491076804746) (lf 139646433427542) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 139650796044470) (lf 7231952413996934955016) (lf 139650796044470) (lf 139650796044470)) (lf 991297) (lf 125353654681700)) (node (node (lf 88859811120685952352403462) (lf 1130534358286712852) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119860392116362) (lf 7305739392490930634764) (lf 119860392116362) (lf 119860392116362)) (lf 3473717) (lf 9371999926323713490988))) (node (node (node (lf 2483200005) (lf 1144014369366933558) (lf 2483200005) (lf 2483200005)) (node (lf 12819226791) (lf 134701986414640) (lf 12819226791) (lf 12819226791)) (node (lf 135805726941351) (lf 108858631045152) (lf 135805726941351) (lf 135805726941351)) (lf 3539321)) (node (node (lf 3288604689) (lf 1144034160575987776) (lf 3288604689) (lf 3288604689)) (node (lf 66524816023605) (lf 6493929528659879837704) (lf 66524816023605) (lf 66524816023605)) (node (lf 2023603) (lf 882806688343162936) (lf 2023603) (lf 2023603)) (lf 119852807749643)) (node (node (lf 103364630364308) (lf 1103464381204840456) (lf 103364630364308) (lf 103364630364308)) (node (lf 5033730115) (lf 909801898499457032) (lf 5033730115) (lf 5033730115)) (lf 3195149) (lf 819740902141902876)) (node (node (lf 828759099600830600) (lf 137999044313114) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6107603027) (lf 6789095454835348815892) (lf 6107603027) (lf 6107603027)) (lf 3350935) (lf 98961818386484))) (node (node (node (lf 581639) (lf 102262635135034) (lf 581639) (lf 581639)) (node (lf 3691405347) (lf 138001460822078) (lf 3691405347) (lf 3691405347)) (node (lf 1630363545429098570) (lf 7010591501604692099110) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 837764098019508268)) (node (node (lf 10537312403) (lf 8053768264) (lf 10537312403) (lf 10537312403)) (node (lf 105016045559963) (lf 74773099184136) (lf 105016045559963) (lf 105016045559963)) (node (lf 7986798679) (lf 909834883848290372) (lf 7986798679) (lf 7986798679)) (lf 9060319304)) (node (node (lf 1297071879269629968) (lf 1130512367248523272) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 55531042086981) (lf 8781316788803793485836) (lf 55531042086981) (lf 55531042086981)) (lf 3195163) (lf 1035913684256079900)) (node (node (lf 102816082665643) (lf 138000520839200) (lf 102816082665643) (lf 102816082665643)) (node (lf 1558295504352788506) (lf 891794097059708948) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3457357) (lf 98964100251700)))) (node (node (node (node (lf 548875) (lf 100060658925622) (lf 548875) (lf 548875)) (node (lf 103915460059301) (lf 1103483074916057126) (lf 103915460059301) (lf 103915460059301)) (node (lf 15504007331) (lf 882787997316579350) (lf 15504007331) (lf 15504007331)) (lf 3457381)) (node (node (lf 1663115) (lf 125351037042752) (lf 1663115) (lf 1663115)) (node (lf 9002857885867424759972) (lf 16845176926) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 13503516619794991923246) (lf 7305739408983605051434) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 98964099989515)) (node (node (lf 101165137297544) (lf 8053768276) (lf 101165137297544) (lf 101165137297544)) (node (lf 69823350956091) (lf 7305676339897124077576) (lf 69823350956091) (lf 69823350956091)) (lf 2089087) (lf 9329115222)) (node (node (lf 12148121765) (lf 134699570495500) (lf 12148121765) (lf 12148121765)) (node (lf 57729259970569) (lf 6789149493632830849036) (lf 57729259970569) (lf 57729259970569)) (lf 3260715) (lf 94566053576748))) (node (node (node (lf 1597579) (lf 100063611895862) (lf 1597579) (lf 1597579)) (node (lf 4228243499) (lf 1130512369530224682) (lf 4228243499) (lf 4228243499)) (node (lf 1892455) (lf 8781478926086960513050) (lf 1892455) (lf 1892455)) (lf 3482023)) (node (node (lf 385031) (lf 126450682986560) (lf 385031) (lf 385031)) (node (lf 105015642841239) (lf 7453115184498247565320) (lf 105015642841239) (lf 105015642841239)) (node (lf 811091) (lf 7453313364872084783152) (lf 811091) (lf 811091)) (lf 1144016568994218042)) (node (node (lf 1286173) (lf 9371981937213971415130) (lf 1286173) (lf 1286173)) (node (lf 35738356228145) (lf 8781478916191355863048) (lf 35738356228145) (lf 35738356228145)) (lf 3260675) (lf 1144040757645852683)) (node (node (lf 15503646887) (lf 1130494776001740822) (lf 15503646887) (lf 15503646887)) (node (lf 42336231399437) (lf 7231979437793722482700) (lf 42336231399437) (lf 42336231399437)) (lf 3424567) (lf 819754093328646196))) (node (node (node (lf 13221568645) (lf 981886979388473402) (lf 13221568645) (lf 13221568645)) (node (lf 35737416605713) (lf 1103489673193881656) (lf 35737416605713) (lf 35737416605713)) (node (lf 1108016365720846502) (lf 7231889378995314442276) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3383707)) (node (node (lf 1812127763) (lf 1144039658134208576) (lf 1812127763) (lf 1812127763)) (node (lf 12416639157) (lf 675614717204676616) (lf 12416639157) (lf 12416639157)) (node (lf 1859763) (lf 891813888269008952) (lf 1859763) (lf 1859763)) (lf 125353654517824)) (node (node (lf 2214846487) (lf 137997836353544) (lf 2214846487) (lf 2214846487)) (node (lf 14161584323) (lf 666609712812425228) (lf 14161584323) (lf 14161584323)) (lf 3244303) (lf 981870486714056732)) (node (node (lf 101166882275464) (lf 1130500273828397082) (lf 101166882275464) (lf 101166882275464)) (node (lf 119860928987282) (lf 765693303332274196) (lf 119860928987282) (lf 119860928987282)) (lf 3162439) (lf 1053941275965259828))) (node (node (node (lf 1630343) (lf 8486484160886587736122) (lf 1630343) (lf 1630343)) (node (lf 12148170915) (lf 1130514570298343492) (lf 12148170915) (lf 12148170915)) (node (lf 131407411765419) (lf 828753597209968678) (lf 131407411765419) (lf 131407411765419)) (lf 1053936880133685292)) (node (node (lf 12147925125) (lf 1144039658134208584) (lf 12147925125) (lf 12147925125)) (node (lf 9224227824150620029098) (lf 7231862342004387381256) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17114783927) (lf 909835983359918150) (lf 17114783927) (lf 17114783927)) (lf 8053653515)) (node (node (lf 2885984291) (lf 137997836943368) (lf 2885984291) (lf 2885984291)) (node (lf 125357547602052) (lf 6789077436038792790028) (lf 125357547602052) (lf 125357547602052)) (lf 3440925) (lf 810742498980167724)) (node (node (lf 6862972516324592599178) (lf 138002265882656) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 137453651968154) (lf 6272640665065582018582) (lf 137453651968154) (lf 137453651968154)) (lf 3424597) (lf 9371972909123995729972)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026920777310011446) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6936768500368374268044) (lf 1103490771497566246) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1876069) (lf 82470352175126) (lf 1876069) (lf 1876069)) (lf 3408231)) (node (node (lf 42334217805837) (lf 139646433034304) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857885867424645268) (lf 5460866824533992112136) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 17114718443) (lf 8781478934883053535274) (lf 17114718443) (lf 17114718443)) (lf 100064618807350)) (node (node (lf 50031738740763) (lf 126451891093588) (lf 50031738740763) (lf 50031738740763)) (node (lf 96111964126363120197550110) (lf 6789194527430081380360) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 69826438225983) (lf 1053962168901124186)) (node (node (lf 15369281669) (lf 1130494775867523092) (lf 15369281669) (lf 15369281669)) (node (lf 50032947060803) (lf 6494019602851450667020) (lf 50032947060803) (lf 50032947060803)) (lf 3522861) (lf 94566053740588))) (node (node (node (lf 7158066364012550996100) (lf 9371927874227233570870) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449600047) (lf 138000118644778) (lf 7449600047) (lf 7449600047)) (node (lf 61029808136231) (lf 828755793682972704) (lf 61029808136231) (lf 61029808136231)) (lf 3506547)) (node (node (lf 1433739) (lf 119852807929920) (lf 1433739) (lf 1433739)) (node (lf 9076653869361651925142) (lf 666607513789169672) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023669) (lf 7231979461982978293816) (lf 2023669) (lf 2023669)) (lf 5100797963)) (node (node (lf 18143888187405) (lf 1035953266674679908) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592305) (lf 855758702970912776) (lf 4362592305) (lf 4362592305)) (lf 3547567) (lf 139647037456504)) (node (node (lf 11208532105) (lf 1130504671606538262) (lf 11208532105) (lf 11208532105)) (node (lf 5302214727) (lf 7305793435686459179020) (lf 5302214727) (lf 5302214727)) (lf 3359035) (lf 8412535051706494795828))) (node (node (node (lf 11074183301) (lf 102262634971194) (lf 11074183301) (lf 11074183301)) (node (lf 11879702701) (lf 134702523203640) (lf 11879702701) (lf 11879702701)) (node (lf 9076870067985174806694) (lf 7453277329477995986980) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 9329115143)) (node (node (lf 12013723795) (lf 128650914381888) (lf 12013723795) (lf 12013723795)) (node (lf 34638576050203) (lf 6125012661583527231496) (lf 34638576050203) (lf 34638576050203)) (node (lf 2007221) (lf 1071957873766760504) (lf 2007221) (lf 2007221)) (lf 128651921014848)) (node (node (lf 4228112411) (lf 1103475376321282056) (lf 4228112411) (lf 4228112411)) (node (lf 15235342531) (lf 6493920523659648335884) (lf 15235342531) (lf 15235342531)) (lf 3178773) (lf 85769960620060)) (node (node (lf 58827026571307) (lf 1130512368456482842) (lf 58827026571307) (lf 58827026571307)) (node (lf 186922681532436) (lf 909808493555613716) (lf 186922681532436) (lf 186922681532436)) (lf 3408201) (lf 98961684234292))) (node (node (node (lf 9740205138888510980100) (lf 1026922977675739194) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 6863008549520194945170) (lf 1103512763743715396) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9224435015574619766954) (lf 7453340380972290916390) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 819754097288069172)) (node (node (lf 10256777031044682629126) (lf 128650914381896) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9224227823600260169882) (lf 6272640657369000624136) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 8121032761) (lf 8053686279)) (node (node (lf 11476967587) (lf 1130484879725854732) (lf 11476967587) (lf 11476967587)) (node (lf 47834058006599) (lf 6789095450437302304780) (lf 47834058006599) (lf 47834058006599)) (lf 3211553) (lf 819749698234925100)) (node (node (lf 8633913991695749628042) (lf 1130494776941264932) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12913288357382577569822) (lf 747680008495218710) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3408215) (lf 1144013269855305780)))) (node (node (node (node (lf 1335429) (lf 1144014369366474806) (lf 1335429) (lf 1335429)) (node (lf 8707709974640019669132) (lf 134701315325990) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1603338648727339044) (lf 891797393312579610) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3359083)) (node (node (lf 81000834017453136398098442) (lf 125351037075520) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 31339772698647) (lf 6051162634893771505672) (lf 31339772698647) (lf 31339772698647)) (node (lf 17114718383) (lf 855777394668585002) (lf 17114718383) (lf 17114718383)) (lf 102263910203450)) (node (node (lf 85232590957989897410068490) (lf 125352379449430) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200551866551) (lf 7453277314084833198088) (lf 140200551866551) (lf 140200551866551)) (lf 140204511772862) (lf 1144034161448697946)) (node (node (lf 10846928735012479320070) (lf 1103489670777962516) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 58829979607107) (lf 7453250294686092181516) (lf 58829979607107) (lf 58829979607107)) (lf 3309873) (lf 8486529189186280128556))) (node (node (node (lf 2483101701) (lf 1035927977907241014) (lf 2483101701) (lf 2483101701)) (node (lf 16040468655) (lf 1103489672657010736) (lf 16040468655) (lf 16040468655)) (node (lf 108203214782563297027211302) (lf 101162049536032) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3408249)) (node (node (lf 2214731789) (lf 8053768256) (lf 2214731789) (lf 2214731789)) (node (lf 1515577) (lf 675614713043927048) (lf 1515577) (lf 1515577)) (node (lf 2007219) (lf 855785091249979448) (lf 2007219) (lf 2007219)) (lf 9328820288)) (node (node (lf 103914386186389) (lf 1144040757646000230) (lf 103914386186389) (lf 103914386186389)) (node (lf 4362477601) (lf 882780300735184904) (lf 4362477601) (lf 4362477601)) (lf 3260681) (lf 774704905868115996)) (node (node (lf 12416589989) (lf 1130514567211335702) (lf 12416589989) (lf 12416589989)) (node (lf 7449731143) (lf 7453376395475658784780) (lf 7449731143) (lf 7449731143)) (lf 3506491) (lf 837768491032854580))) (node (node (node (lf 1105927) (lf 1026922976333332538) (lf 1105927) (lf 1105927)) (node (lf 1466419) (lf 1130511271360757822) (lf 1466419) (lf 1466419)) (node (lf 66527500738633) (lf 7305676356389798494246) (lf 66527500738633) (lf 66527500738633)) (lf 85770967285788)) (node (node (lf 7748434236364146507923) (lf 8053686344) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414164371814563866) (lf 7453178234893030866952) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 8121147447) (lf 104460584730686) (lf 8121147447) (lf 8121147447)) (lf 9329115200)) (node (node (lf 6375858207) (lf 1103483072902791176) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 7305577262904345001996) (lf 1613893) (lf 1613893)) (lf 3227927) (lf 8634058096983858167836)) (node (node (lf 58827831861283) (lf 1130534358689366042) (lf 58827831861283) (lf 58827831861283)) (node (lf 12618104419007622332438) (lf 6789194534027151147028) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3195211) (lf 98964100153396))) (node (node (node (lf 1138699) (lf 9371981919621785370682) (lf 1138699) (lf 1138699)) (node (lf 1387139475112869924) (lf 134703462809670) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 15906726061) (lf 891803992664358950) (lf 15906726061) (lf 15906726061)) (lf 98965375221812)) (node (node (lf 10134659209) (lf 8053768268) (lf 10134659209) (lf 10134659209)) (node (lf 12685058221) (lf 7231871349203642138632) (lf 12685058221) (lf 12685058221)) (lf 2056411) (lf 125353386082388)) (node (node (lf 12013887651) (lf 1130496974353940492) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768159698950) (lf 7453178237092054122508) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3211559) (lf 8633913990591875072044)) (node (node (lf 24741897609229) (lf 1103489671851704356) (lf 24741897609229) (lf 24741897609229)) (node (lf 7181475939) (lf 7453250300183650320406) (lf 7181475939) (lf 7181475939)) (lf 3539291) (lf 837769592020877366))))) (node (node (node (node (node (lf 286725) (lf 837769594302578742) (lf 286725) (lf 286725)) (node (lf 1351106279510409228) (lf 1130534359360454692) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 15369789603) (lf 7305766419586253045782) (lf 15369789603) (lf 15369789603)) (lf 3375461)) (node (node (lf 1155211) (lf 5637734464) (lf 1155211) (lf 1155211)) (node (lf 103915996995749) (lf 138002266128458) (lf 103915996995749) (lf 103915996995749)) (node (lf 69826438324327) (lf 7305703380186586021930) (lf 69826438324327) (lf 69826438324327)) (lf 1026919680415924276)) (node (node (lf 1220745) (lf 1144040757645852748) (lf 1220745) (lf 1220745)) (node (lf 35738356244535) (lf 6494019600652427411464) (lf 35738356244535) (lf 35738356244535)) (lf 2007229) (lf 126453166162006)) (node (node (lf 12148056227) (lf 1103490769752735756) (lf 12148056227) (lf 12148056227)) (node (lf 57729259987013) (lf 909804095509102604) (lf 57729259987013) (lf 57729259987013)) (lf 3162411) (lf 981879282807078956))) (node (node (node (lf 1597575) (lf 100063611879478) (lf 1597575) (lf 1597575)) (node (lf 4228259887) (lf 1130507971483648042) (lf 4228259887) (lf 4228259887)) (node (lf 1099008066820260004) (lf 7010591495007622332442) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3285391)) (node (node (lf 253969) (lf 5772050496) (lf 253969) (lf 253969)) (node (lf 105015777091763) (lf 7010393326728413020168) (lf 105015777091763) (lf 105015777091763)) (node (lf 15973843120) (lf 891806191687614506) (lf 15973843120) (lf 15973843120)) (lf 102263642062906)) (node (node (lf 981886983818403978) (lf 1026940569861783642) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 139650796044462) (lf 7305739390291907379208) (lf 139650796044462) (lf 139650796044462)) (lf 3187075) (lf 126452897874022)) (node (node (lf 12282290339) (lf 1130488178931875862) (lf 12282290339) (lf 12282290339)) (node (lf 128656485138570) (lf 7453313345080875483148) (lf 128656485138570) (lf 128656485138570)) (lf 3506485) (lf 1144008871808794668))) (node (node (node (lf 4630683653) (lf 102259413745722) (lf 4630683653) (lf 4630683653)) (node (lf 16040452263) (lf 138000521297968) (lf 16040452263) (lf 16040452263)) (node (lf 131407143297191) (lf 6789149506826970382372) (lf 131407143297191) (lf 131407143297191)) (lf 3187075)) (node (node (lf 1204243) (lf 1035953265466703936) (lf 1204243) (lf 1204243)) (node (lf 1405158271937331252) (lf 7010438362724686807048) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 2056419) (lf 882806689014251576) (lf 2056419) (lf 2056419)) (lf 119856096297024)) (node (node (lf 103364630364300) (lf 1130485978969063432) (lf 103364630364300) (lf 103364630364300)) (node (lf 5033746499) (lf 1071931485487693832) (lf 5033746499) (lf 5033746499)) (lf 3244301) (lf 8043618171436002656284)) (node (node (lf 101166882275492) (lf 1130493676758532122) (lf 101166882275492) (lf 101166882275492)) (node (lf 6107619411) (lf 7231817312605183361044) (lf 6107619411) (lf 6107619411)) (lf 3375425) (lf 981883680853590068))) (node (node (node (lf 1122439) (lf 1144016568389894202) (lf 1122439) (lf 1122439)) (node (lf 3959840787) (lf 1130534361105285182) (lf 3959840787) (lf 3959840787)) (node (lf 1630363545429098538) (lf 7231952430489609371686) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 94562295316487)) (node (node (lf 12147925139) (lf 119854821228616) (lf 12147925139) (lf 12147925139)) (node (lf 103916399583387) (lf 74773770272776) (lf 103916399583387) (lf 103916399583387)) (node (lf 7986798647) (lf 107759119614020) (lf 7986798647) (lf 7986798647)) (lf 125353386082376)) (node (node (lf 1297071879269613584) (lf 1130514566271811592) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 15302435010) (lf 6051207673089068548108) (lf 15302435010) (lf 15302435010)) (lf 3244315) (lf 1053928082765594652)) (node (node (lf 129204361732267) (lf 138001057775648) (lf 129204361732267) (lf 129204361732267)) (node (lf 120410684874907) (lf 82470351667222) (lf 120410684874907) (lf 120410684874907)) (lf 3490125) (lf 98964100268084)))) (node (node (node (node (lf 286739) (lf 100061195796534) (lf 286739) (lf 286739)) (node (lf 95119232770189) (lf 1130504672680280102) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772442819) (lf 891795195900248086) (lf 15772442819) (lf 15772442819)) (lf 3506533)) (node (node (lf 1155085) (lf 126450682888256) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759956) (lf 138004682096734) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 13503584176538449985582) (lf 7453313361573549899818) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 98965375615028)) (node (node (lf 1269787) (lf 119854821228628) (lf 1269787) (lf 1269787)) (node (lf 69823350956087) (lf 7453250292487068925960) (lf 69823350956087) (lf 69823350956087)) (lf 8523735135) (lf 139646433148939)) (node (node (lf 15369347237) (lf 1130534357749841932) (lf 15369347237) (lf 15369347237)) (node (lf 1477237857281687620) (lf 7231871351402665394188) (lf 1477237857281687620) (lf 1477237857281687620)) (lf 3309867) (lf 1144008871808335916))) (node (node (node (lf 1335443) (lf 1144014369366655030) (lf 1335443) (lf 1335443)) (node (lf 7449468971) (lf 1130514568553513002) (lf 7449468971) (lf 7449468971)) (node (lf 61029942616135) (lf 7231979445490303877146) (lf 61029942616135) (lf 61029942616135)) (lf 3359091)) (node (node (lf 647199) (lf 128649974677568) (lf 647199) (lf 647199)) (node (lf 105015642742935) (lf 630578721601978376) (lf 105015642742935) (lf 105015642742935)) (node (lf 811059) (lf 828759095439196208) (lf 811059) (lf 811059)) (lf 1144016569262653498)) (node (node (lf 18143888236565) (lf 1053962167626055770) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356228129) (lf 7231979435594699227144) (lf 35738356228129) (lf 35738356228129)) (lf 3293443) (lf 128651921129578)) (node (node (lf 8486322024707295297670) (lf 1130496975025029142) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 182524098199620) (lf 7305766414088694906892) (lf 182524098199620) (lf 182524098199620)) (lf 3522871) (lf 819754093865517108))) (node (node (node (lf 10000375941) (lf 1026922976333267002) (lf 10000375941) (lf 10000375941)) (node (lf 11215908654132681342992) (lf 1130511270958104632) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1071983720075411622) (lf 7305676355290286866468) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 9060319243)) (node (node (lf 10403094675) (lf 1053968763756265536) (lf 10403094675) (lf 10403094675)) (node (lf 1515703) (lf 675614717875765256) (lf 1515703) (lf 1515703)) (node (lf 1728691) (lf 8781541992974418231352) (lf 1728691) (lf 1728691)) (lf 126452897726528)) (node (node (lf 4228128799) (lf 1103472077786349576) (lf 4228128799) (lf 4228128799)) (node (lf 15235326147) (lf 6051198665889813790732) (lf 15235326147) (lf 15235326147)) (lf 3260687) (lf 1026906483658850332)) (node (node (lf 101166882259080) (lf 1130504671874973722) (lf 101166882259080) (lf 101166882259080)) (node (lf 186922681647172) (lf 828743699054985236) (lf 186922681647172) (lf 186922681647172)) (lf 3227975) (lf 98964100087860))) (node (node (node (lf 1122313) (lf 8634058113476532584506) (lf 1122313) (lf 1122313)) (node (lf 12148170899) (lf 134703328510020) (lf 12148170899) (lf 12148170899)) (node (lf 9224444023324234498250) (lf 828753597881057318) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 94567060668460)) (node (node (lf 810733704834072708) (lf 1053968763756265544) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9224227824150620029082) (lf 7453223270889304653832) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16577781943) (lf 8781560015069509140550) (lf 16577781943) (lf 16577781943)) (lf 9329115208)) (node (node (lf 2886000675) (lf 1103512759717183496) (lf 2886000675) (lf 2886000675)) (node (lf 125357547602052) (lf 7305586270103599759372) (lf 125357547602052) (lf 125357547602052)) (lf 3490077) (lf 6863008545114027376684)) (node (node (lf 8633859947400709554314) (lf 16845094944) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1126020317460381850) (lf 6789149499130388987926) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3473749) (lf 1035926878395613236)))) (node (node (node (node (lf 1106053) (lf 1035927976698970166) (lf 1106053) (lf 1106053)) (node (lf 8707709976289488486564) (lf 1130512369261789222) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57731139264581) (lf 765696601867157530) (lf 57731139264581) (lf 57731139264581)) (lf 3424615)) (node (node (lf 80999653353768227677749252) (lf 5637767232) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1499191) (lf 5534653800828964536328) (lf 1499191) (lf 1499191)) (node (lf 16040943791) (lf 7231979454286396899370) (lf 16040943791) (lf 16040943791)) (lf 100064887242806)) (node (node (lf 85231410240267290920763402) (lf 128650914381908) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 96114251527134608856825886) (lf 7010555456314998652936) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 140204310388927) (lf 119854821228555)) (node (node (lf 125906229502117) (lf 1130496974890811412) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829979623499) (lf 6789167508031340363788) (lf 58829979623499) (lf 58829979623499)) (lf 3178801) (lf 94566053756972))) (node (node (node (lf 1089541) (lf 1026920778652483638) (lf 1089541) (lf 1089541)) (node (lf 11879702699) (lf 1130534359763107882) (lf 11879702699) (lf 11879702699)) (node (lf 108203214782563847118798918) (lf 891806189405683744) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3539315)) (node (node (lf 1433735) (lf 125351037157440) (lf 1433735) (lf 1433735)) (node (lf 9076626847213796245654) (lf 7231790284410349322248) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056437) (lf 7305766438277950718008) (lf 2056437) (lf 2056437)) (lf 9328754752)) (node (node (lf 1279038238836817932) (lf 1053967665184194660) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4362592289) (lf 7305793433487435923464) (lf 4362592289) (lf 4362592289)) (lf 3178761) (lf 139646433427467)) (node (node (lf 12416589991) (lf 1130507970141470742) (lf 12416589991) (lf 12416589991)) (node (lf 6375989323) (lf 7453367388276404027404) (lf 6375989323) (lf 6375989323)) (lf 3391803) (lf 8486322028001467220020))) (node (node (node (lf 13221666949) (lf 1144016568389730362) (lf 13221666949) (lf 13221666949)) (node (lf 11879702701) (lf 138001058086968) (lf 11879702701) (lf 11879702701)) (node (lf 66527500755045) (lf 7231979450987862016036) (lf 66527500755045) (lf 66527500755045)) (lf 810733704162213916)) (node (node (lf 14161207443) (lf 1144042956669141056) (lf 14161207443) (lf 14161207443)) (node (lf 32439015923739) (lf 6272586614173472079880) (lf 32439015923739) (lf 32439015923739)) (node (lf 8523817079) (lf 7305793463174249873470) (lf 8523817079) (lf 8523817079)) (lf 128652189450304)) (node (node (lf 6375596059) (lf 1130496974085505032) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 6789068428839538032652) (lf 14161633475) (lf 14161633475)) (lf 3195157) (lf 85769960652828)) (node (node (lf 58826892337187) (lf 1130514567479771162) (lf 58826892337187) (lf 58826892337187)) (node (lf 52232641470535) (lf 6789149498030877360148) (lf 52232641470535) (lf 52232641470535)) (lf 3457353) (lf 98961818452020))) (node (node (node (lf 1188989884648439812) (lf 9371972912422530613306) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1482805) (lf 1130514570432561222) (lf 1482805) (lf 1482805)) (node (lf 9224444022773874507946) (lf 855775195645329446) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 837768496066019380)) (node (node (lf 84023517546408279781031942) (lf 139646433427528) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12685107381) (lf 6494001586253917896712) (lf 12685107381) (lf 12685107381)) (lf 1693419988264484920) (lf 9060679756)) (node (node (lf 12013838499) (lf 1130488178260787212) (lf 12013838499) (lf 12013838499)) (node (lf 56630687899719) (lf 7010456379322219577356) (lf 56630687899719) (lf 56630687899719)) (lf 3244321) (lf 9371765739143089799212)) (node (node (lf 1417261) (lf 1130500274499485732) (lf 1417261) (lf 1417261)) (node (lf 105785658223678075989245982) (lf 6494019608349008805910) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3359067) (lf 837769590544482358)))) (node (node (node (node (lf 1597573) (lf 100061330079798) (lf 1597573) (lf 1597573)) (node (lf 8707709976289488437388) (lf 1103512761730449446) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13134550210374361710628) (lf 909811792090497050) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3441003)) (node (node (lf 774704907278172292) (lf 126450682921024) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 65424767508503) (lf 6124949611188743929864) (lf 65424767508503) (lf 65424767508503)) (node (lf 140203773485287) (lf 7305793452179133595690) (lf 140203773485287) (lf 140203773485287)) (lf 981886982677020730)) (node (node (lf 120409073885339) (lf 126451891093590) (lf 120409073885339) (lf 120409073885339)) (node (lf 140200551866543) (lf 792708308187611144) (lf 140200551866543) (lf 140200551866543)) (lf 140204511707326) (lf 1035953267681312868)) (node (node (lf 10847144907794593103878) (lf 1130514567077117972) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99739700883462732043010058) (lf 6789194529629104635916) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3375413) (lf 1026915281094344748))) (node (node (node (lf 4630585349) (lf 9371981917422762115126) (lf 4630585349) (lf 4630585349)) (node (lf 11745452199) (lf 1130512369932877872) (lf 11745452199) (lf 11745452199)) (node (lf 131407143526599) (lf 882809985133166624) (lf 131407143526599) (lf 131407143526599)) (lf 3449251)) (node (node (lf 3288473613) (lf 139646433148992) (lf 3288473613) (lf 3288473613)) (node (lf 35737953558581) (lf 6051207670890045292552) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056439) (lf 8781505964177399201848) (lf 2056439) (lf 2056439)) (lf 9060401216)) (node (node (lf 103914386186381) (lf 1144042956669255786) (lf 103914386186381) (lf 103914386186381)) (node (lf 11806208975238511067168) (lf 8781532959386884407304) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 3293449) (lf 8486313007608072929308)) (node (node (lf 11879620745) (lf 137998776385558) (lf 11879620745) (lf 11879620745)) (node (lf 7449862223) (lf 891789699013197836) (lf 7449862223) (lf 7449862223)) (lf 3522875) (lf 98960878862388))) (node (node (node (lf 73735) (lf 1035930175722291258) (lf 73735) (lf 73735)) (node (lf 3691421747) (lf 1130512370872401982) (lf 3691421747) (lf 3691421747)) (node (lf 1621361843598295112) (lf 7453250308979743342630) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 85770967351324)) (node (node (lf 1220629) (lf 139646433067080) (lf 1220629) (lf 1220629)) (node (lf 1414162721943142426) (lf 882780298318970888) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 8523800679) (lf 7453376426261984362564) (lf 8523800679) (lf 8523800679)) (lf 139647037456448)) (node (node (lf 10625612834976808796176) (lf 1130507969201946632) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 46734412161093) (lf 7453151215494289850380) (lf 46734412161093) (lf 46734412161093)) (lf 3277079) (lf 981870488727535644)) (node (node (lf 90067113590792198824411146) (lf 137999715434528) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1794139) (lf 828743702276407316) (lf 1794139) (lf 1794139)) (lf 3244363) (lf 1144013269854912564))) (node (node (node (lf 106507) (lf 1053944575440011322) (lf 106507) (lf 106507)) (node (lf 1387139475112869908) (lf 1103512763877933126) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1941733) (lf 909818391173873702) (lf 1941733) (lf 1941733)) (lf 98965375254580)) (node (node (lf 1237141) (lf 119854821228620) (lf 1237141) (lf 1237141)) (node (lf 12685058205) (lf 7305658325498614562824) (lf 12685058205) (lf 12685058205)) (lf 2056379) (lf 9060679764)) (node (node (lf 15235113123) (lf 1130500272888872972) (lf 15235113123) (lf 15235113123)) (node (lf 13356253318) (lf 765688905285763084) (lf 13356253318) (lf 13356253318)) (lf 3227943) (lf 94562832351276)) (node (node (lf 26941055082509) (lf 1103490771363348516) (lf 26941055082509) (lf 26941055082509)) (node (lf 7181492323) (lf 7453313350578433622038) (lf 7181492323) (lf 7181492323)) (lf 3277151) (lf 8043618185729653817398))))) (node (node (node (node (node (lf 548869) (lf 9371783759039157452854) (lf 548869) (lf 548869)) (node (lf 97318390292645) (lf 1130496976098770982) (lf 97318390292645) (lf 97318390292645)) (node (lf 15772475619) (lf 7453340372176197894166) (lf 15772475619) (lf 15772475619)) (lf 3391845)) (node (node (lf 1269899) (lf 5771952192) (lf 1269899) (lf 1269899)) (node (lf 103915996995733) (lf 1130534361910591562) (lf 103915996995733) (lf 103915996995733)) (node (lf 61030076833871) (lf 7453277332776530870314) (lf 61030076833871) (lf 61030076833871)) (lf 1053941278180196404)) (node (node (lf 1515669) (lf 128650914381900) (lf 1515669) (lf 1515669)) (node (lf 35738356244527) (lf 6789167505832317108232) (lf 35738356244527) (lf 35738356244527)) (lf 1941693) (lf 9060679766)) (node (node (lf 15369281699) (lf 1130514566540247052) (lf 15369281699) (lf 15369281699)) (node (lf 40136939708425) (lf 7010501415318493364236) (lf 40136939708425) (lf 40136939708425)) (lf 3195179) (lf 1035922479140831276))) (node (node (node (lf 1204363) (lf 1144014369366638646) (lf 1204363) (lf 1204363)) (node (lf 7449485359) (lf 1103489672254357546) (lf 7449485359) (lf 7449485359)) (node (lf 9003074083391570215076) (lf 828747000140202010) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3309935)) (node (node (lf 385041) (lf 119852807913536) (lf 385041) (lf 385041)) (node (lf 105015777091735) (lf 7231754255613330292744) (lf 105015777091735) (lf 105015777091735)) (node (lf 974931) (lf 8781541985277836836906) (lf 974931) (lf 974931)) (lf 102262634921995)) (node (node (lf 8043618171440365453450) (lf 8634112174264247173210) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139650796011694) (lf 7453313342881852227592) (lf 139650796011694) (lf 139650796011694)) (lf 3195139) (lf 126453166309478)) (node (node (lf 12282355879) (lf 137998775877654) (lf 12282355879) (lf 12282355879)) (node (lf 128657491845258) (lf 828739303558807564) (lf 128657491845258) (lf 128657491845258)) (lf 3522869) (lf 819754092523339828))) (node (node (node (lf 9463472261) (lf 102260219052090) (lf 9463472261) (lf 9463472261)) (node (lf 16040583343) (lf 1130534360165761072) (lf 16040583343) (lf 16040583343)) (node (lf 135805189808295) (lf 6789167521225479897124) (lf 135805189808295) (lf 135805189808295)) (lf 3219847)) (node (node (lf 1543675923) (lf 1053967664244621376) (lf 1543675923) (lf 1543675923)) (node (lf 1405189058262908980) (lf 7231799291609604079624) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 2056371) (lf 8781532985775163473976) (lf 2056371) (lf 2056371)) (lf 125353386082368)) (node (node (lf 103364630315148) (lf 1130488177992351752) (lf 103364630315148) (lf 103364630315148)) (node (lf 13356277955) (lf 5534689831825006821388) (lf 13356277955) (lf 13356277955)) (lf 3162383) (lf 837755300651417628)) (node (node (lf 96768164659336) (lf 1130494776270176282) (lf 96768164659336) (lf 96768164659336)) (node (lf 14698569923) (lf 7305604288900155785236) (lf 14698569923) (lf 14698569923)) (lf 3440961) (lf 1026919677798383668))) (node (node (node (lf 1237127) (lf 102262635151418) (lf 1237127) (lf 1237127)) (node (lf 12282405043) (lf 1103490773510832196) (lf 12282405043) (lf 12282405043)) (node (lf 1630361895557480490) (lf 7305739406784581795878) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 94567060209708)) (node (node (lf 10537312389) (lf 1144034160575987784) (lf 10537312389) (lf 10537312389)) (node (lf 105015911276699) (lf 6272631650169745866760) (lf 105015911276699) (lf 105015911276699)) (node (lf 7986667575) (lf 1071964470836445252) (lf 7986667575) (lf 7986667575)) (lf 126452897726536)) (node (node (lf 1335331) (lf 137997836861448) (lf 1335331) (lf 1335331)) (node (lf 13222035588) (lf 6272568601973985820684) (lf 13222035588) (lf 13222035588)) (lf 3277083) (lf 1144000075715772444)) (node (node (lf 129205167038635) (lf 138001460477984) (lf 129205167038635) (lf 129205167038635)) (node (lf 137453652033738) (lf 6272631657866327261206) (lf 137453652033738) (lf 137453652033738)) (lf 3375445) (lf 981883682867068980)))) (node (node (node (node (lf 548883) (lf 100061330014262) (lf 548883) (lf 548883)) (node (lf 97318390243469) (lf 1130507971215212582) (lf 97318390243469) (lf 97318390243469)) (node (lf 15772442787) (lf 891795196571336726) (lf 15772442787) (lf 15772442787)) (lf 3539301)) (node (node (lf 42333143932933) (lf 128649974579264) (lf 42333143932933) (lf 42333143932933)) (node (lf 9002839869819446395028) (lf 134706147213416) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 13503584176538181550126) (lf 828755796233224234) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 100064618348598)) (node (node (lf 50029725442067) (lf 1035953265466703956) (lf 50029725442067) (lf 50029725442067)) (node (lf 69823350956063) (lf 765686709752250376) (lf 69823350956063) (lf 69823350956063)) (lf 8523735103) (lf 1035947770123173978)) (node (node (lf 12148056197) (lf 1130485979774369812) (lf 12148056197) (lf 12148056197)) (node (lf 1477237857281687560) (lf 7305658327697637818380) (lf 1477237857281687560) (lf 1477237857281687560)) (lf 3375405) (lf 94566053642284))) (node (node (node (lf 1597587) (lf 8634058111277509328950) (lf 1597587) (lf 1597587)) (node (lf 4228243495) (lf 138000118562858) (lf 4228243495) (lf 4228243495)) (node (lf 61029942616103) (lf 828753594659684384) (lf 61029942616103) (lf 61029942616103)) (lf 3391859)) (node (node (lf 647215) (lf 8053751872) (lf 647215) (lf 647215)) (node (lf 7010591510958326464662) (lf 8781280757807751200776) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 679987) (lf 855780693203468336) (lf 679987) (lf 679987)) (lf 9060286528)) (node (node (lf 18143888236557) (lf 9371999951612480929882) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362592313) (lf 7305766411889671651336) (lf 4362592313) (lf 4362592313)) (lf 3318163) (lf 128650914381835)) (node (node (lf 11879637157) (lf 1130500273559961622) (lf 11879637157) (lf 11879637157)) (node (lf 1495237412451287052) (lf 7453340366678639755276) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3178809) (lf 819754093999734836))) (node (node (node (lf 11074117765) (lf 1035930175722225722) (lf 11074117765) (lf 11074117765)) (node (lf 1369121227842879504) (lf 1103490772705525816) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1108012517094375590) (lf 7453250307880231714852) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 9060384779)) (node (node (lf 14161191059) (lf 126451891093568) (lf 14161191059) (lf 14161191059)) (node (lf 1515701) (lf 8781325793804024987656) (lf 1515701) (lf 1515701)) (node (lf 9224480056518695862450) (lf 909828286778523704) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 126453166161984)) (node (node (lf 6375612447) (lf 1103473177297993736) (lf 6375612447) (lf 6375612447)) (node (lf 13624729795) (lf 6124985642184786214924) (lf 13624729795) (lf 13624729795)) (lf 3293455) (lf 85769960554524)) (node (node (lf 1400875) (lf 1130507970409906202) (lf 1400875) (lf 1400875)) (node (lf 186922681647124) (lf 882786895388737556) (lf 186922681647124) (lf 186922681647124)) (lf 3293511) (lf 1144013269854847028))) (node (node (node (lf 1188959098322862084) (lf 981886981401952314) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12550856883) (lf 138001863393348) (lf 12550856883) (lf 12550856883)) (node (lf 9224444023324234498218) (lf 8781478932684030279718) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 94566053412875)) (node (node (lf 1237015) (lf 126451891093576) (lf 1237015) (lf 1237015)) (node (lf 9224227824150619963546) (lf 738665112659066888) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139654554501302) (lf 1071965570348154950) (lf 139654554501302) (lf 139654554501302)) (lf 9060384844)) (node (node (lf 6644097059) (lf 1130534357481406472) (lf 6644097059) (lf 6644097059)) (node (lf 15302434948) (lf 675616916899020812) (lf 15302434948) (lf 15302434948)) (lf 3522845) (lf 819749694476828716)) (node (node (lf 8633913991695816810634) (lf 16442523680) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 69825364451415) (lf 7305658333195195957270) (lf 69825364451415) (lf 69825364451415)) (lf 3490133) (lf 9371981916323250487348)))) (node (node (node (node (lf 1138821) (lf 1053942375476887606) (lf 1138821) (lf 1138821)) (node (lf 8707655931444491223180) (lf 1130514568285077542) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57731139018789) (lf 828746997589868570) (lf 57731139018789) (lf 57731139018789)) (lf 3457383)) (node (node (lf 81000833945388945089052676) (lf 5771984960) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34638441930791) (lf 5682227753418909384712) (lf 34638441930791) (lf 34638441930791)) (node (lf 17114718439) (lf 7305766430581369323562) (lf 17114718439) (lf 17114718439)) (lf 102263641604154)) (node (node (lf 85232590831888008332066826) (lf 139646433427540) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 96114251527134608588390430) (lf 7231916385199915925512) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 140204511772910) (lf 119856096542810)) (node (node (lf 8412526040113556504708) (lf 1130500273425743892) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829174300739) (lf 7010528436916257636364) (lf 58829174300739) (lf 58829174300739)) (lf 3211569) (lf 8486484153190006341676))) (node (node (node (lf 872488965) (lf 9371972910223507357750) (lf 872488965) (lf 872488965)) (node (lf 11879702695) (lf 1130504673351368752) (lf 11879702695) (lf 11879702695)) (node (lf 108203214782563847118798886) (lf 882802288551657504) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3252619)) (node (node (lf 11678072966) (lf 126450683002944) (lf 11678072966) (lf 11678072966)) (node (lf 9076653869361651826838) (lf 7305577260705321746440) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2007267) (lf 7453340390867895566392) (lf 2007267) (lf 2007267)) (lf 9060384832)) (node (node (lf 1279039888305586188) (lf 1144039658134372452) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 35737953509409) (lf 7453367386077380771848) (lf 35737953509409) (lf 35737953509409)) (lf 3211529) (lf 139647305891960)) (node (node (lf 11879637129) (lf 1103489670912180246) (lf 11879637129) (lf 11879637129)) (node (lf 7449731147) (lf 882782499758440460) (lf 7449731147) (lf 7449731147)) (lf 3440955) (lf 819754096281436212))) (node (node (node (lf 13221798021) (lf 102260219117626) (lf 13221798021) (lf 13221798021)) (node (lf 1450159) (lf 134702523285560) (lf 1450159) (lf 1450159)) (node (lf 57731273498697) (lf 6789167522324991524902) (lf 57731273498697) (lf 57731273498697)) (lf 837755301926486044)) (node (node (lf 12013756563) (lf 139646433427520) (lf 12013756563) (lf 12013756563)) (node (lf 1414164371814629418) (lf 7010456377123196321800) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 8121147495) (lf 882809987549134910) (lf 8121147495) (lf 8121147495)) (lf 9060679744)) (node (node (lf 4228112407) (lf 1103478674856214536) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 7010429357724455305228) (lf 15235375299) (lf 15235375299)) (lf 3162391) (lf 85769960718364)) (node (node (lf 58827831877675) (lf 137999044821018) (lf 58827831877675) (lf 58827831877675)) (node (lf 65427317907527) (lf 6789167512429386874900) (lf 65427317907527) (lf 65427317907527)) (lf 3490121) (lf 1026919677798449204))) (node (node (node (lf 1188989885118226438) (lf 8634112156672061128762) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 31339638579237) (lf 134703462727750) (lf 31339638579237) (lf 31339638579237)) (node (lf 1941739) (lf 882796792738512934) (lf 1941739) (lf 1941739)) (lf 98965106720820)) (node (node (lf 12282159251) (lf 126450682986572) (lf 12282159251) (lf 12282159251)) (node (lf 12685107373) (lf 6789149491433807593480) (lf 12685107373) (lf 12685107373)) (lf 2089211) (lf 8053686283)) (node (node (lf 15235063971) (lf 137998104789004) (lf 15235063971) (lf 15235063971)) (node (lf 98530627489893313900199942) (lf 7231817308207136849932) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3277089) (lf 837764092986343468)) (node (node (lf 26941055131685) (lf 1130504672546062372) (lf 26941055131685) (lf 26941055131685)) (node (lf 1859683) (lf 7010528442413815775254) (lf 1859683) (lf 1859683)) (lf 3473755) (lf 837769591349788726)))) (node (node (node (node (lf 1138823) (lf 100063611781174) (lf 1138823) (lf 1138823)) (node (lf 1433647) (lf 1130534359494672422) (lf 1433647) (lf 1433647)) (node (lf 1603336999258325028) (lf 6789149501329412243482) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457387)) (node (node (lf 85771370446980) (lf 128649974612032) (lf 85771370446980) (lf 85771370446980)) (node (lf 34638307581975) (lf 6272523563778688778248) (lf 34638307581975) (lf 34638307581975)) (node (lf 1144045712696983726) (lf 7453367404769078444074) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 1035930178205564986)) (node (node (lf 120409073868947) (lf 1144040757645852758) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200551833775) (lf 8781442887394336833544) (lf 140200551833775) (lf 140200551833775)) (lf 1040505) (lf 125353386246244)) (node (node (lf 10847144912192639614982) (lf 134700107366420) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99740291233317385788735498) (lf 7010555458514021908492) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3391797) (lf 1035922480349102124))) (node (node (node (lf 1409392645) (lf 1053942376416755766) (lf 1409392645) (lf 1409392645)) (node (lf 12819226795) (lf 1130514568956166192) (lf 12819226795) (lf 12819226795)) (node (lf 127008828350631) (lf 891820483057057824) (lf 127008828350631) (lf 127008828350631)) (lf 3473785)) (node (node (lf 2214731785) (lf 1053962166686400576) (lf 2214731785) (lf 2214731785)) (node (lf 66524279136309) (lf 6124994647185017716744) (lf 66524279136309) (lf 66524279136309)) (node (lf 2023651) (lf 7305793459875714990136) (lf 2023651) (lf 2023651)) (lf 9328836672)) (node (node (lf 103914386137229) (lf 1103458883646619656) (lf 103914386137229) (lf 103914386137229)) (node (lf 1597507) (lf 7453376393276635529224) (lf 1597507) (lf 1597507)) (lf 3326217) (lf 810733702887145500)) (node (node (lf 12416491657) (lf 134700241584150) (lf 12416491657) (lf 12416491657)) (node (lf 1728595) (lf 909804097522712588) (lf 1728595) (lf 1728595)) (lf 3244351) (lf 98961147297844))) (node (node (node (lf 188423) (lf 102262635036730) (lf 188423) (lf 188423)) (node (lf 3959857203) (lf 1130514569895690302) (lf 3959857203) (lf 3959857203)) (node (lf 1925227) (lf 8781415882289246978086) (lf 1925227) (lf 1925227)) (lf 85769960259595)) (node (node (lf 46732801187861) (lf 8053751880) (lf 46732801187861) (lf 46732801187861)) (node (lf 105016045559987) (lf 891787497707929608) (lf 105016045559987) (lf 105016045559987)) (node (lf 8523800663) (lf 891820484667686980) (lf 8523800663) (lf 8523800663)) (lf 139646432968715)) (node (node (lf 1297054836638056464) (lf 1103489669972656136) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 55530505183301) (lf 666609716973174796) (lf 55530505183301) (lf 55530505183301)) (lf 3293463) (lf 8486529180390187106332)) (node (node (lf 90068884478223274941366282) (lf 137999849668640) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 52232909840411) (lf 7305793440084505690132) (lf 52232909840411) (lf 52232909840411)) (lf 3342667) (lf 98961684267060))) (node (node (node (lf 221195) (lf 9371999934020294885434) (lf 221195) (lf 221195)) (node (lf 1387137825643986964) (lf 1130534361642156102) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1941677) (lf 8781559997477323096102) (lf 1941677) (lf 1941677)) (lf 98965375320116)) (node (node (lf 12416376969) (lf 1035953265466703948) (lf 12416376969) (lf 12416376969)) (node (lf 12684992669) (lf 7453232278088559411208) (lf 12684992669) (lf 12684992669)) (lf 2056429) (lf 8053751819)) (node (node (lf 8338730055520019054755) (lf 1103483073171226636) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 126457193447558) (lf 828739301008474124) (lf 126457193447558) (lf 126457193447558)) (lf 3260711) (lf 94563100786732)) (node (node (lf 1351106279510458404) (lf 1130514568150859812) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 15504023779) (lf 828744801116946454) (lf 15504023779) (lf 15504023779)) (lf 3318163) (lf 8412553067204515938358))))) (node (node (node (node (node (lf 286731) (lf 100060390490166) (lf 286731) (lf 286731)) (node (lf 97318390292621) (lf 1130500274633703462) (lf 97318390292621) (lf 97318390292621)) (node (lf 15504007363) (lf 855766399552307222) (lf 15504007363) (lf 15504007363)) (lf 3424613)) (node (node (lf 1400971) (lf 119852807815232) (lf 1400971) (lf 1400971)) (node (lf 103915996881045) (lf 16442523742) (lf 103915996881045) (lf 103915996881045)) (node (lf 69826438324303) (lf 7010591503803715354666) (lf 69826438324303) (lf 69826438324303)) (lf 98965107179572)) (node (node (lf 1515657) (lf 139646433427532) (lf 1515657) (lf 1515657)) (node (lf 35738356244511) (lf 7010528434717234380808) (lf 35738356244511) (lf 35738356244511)) (lf 137455329968316) (lf 8053768203)) (node (node (lf 125905692565667) (lf 137998105296908) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259986953) (lf 7453223273088327909388) (lf 57729259986953) (lf 57729259986953)) (lf 3244331) (lf 1053936877918748716))) (node (node (node (lf 1335435) (lf 1035927976699150390) (lf 1335435) (lf 1335435)) (node (lf 3154468903) (lf 1103490771766001706) (lf 3154468903) (lf 3154468903)) (node (lf 1099008066820014244) (lf 828747000811290650) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3342703)) (node (node (lf 647185) (lf 125351037141056) (lf 647185) (lf 647185)) (node (lf 135802505339063) (lf 7305541231908302716936) (lf 135802505339063) (lf 135802505339063)) (node (lf 974899) (lf 7305739412282139934768) (lf 974899) (lf 974899)) (lf 102263910498362)) (node (node (lf 981886983751221386) (lf 1035947769116541018) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1144019321196298414) (lf 828737105206640648) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 3252619) (lf 1144040758250029158)) (node (node (lf 15503581351) (lf 1130493676490096662) (lf 15503581351) (lf 15503581351)) (node (lf 1053962173196812426) (lf 828739304229896204) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 3359031) (lf 819754093060210740))) (node (node (node (lf 11074084997) (lf 102260353269818) (lf 11074084997) (lf 11074084997)) (node (lf 1450033) (lf 1130507972423172152) (lf 1450033) (lf 1450033)) (node (lf 1108016365720846534) (lf 7010528450110397169700) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3416479)) (node (node (lf 1812111379) (lf 125352379449408) (lf 1812111379) (lf 1812111379)) (node (lf 12416639157) (lf 7305586267904576503816) (lf 12416639157) (lf 12416639157)) (node (lf 1859795) (lf 7453376419664914595896) (lf 1859795) (lf 1859795)) (lf 125351036977163)) (node (node (lf 2214846491) (lf 134699301470216) (lf 2214846491) (lf 2214846491)) (node (lf 13624713411) (lf 5682263784414951669772) (lf 13624713411) (lf 13624713411)) (lf 3211535) (lf 85767678853148)) (node (node (lf 101166211170440) (lf 1130496975293464602) (lf 101166211170440) (lf 101166211170440)) (node (lf 14698569875) (lf 7453178241490100633620) (lf 14698569875) (lf 14698569875)) (lf 3547567) (lf 1035926877187342388))) (node (node (node (lf 1368199) (lf 1144016568389910586) (lf 1368199) (lf 1368199)) (node (lf 12550840499) (lf 1103492972534120516) (lf 12550840499) (lf 12550840499)) (node (lf 131407411962059) (lf 7453313359374526644262) (lf 131407411962059) (lf 131407411962059)) (lf 94567328645164)) (node (node (lf 12147990677) (lf 125352379449416) (lf 12147990677) (lf 12147990677)) (node (lf 105015911211163) (lf 6493992579054663139336) (lf 105015911211163) (lf 105015911211163)) (node (lf 17114783975) (lf 1071964470836527172) (lf 17114783975) (lf 17114783975)) (lf 9060679752)) (node (node (lf 2617548835) (lf 134699302060040) (lf 2617548835) (lf 2617548835)) (node (lf 125357547602052) (lf 6493929530858903093260) (lf 125357547602052) (lf 125357547602052)) (lf 3293467) (lf 810742495222071340)) (node (node (lf 129204361715875) (lf 134703328296992) (lf 129204361715875) (lf 129204361715875)) (node (lf 137453652033690) (lf 6493992586751244533782) (lf 137453652033690) (lf 137453652033690)) (lf 3391829) (lf 1026919679140855860)))) (node (node (node (node (lf 548899) (lf 981884780365217846) (lf 548899) (lf 548899)) (node (lf 130304007577741) (lf 1103489671985922086) (lf 130304007577741) (lf 130304007577741)) (node (lf 8634112179769926238370) (lf 8781541974282720559126) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3359079)) (node (node (lf 42334217674757) (lf 8053653568) (lf 42334217674757) (lf 42334217674757)) (node (lf 9002857884217955877012) (lf 138004682096744) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16040943847) (lf 828755796904312874) (lf 16040943847) (lf 16040943847)) (lf 100059853537291)) (node (node (lf 50031738724379) (lf 125352379449428) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823216705591) (lf 8781415865796572561416) (lf 69823216705591) (lf 69823216705591)) (lf 8523604031) (lf 1035947770391609434)) (node (node (lf 15369412773) (lf 137998641659924) (lf 15369412773) (lf 15369412773)) (node (lf 1663051) (lf 7453232280287582666764) (lf 1663051) (lf 1663051)) (lf 3457325) (lf 94566053675052))) (node (node (node (lf 1597603) (lf 981884782378696758) (lf 1597603) (lf 1597603)) (node (lf 7449468967) (lf 134701583761450) (lf 7449468967) (lf 7449468967)) (node (lf 57731273252903) (lf 792726996127137824) (lf 57731273252903) (lf 57731273252903)) (lf 3424627)) (node (node (lf 81605370723245044590002182) (lf 139646433132608) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 9076653869361651925158) (lf 5682263782215928414216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1666396739890462770) (lf 7305793455477668479024) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 9328721984)) (node (node (lf 15944730714125) (lf 1144034160576233562) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356162593) (lf 7453340364479616499720) (lf 35738356162593) (lf 35738356162593)) (lf 3514795) (lf 128652189565034)) (node (node (lf 12416508069) (lf 1103483073842315286) (lf 12416508069) (lf 12416508069)) (node (lf 182524098150412) (lf 855760901994168332) (lf 182524098150412) (lf 182524098150412)) (lf 3309881) (lf 8043600170231632674868))) (node (node (node (lf 13221601413) (lf 1053944574500143162) (lf 13221601413) (lf 13221601413)) (node (lf 1369129474381430800) (lf 1130514569493037112) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1108016365720617126) (lf 7010555471708161441828) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 126452897726475)) (node (node (lf 10403111059) (lf 1144040757645852736) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 693629111553441800) (lf 1531963) (lf 1531963)) (node (lf 2007269) (lf 101162049847352) (lf 2007269) (lf 2007269)) (lf 128649974513671)) (node (node (lf 2080595991) (lf 1130494775062216712) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 6272559594774731063308) (lf 14161600707) (lf 14161600707)) (lf 3326223) (lf 1144000075715313692)) (node (node (lf 32438747504683) (lf 1130511268944838682) (lf 32438747504683) (lf 32438747504683)) (node (lf 1531270608053633044) (lf 891794094777696276) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3342663) (lf 98961147363380))) (node (node (node (lf 9740205138888510980100) (lf 9371927876426256826426) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282388627) (lf 134703328591940) (lf 12282388627) (lf 12282388627)) (node (lf 9224444023324234301610) (lf 7305766428382346068006) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 94567329103916)) (node (node (lf 10256632915856606773254) (lf 1144040757645852744) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9224218816401005428890) (lf 8781388844198808289288) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8121147449) (lf 1071967769371410506) (lf 8121147449) (lf 8121147449)) (lf 125353386082380)) (node (node (lf 11208532131) (lf 1103463281961631756) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 6272586616372495335436) (lf 1630279) (lf 1630279)) (lf 3178785) (lf 8633895976193365557292)) (node (node (lf 8633913990596238000266) (lf 138004682096672) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12913148743045081579550) (lf 7453232285785140805654) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3539285) (lf 1053941276905127988)))) (node (node (node (node (lf 1204357) (lf 100063611715638) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488486540) (lf 137999850127398) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1603338648727339076) (lf 882790193923620890) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3342697)) (node (node (lf 81000834017446539126980612) (lf 119852807848000) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34638441930775) (lf 630578716770140168) (lf 34638441930775) (lf 34638441930775)) (node (lf 16040911023) (lf 7453340383171314171946) (lf 16040911023) (lf 16040911023)) (lf 102263910039610)) (node (node (lf 85232590957989897477251082) (lf 119854821228630) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015911309487) (lf 7305703361494888349704) (lf 105015911309487) (lf 105015911309487)) (lf 1148555360443678910) (lf 1144034161180262490)) (node (node (lf 1368103) (lf 1130507970007253012) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 7305676342096147333132) (lf 58829979639883) (lf 58829979639883)) (lf 3244337) (lf 981879284820557868))) (node (node (node (lf 1409359877) (lf 8634112154473037873206) (lf 1409359877) (lf 1409359877)) (node (lf 12819243183) (lf 1130507971886301232) (lf 12819243183) (lf 12819243183)) (node (lf 108203214755541699262988326) (lf 855785088431357984) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3375481)) (node (node (lf 1140957193) (lf 128649974693952) (lf 1140957193) (lf 1140957193)) (node (lf 9076653868811560468630) (lf 666607518621007880) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2007251) (lf 855785090578890808) (lf 2007251) (lf 2007251)) (lf 5637668875)) (node (node (lf 86322065875085) (lf 1053968764695822438) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362543137) (lf 882780300064096264) (lf 4362543137) (lf 4362543137)) (lf 3227913) (lf 8486276978811053899804)) (node (node (lf 12416508041) (lf 1130512368188047382) (lf 12416508041) (lf 12416508041)) (node (lf 6375989319) (lf 8781532961585907662860) (lf 6375989319) (lf 6375989319)) (lf 3473723) (lf 9371765743541136310324))) (node (node (node (lf 7231862348606289805445) (lf 102260353335354) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1450157) (lf 1103489673596534846) (lf 1450157) (lf 1450157)) (node (lf 66527500755017) (lf 7010528451209908797478) (lf 66527500755017) (lf 66527500755017)) (lf 85771235622940)) (node (node (lf 14161240211) (lf 126450682921032) (lf 14161240211) (lf 14161240211)) (node (lf 1414164371814629402) (lf 7305604282303086018568) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 8121147479) (lf 891817186803892286) (lf 8121147479) (lf 8121147479)) (lf 8053587979)) (node (node (lf 6375596055) (lf 1130500272620437512) (lf 6375596055) (lf 6375596055)) (node (lf 8338874188302428700867) (lf 7231790286609372577804) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 3211543) (lf 85769960734748)) (node (node (lf 58827831894059) (lf 137999044902938) (lf 58827831894059) (lf 58827831894059)) (node (lf 52232641372183) (lf 7305676346494193844244) (lf 52232641372183) (lf 52232641372183)) (lf 3162443) (lf 1035926877187407924))) (node (node (node (lf 1122437) (lf 1035930176930496570) (lf 1122437) (lf 1122437)) (node (lf 31339638464533) (lf 138001997611078) (lf 31339638464533) (lf 31339638464533)) (node (lf 15906726117) (lf 7453376409769309945894) (lf 15906726117) (lf 15906726117)) (lf 98965106786356)) (node (node (lf 100065692762246) (lf 8053751884) (lf 100065692762246) (lf 100065692762246)) (node (lf 12685107357) (lf 7010510420318724866056) (lf 12685107357) (lf 12685107357)) (lf 2056427) (lf 9329115212)) (node (node (lf 11476983971) (lf 1130494775330652172) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 7305604284502109274124) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3162407) (lf 8043618180232095678508)) (node (node (lf 26941055131661) (lf 1130507971080994852) (lf 26941055131661) (lf 26941055131661)) (node (lf 6913040483) (lf 7305676347593705472022) (lf 6913040483) (lf 6913040483)) (lf 3490139) (lf 837769591886659638)))) (node (node (node (node (lf 1204359) (lf 100063611813942) (lf 1204359) (lf 1204359)) (node (lf 3288719403) (lf 1130500274902138922) (lf 3288719403) (lf 3288719403)) (node (lf 1603338648727093284) (lf 7010528444612839030810) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3539307)) (node (node (lf 94567463469188) (lf 8053686336) (lf 94567463469188) (lf 94567463469188)) (node (lf 93696104730989123407855654) (lf 6493884492663606050824) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1958065) (lf 882798992432857130) (lf 1958065) (lf 1958065)) (lf 1053944576446644282)) (node (node (lf 837755303000948874) (lf 128650914381910) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 105015844192430) (lf 7010591485112017682440) (lf 105015844192430) (lf 105015844192430)) (lf 1040449) (lf 125352379449355)) (node (node (lf 10847144912193109417990) (lf 137998642249748) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 129207314768067) (lf 7010591487311040937996) (lf 129207314768067) (lf 129207314768067)) (lf 3424565) (lf 1053936878858616876))) (node (node (node (lf 2483134469) (lf 9371999931821271629878) (lf 2483134469) (lf 2483134469)) (node (lf 16040452267) (lf 138000521216048) (lf 16040452267) (lf 16040452267)) (node (lf 135805726941383) (lf 107759119400992) (lf 135805726941383) (lf 135805726941383)) (lf 3506553)) (node (node (lf 3288473609) (lf 119854821228608) (lf 3288473609) (lf 3288473609)) (node (lf 66524816023607) (lf 6272568599774962565128) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023635) (lf 7453367412465659838520) (lf 2023635) (lf 2023635)) (lf 119855827861568)) (node (node (lf 86321998758028) (lf 1103463281693196296) (lf 86321998758028) (lf 86321998758028)) (node (lf 4765294659) (lf 8781541966586139164680) (lf 4765294659) (lf 4765294659)) (lf 3178765) (lf 819740898383806492)) (node (node (lf 12416589961) (lf 1130534358420930582) (lf 12416589961) (lf 12416589961)) (node (lf 5839167571) (lf 6272586620770541846548) (lf 5839167571) (lf 5839167571)) (lf 3277119) (lf 98961684168756))) (node (node (node (lf 319495) (lf 102262635069498) (lf 319495) (lf 319495)) (node (lf 3959873587) (lf 138001460740158) (lf 3959873587) (lf 3959873587)) (node (lf 61030076604459) (lf 6789194543922755797030) (lf 61030076604459) (lf 61030076604459)) (lf 85771236081692)) (node (node (lf 10182836931262867980292) (lf 139646433132616) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105016045559979) (lf 909801896485847048) (lf 105016045559979) (lf 105016045559979)) (node (lf 8523800631) (lf 891820485338775620) (lf 8523800631) (lf 8523800631)) (lf 139647305891904)) (node (node (lf 10625612834976808796176) (lf 1103490769484300296) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 55531042054213) (lf 666609717644263436) (lf 55531042054213) (lf 55531042054213)) (lf 3326231) (lf 1026906485001322524)) (node (node (lf 90068884532267569981440010) (lf 138000118136864) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1558297154224275530) (lf 882786897804951572) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3391821) (lf 98964100186164))) (node (node (node (lf 352267) (lf 1144016568390189114) (lf 352267) (lf 352267)) (node (lf 1387139475112755220) (lf 138002266046538) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 15906676909) (lf 6789194546121779052586) (lf 15906676909) (lf 15906676909)) (lf 98965375336500)) (node (node (lf 1237129) (lf 125352379449420) (lf 1237129) (lf 1237129)) (node (lf 851282596235411612) (lf 747672311913824264) (lf 851282596235411612) (lf 851282596235411612)) (lf 2056381) (lf 9329115220)) (node (node (lf 1351717) (lf 1130507969470382092) (lf 1351717) (lf 1351717)) (node (lf 15436669062) (lf 882782497342226444) (lf 15436669062) (lf 15436669062)) (lf 3309863) (lf 94563637657644)) (node (node (lf 1351106279510458380) (lf 137999715909668) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 15772459235) (lf 828744801788035094) (lf 15772459235) (lf 15772459235)) (lf 3342687) (lf 8486340043499488362550))))))
set_option maxRecDepth 524288 in
private def p22839 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13dc6f884f509ee20fc18488148b2b165427a84f70a3e095c3d0459589ee095c3c345358c6a15ec69f40df81be14d22a8c30b100114d668484f709f6147c427429b83be161c2c286350c8a15ec2ca82639a7e0c2c12740df9bce037a091c25d04f1037e06f8ded0aa2048c51b8263037227dc28f8df284c737b406f89cd0aa2147c6f7412381be37b44e68d3d136607cc2a98a23039e098c2d886490b3607d40fb897f1bd2265c062812304ba09e415c8def066a279206fcded04c616d431d85a90b6219242cd81f30526097c6fe8d3d1ab626cc2a98a23039e037c5068d7d148e0a6c29a4d7d835e06cc4fb81f5146d037e1498d5b03e6154c511807f1a7a26cc14c8a4701be07d451b81bf12b634f44d9808509f213dc27d8127003e00b44f281491afa02d41d3823914ba0ed45314553810a13dc27d8dfa81bf291c04281f309ee13ec4fb8279037a06e44ad8a3701be25fc0fb8a2302e207ba06fc0bf1bd634f44d98de9132e03146e78de301bd14d669e82931ab626cc02e808503e613dc27d8a0d053e37fc4fb81b102de06b44ad81ef146e37ac51180bf03ee01b44bf85351bd219144cb8553018a037c15d82bd11a137fe69984c509fe12cc15c817f05120a4c6ad84f70196265c13b87c9057e1fba6fec2931bda13d427d8321139937ee0f78df9805634ca131cded04c537de1c4803b00e137d622988d09be712cc26184fd09ee108c40a82c70f9206044624df1861e0c0c4694ded8aa20c246f64def9a7a131425d84f7056220526f6c55109ee1474468455189ea13dc46982d98a4224ea131c2d705b2098c12f825d039e048e0918de70aa115560fa89c28aa327344ad8ded12fe34f44d989e5029237a44cb805d01de15542ad86430c4615442be80df1a7e010450681b113ed37b60fc81f713ee06ec51b41239bce27344f280bd1bd6016c03685330a6a190c32285770aa634fc50680df12fe07e40fb89f7035a28da06fc08509f213ec6f4899701be04a40914de9810a13e427d8de89bd7021427c84fb006a00dc4bf89971bd3032c09b81249bcf355c6f2c245046e359a6f1c5530c8a14d26f0c9c708be274a683cd071289377e26184bb09ea13dc6eec44d0939376e6978d6694270edc1d98a12854b13d427d82a5064d360e27a84fb1b05371e69782471acd370612e8dc69b070b2419049a39b82360c4d14dd98a421e2a6ebc4f909ee28ac6898a289bab18d42bd4dd38ae6374631a85369b9f017c6dd4a13942a344c5094dcd80ba02bc6c580f29b970f5c50b45238a8a148c2c9824e9b9308941274dc784f234a416b4dc58c9216c26e1c0c1017e25226dec8d10a3a234a2a0cdbd0a8137060a4814f138136fe0ee85851b7b364c1264dbb806e01b26dcca15086229ca6dbc6450a81352627c84f7138a274c2188d1313a124b62578d490c05142e285892c9b6b013404d4db383ba15e46d8c6450b0936266c4857a9b5f017c6d24dad815e02543aec5450c8614fa39dc083008a026a39bc7370e7606043ae4dab89fe03e40a04d81876a0ee4539452d8aee15fc291852d0a6617346c04da98a9202ba293c0af0a8a152429185270a66172c6c0cd8100e1369e31a85ca9b4b05ac0cd4da3810613e427b83a49b4310b45214d9f805607c26cec4c30976112269ec0851a79366e05785450a46164c1264d999a2629da6cbc9d11a26274a6cac06d000203ba6c9c6450b29364604480b49b0f361c0574d8f8c6a15626c6c0c1066a34ea6c5c5591b1318d42a44d878a960f2407745998a5a16626c2c14f1b07054c4dd4d81800a0dda2d6c07d00fe271a161c05d04ee0b0c07785ad1aff190c2aa4d7d80ba00e405e8d7b80da02bc69ccd390a65159631185649af313ec27b817703e135de11e83229a1f343c1254d4b9a9615da6bac14f01dd35ce32285609ae3190c2e44d6f8c8a151a6b6cd671ad713ec27a8d69846e0c8a6b3c4fd094535962b7815c9ac7017c19a819902b615dc321856e9ac3056c0578d390add357e27d84f91abb02140914d5b89f613d41904d598a4614cc0364d5789f6355627a83229aa706646a8c55b0c4615f26a7c0ef00da35362aa8d4b8c8614ca6a4c6490c5535060438d409a8f15740b581991a8b14b42bf4d438afe02bc296854c9a7b13ec27c8d3c9a8308f40f64d3f82d6066269ec0cf024d34ee12580af0b2634e632185449a6f13e427b83b7076634d653e8d13150934ce27d84f91a6302140934d2f89f613d412283228b57125428b45318a6216aa694cd290b6134b631c859d8c8e1672695c4d104ca0a2a2d3c6490b4d34a6324859a9a4f0f041e6462f8c5e12ba2b4c5690bd318ec2f44d258bee18042dc4d238bca17ce32485f29a4309ec297c5a30a5e17b41e6459f8c76167a68fc17b047e07aa68ec23d03d1346e11d81ea9a330efc1e54d17802e00b41b2420982e208240f44d15869a0e82689c089069a0e9a688c24d1a1f15dc686c6430b250bbe27d82f505dd342e27d82ee8793188c2ad417585e6099c144417382e605d4266437b80d20dea066c0cd0791342627a84f709f621f21d0c0890741341e4b183dd12c93416268818f084d340e044834707413406034834506f933fe031837c99fb08fc0f64cfb82ee07a267cc6390c0b191c3024cf787260f8267ac25f06060b52679c177047606aa678c3730715) (q (ReplayFast.packedGroup 6 0x54c03e829b017e02dc51e8df313090a966f28a5c8537016c27b84fb010e34e40f88a15004200bc0b2822f1a8610a41be8db8803b387c1d2801d00fa016c53f82a5043a08e41218245047e28fc50b8a5f145a02fc0b581510cc229dc536839705363422536c05b015e350c2a284290c8634042998a6d1bee2a22330c3b11a8610bc54442a5874a29fc00e807d00d613d427d849f147e390c5448a2d0cc205446c28a5f054a0c9c15581c88cc3087c05f84f509ee1274214805b0a6e29dc2218a1702d636946a1857b072e18d42c381de8a6f02fc1d88526874b01f40a98661043a08e41218245074a38bc51b8a0d1c8e29821d2c66101620f740a9807d09f213dc1d2853694d302fc05b897a8a6f090c11c821d00b628f450a80bf092e2a0c7238a731a0229a401d838900e214dc31a85971c69391e05f83b7085e149a71ec0af0a8a190c2c98e358662093a330c3dd09ea13ec3308e1f1c7919861ee801d09ea13dc24e84291c8638d470f849f1c86198405a806700d2377a330ca3d09fe13f427d86609c6b0f740a9807d1bae381471a8a31076e02dc11185269c8713dc27d80871c8307c4010875c8cc3020c4c2821703ee1982713c985042e1dd60fb87749c3f13e427b8e3a8ebb021c05a401d8eba007405982451c82297a00ec4f509f600741918a5e803b13dc27d82d11c8228b4010801d03e11d76087811100fa016c7138e43043a08e4122823f1c3e288c70b8a37016e00d40fb875d0125390e27c84f71c76390a722c0230169390e27a8e2707ba13ec71ec32314b9389e1ee84f909ee13ec1688e3d0042007401180b303e2389a720c2d11c8228b271ec2d11c7a38b4720c087047e02d271fc4291a8538f6168836f07ba13e427b8e39145638ee04483a49c73130c25d84f509ee021c69c823f1bb928ee221849f147538de54583d7137d387e52f897f07ba387a702ca2d12f20f747024e35893e287a719c50b14b938c62a586230bf6288c5168a3307e314441f8454f8a9e02ba712c2d109ea13dc27d8e249a6b2a2c1ee8d349c5738047154d3589f213dc69a4e2f89f213dc52d8a5f1a260f7452e4e2d9bae0f745164e2b944608ac5314e2981be37844ec439d88be0e72700c2291c01389e1d38a2a9c4b117c286887c888713d427b84428a4f0e1c02d85269c47344c53f4d819b0229f41d88a849c4315140574e1f9b4629723bac32f05a21dd270ecde90446288a70dc0af1b36151432185931bfe288c0fa89f69c3305ac6a14d9789f213dc1d983b71b2d148e057832f0a45385e27c84f707660edc52e8d1314b5385670a822f0462283270aca1d045a298a709cdfd1c1536666cc8a7e9c2307cc126433388920dfa189c51105a20ccc1894e0f88be21aa6a1cd430335142e22f850a9c1b117c511462d8c8e18b42574dfd89f213d427d8dfd06060c2c4374e0b89f213d427d880f11820c3c4244de780b6379a704c2d10621381e08281409bcf00e40364a039466379c5014e059b4628aa6acc05b1ab137a6114821f146d110e221849c932300d401b89771bd22642701c05b1bed284e27c84f7142538061188a329443288c14b8a209bff0cbc1274d9594ba0a5c5274d4f80b636242fe857f0332002c0018d4e9b13016c29d855d1b2934de1dd8d36833f36240cf4dfd89f213d427d883106121fea6fdc6230b7d35666ac85449afb28dc14e89ac8ac703240a7807f05a20a740898d7d1b1e158a2a8c551109d35be00880af1ade14922c5c5fd0b15379e0b88de69beb08cc50245cf8b82173a6f9c08309ee13ec10381ec8acf17f42b34d2d9a5a048a3aec75d015d37c62a380ae9bdf287c1688a369bdb021c69c4de789ee13ec043820503dd378e6e9815a9b6737442a14d7d819203ba6bcc07f03b5356e69980cb028934e627b84fb1a7116ce32385b29a7305dc11d81f08a5717f42954d0d815e34e403747a18a9a02ba3b7c9cd1a7a26ca2f3c6470bcd16c612e827a8b53097416b40df81be16546f385a91a7a16c44d989e50292017451b8d7d09f213ec093802b003e00b43d0876f0169272e1d38a5c8edf28dc511821f00fe03046be84f909ee0e9c52e876f048628340b58dbe8edf28dc511821f00fe03043b78a628f4334f44d981490182017427c84f709f607c410e823f074a298c52e80810edf0ed46cd45b19a7a16c43b787a08ef308fc251476f9afa13fc26284bb09fa0adc15881a51af206bc10987788b6335f427f84c5097613f43bc8551056e0ac40d28d790edd154627b84fb0aa116a66f384f709f627342d889cb0aa316a42a88d089397379c4e685b10f41160e2c18d0d04951e8627b84fb1bc516c62d885951392379c4e6822301be13d427b8293034a27143d0823f13b2270419788d30a2227523bcc4f509ee13ec3bc47a180be271c2d6816b1b6634fa2d8cde70b2a037c6ad89cd1afa13d427b84fb1af216c40d489cb0ef31de43d083090f0d272e4e489cd09fe13f427b8213035e062c4e589d7065223146fa88ca8b6327244e684ff09fa13dc27d85b1042606bc4e583291bc716a442745b189ea13dc27d85b10ef135f627f84fd09ee021c04182170cd1356e2ca89c91bce273427b84fb1ab63424427830b0652200416589ca9ab7379c4e684c5097616a441fc2cb055d1dbe0d782128b2b037c2ca45b18f420c3c3b745a989ea) (ReplayFast.packedGroup 6 0x287c0418a3f1a72144450383331b4224a2199c001017e04341318a690106287c69c8d9c821b007400080b704c62a2408680671bda08d42ec8a2c821b000405b810d04c61aac00e84f909ea0ccc68480691ada144438c850f84aa02d2199c4f9098612ec27a836f086211443868d851251098e24f800100eb02fc05e89e080030ccc6b38d2f0002007427c84f509ee13ec03a82631a6e143c168886b10de121c54545c9865e2122287c00104c634dc52f426380ea000428780670886090c70f826314b60ec452e450f80020c9c70b8a5e864f007470984c5097620fa03ac00100ea34dc54583b9076a045a127c32f1c15045e27c84f71b3101d6000809700ea375c1d98a2c80eb0edc51640018666359c69781170f2a01f403a8333000237b470e84f509ee090c1278327093a110c2148a5b0a4e2982193c24300ce098e00e8624849f090c6f684f509ee127422184291452149c51840018002045e1998d6680031e54199807d00b600041278de9015e15143218533022e296c506816b0d52340452c8df714c1045e03e805b015e151c32285850ac201d400e84f909ea13ec168886f0d36046408b800b0252076c0f981f703ea0c9c02d80af0a9218d42bd85450c86164c131424f849e025c511424f8f2a01d403e805b044602bc2a286430b26025c6ff89de800300041998de900ea007403e805b09f213ec05785470c8a15842c2824f141a0b4434d8119022e002c09481db03e607dc0fa832792ee36d44f8424f8a9218d42bd85450c86164c02d8d3f1b4a0a4c217824f1bfa2982000c36f00ea38e45318a2302a200041c38a3080eb0ccc6b3850f066601f402d84f509ee13ec1228e43064e127450f8293085201d451d8a07044e28fc0a9819e80eb091470f8a3d09ea13dc24e84291486016c1c3834306ee172432180748a1f0ccc6b38333146e007427c84f509f6025c6f7850f147d01c6219862d0c21000603e805b015e152431a857b0a8e19142b085450c86164c299801d140a288c0388001000604640cc8303049d1c4651f83d713590e7651b83f114890cce00e84f909ea13dc123833300ce37b411a839d134628ec53b82a5016a1c64243871094ef34dc53b49a3846a0dbc2a6849f1b010e761998235073a05444d1439d866608d427a84fb06460e7419982351bda019c123801d147624946a786250bb12496152854d1b1602d2312c4f909f618922ecc4f909ea28cc51185110e3202d21f8c4f909ea13ec168851110dd0e7619982351aae0ccc11a8ded003a01f402d849f1c5602bc2a386450bb20e74492807d00b60ccc6f68235093e38ac0578067003a13e427d83f10c4b0b4434d80b4873b288c152854d073a29721f8c54b0c4617ec00e83f10c49362e38b8a5c9a9f37b453bc01d09f213dc27d8a77145a2a2c68982d11c1e29fa492c5470c8a17641998ded003a01f45458a2d1c3e29fc1cec34307391e560a8815314bd01d62998074866735ac199419f833e02ba285c2271a7d0cce1998a5f0666007427c84f509ee127c152870f14b601a46898a5d0e2e02d4119850a8e2f13e427b80871c1a1c42387c2a5141a13e426184bb09ee13ec1b7843108a21c34387892510d202d41198a2304a607543ca4333803a0ccc27c84f7093e34dc54583b9076a388c6844333803a13e427a84fb093e0ccc50b8a1d0a2221bc38b8719016a0b446fa433382a201f402d849f1c2a02bc6a78069093e130c25d83329a9f007427c84c3097613d427d84511a12353c218870d10d224a41688d858a2235b63ae8a2c9a9f007427c84f509f62a2c31282d10a1f143c4374d0989f213d427d8a7714fa1444437871705a228a43aec2330eb9142e2858a22821b28140868976951f123450e4a8992fe04345114a6d815e362c0784a63898612ec27a84f7043a37724d1c10b09ea13ec0a389a313ca0aac1934a0389f213dc43ac089074d161e03385868d5728cc086898a8887090c22146a980b638fa002c05b00091a7e6dc8e188c4b151432185331bce280a1c8c29d1a9d0a6e111822d140d025e11f8e42803b387c00e4005800a01ba00ec01d05362a2c03e84f709f629fc04b80bf016e28fc4c38d6b0106297c0868a2d08be0b4434f83910b0f08d405a4391817e28fc05b8987021a28b40528a8b142e05ac0ef85870c6a15ec1c8842d15110e46052805b1b4907b650b8a8b098612ec27b84fb14ee11440b2c43110e904361198df2812f007414d8a7f012e35b452f4097803a0a6c54580971bda38945164097803a0a6c54583b500fa054402d8231015e151c3228585142e025c516845f05a205ac0ef40978536007454583b500fa054402d8231015e025c51f82311c79025e04385470c8a14942a286430a7e0a6c03e805b09ee13ec1198df303da07c44c381f302ca00d404b809307220434008454d89ee13e40448e45074d12362178a8e854b35b4531429b89ee13e471d829a812f00d404b429b87ba0a6c152801d07ba2a142468a2b0536087469b815300fa016c18980af017a27a2189c3dd02a6152c31185bf062627a2246c01d1a6e01f40a9829b043a016c1ee8233147a02fc0588d39142a2a1411e8a5d0a220e942168a82874b02bc2a685fd0c4a123214dc01d07ba2a1414d83a50cc328ac27a84fb05a2144435586a901690e966b68a5c853700741ee8a851a6e))) (q (ReplayFast.packedGroup 6 0x21f428881ec86fb12ec261845114fa2a2c1ee84f909f60b441f88a8f10d10c9e00084f909ee13ec4ad896312da0b4422f8d0710d5094629a85bc821b28ac24f8a33076a281402f800112a6271c03280750b5a277c08680af017225e404180b503b736ac128873a821b28cc1da8a2d07ba38c203ac0750452089c50640758bb2288a005c1db001605ac08c8a1500670f7450b40018002379427d8d550003000427c84f709f600cc4e68085024e00b44e5800100661dbc4e6810d00ea37ac06f8081064e28346f68a23067a117c152839d06fa016c6bd439d8762110c52d4327800200cc3b7832706fb055c52f4327821a00cc51b8001139a13e427d8085024e032c4cb80751b9e14cc32185450442020402d80af0766297a019ce1f0002037c1be80331bda24a469e886f06fa00cc6f6892909f213ec04281270196043403a8e0100b60c9c4cd8a2b006e01fc6ac80af1a6e29fa193c37d006637b449484f909f6021409380cb021a01d4700805b01020c9c2ad80ae864f000406f8ded00b615143218533064e117c6dd8992864f1514321853300b636ec4d0403380020074086837d064e385401980751a7a1ca41be8e15021a0c9c019839d0a6e156e1d983b5151514de2a9808109f213ec0428127018601d469e805b015e152431a85590a6e02042bd453780b626b43868a06873b13e427d8085024e030c69e855b123900ce00089d9125227244e989d101020ed400e80bf00b602bc2a286430a66164c05f808709ee13ec019802b1c2207ba019c069010e000402d8de700da270c019803b02e200c41a289ce864f0df4086800101be0e746f689291a7a01d44378e01125213e427d8085024e030c69e836f1b02000406f805b0a6e020405785490c6a15642a6832708be38dc078432780b60c9c516454d8e3226fa29bc05b145626e453f807f07ae29b21cec001003a0df470a810d073a021469e807509f213ec09380c306de360402d8625015e152431a85590b960df40868e15073a34f431284f909f6021409380c3098a12ec15b807506de360429b854d0aa615ee0f9857a8c4b12ec1b784c308a2020454289b914fe36e41eb87008af7016c6cd454d947a35f44d687110102373229bc39d1a7a01d41b78d8100b614dc312872700fe1a7a1cec36f1b0200044ec89d3138a007421880810002272405f852713ad0df6000839d06fa019c121844313a20e9e04280b486fb153408683a7010a01d427c84fb024e007c05a823f0536016c1be8a051322285c03f8a131af50df6086839d074e021469e807509f213ec093801f016a08fc016829b12e625dc1be857b02d601fc02d84290d5236941d9857f137617f414e8d8892ef0e444db4973872226aa1d3c29b0002274c0008081139202fc02d801d13aa365c71e439d89f213ec1d38085024e007c1ce8925848602d21cec3a71a7a1534086807505360e7411f85370e5328542bdc39113711536000801c8a6f0d0c1d88081053613e427d8085024e030c69e805b015e15142a385490c86191431a85330a4a15642bd85370a9a172e4d48dcb01e1153627c84fb010a049c06580c31a7a016c0b58011006e263414e8d3e8a6f13e427d8085024e032c4c98dcf14090e9e086800109ea13dc4e489d3044602041d38243093a10a44eb801d0a6d0e9e0868001139200044e28081044600744ea8e4713ad0e761b78dde867b37a470e8a1e821b000406f84f909ee13ec24f833d139a0a940428127005a043422f89ca821b0cf4086823314450cf624f833d1bda08d41ce854c867b000427c84f709f60cf42e580891a260e9c4e8802d024d172e19e849f1c2a131425d85cb1a7a0e7415b8728923b016c4df8a33143a055414e8d4712491ca611984fb1a7a000406f84f5003a1c9c2ad8dd7022e28544dc8511053a20140ea82530ee5156e27c84fb010a049c0618d3d0002037c02d8081076a117c50289ab053a03bc2ad86230a9602bc05e89de8e4f000400e84f909f6021409380c31a7a016c5198a8b124a01fc69b855b0c46152c4bb80ae8b9700044e8892900d21d7219ec4bb093e130c1b784511c2a000402d84f909ea13dc00e8727071e02241d3802d067a0d1c69989cf13b227546a48385077214441bb87290b9618d42a480af016e368c4b947278976127c261836f08a2385400080df098a13d46c087271a7a0e7415b82330c4a01fc4d1845f1b7229fc4dc85111239268e27c84fb010a049c0618d3d000200744df8e37143a0a746e68977817a27ba393c4bb09860dbc228800109ea27644e289d512521444218808704661c9c05a439d89f213ec1ce4929800238a22a6c00101be27642a68de0923b0f5c48e46258976130c1b78451145a1aac312492580b626fc3868a1c90df05544df89b90e33117c4d5470d853a03ba355ca3308622812312c4f5146628144d58511053a20ea2ecc22d14090e760428127003e02d2193c3d701e1098e6b88532821b000427c84f709f6273451180851b3e049a00ec15502b226ec69e89d4800300046ed8d6b0003000405f801d04c60434193839d147d0c9e00e8263064e019c11a8925003a0c9c08684f909f60b4434d8586864f043400e8001016e098c27c84f509ee0c9c4bf82a514be368c719448d943a123453e4333855e384a086c01d000202fc13184f909ea04345348a37148a) (q (ReplayFast.packedGroup 6 0x20408584c5097634f415880df1c260e5c03a8ded03620cf40938d3302aa0cf408584c5097634f415880df0186032c0cd80af13c6276c4c78329052e0b0a057c15500ba030419780af1a760a5c0ed8a20833705544f08a3513e6265414b837c824f020469e89a5135a1144197844280eb002c26284bb1a7a01041588074815f13ec060832f1a7602bc3f9854903aa18d44c98559062501d669e810b00ea037a020c00b006601040008963036e28540de89fd02ce297414d8d3d1372017414e81990aee190c2c984c509760adc51e810b01be13ec4f480c1065e1fcc12581d503e6154c515404182b606dc0de8d3d03da056c08581270ede28344f28a3714c227dc0a480c11a66059c11080810216037c01680c30196265c02083991a86066c1ca84b2873310a42178cff14b5049e69e84c509760adc040810b01be384c1cb83991a7a07b414d8451010a13e427d81270186032c24689dd13b6263c14e816700820664259c0110a5615fa246c4f909f6021409380cb1abe04a40aa829b1a7a07b424680c1065e3582246c1ed140e26544f98d7d02ce354c18944519a7a26944d689a7029603041978d3b03e607d42a989aa82b700044ad89570446056a221cded09ee018436789b7088615320adcd3d0002255c6e189431292055419780011a7a250c02e80811abe04a40ad85750c46152c05783b312c90c4e06280ee8067002c08580330b2a06d40198ded06250fc6016836a862700044b1895308be127c4b640338016042c06f803314ba0c4c511845f093e0a92019c00b00660c4e12b855280eb0c4c70940338966002c69e84c509760adc01981bf0986127c22484ff03760a240818075142a27a45428a4f13fa266c541832b04ee10b43e340759a7a042c06f8e130a9a0e4c03a829d140a117c50e437d86560b0a189c393062601d414b829d141501d603a8808862726a44d289b106560a5440441ed80ba017c4d440338216037c042800109ee13ec4b1849f12da117c4a982331bf207c2005c00b1bda00cc4e98e29088627441d881ed1392110c4e88061139a37b44e38229000225142d689c10296030419781b10aaa34ea0f6c033001600040da894483b707d44fa4033801637b42d681ed006629746b38a3713ca03040a3800112b637b419e8443073a296c03081b11c3500ce0f6800b1bda00040ed896313d200cc6f684ff09fa0c4c199c1b10425076e0f681db1acd0c9e07a80d883b7002c0f681da862713fc39d81030281076e1218ded00ce076c04180b483db002c0008313001600040f6849f001606d46f6800112da38944a94313836a256a0f6c1b512c500760438cfc8017007400589c9138203044e6814b138a017c4e98081053627546cb85228017002c00e8a5d1ace28dc4f280c1028e2834110805f03da291c19a8a5f00fa13e427b84fb07660f7469d86c3109222f40f981d519fa288a0f6c1ed1419093e11f849c83db27940a3807d14be0ecc04b800112b628dc060805f044206f470d407589ea01d41848820801700740058d6682cb017c0cd400b812e00740058a2b05a228f44f4832f09f213ec42484f510a629fc1f68846806728ac51e84ff09fa13ec713400b803a13e427d800b140a281c4ee82d1065e00cc42441178a9602ba005c05f003a0a6c0a8807d09ee13ec0b281db049e0b440f6811707ba27ac19780c1109e0e5c05785470a96191431185610b0a16fc0058e0903ea0a544ff81bd14a5045e26284bb022d07b626284bb147e0f7408bc11703da384a127c08b098a12ec50f89df1c0a093c08b81ed81fa0ada0edc4ff09fa13ec10b814303b60b440f6831307ba27ac3ba8986862713e427d88490eee0cbc0fb897483db13e427d89e112f628fc09683dd0e85076e27c8a1f12f2277c516812d065e0f743a44165800213e427d895312ae252468382d10b91045e26284bb0665043602f856280eb13e427b84fb10021fec1c987f4803b13ec00e84f7010e08cc720401d80ea1e5400e89cc80eb000426284bb00ea0adc24f8e29022e05940ed895b14ba283415289b308be04341b784f909ee38bc41641db898a12ec15b84f509f60b440ed8a1513722a1414e88050a2229fa0edc4c509760adc0ed81ed053a38944df41db85a213e427b84fb0ff620041ee845f1515059608b849f098a12ec03a82b70002130c27b845102ca256c52e8a0d14b60a944d9843108be043441b41658976127c2618451022e38a42628075056e13ec1688165142a26e45428db9053a1ffa0b2c117093e38a426284bb00ea0adc16881db0976130c22884f709f6059450e845f0aa1059627b84fb053a26dc4df854d02c907b67128a1c83b712ec261845109ee13ec40087ff08be123208bc49f1c52131425d8075056e288c50289ab14660a7408b836f09f213d45168e2d0a2220c208bca33098612ec27a8a2908a21aac286883a821b0a640df8a4680eb043424f8e2903da0dbc193806500ea13e427b811714ba279471782a50e2e117c05a8dab03b61d64096897e822f0dbc71485ad06fa389450a89e9022e017c69b83f10626198405781db017226121bec2d106de019427c84fb13de34d434d80b51b56076c3a1812d131507b60f68a5d14b61c3c1ee8a5e83db12ec261845100ca13ec16881ed142a29cc54284310d3a143a0f6c2d109ea13dc27d837d08be) (ReplayFast.packedGroup 6 0x250e0b881e892532e9c01e8bda8ddf0fe420e46e390de02d40428d0a8dc31b8c370835f0ddd1b8e1b0835b0dc517a62f4861a923b3034607842d17d921f61ee839a8227053c06481128a8717542a140939b66024a245c45f091521be043823d016921ae02e8a6c84970154018419b843e092c0cd8d7886ef0ee4215837690d3033c07b484f84ca0bec14542e785ce08f418f484985ce145a2e2c59f0b8920de1fb841890630efc1e645518aa2180a416c0e705152016065811e90030d340ad436d8b56186a1b1c36300360db23fdc04f0feb0d1c1b247958b0609e23bbc2671a151dd62f38605082e12a41e54773831e0a321a4c4c70846108402a834906c91dbe132828c8ed734a42d8475987fe11aa3a4c11b07cd1d0e201840100611ca612980b48e4f0bd428347198bf61232099c0dd02651c5e0f282e88e23156c2fa470f84ba0b6a321c17103d518ee040807f0e1901d632180750c7631c2386c3f908c91c061e083e08d9f017c2e68da71a8a36a4003c00702c91aae04083b50b291aa61a2837a8d3f013c04e469d86860e1c323469b8262024a188c223065e0c42347c03b017e0e240374661880a11aa324c03b070a191e1bb826300dd1916022809c8c8701d4602463b853a0a6465a460f819e047a303c0930c1e05720b9c4cd02e600c42008194887f11dc30340d7823e357406b83e48537103414d443b887610fc266463589d212321a8c351069e1332319c2fb051118c61c3842f00e6352c0b2450b853a142a317c5c906c9083e107809e8c5709941444629846e0c7a313c4750a0d18966bf8d648c4711d42aec49108dd142e06280ef0aba3514285462180ca02d2057c295015d187625085068c3302dc01a806c8c2f0cfc1ba461580ca0cca309c15d012a183e6db85708c13088421684888c0f0ffc238460188ea11c22ffcdd302b917f612e82d4802303c41e480108bf7126405a45f7868a0d922f6c221085a34440b245e387ae03ca2f0c5951ac9177e2c284ae842b085418f45dd88e20ffc20681948bb3342c18f45d78a52166a10ac2450919084610a8505042117566e8806c8ba70d141b441dd80fe07d40b481dc8b97353403645418a82024a2e4c34b06921332189c06d1a9a14aa15ac21f03ea05a418942ad855a130415a412780be049a2e3c0c11ac5077610f81dc8b83017c6a1419f80be067a296c0610a5916fe1118dfe8b7b01a405a45bb8002341a036c05b00d901ce02d807280df016c037411380fa044a0ccc05f0331045603e8114823301f408c437780c20dda049c07b01250dd6030837486f301841bc419d80be06720d0c05f034103ce02e80f281e3017407840ef80ba03ba1cdc0810735025603d8094813301ec04c41df80fe077a06fc4f501bd16be31d862e8b5b18ec30945ab8c76181a2d2c6470bbd16563218e208b23190c310458f8c86175a2c2c5c70b75160e2e385a48aff171c2c8456d8b8e15b22bdc6010bed15de30085ec8aeb18042f1456b8c0217522b3c6010ad5158e314861c8ac318a430a455b8c5217822acc6290ba5155631486088a53192429445538c9218622a8c6490c1d15362e086268a97170430b45498b8217fa2a3c5fd0b5d151631185fa8a6f188c2ba45258c8a1492257c633095d14d631884ae8a5318ac25740118a520042292c52500210b0e05e805b0585142e02f850a8a57032402e8d74854b051c152452389ea16aa28dc0871a3d14660438d1a8a2f021c68e4209810e082204fc083013d108e2678422851b1344146428f89a20a3a1d1c089074511b627b846c8357019c0d541f1810e07c20f4c08703d107ae04381ea8a2b021c67d41ef810e07ba286c4f50a3513f627a851685d713ec175448d89ea1452243c4f50a310f9e27c83e688e313dc23843e989f20fa21f2c4f907c903de03280f6813b020c04e409b8106026a050c083014110862678420884f133c2134425899e1092237c4f708dd11ce27b847288d713dc235428b89a20a2a148c4d105210a26268828885e313ec17842ed89f60bb2174c4fb05d104860428120823f021408f4125810a04921f5c4f907d50dfe034837e80670e3c019417589a205d2228c34d06f5110e0338cf2873b00044b14399800225821cac00112ad0e06000894e86fb00044a1433d800225a2199c24501690c4e03f8dbe83bb160c0ee42c39bc601b2152c07d018e04ac089429b881600c2128c5a103db18a42c741db83b604b40958b5a83b72e0c0978bd08337364c2c2415b80d20e0206fc4910a3502be116805f02a2094470440978ace15fa03ac07517de0a5c6334075853a0a545fd40418b821772019cd6b0017000427f84c5097613f427d800b021634f401980410562037c03a896314ba28f452789b91b2a0ca43f980971bda28ac0ea8333015d025e03a89e900ea00cc51e8041142a131425d800b1a7a0ac427a89b91b2a29745278329103213ec3f9868f02aa0174111810b01be03040938a2b0aa607cc6c68487012e2a12093cd3f03aa343a057c4f509f61db43b583090ee501d6040800b0216131425d8d3d00820ac406f803302b601d43b789e5148e28dc02e8149015e28346f681b1067a288c4fb845f03ea0a941ce8d8c815f0cd4085876f0292017404080df09f213ec14c8221101e1fcc1cb8d8d03e607542a98a2280eb002c019804102b6)))) (q (q (ReplayFast.packedGroup 6 0x2b8a2c5c063163515ae0318b3082c30cbc0b04371818a019c031805915f22b6c58a8b2b04420524060832f09660582089c50b00020e7425089f7018a019c031805902260dc41d8852515f22b6c58a8b2b0442052406089ea8a4b018c1c18ae30706018c58d838300ce018c57f80c10292031403180590442361c14e8b3086e3018c59a83831681044e2858001073a12844fb80c50166019c0318059004215ac56f8afd166a2c640a4833f0086030411083711ae636dc2928a3302ce2c2c575858b109207a456c82cf0256044a2c5c1f304161a6c55442df85be08222b5ca3b0a16000425089f701660ec42c5864d0ad6004c17a809e8c9b0e74062806700c6193457c8b15166e08841eb8adb0c9f0524060886a8c9b192c1658a3c8c97036c03189e5027e196c1ad86588b17142c00084a10b16018c325814902ae2b82325c64b0a0e0ec4033806314622be456d8b15166e2ce41eb89fe8c97018c26786e112b9162e0598a14873b018c01180810b16280c1ce458b8b16018c3258a070c9a0d6c4ae458b80f6018c552838315550b8e03e807b00fe02cc031801f0042155c54a8a9d05c607a417e811e8aaf004c4a943718aae0dc46f8456f9af2162c4ab456b85960c7a259c5730ade363c2ca837186e203c2250c0011476142c4fb8063093e27f403380690896128403180c500ce016412b81b9059a109c2b58aff16722bb4218833f0086059c32784b3139d15ae03183830ad619ac57445cb80c62b6c1c18ae280032874000850b070e0e1461f40018a160e1c1c289f7017a00dc0628023002600041b28149018a29146c7857302ba04c45da4001817a000437685cb148b290c67146ed8dda0d9c00989530a0d290e0ab83d701e128ae0dc842287230e24532415582aa0e42285ca2b0a1601a450e8c3d0712310251fc0bd00d928f605982e1063d28ee4fb8a3781b601940318108946b052450bc0bd1451142e285814900ca01a40a68c0a8a1728ac4fb80bd006e175451589f7017a01a40338065003e05740948131146a2e344f88b6b023e285c17082e31756142c5cb4a1780d227dc5158a350262285c1b38bb107122eea50bc0691306285a51ac12900260272519c07f02d61492309c1310c2528ae031806900ca2b1c4af839913ee008c0098add02920d945038b33154e010c51886e1026202e4210815d07fe15c41d18db7167a0ea404a49ff885e088406086cf06f2002400789d093ef27dc50e806900c628ac4ff8b22945727dc03480631456041455a4a3188f61b82515ca1d13ee28aa516c06500c62b141c18aca945728ac0318383020a2aca515c063020a2ada514c5ff00d927de5158389145227dc082806917c127de50e806913ed28ae0348a1d145232f40828bdc936311ec4d845498a92157a514c387070a287403489f7020a2f7a511c06500c605340ab8ab89443075467a4a1f8bde160c13f4a1d8046004c1b24543817a150a50bc0630732141a50acd570015284e0b585c0941b089c6d74a07802628164a9809f0df311f428346ed8046004c2678368806700cc1ce46e18dc21bb41ae86f893ff2c9c1c18b208a8704b42a149fd96860e0c59d471b87fa108a2b5c45708b21c6a227c56b0c7d0e4611683908897113c25e844a93ef27dc1c48385199127de65e8387198527d6004837893e732240fb8ca68a8700d42a1809493e327c460c812f170127c6098812b16ed266e267899a93df059c4e843678046004c23d836693af139c4eb466b8cd61a1c0c0871c93d70a746c349e993ca2ac4548812d155d27964f28a97025e2b3a4f2c13102562a524f1c4750745191e00780030c8d276e17b89da93c311fc2834649867e19224efc5d704f127763ca883693b7046c0a049d982fe091c0e249d780d2019c24a844e93ab019c03282650565274e1fe844c8623052c18849d184421702296c52d02c9273e0b389cd845e05924e5c40508e5272627484fc81e7053c06480f2938f0d5426649c5844e06824e1c5630be919062a9859a8827166c2c185290c82104c2794569812215a24e0c49509ce12324dfc35f13770fe420b44a5894a129c690484f8592213a4dcc35d08b2105a4dbc35f0ee926ce28281430282012c04f49b187fa10824d6c45507ee105c1d585750c151fd6211842100aa1fd22b4c1350ad20f3a1f8c01707e126ae57a8c63070a31924d4c3f908321e563ca860c8327020c043847f032608624d3cc8f174e07dc655452389ce148a2aec4750ab926961b085358a6a268e2bb83ca934315dc29a499b88f6141a4cbc1810245265624784a293272f2c5e0812d16a526462aa85a0931f062c108498d84b609ea1d2c3b50749262e0fc81f51739261e5c281f7189d2616044808507d125a60438969130a04b40978bc8930b25a40418087169e04ac5bd43df87260f7a4bfc1d50726325c5fc829d18b525ee1fc81d5072611924bcc5830bdd25de041808708fa085a4bac1d505b6118c4b9c5630b6d25b62aa841692d3020c043808516de304c0988bbe8d3b0ec434e455d8112021c2ae45478a8e14ea2eac5d50ae52596012801509a203aa4b1c083010a050a4b0c02501ed256e095812d16a905ee027809e82f305e40bd84cc92af01fc10f87a092a7027c17e809c929f30ec0968c2a929308b40ac8da8928b03a41484207840e027a102c233040a) (q (ReplayFast.packedGroup 6 0x4042924b33905e2fbc5994a7786be11544d14a2394461b524e1c3c1078624222abc0010d5914c62ab853114ed26464e18cf6880f264413c42a7880e0a9a20ac4d90829302645f82bb105d30160c1818d0061163e19282450482112a29fc58f0a7d15be10f856e882b096c15e85290a6a104c31b8279082a13ca4efc25b057a277a5fdc4e50a69184e166861297f325e41e743d383020d841e989eb0c1526464c886ee96430d840c08a930b4627ae2bb80aa934327ac37747118e220eaa2a2c9a1079d0fbe08b854507dd14961368b210a492fbe27285d784b6175a5f6c3f908c515ae08d856b07d126a60c089a897c31c044e1846093770f3c4f589ba906f115441b4bdf87260eaa562c39306c202ac4c385eb0216158c5628d0a97bb0d840558bd193d6107a5e5c25b179313845e0c3bf0a692efe1ad8d18976b11ec38d4bab88f6109a5cec63909e52e361d58b858ab617aa5c1c393130d2e0600c802f06c92dee0c8842696ef0b0440541858806061421247ab8fc21efc15f87aa96db000433b4b6b810a009c1754b4389b2135c4064b41846607aa15bc26d063213a459082b696730d1c1d14b3786f6113259ac48109451c9e23e872696671e5c45f8a8f105d2c8613082e885d7342c175823d03d52c6e67c84f29633100c0c28422962b2284048878a9207134c26a890295ff0aec3b84af984da0c5c1744aed8a4222aa575c4c108992ba631b84f295c709b417849a3934626ea570c3bf15bf0d7c4df89a39346182a56ec3c115b70efc48b456981ba15a2541c47b15052b661b08986959f0f041af83ca959b24d428f88c686d301541b4477586c21dd2536c1a914d92b2e25884b5088d2b26290877f114e22a4405818108a6096c15e89dc8a6315ac2984ac5839a1c32560c9570ec92aee29088c89573037425686ee956f14844504a899512263252dca5b0c152ad60d4844a9567096c2eb87589563096c2718528955f11543f54aab84b609e2552c26d152f13ac1594a5f89d6297a53bc4fb05ee046c53b4a9588b226fa549c25b057609e2547c25b0576060413c49c7809a026a3cac2bd0f2a0f4a1a9c353138d09ee544827a951714746ec4a8994b6168a542c8330576231a541c9e5074529fe1fd848308c129f604883ac94ef0f9c25b850694e7160c13e4a6d89d614923bcc77903d529a6026809c948b096c5224a63949e255e2908956895b182c30685830aee12b413e4a6184ae084a37cc2c10df1297e0d4844c94bb095c0c58212895b12b41e74a5b8aee0f42529c4d71175293e3b2851f0e99291e44f851f120d29160bf8278947b0f1c08e83e694770c64274848694670d8468c4a31869a0e8a516c5210d0d1c9e27d8726945316ac3774a238dce1a4415d80008cb71b54346865b0d592306460851f0a3a22fa460c8c10a4224ba50fcd2505b51b8650f851f0dc1287e457852112290b666de851f05b1285650a86598a42196250ac7f10a3e1f2a503c7ef0a421f22501c5630e1927fe4bc83ca93fb0b0415e881093ef34a42fe49eb8aee182a4f2c355068e10823bcc2330ef127461ac8420939b033c09049c58c7216742f3827b095a0f324d6ca1f0799262e0c58426819b0334266436d87f20db44df498787821c0469183ca92af14743a749498962141a4a0c51f0a4221fa424c70f1a52048a1b6c36d08c920b61af8d188eb30aec4c646f9857a2052376ca1f07a11b8628e88ac8d371474464466b893e11220bbc177047607c232dc2bd0001196628e87cc8c0f02e4303416d817a05b2053c0b9014d19364c589868c970d744d6464780be2522285c4c90a150e7626b839c815b11e405645bf818216fa309c2fb1059146613385188b9711dc3ac42df847a0b7a0c9c2f90325162e073884e8a2b08ec28a456b9c760e8c01783530e9207ba2abc11b07d114c6282852d82360f9c2658d0a8a5701f403f870e84030604100452584da0aba28dc3011391146617982e88a170bac17882f50a3512ce264844c895f0ffc23b84228943132c15944098c8e14b21f1c16b13890f5602880ea87a70d84377439d877e0f621bec68b0e42197c37b80dd06c226621b8c4e109ae137449c436792220d844804093806a024a171c4cd0b920a9e204803084c305dc28c422d845a0a540cf4093816e024c036416d829e18942954161864618d418f415f85fa1be2089c16f035502b60f2821280b310c44e640018002142c4fb8059070e01940568113029a3042089c06517c502b61c3806517c60e1c1c28065015a3024032806306fa1bb45b640ad817a00dc0988a2880b30194031800106fa142c4a080ad0a0e155c1718a9300ca018c0008ac914462ae44fb80b902622b2c031800100ca019c55e850b085e0edc02c8abb02ce27bc2e08ac1045e127c566405980c600040328067157a142c21783b7147601640dc8ac113fe08844e883d507a6045c0cf826102da12bc29b853102be0cbc15040ad86ce28b2055c3c10795029e01e8612800328740004023891e112a000c001147627dc28584a102260e742e580a70046280c06280ad0dc202ac2678a310a0d02ae0098953015502b60a4806700c62be458a8b37044203041eb83b710d502ae01183a30742140c50186e10c960ffc51e83e3054e0a8c26640a7818a018c02c83710706149405680ab014e12cc2b5858b02c2) (ReplayFast.packedGroup 6 0x248449c88d511e62dac1b98337186513be267847b01c224bc5fd890304aa150c1ac88c1142a1b8428e84ef0a420f04429882115d926960ea85fc920724ac481497f80ea147c16c897f11811e9e15f87a6925711ec2678907925e2fec615490381c211ec267892f17f60b6450a868711a6210415d88d491a7147c6538c008d0f147429082bd1031109e213842308020d92298c6870a620b0432d47b7857e0b043db45d78bae1eaa009c47b01c20ae4009819116f601240e381cb046a324215bc521056d22f628f86d882e714740b94821919e0fec4694543884e10840d681b91901061626484bd056105ce29086de821b1b3422b86ae81c331fc23d84cf06922fec65d8b7b1362109c21084c9097a100408680e1094612745fe81a5107d038626184bd099205fc2518481013e127405880b302e62fbc1fa80e1027e042c2a18185196d150e16c88c1142a1b845f0839307822084483890313bd0616628892a821b11ec65d8427037206b412a8421097a132463f89a508f632ec5bd809f084e06e40d681bb04aa1084261817f18fe2fec0c281ef13620d2409484cf0642141c6718139150612741f580db01f62a3c086854300ea31c429088bc8a8730f42888c37173e2c7c65a8c230752150a671c13f198321a4084497f902e214444f897f0f1132ee23d83591976036c02983650802108c0bf8c70997b041408181c8997705ec63f8d1717f604fc6158d30996f0b64460851d1963147c37089870726227a653c3fb1199324600a80b497f711ec1ff87f517f517de23d871b07fa06a464681910bed3236275844c98ff133c23d892e830f100c0c3842282ef05dc63f84489903132425e89a498ff123c24b81f090ff21fc46a42538432086c12981f083fb07540fe4c71942a1bb437043959b8e0e52495c8bd0a4224aa628c51d0a3e22b4447835b113d313e247846c989b14546144bfb97f612ba623c085010e342a622cb8718a207dc6264c4188f6108a61fcc7f188a07ec5c94c3d996233042888cc48c9b19346408b9503f6311a1a3c089068d30ae23d834915060f92614c4510895050e0a18506984b08cc11c846c983308cc0f44c1383aa0b52608c0550841302e0b881ee8517099c14543d3922e0f4c48f41439ab6050a1a3c347006103c606280f0925724ac4834c01913e22fc44787cb10a22334456835b04ba136c1e0853497fb091424e4b6b96d61e8a43fc87f060621025fdc3ff08f6172c238817116412fbe1e383a307c92b6e4e18adb121527ae24785ca925f13ec17b85068f0f1e1c4f54075908224ec483892f072601d25bbc55308c52db642981d511a52dae49d81d510fd2cce21184c905112c86238849303d12bb612e8534821b32346348bfd184a043465b4ac58a0e128c697800a951f30a46488c6d1976043460049eb90a20c3c40b49a99aee0aba4d2c323055d268607a82ac925723cc1ad8914917b2244450835b115d22c607382908ff3132c15747c986120c2c3fc4795908a0c3c405478786160c2440147839a6204fa3b6c323055914b617e81e50a5a0ffc23c81e508e20e841a3818b08491d9e23c82fd09ee141a338c3c50745175e5bb82bd0f5515ae1fc89b88a6319c45b682bf0ce910563ce81810fd5104e1fc846087a70e4c47c42b780021b9a08dc5d7056e132c133826d0236148445587490825046e15b826d04ce09642eb83f90a62148408d856b0ece0f0420a876d07a620223b3c783101e225c0c087948ad71f0c3d287bd078213644d2411b89f612e417b811b0a0d14c61fc82b704ce132c2eb85210dc21d2449542b7856e0b642eb8521056e175c298856b05ee14744608ac5114114c637082b78bae14c430982b713421d9c29084138f9222f43c3881503021be412d83c109b209e42d1841313d51d9e3098521056e14c445887670f061db41e0841491630adc29882f711620f0456287bd101210561fc841491631f0c40788b1057a096c4d449a18bae268457642b785ee0ada4d0c5d70a62184c1fc852112570bdc3df88a50efe060445184d70786277c40582b7856e13a45f748b188b2221a3f7cc0505111e5e1e083bf1161175e2eb87968f6b0d8461e45d784da099c12c84cb0e922dac3da85d70f3e2414495883d164223422ebc3f916660f042eb87930f1e2a3c3b845d787820fe40c089a106c2207c44f85d711f11ed63ef87ef0f6a1f941b083f9078214d427287e296d72dac3f04b33922e0efc5994b6b92121e444898823115a242c1e18c10951f0d845fd411b823626ca53bc7890a3e1e8a511c8f313ff147c44749a1934202aa343ca230d0d1e5e3cb82f70dc215ac46082d9158a291a2b5c2f7023615ac68548fb877e29da3cbc2f711f613a43cb89c3151e27fc4848791122622b46088822951f1e5c17b8c190c2630aa3cbc4e90a6222fc495890b0f2e245c41783f9077e175c60948fb85ee23ec4e18b6b187e302c4ffcc410f3e2344482883d06c227fc5474c4187f22b1444f878f11f2175c40f4c3f85ee24243c88913115a0fe42eb8c0b10452dae47d82f716d6306461f82f7158a1cac38c4c3f8de61c6261ec35f11b130ae3ef8ac5140d306630987e091f714c4495890b0f2e245c47d83f9077e0d841e585eb0aaa10740c08c138c261f92608c3f90bad303e18d849909f9175e27285d7151d302e15b8bef8632))) (q (ReplayFast.packedGroup 6 0x20c1cb8343154e10bc54d4397962e10bc579434399d6022403c8087010a0d0c2178af115fa2b4455e81f7043e0ec40a78d9a868733ac0448087010a2cf45848ad715f62b1c113816b03ee053c06486691af215bc2c483970aca04620ecc0b113a6139c19241d787e60ff402080b1064a139c648408d8106021c54e808d153207d454f408d83ee07e4573404187e610fc044808300f2021c042898f0ca21a4c39786d915d6142c4b086a7156a0c0c56a8b0715462cbc5898ac303ae07540ec80bb07620d0c0a780c90082045c6b783930aca023408a450b8db21a4c21f8083010e02143bb82ed15ca142c34585050cde0aec38d81af160a2a840fb8b1095d70fcc21f872f0db21a4c0588087004e021439281ab07f62bac353877705e20bb434584cb099214143e184230e2a05fc549859b15620f0c3844aeb956a0c0c2178af6956b021c0428b091a462b5a326c083010e19324c7c0b1004e263c0d581b11769263e36c8693131e1c941fe844d09ce2afa4c7c6d9010e02144c781c305722bac18186a705e20bb42648c70931f1b640438085031e1a2c15d8aeb06060c2c353873505e2130424345d98106021c4c743f387e62ad42ec4aeb8106021c65981bd15d52ca617a8216961b02c418f45d98e4202c404380851a3a1c945868b2909ce1254223844b099206d425185050bb12ca60588324961b148c45e4aeb8422193433744b3898212ca285c44b010e0214178850b15d52ad655a88bc957f147c39a4ab59a3e2ad43924aad8112021c650842f18b51526043808506322b8a1f9caad1a410f7628482930112021c5858b0707620aac55f8b0d0192053c1eb83dd07e615242f14b258112021c3004b0195e2117c5804b1f825a057258ec49f08952ab655688bd917a1cd2577c30b05762c7a556caad0a452b96043808505ea0bb2556c0b1155a1a2c3bb8ab5063d2ab65568693156b125455a4aad955a0aec36c4aad99f62ab43978089010e2c14592849508be2ca23bbc087010a0bcc3bb4aad99f61cbc24a8083010e112c0d781b3042219bc6198aad08be2a7654e8ae503f62c0a556caad163a07ec5774c338112020c0438aa918662c2a67dc4e7080a33ea691c2d1165934863928d1f8e42347622a86ea9a3700a400a836a84e300bc0168270887f021c044843e9a27027410c4d1185f206241094d0f928e0cd44aa4d0d857620723d5c51d1175171615e833b8582203213cc5c5067506760b3819c84c712ac13c407384c601ca2ebc5d70f56208c15d88ac9a1303743a8467f858219fa4ecc4990945170e2cd85c31526276419d4d078a3e248267fc255034a072267ec7c101ba1d1a16dc25d03aa0b6a65ccc6b17fe0a7465c4cfb8936111a67cc18b08fe108a679c4e709361122677c035185533ae02d805d00c22b1a671c05b017e087c08b4cb7808a027a60ac04d013d0f7e1e183de943b101450e4b71996e2dc40978c148c570b1c3154cbb891e198265bc13116e132ce659842f18c11fe625f87f8909b233c426830f102531f605b806e98f708fc0f84c7786ba105a60bcbc518f633a42188cee978b2f1463b842b18f92f16217842d19d52dd65ba812f02562dfa5bacb750262305a34ccbc516b119ce34c80dd0ce532d65e1812d17992f165e7812d17892dc65be812b16e117560bc81e882c717540b142d784be0b5a0cdc16903ea066a0eecb51169607745a74c6f805e00b413885c897f72fec632829d19652fee14c829718dd003e004800f0b8111de23b8bfa9963114c21b47a99962202416087a899630afc15e87bc994f03744c6477d8efa1e3a648c495088d31461668c50851f0bcc1474c7f831e2ed2638c5050845314623d818f16323414211828d0696014c07180308efb14843be4c4f898e0f9a622c405089130f61cf83e4986f01541a34c33839a07e4622454f886210b466440999072233415d87ea80830d0c1d880610102053c2a78df1008236c46db839b1af2043c04c4c2b80b63432611c087047602d2600c3b106860dd22f1c1570bc52fee1ff846c97df12442514be1892211b25cfc5e70ba12dee18084868e9312fc3a44aed871e11aa547c46907452a0e1eb8c688a530974294471785ea1c5a50ec475189d22c617d88b093d711ec5bd497f89ea266a056c2f50159061e23f818685170bcc145437d899e0df21d2c081074924ae02e8d86824f075c09345c78442171a078c14901e1241e17c81890511240e06e85b091a70be4283484180a60d9240ac8150a4220f2407c5211029004e23d801305f6063c1668b328f87021404483ea8f6f091425145438f6e206415e87cc89df13bc2a187c28f5f03d4159478385621a1e0d283228a870af440744ef85820afc3d742e3897e130406c401388f6133c00982fd0316064621184c30a0d038627581a9166d01d642088d505761fc2009c0e108f62c642678349002626c438d83fd0bee0d6468b8a1d03221fd41b289eb005224bc0f782710642002c171892b0572150c2518441013e072419082b909de040c07f813f021601d416c8cb11181150e15c8321037606b404f8ce301f625fc277c6871429004e23d84cf120e240c267847b125e2fec00980e1057213bc04f84a3093a2ff40d282ad039203d407c878289df133c070847b125e2fec58c81ef1206004c12a854306ca0d1427782d911a6) (q (ReplayFast.packedGroup 6 0xdea020c0790eee010404680ed0d4e0b1c13289070cde1c9403581d3087e063c39781cb0c660754123865f03a2024437b41d3811a3482076c07901da0b340588079011a009c0d5804100d6071c0c78d1e81db1c94046c42900f21ddc020806b0106021c353808d0d2603b4225811103a619bc58686d9060607fc39781d503b22e520ffc089010e272a0ecc035016e02240438c970d3a32520e9c083010e062448381b30421044626084c9088d03b636c8495157d02363bb86a7058e09940d48907089632340e481c70cde12041fa8405048e05fc39781fd03aa2ddc2c640798db20444020806b00f2095c2ec8721011a3474392408d83520b2c0e44079822201040358015004e01e427581a913a6065416581c680f319bc08880870e4a347c21f807901da1cbc14f86a703aa127c04640ed8e4a19bc0888411099e10fc23d872f00f2091c0d681b303a60754353834301d9074e020868b02220a4c043808503a202dc01a81d3070e32246258c2104ee0c4c5eb80fb17ed074e01a845b18fa152c29e41d187f6020c04381ff172e16342158b7680f30104392843f0e5e0fec23d81110d1601ac1ee86a703aa128c24084630c36187c2cf85850bfa0c1c18280790652048c0bf82cb039501e6044808300f2021c6428c8317220e1c0ec411180821a2c34986d9057602c4128824704ae19bc0e886a7063e0c0c0e982790d260aec12b866f0606074c4c2871502220bb40ea872f0aba2afa176c303057601ac0418087190e33d45ca81b31b8a00d450b85c284f30c0c34582bb0106009400a81290dfe03ac06e895b04f226320e9c083010e02145b98c1f03f237020e8c04104a2095c337868b0d261b6415d80b10112020c04382ed0a0a0bdc32f839707e60c94311872f130a1bdc38a809107262e8c5cc8bb9036606e40e881d3171e2e1c01c863087e719bc0448083010e021417884cb09921f0c23887150e5e1bdc048839317590e5e3498087010a0c0418582f10e6a130424f84fc84a3010434586d90d2601ac0588015010e009c04283970a0a0fcc17b82f50cbe19bc128830106160bc439a84c90a4606ac21c81c484a301041cb850507e60bd433782f70cbe1a4c36c80b10112020c0438085094e0c9431183e904a21cba253c66f0d1600540438027010a0bc432684c9087305fc0ca842115260d642d0855b0dee02441d743f38a0a1a2c34986d9057602c40448083010e0214353831f06060fcc10882fd02fe197c6e0810f07d21c521f9c3030d16022400a80870cde19340bf85dd15261cbc2cd81d51b8a33d21cbc6d90d261a2c0588015004e25dc33782ed0d4e0c7c181864d02fe0654549843f0b361cbc6e289a485db010404380890162021417683250c461cbc041866f12c6261432f82518dee1c54048839317720e1c37541d9876202dc67741d787862ac20c9c25103f903b61368c46811b0764216842b18b101061f981d70bb203b4020843f010e1cbc392866f07f61b6404683970d4e075423d84a30902118c30f857f0b0a10e434585fd0596064c0e1832902fe07f221cc18f058e070a1cbc0ed07e610fc0eb8041010e02141368d0b0a0a0f72046c19707e6075c2ec866f0db210fc39780ed0e4a0fec020847b07ba1a9c0ea84a30902118c30d861f0b5a161404686eb072e0c0416a84a70e120dcc21c43978aca142a046c08d035e0e5a2b2c083010e06dc0d88c3f06560ca4617450b810e2c1c0d8864c87bb021c0428ae30a922ff425143978162021c0428ad316122c0c582842b06522c3c1ee849c83b332942178c5c83af03b402083f3087e020c04380850e5e1c9423d82570cde075c2118397099212f468586a703aa142c0da81bf056603e40ec450b810e2c24215849f161d075e1f9804101da095c3378725087e1cbc0448087010a06b40dd81d703aa1a9c571854917fa1cd45e28483160210bc59f439787e6010407682570cde10fc397847b0e4a133c21184c70f861c5437b8393072e07543538777068724bc1a143978112021c58581b515590d0e36c82ff053f152455f4249810e021413682ee83b325a409f865e832731542178c8881db01041f983fd14bd01061f9804101da064c0dd8bb48327064c5da81ad03b1064e5da85230372063c349868b0db22bbc39a40ed80820fcc0768193161a2baa0ebcb09085e2bc20c9c3f30326010423d877703ae06e421184c70f86133c21f892f01da0224041872f0cde197c38a86f701220e4c55441d787e6010407680b1004e06ac34987250d161b6415d8af5085e2c8a0c9c257008103b6043808501da064c67c81bf09920bbc0eb40ed8162009c0d5843f010e06ec0df80ed0eee1a4c397866f0d4e1c944b08b0d03aa1b641818cb317ea0a6462b40ed88f6108c26380ed03af02c418f802703561a4c36c868b0d4e1c9415d8303196503b623d843f099e0224041892f0f861a4c39786d90d1619bc32f871505761bdc0488393174501061f9804103ae03b458682490eee0c0405880270356020c04386930db21a2c337872509c6096c15d834302fe06f4549859b0b4e0a7c21789f317410d0e08381c2854327c434c42498106021c23f8b2881db0fcc02081d7161a1b643bb82cf0162009c0d58301087e17640e281c902fe0ae4349868b0cde1c94271825b15260e5c2cd82490b4e0d0c07682a08687) (ReplayFast.packedGroup 6 0x3f45a2405996922d7c0208063016a09145aa814b065e090c5a6823f169e05ac10e8003037a2d4c14a80af0332171c5a3857d025237ec02c811e812f15fc5a44059859e0c42012ca91003f02f45a4400f86523722004c06718462d3c29d85990a66164402d8041016a161c121824116a22d845aa85dd076a1aac6e4830d0455000e3268b590aca2d740078b4d0232003c5a680030bba2d4411a862280072d5400f864d16b2030c0018b4500b2178c2af85cf1b1e003c5a6815707ae00945a380d500ba18c40158dcd045200245a78379047610a406981ab16c20ac427485110e15007e02c864d16b2030c0018b450bc6157c2e7800f169a055c1eb86310366007c5a883750bba00246e64059801e2d340018b4502ae19345ac83d70c620a4c02c829716a22d4c2ee81b7035e007c5488b4b007201bc29e80cf1856173c21489f4803f06dc5af83871521003e0078b510c9a2d6400f8b610862188c3268b5900062d140618233046e2d3c5aa829d012e178a00fc00f003e2d42069c025168e00b4015807f01022d3c0698b5a801f17740018b4502ae19345ac83d70c6215bc00740d388d207c408e8874801f1b3c0078378804b03640698b61003f007c012861e81b32d4431185dd01a62d8406c8b4d00062d143268b59048a2d5414e85650221034e06c8b4d00062d140a7864d16b218c421883b90c4603cc5a885dd01de0a740698b5481e7188c3268b5901b22d340018b45046608dc5a78b5502d60a740798b5c81df19345ac83b900062d140a7863100fa03645a68431033d036601280d90bba173206cc1df00062d140a7807d0c9a2d6431880ef16c203641208b5502220a5c5a981b716be2a44215852681b301f40018b45029e18c402e80d903be045c1e4864d16b2030c01581ab0526178c5ae40ef80fa000c5a2814f0c62017406c81df022e0f24061802b048606ac14980ee83bf19342c241198482188a088c003168a01f40a780c30c6224aa06cc0030c9a042c06c82430c4503661718111088e131c06c40d3846e08f45a88b4f0bba1222067c63108862d3c03f8c2a812f35441f1405980060ddc5a24003805a025c001815b16b1000e311800316c2090c5a68059047e2d3c0b586310ade059202cc62300062d841218b4d00be033c5a3824516aa08fc5a782d102d608e45a885dd0cae01f431880c3005a15e46ea8db11ae636a40ef81190762117402c40978c46000c5b08243169a08fc5a7816b04722d442ee824516aa033c5a380d301a218c44b8896f085210ec5ac8653012e0592001c62300062d441198235169e2d3411685790aba10a4506455d845a15e4311800316a208d45a68233169e05ac2ae802d02b508b60678b470c46000c5a8823716aa08cc5a782d1046a2d340b586570c62030c0168db11ae6077c08c845d08be01661ed887516b5000e02c8b5900062d34311802d034e056a02cc003169a0164548805b019e2d1c311824116aa177432b807d0c620ee43d08599045a0cbc5a4422d8bba372202cc0cf168e188c0018b4d04822d5411d8b4f05a22d545a4832f0bba066c0d88b4a8007177432b8623019e2d1c03e863116ba0eec0018a910ca217744f7848916962d3c11e8b55045a16b2001c65700be033c5a3807d0c621e846a2864d16b201640018d7a8caf033c5a381471691194e0a88631018600b40b582d10912283408c83b10af20f6c5ad8db110ea11740ef4651885a2d7a21ec43d088a1332326c02d06f518c610e8623803e009405a422f891a12f423540f3845e0f5c21880f28c3f08e405a460982f207c22eec0c11691160605f8de68a9b0eec5ae4377852e06cc5a941a180d2010405a886f043a090411b8b4f169a2d440b581a102ca16042a6860908be0ddc5ad45d98082161a2e6c58716a117260ad834516ad0686020842d06662d82079c1a11aa203ca126c21f0499170e6a5806e8b5b06f45a945a780c602d22c4c14b04461652114c07f045236a22c2c56516b1092e2e4824a8aff052407f8b448adf10bc5af4565876e2d72126c1f50499122603f8a1286ef01a4216822110de2d3c50685810a9a122422e8a30800b173429d800506ed157602c8b588a971dac2d4420d841a05ea292c4e906320bcc27e84910a4914be23e82571a21148e5b889928a17213443c83031075129e41a88c9060621ca245c48b10220c3c425448b86160c243fe445b909a0c2c18487fe8227044c0e5444b8f0e21fa21cc3f719610fce1f981f903ea2d9a1f9cb6303ee2f9a1eec8ad0e9a03743e5421980a603aa046c08d04310e5e1cb842d085e29ea1cbca1b085628421a1c88906271484473422b8456122a183c48f188900360068374860b035408f429f904a218c18188ae83a7219c41583031175043623a8c250926128a076c52102e6270436640798a421b32020c0ed03a601041fe849509ce01e4223404180821484086804083a70a7c0e9804108b21aba176c4d913bd0a7e0e8804084f314bc13e41358122037409a42778cce195c36986c30d661a5c128c1d50112020c043808501222e645b78393021e1a820ecc6810ca619ec342839303b107fe29081730aba1b4a0ecc089010602140ed81d9183604c45bc41d98112020c04281db178d023600a80270119074e290804083a3148436440ed82e60102046c2570329010602080798052))))) (q (q (q (ReplayFast.packedGroup 6 0x1b5435684b30d96196c33a8557048e1a5412f80b3063e129c0338065004213f406c84810da207c41fd852f0cca07540a58297052a2fa2123c457093605d4145817f031e036c35a86c506be0fdc52d841a80e3129c24d80b300ce019415982ad04da0c8c246806700ca126c25382b304da1a5405982ad0646275433a830104b2091c36a84b30d96135435684570902124436883fb0d760dcc21980710c220f0c2d986bf0b52042c1f344b38daa275c25944a78daa129c36584e70965129e35d86d5094e13a4259c51d0db5129e35683730daa115c03480670d1a31e42ab86d50d5a0dcc22b806900ca0a6460644a186be2f0224dc2b90aad122e27288e0891309742ce81230c5a05fc1fa8c4086eb2e9c0988c388423084406e837487db1d943ad83ed0ead12163bb832288ff0e4c56c4473917223541f688be8653135c194446980fe01ec0408b98878f0f0c45243c589f21334182c3c7078a00c2172c2e50609118646b88f506be23f222ecd2d09e5111e22989a28887339c64f845f19c110ee0a6815717c5017e02e805f17e110e614c8c06886b00dc51f4073870a01ca204c2f903120a42039c617007601ca061c36114b6030a202c0dd077e0d842a243a585fa0e943a9438b9a322e7c1c543a585fa0e943af81878a0a061a1d2c2fd0eae0e943b084e10eaa0efc17c873d05ea1d1412e83f30ea10e964e083a487e70f8c1fb892c87c711541fb8c7685af09bc193418784ae062c25781870945077608782d6830f0bf4282818b1316061c0ee43df8316095c5d584a3030e12bc0eec69f03b90ee628f85210e6103ae016801b01d50e9617e8a6286fb00e412082468433345c10c42d786060b5a1bcc505189e10921bbc7a90fbe227c15d881e86eb25e413e434b8916129a197c4c109721314265860881a3034407b41778992130426284cb02f205da195c11f07d50ca626c84d31055093e0a3824e83bf10140ef41fb89b607ea18ac4d508710c4603f8ce2847f12d411f430d880a33ca171c47517c10b4623a8cba859313441be42b588ea2c82129c47d04a50a764fe8a84851f11fc52e426389de30243f2424f81722c7a126c0bb0a81091e25f84a0847f12f426484c3022d08b61fb8453045a346211ec22d105908ee2fb89b08473114c1fb8361146608b64b685ea84570fdc22a843284530dcc66f4215836e110c174421181ba0f4203ac54300e907ee1fd8483086907d645780dd0e9d077e24d866108e611e428a41dd8436084417a8c7a833306641f98b64836f09040d541a78726264423041a1830218142ce82630831067e14d8600833b05240ae419b88a627720ccc08b07e62f940fd8bf282df1f543e783610fa105960fd81f71891056606e86ec82ab0854243414f876621f20a5c46312e60b52093c24f17fa0ba208ec0cb02410466025809c822f0d440ad41118f92203207ec88f103a0aec3ec40f3859a22c2077c35510e9036624884fc81ab13dc31340d384aa2762067c4930169030e1b08416815f099416480e90519028e17e8140812f0be40c4862a80b302240338924807312fc26582b0804b133c4f0401f80f6087c0fb8d9a801f0e4c38883de80131344469400782161c3a002c267051d000e004800516b201a400f8003169a08840038a910bba016c0078b5f008202d411f8b4f00fe00946d484891ba210a434785c8804b003c0028b5900d22d7c02080b5048a0092007cb5f001e2d6c0408b61000a2d64004801f00062d3411080071522177402d842d03422d5401283a50d56067c18585931b9100965aa815916b9003e002845116b100260028b5900d215345b08b5d07662d6c6c88497100100162b28003169a15bc0038a91003e08842ee809716bd000e012823b169e090c5b0801f0bba001c5488b5f00062d2c15a824d08ba117c2cb8b5b1ba22ce43478b568007007c0128b5f0006001c548824116aa090c5b085dd034e06bc4008b5316b2003c1c385990009000e0b7801f000e2a44012823b169e090c5b0821d0162019c0018b5b08be00243478b5700aa00c41a2834b16b211cc1c3842b034e23aa012c06716be010405a401f96a22d7c02080a3003e0104216842f16c22d6411c85bc803f00940038a9100d22d641c386e5000e2a44012806916b20e1c0338b4d00ca007c2598059052613ac15981b91696067401c85c280b3009402c80b313820c9202cc0071522019c5a68065003e2d140aa8b54804b01645b08041000e17645a6875d016a2d3c012823700fe28345aa8dd50a9a191c5ae40a38b0e2d3204bc38708110166020861e800f001c5a881bb169606d45a68b5f0082018c02c861f16c210b44e7857d1bf6028c05281bf16a62d242d3823716aa0a5419583150a222d7202ccb5f0082169c0038b51036a2d345af8b49043a08e411b823316c22d545a7842d02961534244400796be01045a480630bba02d410e805916c202bc0d881bd169a2d4c02f842d066a025c6e48b5d0b2e16641dd8dd5000e1e82057cb5f00b22d840208063016a08742ee824716922d2c0578b4d036e308c0d38b53169e084419a809700fe07d415a86631b3612143c240af96be08742ee8b49085a059c0b285ed1baa07d42cb8b4f0b7e08f45aa405996be010403180b50bba091c5a48243047e09145a68b4f16aa0cbc02c8b4b038607740cd8127053a) (q (ReplayFast.packedGroup 6 0x78405a445b88b6142a2eec393182d044e08981c88b7b0fec4ba446189aa11822cbc6f9140d163e2c782bd057e1f1a2c7c81305821eca2c2cb6d0f150c96192853584ce0bcc0ba864305d113c62ee86e089370d84450424b8a42147440c422f845e092c23d851101a616f2125c22f0495118626b84d9104d08be11780410b0a0f7e0c78c410992126a125c4f1021a092a186c47d07bd09ee06e827a85db0d6c230422f8b1e0c342c7822f00a2149c27885e909b2096c2cb8521111a0fec44283bf0a6a178c17645e98a42201a2c7c58f08ae13c429087c68b1f17a422b858f04b60af426c845709e21614290889b06b622d41df8d190a6a17bc1fa8583148a31022c2c45909e216122f6c97f002517a622b84f100a2148440945e382fe177e1ac8baa8b1f13c429088a885cb0b9424340f3831e03ca2b2c35b02b113c64e086e10aca31fc27845198b1e1462278c5651382004c5da817f13620d6427885dd942a0564531453b84b609e2262c4d10c260bec07380f3098a14ea2eac2bd0ba917664fe87b10bab0afc3e2402585fa00922aec4d709aa148445a428f830e0a3a028c55d0082122a026c04d00a205122e6c3fd13a60d1459b45c9863a12644e445c787ea27422e1c18f0c5516be2908b1512ad15762ae823b0b5d00ce019800a8b7b010405a42db916e1f0442382db0f0116be28e8521119e115c448455d8aba159408685ad88b216122d3c25702be11f417e84f709f238ec562459986fe02845d042d589f60b522cbc52111151646290869a8b0f147446745858a42230c22b88888aff124431a40ad84ae02b2125c24b08a6116428e88ee8afb00bc0f443958992175423640cb8656032c1f5403380660e522bcc505094515be18b80b48abb14842ae45658a4227042aec51d11221164464426f84de1eba2abc7e90582232213cc3bf01ba09e22a6c1a30306071a2a2c18d015d150e28f88f28a8304342938a228a231474288453d873e11aa29dc14502be3052293c51d0a4d14c623e82fd14c1149e08685118a422242125c51d11d107be12f81d5049505e60bc81ee87c30fe42da85b70b5607b42b1841d04020ea423243a795622ba2140c25b0335092e1c983c3021e287c1f040fd8502092a038c0fd00e2201c15e87ba80e30b040384355945216d2086c10d06a9000600083a6878b00041e2430580020c12287c0010a1d067e000819e854f000415340cf8002033a26dc0011b21092e000824a8967000461b433380020cca253c0010e85126e0008c50868f00041a3447f80021c62233c0010dc5111e0008c04880b00043ae4343800221ba189c0010e510a5600085fa816b000405a4031800200c2101c491091904360868889111e22041b08885045a2704445410d86860a5429087d904062384086827d077e0f3c2f785830eb228ec40e429586260434290827d11c20efc14a83cf01b60b3414542958bd6155417984d101aa23c4377817f05290d0e189810d00020bdc4b184f505aa12c460780b485ab0bdc0af80d502350ade2f483ce847b099c166890684730f9c33883e8821b04341aa416f88ce2202086c2b7021a13d40b7800905aa0d0a0b7c23d13820adc1a1816f04ba101429082391101101646c88e111da1d4427083f708090b5600089c101be261423f82d4847b08f415b810d09ea26144e08343088e057c16a848b800211fe2748718888f00044c284b10e310b5622382d51102223c11cc8850472222a16ac52111c2207447883bf06060b52233ca331109111e3bd85210f1908f608680df8922123411e80df097e13a417182e707cd035e06b83e885ab0fe40ea82d488731dd45ce441b8982132413483b981b2145c171430d8a421eea15bc2b710b90b5612f82d50b6a122c2d7410d821a220429088d8821b0434169c8e30a42221a086c30d068604341aa89c107820d84169888f111a111c44542d38a4223c447688e109c20fe41c983c106c211fc51985350bd60b4c501435591ba08be2908882821b02cc11783a1005e0d54171810d04ae07a2117c475092208ba186c85910aa21741868361045a215a186c9c110b50ade290884283bf33ec1868d1503bd0a6e27083f70bbd05be3ec87d10fae05bc3ea822d0fa50a561668174800b05fc06d800484fb23743da88e6848f00041828c3d006108f626384bd07ca119c246421380020a6a101cd0911b907c607180010fdd02ce23a8bee80e31e9c3ec40698216381a033c35f07ee08f2032c0910405018e0a08953027d008617e82128003008415c800100ca1b9a011c14d02b9008601082b700421484010827d00c602cc34886e700460c7c3518303048e07c41c38070804701a40338175051605fc0c780db0df61c741af83d10bd6155437788370e56008c391427d8042018c4ea84e907710196290802080c714c40108063142a0b0428f873080c70084516806700ca13a4159825900420a5403182c10e0a1bec51b81c702fe09f42d18577177e1bca14ac6e7058219da123c06900ce01945fd8c0283e3019c032806315ee0a64561400988fa00220a5c3f7018501c60338065197210e463940218daa02cc03286ad09661b2c22b80710d1a196c33a82470d2a0c7c01086db061e301c36a86ad09661b2c038865b0cea155c34682470d2a008436d830f01660c7c22b8067053231ca010c0710d1a) (ReplayFast.packedGroup 6 0x2ea202fc17905e60c8417c81110a8213fc268828505060a7c02f837b05da00a428781c8850b05e417983210a820bec17c8111050a13c4146817700121504190845f06c602845d4841906161e8a142c4ff09a20a1414381c705da0d461b1805e85db11141a8837a82231504225800909e2044200fccd90876007a02fc2ed0bf5007e66b8c99175e32b402f801f19b1115e400815b005e074a0e0c50f03810d2e0c78c4109920a32176c2ed16560e1c66942ed87120e0c59641f188be07c422b82ec853f063c1b140938832024a088c34b08b6142c14f8067022113160c784ae89131484404443d90e207543cd4179898a05e21a7c34f10bd10ce04f81448833324c62981f91751102e60c81c0869f227c40f878f1442241219dc9131222120c48a432587ee10cc2a88418861f244c19d8860847b32dc0a241d388160ad2088c11103a5007e1db801e8223044418787c9108d0856466851f127107c622b8459121905e610a817904ce13ec268877703e20d441a7834d051608f408184ed087a07241688255064908560bc828b0eee07c4017823d04ce13ec268810301aa18742448cbd0a32085210dc51d13fd024e5958ba9129e024a0bcc21b02f1117e2b58597121d05e60bc818f08bd05e62e3854106c6026c1908643001217c4225856b175205e460585de82f315ac52c84d10512132c26081790bbd190e26880d48c5b116422a856b0c5918de0488ba88c5b2ea4480879d01221d822f8c009159917b628f89348bbf324c2eacb6b0617298c28f87890122227a14fc29f0f2a0c2418587f68b8f06344a24235839608d40e345b38ad620dc37789368b2f0d6c1af88fe8ad70d741af88f68ab319bc0ea86a68a17116c22a834a89e32874168848f18990ad623a82b508d512a61cf832a89132d0413081c8885b28c450e880085430a844f4838516ea000c216812d178510b65e68385179d10ae215842d085e332a215cc65085631b2237c46d08de0224109445f88f62cca20bc4eb107d0aa608688df0552236c5ee88e487e733b4674845f19450f661ad8bbf07262e321e8c35f14b626fa1c5c35b17bd0cee0ea8790862b332c636842f19a10b6e1af8bd11059094e1ad838a81af28ec06b83a3047200b408f4071821a1f6a004c00900e2203a0b7c09d04a501c618a816f062a002411782db00e214843d2880b16861cfc27980dd0c72179c1e842db867601c616d85d706ee01c41ad8bbf0bd61564244824a8677133c290824b0f4a202c5a1880d08f6270449784f3077e204c3f9833b0c6d0f46405883110190c56004822f0a422044405831510190cee1fd852885b70cec3d640098a42002436983d107be0b6a1e8c5210012165c26c822f113a22dc45584f30c72179c5df888c85b7148416d439d8c0a179c20b84a9079d0b6e004889d118a22dc16d88ab06c208b42fb88ca85b7002426c822f0b2e10e4455408d88fa021c041808d042d0a6627c85068013148400440f3859a1dca004c00901e605be0c783df17560054014836481e708bc28e80f3057a01d43e089c100e2163c3d485d7177e0d6c2f5855919e103ce00480f3045e136427986390c7a16742ac829902de179c23d82db073a171c5df825b0f790e763df88a90bbe15aa16dc8830f76096c2e3429993622ed44e0835902fe13c20b7c8a305b61f02004c0090a16194c2fb88c307f6229c45984d9045e149c1b9816f0be218441ce416f845e05ba10dc47d0812062412b80e9013a086a004c6530572142c26c822f00120a641ec87810a4e16cc1af8adf0c160ef41e3857707a20f9406d838f05160db40ea884687b308bc18acae10a4d0a6626c850b0ca608bc451816f0bee17c4308852711520dcc11583150902065c14c83d9077a0f1c1f383e510d2114448e4009857208bc00483c707e62b7c29343f38bee241c2938893115209641f9416f8bce18140b78650878f1e5c1e3450b845e142c15e85d50bae1f0457087ba8a1703cc31687c50e96229c2f680dd0b4615dc285462d845e136429384f30c7218144db86508bdb1f143a58ca7114d16ce44288b3152a228a2b5c59d15550b6e653874681e71314079822f057a1f043dd87a905b6175432b8bbf06b617ac2ac851d00ea12264e08cf10b1d0b6e2b5860b0aee1932079c65301e608bc329865b099e11ec2f6892f05fa190c11784d909e618e423d85b30692171c3e082db108e042c24483e70f2d171e2f383bf1a32171c316465b81e61364267847b0026270445187bf110624bc45484f3108a18f422e85590bbf05fc2ef8cf08ca708bc32d84d909e618e430285e702df194c4df816e8cb708bc26c8b1b0ca31944453465781e6175a329c8a7116622245df88988ca3224c2b588828c87096c321400989f20022326c7c10f7a28cc3df464791260e4c452464384be1ee2318c51d1141188e27a8008886f043446f4235846a06aa1cec43705320e7230fc47b1a0918261b98ca283e3099c0f8454d858e15320bbc4b902ed0b9626082e48553043447440d18552034200fc0bb003d058e05e81628593259416445898182162204cc58f0131180629087bc8bf7335c598838519a90b9626582e507cd17de63f89c10a4e08bc28e8abb0a4217a637082d915c222ea2f1c0f9038112160588484878f0f1c451450b916620c445341f1859a0bcc0f8828a83c3))) (q (ReplayFast.packedGroup 6 0xada066c2cd0032007c315850500ee033430f41c1842a0b644608a47072605be53f8b6b0e1904965668a4706ba288a074c93b11a20c2443d407780560b3400c801f012e1dbc0c780391816271c1b180af1c7601da057c45f04f901de16c88c1148e0e4c5d985d51939015e16c88c10bba291a015c057005613dc26882870c4d015e1668019003e02bc1668019003e18ac28280970056038c02b81c108de040c18e4057803e040c2a6402b80720064166801f04ca1dbc0c688bd005612f410980f50f0609ba015c2cd0032007c3b7818309ee099404b84d1056a00ac1a983a080570b3400c801f04ca12fc0158d5d064d00ae1668019003e025c3b78183007213140c68125138e074c511845f065e298a00cc019005603a4166816f0056006407482cd007209a402b826505d6035c1284057821a036c02b88050471015e22f82a900ee097c56e83cf0bd617942aa8dc5069e0f8c02b4269831e11ec21341dd8a0a0de42128085094d062625f84c1097a0a24282842501962e041a34019805603a41668019012e062417c890708f2130468981e301b30c7c06c40198afe006202bc8770ec2249c0ee883880330b3400c402b8056015c06b802b00ae0994166840905d600e4128c251016907be21e893280af0b34015805703de00e4086845f06c610244c282e5051a05fc0c1818d18160c141f2838f100209a42d986030c1637142ba83ab069d09a649988710f36246449881d506e6326a0f7c18f01e60a4426584c904d614142128b390655015e01c82cd081200ac1a580770552097c1288363021a015c0bf85b30c06182c6e285530aee0d3c14d8bbf123e1e4c510886480ef23fc49988710ebe20cc491879b03de246202bc2cd08120a3426584c904d209ac71d837f06ae00c403b80a100ad00ae2bf82cd0812106c015828c803300ac00c42518e5e197c353866f0dee094438a416f83120be4483826902dd0d0e1b983f2865f2dd465a80028537200c4198771105e25ec41e425f9046242c4848911121e218419789c304be0a6a197c82312261e44510886085f7095c23e852f0166034c19742ed883a1bbc1fb8936855f119c17442a98f121d3440b889f1172214445f81ef11a1007600e8d4109f900e601c80970c4604420e3c31f09f900e601c861f0072063c17682c70ede170c28280cd80a6109a02cc4af001100e616680390bee270400f84eb03520c1a01cc05905da00e4166828b01b6149402881c68073033402c82ed00a200e442780db038f164428e85210dc2208406188a080730bb40288059007203340c682a903060b340e3838f055e032c0b98304855f06340c18d2b05660abc25f83e4856714140d2849d0509071e02881c70a210abe13282af04de1214182832a819b0bb42c582ed00b2172406b852104ee02d201cc059019a0bb40288039055314440e3851d0a42230416c8393114100e617682cd0ede038c06682650c66016402880fb0a22071c1c7832b06fa0c8c01c41c78a3a164429086e105b216141b640cd859a0bb4132876f09d2033415980f9038d033617682cd0ede0994319805909a218ac27f84e90b92068c06b80b50052103c06641e781ea1db202cc2fb03ce0bb402c828702fe134415484750531016617d82ed03ce05fc166828b0686124c02c82830553014415442838b160634104832313420a7a0e9c3f106d612cc0e94059859a0a2c0f3834305da162c4e3817f05f606c422b80510212183c02c83e905050d0e17682cd03ce063423a8285068611bc23684bd04dd0d0e17681e7031a0b341458475050a162c17d818302fe01440438517055a03d414f82a98a3a164429088c10dc22f7445042838a3a0d8c14182a8850b06b425141e785f60b340ba84d105da09943b786330a8a038c0be8475050a00bc0d1840d0742079c235428585f60b340ba82ed0ede15140718475038211bc1428b25090a061407c831d893e072a142c4750382033c23741e7893e070a0e0c5150a2e30642f182ac82fb08241098285097e032c1cf8031034605f40f38323055a03e40e0420984122c920cfc031073e067a185c46f010e084c29e803085f715fc176c11100120b3400c800908ea044424882cd031a00ac14580e308de0d0c286402b8222060c2488203097a0b8c28b850c803305d423a849105da0064015826908de0a3428a8103038d0bb60ba847509220bb414680e90206038c237851508150bb626084c90771091e13282af0ede05d46b4824685d713a418e81a5055d0a7e0c183050952111a142c3c5034626a40be42478bc60aca104c4c70f85039e17d80e70b8e10ca0bcca3d048d05de08e82ea82230b3400f405f8a3e233200fc1790a0a007c0c783df002a109a00fc17905e60c8417c82fb0a82044402f82850e760d8c0bb817905e6150428282fb05f20a14088832100be0dfc276829f037606c4251849304120d8c39d80ff003e16b431681f111fe1d7c31b879a853f141414f84a30386124c0d5826902060a3214fc2f905e613fc28284d104aa127c081828d09960e52142c05f02f20bcc17c81110a820c841bf835085070a8453141778012117c2f8862d19a9017e0bc82f305f60be40888541064213c4004805f0e7605dc14f8c0b08be0a0a0bbc17905e60bec17c811109e2017c39d8103051a05dc00485410642117c1b182838bbe) (q (ReplayFast.packedGroup 6 0x634246402780e2038400c80510822005401381950156063c0418085027e036c06b80c307f207fa0cfc6af058219e20c7c67d05821ae20c6c4810455052e2698a5281c30064208852701c2122c290818f0a3a052c370822d11750386275805103522704183818c80e3006415c80710352095c23e89c10946125c0cf802904923204070419f80e205d623e82570946125c05a414b8a3a065a038c47d00a2104412b84a302960bf42d3896306c627b45378a41052a0cd40c78070829701440a5841104ae0d8c23e837f0946014414a810d02ea064466f852106e61b320c8c67f0d7905d6208810d0a1205d40c84071882201c20cbc7ed0582233a038c51d11220b040384191831e0d7c16087dc831f0d7c1ae8892831b104428e85210bd2149a0a5c51d0a42052c4504189897625220c2c01900e9039e208801901ce1ea40048189015605fc244825b0a42066c0c2889a8313039c30040f589b213ca073c52101ce1164055810d08a6161c0c2822e81cf039c28e80750012124423a89c102ee163c07a835d031e174467840e78a3a039c05581890012124423a89c1032203d20c4c00902fe092c12d819b119e06160c682d1091e06b461440e78f4a136428e87cd1382065c07a40ab80321484055805901ce147446486c90915039e02c80ab0bb21474464800901ce20443e2874b01be270445383c7111207c407140e780b202ac3a587c50bb2039c45340d78d660b0433d40ab81ae02ac02880590a42149c44988950c6215fc570889c81eb043444840d78a421474055805100b2035c27581a90a4e270400c86e101ea0f4418382d881af0064055805100b2052c293836302ea0dfc0c288a9114615fc1b980d71c7622ac3238cda830b00640288185116a2b842bf88ca830b0d841fb822d19fa030a0a5c6e101ea052c46741778b8a1f0415f87ac815700640bb83770012016428e807501be27042778099021a0d741f1860b0aee02ac2eb417782ee116402c852682ef06140bb851d0312270455b4189801200643008ab701be06220bbc009015a14740bb82d1091e30a40c680a1138206cc2d78ba682ef147400480ad003201640bb810d08c2065c29084f30c7218140d083e30f09065e29087c716360f8a0bbc5210496285446781770f15061600480190a3a061455b80df03be18040c4c52108c2202444d818907ee0e9a0c4c897078622520c2c00908ea01640c482570a4e06340c284910323063c31c8124831f0d7430285a513720eac1fa8aec831b11d44ca4185803219640c28521119e0f8c306858303ea16c20c4c0090032016427884610a4210e456487be830b25044294183803219620bec09107262ef20bac41102e905e60c083e082ef0604140417586c20d7421b416f86c2107a092c55d09e5045e4c2847e8223135c26a870281f30c3417f40f583ea1f3202ccbab00b2133c62084c3099212f4317801500920b2c28781ca81e7040c11e40e988f6133c0c840e781ba12944e284f281c703745fc8ca6819b124423b40cb970a29f204bc8f701221e42049c85f072621b201cc8ff12460e4c499402b913e23441c988be803f007c41484e11071007e27184e51235006600c801f05e6099c01582c703522a5c07d8d2a805700e4088401f8032007c015803993820062015c11104ca13ac0d484170a8a09bc2428323054e0914224401f80320b1c4e081108033006400f82670c25007e166802b003e162c00c402b859a00ac00c82cd01cd00ae17d890680330064166828b0eee00ac00f80b50ade06940c28cfe80570b3400c8267120e00ac13382f3007201de18d8466805700ac166801902ea06340c1877702f100e629a84990a1900ae16684d10032099c0ba8183120e0a2c17980d502ed006600c803900560b3400f80970a8a026c0798363015e03d4071817d00ee05fc0c18c0b02de0cac18280b100821cbc24e844280ef05f407a80db00720b3400c801f005603cc0578363012e151404d84f904ca1344139862b0312068c0d28261064601dc08b82b1024a183c07c8c4f01260f1426680e900821bfc1de89ba80ef09840d2819701b6026c14984bf01960e3c4008125093a01dc0da857880ef02bc1b181c1067601dc10a82d90906033203bc39d0c22085416c8a4703f601da0c4c2cd0032007c315802b048e12fc0c482ad0c1e0f9a0c4c323048a08dc2bc417d81ea038c01c82cd0032007c04b802b01e615140be817f030611d418584810926250c0cf80410e121bac392872106e20dcc192417d81ea038c1668019003e00ac2a2826509a205f20c2c0f9055903d601c82cd0032007c04b802b01e602bc2a2809b1a561dbc282817f030603d460582b302de06141f5832b0c1e079c15682550f6d061618284850ff105be1c78801024a0bb43018553042a05bc16c40f5803e1dbc2a28209053e03d40c484bd030a1a1c1374189803e34ac104876f0a8a0a7c07a8189034a02d20c4c505003e0a0c156849305be11b2079c54509f20994268818f0b8603cc07181dd031218ba0e9c90912220dcc46e412591fe1d7c3cd8919126207bc473809106e62e5a066c93508aa23ca03bc64b11e500ae03b802b00320b3400f8097007203340c780db0249033601c802b059a006400f809700ee036c06681248383331459d8bb7058a151c30c4125959a049437081c115ba) (ReplayFast.packedGroup 6 0x5240138bd301720382025c0f117d5008e6328a091416008c57a8c6900962e2401ec045013e057c3224023807a31940138bd300d602f404a85330a7214dc011812902622e2404e869f0142006c4d583a318d200345f5860f10d2136c0f282f515f1008e0118c68812b009c21a8bd2807b31940138bd3183a031c0958147007a2bd401b80bd016e15cc2b88dd11ae601bc08a8095135502de632803d15ea02f40138bd3183a051c095815c807b30740138c69007a2e240228063013902561ed8d02809730b403d83b700c2009c5e9814d017204c42f0821d09b500f60138bd3007a01ec1db8061018e054c0978c2d0172093c30385e10ae207cc10e8d73022a0a941ed82cf039e0e842be8c54806b0f5c06640278096009c63183451081009e0818af501922e2401a80b7185a31a408c8c6707660d041d48095183a009c09685da804f319c013839b07b60472096cdd10c31025609680948233114402540c9804e0462025cc6502062bd463480fb02ea2faa013c02718c603245c48c2d026e30740a3812902062bd405e8196804f03245c48c2d026e30740a3813d009604a435481351412282c05e815d0ae614dc6e880271886160462f820f0a0d009e0bd820d0416317c62a8027062103260648c1d0272064c6318a0b13360d8a064cc2d0326318c12785731b1e210463480fb068a2fac63280c91485064e0c980b70269064e07d8beb020604a457a8c2d032606720cbc15d032715cc6e88e0318d505d663583d7070e03b209ac10315e90386098862501e1033607f8bea81330e246354077933e267428340718326048a003c1cd000d019600488d1107a0c0c43d405f878203745594025804a017c00c87eb00e2244446680190fd61e7402f8761013201dc13f85a103da033419c80651201033602f8761013209fc2d18567026a240203bc21500321fac04c872502fe1054498848b175620e41ac8a8880bf017c43b82f709f6266c498807709720b5203bc21500be21dc17b802500ee0ba402680cc80ef0bdc03b40cd80321fac02f887709f60bdc4cd8931004a1e740c0836706c627e416a405f804a017c49c80190fd602640668931082a048c2cd8dc50f3a05d40cf893703aa03840cb419f80be24e42bf817580be24e400c87eb0132033449884150246166c6e2879d059e233441c8cf51442073449b82e308ea12f406980d8819b11ec02f89390f3a00643f582cf01322334392848b1072034c58c81e9019a24dc0ea8a210b6a16dc2cf8563024605fc62083f5097a118c24081c6804b233448881a302ea095c43b88ed003224043f58d6706b6067c3b0815f004a0d8c51c833913cd068e39282950429067e06e80991206168c2bb8831123502660018019013105d6392831308fa0bd4488872511da24041ad81750bd6156c1d7808b03c2085a0cbc79d03aa1fac20a8bed0c82048a0c8c0190fb1063e00185d682ef000c2ec414f800605dc3f18829057622e204ac3410752053c29f8094804311f401041878006061c1608d0c830f000c40382bd111d05ce4fb85b081db03b444241718006206c15e88e081db148447040d780c202041d88da8809b03b427d82f71336013406b40fd80060262076c17103d20814605849308ea128a06bc17100320652059c4910166101417184bd091902c6190800a801b35fc6b883d7076e0034521408989a203f2013cc65076e31a2001c0190006009c4e081731179009e0018087004e061c147843f008200a400a815b06ca02242a480b1033e06440c780d701da0d6c11440b18052056c02080870e4a1c2437581a30c110226001802902b6021c0138187051e10fc0588083093a004c0cb802902b6010404480870e5e1c9438483430dd5068e2ac872e830f1a0c36482c10e41000e00c8002827f223c456889f0e9a22e43c4802b0195049e0bc8a4714c608541b9809106b62ec2074c8dd05421d52001c00301d2049c0c58058824f03a4013812681d3000c09f818b030e03a209fc48b004e231c28f85571269000e001813f091608ec009837f0142065e028851d032e148428885af11760dcc5dd413f804e000c093c48b027d032e5df835b0195000e0d1848b0476068c50a817908f6049c00986e1014229dc0d28a23066e291c531821507ba000a0d2ca7714460efc5238a6306b615a20d1c027118e147c2458934831b1f7c42f89010f1e241412e85bc80070dcc048835b000608645d8417591da246c4888bbf120104fe28e8556824f08fc680842081c3120428d85fc81871d8c06e891280e3244406e876080cf0d7c038402780ce009c06186f70e4a0104014841102b61c243758d1b06e60d7466f40c38db2270455f40678572030c136806705d602d2033c0c3027e019c12b847d05ea09b4251856f0e2e049a033c13f0032009c370806701c22abc3ec40e18dc2019c070878d08aa1e72033ca1501c21e343c980670f3904fe06182b9035229b455283170c41030e24580271446009c09f86e100320d7c10a8a1502f2030c1fb8275179104fe0ba848b00322854013813f0dc229dc070c181018708540bc80e10186086a09fc019142a104405784f1027e0b640bc8a7703021bbc3058577105a288a0bccd07117104fe45689150f2221841878913061217f40bc88f681c323cc49089390187115416d407186e6138468c85eb0ac2)))) (q (q (ReplayFast.packedGroup 6 0xa4006801719fe02d200bc47b001612f4211800d002e06b414282430882044a00bc47b001612f4210804706ca0d1400681c9163a002c00b84ed093e143200bc019012a11ec00584bd0842345c023836500120d145c087f5001a03dc08480eb0026270406985130356009460b80170046009a00bc0090056098c1bb8393140e005615d883c801711ec00a8421008e0d940148d171702108c00f800b002e360c044401788f600542108423003e002c0d785cd008e0d941a287f50692003404a801700620cf41cc8d5f0b760e04117842f124d00c623d84cf099a0a8c13882dd0a0d002e00f82b908f60054210804706ca00a468b8b8106b21fd42118349099e002c24384cd0112004c12c806e803f11ec00a87f5001a00cc267847b0692005400684211a2e0064211804706ca005c1ea8109003e27340c580a106b205fc266803104da0134283403184b20254004800f012e148c108818e803f13d424380d10999005e014847b099e24bc009848b09ea31ba00ac00d08f6133c1fe8015025224bc009848d090e126424f801702260724149800309160aac0428041164e30e4613816d17fd005e1658154802b11ec00a84270986133c264862f07fa08fc0068095003e005c04289cd0212062c16581b901360024251813f052a02742a1401f820a03ec26184cf0992005431783fd047e025407783f5001a007c117800900062c9c6668ccf1992330c5ff83b307ae01ca00fc10501b611ec213817f012a009456d801f04e600c4024890b122623dc0e9818f0726331a024c273079a17ac2f285ef0ab62ac42c1827f0006098c1bb838b107900c60c389ad11b9007e012847b084e064404a847b099e141c1438a070fca1f7c3f087e307260d6c1b98cda802f11ec00a842702fe130c26784c90c5e0ff411f809501de100c20083f50692003400b803105ae0024012801f0092064453482a101d21d8c3ad875300960e4c1ad8cda8093012446e88e30ea2223c02f881c809329a415080e90ea61d043ab835b1795005e1fe823f01de132402080490012044400181250c72167400c81d90012000c020808704e6005c22e827f05de19cc32a404981061bac150865e802f020c04c401593d6005423d84cf002e24bc009848b02a9005e1fe805500b2013c2008841002a100c00680170212273411a80030916148c527401787fa015402c8025002e130c006809508f6133c28382cb024201641fe823f01de100c264847b099e0124026c01901f10126393877905e206dc0e2849f091a015a007c3ed001d011e6088422801b11ec267800d08462eac26184c9097a0124317400d812a11ec0bf81bb0362011c71d84a3090206f400c818b196e32f407f800d000602440528097009a23e447b853b103d013656d80030152029c417804d121502a60018913009a20f2053c39303b633dc0d385f507ea156c210835917bd025e50387d90fca1f7c3b487e1012e1f8a052c0030011025e1c980ca8123000c04a8009012a2b6c04887630eb61d543a9875107b21d5a048c095000611ec267892f0026018c0aa826306ee175c08584bd08420d641e589870bca00ac1c98dc5065a281c2d4887a801b11ec58c80950ef2006471d800d0122004c03180d30001024623480a5012e0244117837517b5025e6188b9302622f52048c22702d602445cd8b7d174a2e8c5b480c1029a0ecc1e983d70b8210a42cc4091812e029c04881f70fbe03745ec40a78f1a1e3c2b28768814b029411787630eb61d4c39c83931746322c0fb8ca8814b323c6558ba7134e24a4113824c801f1d4c3b18757001e1d6a04eca77024e1b8204cc09900121474290827714761b7a04cc0410cde197c39786f702fa1c5204ac09507fe11ec3fa4095887e033c2e5406f94c6285413d86e0809b096c13c821106b605c2025c75706e61d42022c02f0036065201ac48d048a121a011c54f0629003661680b718c631a40a6802318ce009c5e9800d014e2e22006c00d016e31a40a6802318ce009c5e9804b18ca011406b804d1b1e00d44d5404d801a009c5e980b718c6010c634814d0046319c02280d71b4e37440378c01012a2bd2025ca0914160dec00d8a04806b03fc01a804a808b02dc631802318ce31a41d9802717a602f457a80ff17d631ac0628383019100360068af5008a0254632837b043a013204ac03518d1003605b8c63013202dc10e8c6318d20034632837b009b00a405a400d804e2f4c02180a500de14cc0118c6707660dbc324800d17d6013462f849f018d011605b8c63008a2bd404c80ec808b0114066404d8446087c1128c6118aa31b40438614808b02a40118c67016e318c1a0802717a6010c634814d010203140788011012a2bd404e8b89008a317c10f8c550386082c026873a808b01140dd8c4302d2081c62a4095879214e404a40b7816e2fac0138bd318d203840788d8f0ae6046408e80a50339047663480b717d603840138bd3018a008c63383b3029a0204435864f0172317c5c4825702f503861eb811c816f02dc07f8af518d60e1c08e40b7823202dc0708c69029a009c5e98037017a17fc03740b7816e03b208ec6a918c904660138bd3025204c434f8b88822b16fc2c4859281c303fc57a40c994860f5c2af85cf0c2d008e22880231859031e2158c6a814f0ea405340b797d61aa45418c64813b) (q (ReplayFast.packedGroup 6 0x1541b1806312cd00be080895900060034267850309a203ec49f8d0f004e21a40a0801f81ce0f7200dc00d1482286411080bf00b601b44f685330292011c54383b308a22a02008c4cf09a2009c0c783610055003624f801f001a015400881ad036a06cc00d896712b2018c0018b810469004600f837f003e004402a84cf005e0e5c12b802508b21e62017c02f037e007c2688a79151a286452a843101f900be00684b50a0200bc01f846b12ce0034228895f00aa133c1b18060807f00341178966805f007c006802506fe015a00fc4b509621124565801b8a0212d4228846b001a133c0da8967045e0d8c057895c801b006c228801104ae0dfc168800d138229da00dc055099e0d8c00bc06b00c6005a008c055099e12d425884d103e6004402281bb06d206b459b815b003d00460f98011005e00fc1bd801b00de027c49e406f807e0dec00d86a900aa01bc1c4809f131101be04f8980807f00bc02a803f02f6007e00f806380c20e444af406187060e1c4ae403f9312260c1c3893c805f12d425881b5037e00bc2268cb7131225f4268849f072e03f2017c1b5096a12c4335837e8023018c0f98011007e015426784b5096200bc0328a650712257c0da844d03e100fe0088a79005f08cc1bd845106fe00bc16881ea802301540088387070a0194537401180c2140c280806f140200fc4b38065036a29bc50c833f02ce040c07f8077150e27b44de814d018a0f5c008406f80aa0e0c1b7808b099e12d4258850309a201944ae89f9036a040c2268a0f133205144f3842f02621cda032c4cf06c5018e267836300c6133c25a8501015e01bc032845108e208bc50081f9145d01be02a838503e6133c28180af015601bc0fc80f3129501be28180f312a101964fd81f9144d018e4fc81f91449017e28e8022801b002411780030019017614b881680b32bfc3c4405380a6174a02bc94d12be10c44b540558016150200ac0030029013e02a8001009a002c02780310c7a158c02c852100ae15240ff86970d92199c359897b0d850166005801905fa0234245405580aa00c431c86050016015c055817f1382043403c883703a1015e2458055809a013e1018008809b02cc274800909ce0094005804f003201343f187e7140e23ec3ec404d89d2002400584e7004a013c0268815105220cc47d881c809b13a4004800109ce0094005804d15b6013c55885e5015e0f2a027c00b0002006427484e70096009448587e11212208c48783f703ae180c46e83e311ed01361fb83fb1265012e2908021809622a400588a7009e22b400c87bf110600840cd825b00aa202a010c04d04ae22b423e800b114e05fc02b800901ce02b417e80210312078c06c86e080af002c4538883009622a44568055806218e430283e31125013e00c818e809b002c4568019114e012c45484530efe1efc0c781a1159218e4018404b915a14744e088ae80630144001803113820492018c521029613ca007c031001d01260188114802300c4008404780621652021c9050f1e075442f403d9192126c4574035869a2a3c2164033804e0d7c0c740318066148403e808100161b1c35880350d6e2b6401840358a3a00ce36b8043006a197403e807b009217e42b686fd026600ca01ac07d010200d42c685f3007a011c3894035806a19b403d807f00161c7c1008032806b00d401ec0010e66147c36b40358dea00d4040807b0e2601242fa855b0ac600f4396852d0e3e0eb41ae86e8807b18ec01e40358d4a1b5c01a85b90af60124021c7130002010a024c07d0102011e38086fc8087147c399403d80161c7a01ac52b0067006434440318d82000436e402d89f602c2013c177004e1f9a002c605073a001420f402b80060dda014c00300e9009e001829c8047000c0c2401381ba043c5bd854a801f06041fc825d03aa048c42484070b42166c02181ed0ac6371410081fd08c611942fe80bb025e0ea411883b502a236b2000c9c1004e0002006c2cb14a90006005850d091a12fc1f380010052276c0b08241043a18d431482e710d20f9440084bd00320f6c0868023028a141417e846d0012009459c838f074602bc022800d00560664016800f00ba02e40b28013195d00b661a816516fd00ae3c7864b0f35008e24684bf07ce12c427c813b031200c401e80228053143431a848d097e0f9c17383e5097a00a408f802d005600c625f83e513c60622015c50508da0e8a014c50d0c6a123425f83e705ce130418d82e1055d000606f80290056000411c402b897e0f9400c80eb0745000601a80008053040c08b84bf0e920f941f381390312037c1d180270016008a013c9850529008e00c850d02c208dc120847d008a071200fc967002f29e41c28a6e8027055c1db83d70e0e0fba007cbb1176e10c45c5400d98ea33942188cdc8017002c23d834907ca11ec4f280950745002e00584bb08f612f42108b81008e003408282b906b2108c0bf87f5012a133c00c818b14560b2c3bc84a30a0e0024240817b15b6005c007892f0026018c4e0810b004a063400f83fb0046069c1e5890a804717ac2f7855b0b060eac1c9809302461f9200fc009140e01946e0887a801f0064260804d001e0bc408587630eb61d4c5c18754802f2b6c04b81591216244c05388f6801f144c007809702b21b82006c47b001612f4210804706ca) (ReplayFast.packedGroup 5 0xe4428881704ba137c02a835f007603f427888d106aa304a01dc18f07ee12840a7403984e6147c01440378006016200ec273031e0044026801d029d00ce019801f002100ce13982b90006063c0948011007200a4225832100aa0d7c019836301e600ac61d8b2b006e147c53b8ba9011e058a01bc09f136603cc0728cc0806700cc01b802d0ff6296201cc273031e01340a78273003b015403389c101f9004646385ed0022000400b801d0ebe013402d8871007220cc18c8486807300743af80190fce000400b8011121e0f0405780e2803b0004008890f003a00ec01c82f70002005c05783631c76261c0348cbe803b013400084f5008202bc1b18203007200740f78e3b1939016e00c87e7121e004e026801280af03742a54053874a011623e8044807711d401d4049830209fa023c8b9009e1eaa006c00d0ecd01160068298808300340af403f801a035201dc00d125d00de0068142806b00343934033801a141a017c521005e000402f8055004e008401780010066116421c86308067134c26c8818805f01540138459002e013c0108acf0aee18fc28e802301ea2062013c04f0b21007e00682d4802f2304005801705a6248c4e0802512160134033891680370d7c02a4017809e2302008c019004d003600b800d020e0042006c01b001a013c02f400d803613440c7801f0022015401980ff00ca0ccc006401f899e140c4b18d1b05910036001800d1472279c4da8a57066a017200dc4cf00aa29541b18a4903e2117c247822e802f003400f4011899e0d8c008803700aa00bc00b838913da133c02a845f07120e1401d8a79020226f451a8129015606bc00d4017802e00fc1dd83b314e200d4533403f93ce003451c805b007e29c4537804100920ccc52b403f801a140459a4017802e015201bc02f150e0154267838900a5007e28084a28023004401784cf00aa0d8c01f4011805e011400884cf06c6003451c8a6b13ce053419a801f01f6266200fc4d1099e009c0018037058604a400f403389a2133c0194045805e01140238a75099e01541c2805386c629aa023ca510006133c354837f00aa114453582d10012117a022c047135e00bc0228053137a0e1c02a4047805e01141eb804700a7003426784d1096e01541b180110056063c0138a651472279c129837f08a20cd422c89c107ca11ca023ca4d0d5200fc02a4045805e133c1b1805509a2053c01fca4907122952017c02f007e133c1b1895d015e013c4a3805506de0dfc228804500a60b4415c8329045e011c279405380a200c4023c44f071901164ac8055001a255426784d1066a0424010802706be014c4ae403f899e))) (q (q (ReplayFast.packedGroup 4 0x134243404f816601342468001002e00241c9800b000a120424a8413004a186c2d583e300a9012e20e85ef095629ca008c173066201c2004c00905b100160028010808700140214025800a0092022c00514ed00fe0028178807b0014225403b800a0f7201cc00510a100de00288f6806700143ef4031800a227a017c0050de100b60028752804f00143e54023800a1e2200ec00511a90056002885e802700143f8400d800a1d32004c00511a200645038013001a28ec0028019140e004c0048763107a244c0618ca70b4615dc0008d27002d004e0028014801b001443d80050002005c00c8a0700121d8c00989128013002c0028905000a002443d8019140e0074019879f0022060409185a30aee247c4898bbf00a9002601a800b000a046c00840058016009c0028023001200340734023809e1b8402880310c721814011817f009e05bc2908630804700c431c85e700aa00b40118016805b001405582fd0089008e567804a800b008c29080048047104431c8031005d0016027859d000a060c28e8a8b0046265c42940058096007c28e804f0a421e2c01180e700a200c431c81a1142a0014208851d0079007600e802d006713d4020402d803a000c17e8129008200fc0298e3b005900761398003002200cc17b818f003a00a422580370302) (ReplayFast.packedGroup 3 0x4c01c803f077e13740058005001a17942f78dc50a52160c1fb83f9004a002450e81cd0bfa000c01e400d8002346401f40038016001400980390032009c01080110006240c091800d0302008c165804106c6292a009c021006a011c1df80230032009c008800b000a007c0c0803b095a012c1e740118026002c008401380021b82008c01b0009003e00980dd1581000602780310016001400c804f006600043be8181005e02cc004802b002e00b401b80150086003c00840378016007e00f8004802f006401b80330012006c55c400189ea0104000804f005a00640158033002e01341808035002a043c02b8036809b)) (q (ReplayFast.packedGroup 1 0x146e28583000e250401a801f008a003c02440078016001400089030b62048c53180db02fe06040228531000e028a001c01100320004010801d004e) (ReplayFast.packedGroup 0 0xc008801900022854370851f001a002c01485e50bde))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22839 : (runProg 6 (evenMask 217) (s22839,get4 s22839 0) p22839).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h64 h76 h79 h84 h96 h104 h108 h112 h116 h120
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u112 (R u104 Z2064 104) 112) 120)
  have u102 := (R u120 (R u112 (R u104 Z2070 104) 112) 120)
  have u100 := (R u120 (R u112 (R u104 Z2073 104) 112) 120)
  have u72 := (R u120 (R u112 (R u104 Z2076 104) 112) 120)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u76 Z2275 76) 108) 112)
  have u106 := (R u112 (R u108 (R u76 Z2281 76) 108) 112)
  have u124 := (R u112 (R u108 (R u76 Z2287 76) 108) 112)
  have u48 := (R u112 Z2454 112)
  have u111 := (R u112 (R u108 (R u104 Z2485 104) 108) 112)
  have u110 := (R u112 (R u108 (R u104 Z2491 104) 108) 112)
  have u128 := (R u112 (R u108 (R u104 Z2497 104) 108) 112)
  have u80 := (R u112 (R u108 (R u104 Z2498 104) 108) 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have good : Claims4 f s22839 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5427,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z6394 u116 116),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2541 121),Z7256,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3763⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5587 u96 96) u100 100) u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1316,(R Z6666 u116 116),Z1316,Z1316⟩,⟨Z2825,Z7634,Z2825,Z2825⟩,Z4284⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R (R Z5745 u102 102) u124 124),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1553,Z6817,Z1553,Z1553⟩,(R u126 Z3204 126),(R Z4603 u107 107)⟩,⟨⟨Z882,Z6070,Z882,Z882⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z6939 u80 80),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,Z3506,(R (R Z5238 u96 96) u107 107)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5463 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1135 7),Z6456,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2607 u116 116),Z7336,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3818⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z5607 u96 96) u102 102),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1364,Z6721,Z1364,Z1364⟩,⟨(R u120 (R u104 Z2920 104) 120),Z7667,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,Z4408⟩,⟨⟨(R Z647 u79 79),(R (R Z5816 u107 107) u124 124),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R (R Z1602 u79 79) u96 96),Z6840,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,(R u64 (R u62 Z3277 62) 64),(R Z4688 u124 124)⟩,⟨⟨Z943,Z6168,Z943,Z943⟩,⟨(R (R Z1919 u102 102) u103 103),Z6994,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,Z3568,Z5309⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5508 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1172 71),(R Z6526 u116 116),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2657,(R (R Z7472 u80 80) u116 116),Z2657,Z2657⟩,Z3864⟩,⟨⟨(R u7 Z342 7),(R Z5631 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1407,Z6753,Z1407,Z1407⟩,⟨(R u121 Z2957 121),(R Z7745 u111 111),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4439 u96 96)⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z5962,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R u1 Z1666 1),(R Z6872 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z3373,(R Z4964 u124 124)⟩,⟨⟨(R u84 Z1017 84),(R Z6236 u80 80),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u57 Z2089 57),Z7058,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3613,(R (R Z5343 u96 96) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5549 u106 106) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1250 57),(R Z6596 u116 116),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7588,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4200⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5678 u100 100) u107 107) u124 124),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1476,(R (R Z6790 u80 80) u111 111),Z1476,Z1476⟩,⟨(R u57 Z3032 57),(R Z7806 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4470 u100 100) u102 102)⟩,⟨⟨(R (R Z783 u12 12) u48 48),Z6004,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1729,Z6900,Z1729,Z1729⟩,Z3443,(R Z5049 u124 124)⟩,⟨⟨Z1051,(R Z6308 u80 80),Z1051,Z1051⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7156 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3675,(R (R Z5380 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5432 u96 96) u102 102),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1107,Z6410,Z1107,Z1107⟩,⟨(R u121 Z2548 121),(R Z7270 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3780⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5592 u96 96) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1336,(R (R Z6704 u111 111) u116 116),Z1336,Z1336⟩,⟨(R Z2848 u56 56),Z7645,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4307 u124 124)⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R (R Z5759 u106 106) u107 107) u124 124),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1557,Z6822,Z1557,Z1557⟩,Z3211,(R (R Z4616 u107 107) u124 124)⟩,⟨⟨(R u84 Z901 84),(R Z6094 u116 116),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1834,Z6961,Z1834,Z1834⟩,Z3522,(R (R Z5245 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5479 u107 107) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1143 7),Z6468,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2613,Z7361,Z2613,Z2613⟩,Z3830⟩,⟨⟨(R u7 Z312 7),(R (R Z5612 u96 96) u106 106),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1379,Z6725,Z1379,Z1379⟩,⟨(R u57 Z2945 57),Z7691,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4418⟩,⟨⟨Z652,Z5831,Z652,Z652⟩,⟨Z1611,Z6847,Z1611,Z1611⟩,Z3323,Z4707⟩,⟨⟨(R u84 Z952 84),Z6184,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1931,Z7001,Z1931,Z1931⟩,Z3575,(R Z5316 u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5513 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1196,Z6538,Z1196,Z1196⟩,⟨(R Z2661 u116 116),Z7504,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3881⟩,⟨⟨(R u1 Z398 1),(R Z5642 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u76 Z1423 76),(R Z6761 u111 111),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u121 Z2962 121),(R Z7752 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4448 u96 96)⟩,⟨⟨(R u7 Z710 7),(R Z5972 u80 80),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1694 65),(R Z6886 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z3385,(R Z4983 u96 96)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z6252,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z7070 u80 80),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3642,(R Z5348 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5561,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1270 121),Z6608,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2761,(R Z7594 u111 111),Z2761,Z2761⟩,Z4240⟩,⟨⟨(R u76 Z480 76),(R Z5697 u100 100),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1495,Z6798,Z1495,Z1495⟩,⟨(R u121 Z3057 121),(R Z7821 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R (R Z4507 u100 100) u124 124)⟩,⟨⟨(R u1 Z817 1),(R Z6024 u116 116),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6907,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,Z3454,(R Z5206 u124 124)⟩,⟨⟨Z1070,(R Z6328 u80 80),Z1070,Z1070⟩,⟨(R (R Z2345 u110 110) u111 111),Z7215,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3710,Z5407⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5437 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1123,Z6422,Z1123,Z1123⟩,⟨Z2560,(R (R Z7290 u111 111) u116 116),Z2560,Z2560⟩,Z3786⟩,⟨⟨Z267,(R (R Z5597 u96 96) u100 100),Z267,Z267⟩,⟨Z1340,Z6713,Z1340,Z1340⟩,⟨(R u120 Z2853 120),Z7651,(R u120 Z2853 120),(R u120 Z2853 120)⟩,(R Z4362 u124 124)⟩,⟨⟨Z615,(R (R Z5781 u106 106) u124 124),Z615,Z615⟩,⟨Z1574,Z6829,Z1574,Z1574⟩,Z3231,Z4636⟩,⟨⟨(R u84 Z906 84),Z6120,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1876,Z6971,Z1876,Z1876⟩,Z3534,(R (R Z5275 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5487,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1149 7),(R Z6488 u116 116),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2632,(R Z7424 u80 80),Z2632,Z2632⟩,Z3840⟩,⟨⟨(R u71 Z325 71),(R (R Z5617 u96 96) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1390,(R Z6733 u80 80),Z1390,Z1390⟩,⟨(R u121 Z2949 121),Z7733,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4427 u96 96) u102 102)⟩,⟨⟨Z663,(R Z5855 u124 124),Z663,Z663⟩,⟨(R u64 Z1615 64),(R Z6854 u116 116),(R u64 Z1615 64),(R u64 Z1615 64)⟩,Z3339,(R Z4730 u124 124)⟩,⟨⟨(R u84 Z999 84),Z6196,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1990 7),Z7009,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3589,Z5321⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5519 u96 96) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1209 84),(R Z6558 u111 111),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2665,Z7516,Z2665,Z2665⟩,(R Z3966 u124 124)⟩,⟨⟨(R u65 Z427 65),(R (R Z5648 u96 96) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1461,Z6766,Z1461,Z1461⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7768 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4454 u96 96)⟩,⟨⟨(R u7 Z719 7),Z5982,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),Z6890,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z3412,(R (R Z5000 u100 100) u124 124)⟩,⟨⟨Z1027,Z6268,Z1027,Z1027⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z7076 u80 80),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3653,(R (R Z5353 u100 100) u106 106)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5575 u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1282,Z6626,Z1282,Z1282⟩,⟨Z2770,Z7599,Z2770,Z2770⟩,Z4254⟩,⟨⟨(R Z515 u12 12),(R (R Z5703 u100 100) u124 124),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1499,Z6806,Z1499,Z1499⟩,(R u64 Z3089 64),(R (R Z4545 u102 102) u124 124)⟩,⟨⟨(R u65 Z843 65),Z6032,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1770,Z6922,Z1770,Z1770⟩,Z3470,(R Z5220 u124 124)⟩,⟨⟨Z1075,Z6352,Z1075,Z1075⟩,⟨(R Z2425 u48 48),(R Z7225 u116 116),(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3718,(R Z5417 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5442 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1127,(R Z6442 u116 116),Z1127,Z1127⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7300 u80 80),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3801⟩,⟨⟨Z271,(R (R Z5602 u96 96) u102 102),Z271,Z271⟩,⟨Z1349,Z6717,Z1349,Z1349⟩,⟨(R u120 Z2860 120),(R Z7658 u116 116),(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R Z4384 u106 106)⟩,⟨⟨Z625,(R (R Z5805 u107 107) u124 124),Z625,Z625⟩,⟨Z1592,Z6833,Z1592,Z1592⟩,(R (R Z3260 u111 111) u128 128),Z4648⟩,⟨⟨(R Z938 u20 20),Z6138,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1888,Z6976,Z1888,Z1888⟩,Z3550,Z5298⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5501 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1165 71),Z6502,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2639,(R (R Z7451 u80 80) u116 116),Z2639,Z2639⟩,Z3859⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5623 u96 96) u107 107) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1394,(R Z6749 u80 80),Z1394,Z1394⟩,⟨(R u121 Z2953 121),(R Z7739 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4432 u96 96) u106 106)⟩,⟨⟨Z684,(R Z5868 u124 124),Z684,Z684⟩,⟨(R u64 Z1626 64),(R Z6861 u116 116),(R u64 Z1626 64),(R u64 Z1626 64)⟩,Z3355,(R Z4935 u124 124)⟩,⟨⟨(R u84 Z1007 84),Z6212,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1996 7),Z7016,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3595,(R Z5327 u96 96)⟩⟩,⟨⟨⟨Z88,(R Z5526 u100 100),Z88,Z88⟩,⟨Z1235,Z6572,Z1235,Z1235⟩,⟨Z2680,Z7571,Z2680,Z2680⟩,(R Z4078 u102 102)⟩,⟨⟨Z436,(R (R (R Z5661 u100 100) u102 102) u124 124),Z436,Z436⟩,⟨(R (R Z1471 u30 30) u61 61),Z6773,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u57 Z3022 57),(R (R Z7794 u111 111) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4464 u96 96) u124 124)⟩,⟨⟨(R u7 Z725 7),Z5990,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,Z6894,Z1712,Z1712⟩,Z3425,Z5032⟩,⟨⟨Z1041,Z6292,Z1041,Z1041⟩,⟨(R Z2213 u44 44),Z7118,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3663,(R (R Z5361 u100 100) u124 124)⟩⟩,⟨⟨⟨Z194,Z5580,Z194,Z194⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z6646 u116 116),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u126 Z2807 126),(R Z7616 u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4268 u100 100)⟩,⟨⟨(R u76 Z574 76),(R (R (R Z5723 u102 102) u107 107) u124 124),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u126 Z1544 126),Z6810,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u126 (R u121 Z3156 121) 126),(R Z4566 u106 106)⟩,⟨⟨(R u65 Z854 65),Z6056,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1791,Z6926,Z1791,Z1791⟩,Z3500,Z5231⟩,⟨⟨Z1082,Z6370,Z1082,Z1082⟩,⟨(R u57 Z2512 57),Z7232,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3741,(R Z5422 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5429 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6400,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2542 121),Z7258,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3775⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5588 u96 96) u100 100) u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1319,(R Z6668 u116 116),Z1319,Z1319⟩,⟨Z2836,Z7636,Z2836,Z2836⟩,Z4292⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z5746 u102 102),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1554,Z6818,Z1554,Z1554⟩,(R u126 Z3206 126),(R Z4604 u107 107)⟩,⟨⟨(R u84 Z892 84),Z6074,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1821,(R Z6940 u80 80),Z1821,Z1821⟩,Z3517,(R Z5239 u96 96)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5471 u106 106) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1137 7),Z6460,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2608 u116 116),Z7353,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3823⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5608 u96 96) u106 106) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1368,Z6722,Z1368,Z1368⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z7671 u116 116),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,(R Z4414 u124 124)⟩,⟨⟨(R Z649 u79 79),(R Z5826 u124 124),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R (R Z1603 u79 79) u96 96),Z6841,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,Z3318,(R Z4702 u124 124)⟩,⟨⟨(R u84 Z945 84),Z6172,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1920 u102 102) u103 103),Z6995,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,Z3569,(R Z5312 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5509 u96 96) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1174 71),(R Z6528 u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2658,Z7491,Z2658,Z2658⟩,Z3866⟩,⟨⟨Z387,(R Z5638 u96 96),Z387,Z387⟩,⟨(R (R Z1415 u12 12) u20 20),Z6755,(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨(R u121 Z2958 121),(R Z7746 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4440 u96 96)⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z5964,(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R u1 Z1672 1),(R Z6883 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z3375,Z4971⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z6240,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u57 Z2095 57),Z7060,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3614,(R Z5344 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5550 u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 Z1254 57),Z6600,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7589,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4201 u96 96)⟩,⟨⟨(R u76 Z469 76),(R (R Z5685 u100 100) u124 124),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1481,(R (R Z6791 u80 80) u116 116),Z1481,Z1481⟩,⟨(R u57 Z3033 57),(R (R Z7815 u111 111) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4490 u100 100)⟩,⟨⟨(R (R Z784 u12 12) u48 48),Z6008,(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),Z6903,(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,Z3445,(R Z5052 u124 124)⟩,⟨⟨Z1053,(R Z6312 u80 80),Z1053,Z1053⟩,⟨Z2339,(R (R Z7200 u80 80) u116 116),Z2339,Z2339⟩,Z3677,(R (R Z5388 u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5433 u96 96) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1108,Z6412,Z1108,Z1108⟩,⟨(R u121 Z2550 121),(R Z7275 u111 111),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3782⟩,⟨⟨Z247,(R (R Z5593 u96 96) u100 100),Z247,Z247⟩,⟨Z1337,(R Z6708 u111 111),Z1337,Z1337⟩,⟨(R Z2849 u56 56),Z7646,(R Z2849 u56 56),(R Z2849 u56 56)⟩,(R Z4308 u124 124)⟩,⟨⟨Z599,(R (R Z5766 u106 106) u124 124),Z599,Z599⟩,⟨Z1560,Z6823,Z1560,Z1560⟩,(R u64 Z3219 64),(R Z4619 u107 107)⟩,⟨⟨(R u84 Z903 84),Z6100,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1839 u40 40) u44 44),Z6963,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,Z3524,(R Z5246 u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5480 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1145 7),Z6472,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2619,Z7362,Z2619,Z2619⟩,Z3833⟩,⟨⟨(R u7 Z315 7),(R (R Z5613 u96 96) u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1384,(R Z6729 u116 116),Z1384,Z1384⟩,⟨(R u57 Z2946 57),(R Z7695 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4420⟩,⟨⟨Z653,(R Z5833 u124 124),Z653,Z653⟩,⟨Z1612,Z6848,Z1612,Z1612⟩,Z3325,(R Z4714 u124 124)⟩,⟨⟨Z969,Z6188,Z969,Z969⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z7002,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,Z3579,(R Z5317 u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5515 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1203 u20 20),Z6540,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2662 u116 116),Z7505,(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z3931 u102 102)⟩,⟨⟨(R u65 Z418 65),(R Z5643 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z6762 u116 116),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u121 Z2963 121),Z7753,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4450 u96 96)⟩,⟨⟨(R u7 Z713 7),Z5974,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1695 65),Z6887,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z3386,(R Z4985 u96 96)⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z6256,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z7072 u80 80),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3645,(R (R Z5350 u96 96) u124 124)⟩⟩,⟨⟨⟨Z141,Z5562,Z141,Z141⟩,⟨(R u121 Z1271 121),(R Z6618 u111 111),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2766,(R Z7595 u116 116),Z2766,Z2766⟩,(R Z4246 u124 124)⟩,⟨⟨(R Z491 u106 106),(R Z5698 u100 100),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1496,Z6800,Z1496,Z1496⟩,⟨(R u121 Z3059 121),Z7822,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4508 u100 100) u124 124)⟩,⟨⟨(R u1 Z823 1),Z6026,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6910,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,Z3456,Z5208⟩,⟨⟨Z1072,(R (R Z6340 u80 80) u111 111),Z1072,Z1072⟩,⟨(R Z2347 u111 111),Z7217,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3712,(R Z5410 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5438 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1124,Z6424,Z1124,Z1124⟩,⟨Z2563,(R Z7295 u80 80),Z2563,Z2563⟩,Z3787⟩,⟨⟨Z268,(R (R (R Z5598 u96 96) u102 102) u106 106),Z268,Z268⟩,⟨Z1341,Z6714,Z1341,Z1341⟩,⟨(R u120 Z2855 120),Z7652,(R u120 Z2855 120),(R u120 Z2855 120)⟩,(R Z4364 u124 124)⟩,⟨⟨Z620,(R (R Z5784 u106 106) u124 124),Z620,Z620⟩,⟨Z1577,Z6830,Z1577,Z1577⟩,Z3255,(R Z4643 u124 124)⟩,⟨⟨Z908,Z6124,Z908,Z908⟩,⟨Z1879,Z6972,Z1879,Z1879⟩,Z3545,(R (R Z5283 u107 107) u124 124)⟩⟩,⟨⟨⟨Z35,(R Z5497 u124 124),Z35,Z35⟩,⟨(R u71 Z1158 71),Z6492,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2634,(R Z7427 u80 80),Z2634,Z2634⟩,Z3841⟩,⟨⟨(R u71 Z328 71),(R (R Z5619 u96 96) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1391,Z6740,Z1391,Z1391⟩,⟨(R u121 Z2950 121),Z7734,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4428 u96 96) u102 102)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5858 u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u64 Z1616 64),Z6856,(R u64 Z1616 64),(R u64 Z1616 64)⟩,Z3351,(R Z4731 u124 124)⟩,⟨⟨(R u84 Z1001 84),Z6200,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1992 7),Z7010,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3591,Z5322⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5520 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u120 Z1212 120),(R Z6560 u111 111),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2668,Z7531,Z2668,Z2668⟩,Z4060⟩,⟨⟨(R u65 Z428 65),(R Z5649 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1464,Z6767,Z1464,Z1464⟩,⟨(R u57 Z3019 57),Z7769,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4456 u96 96)⟩,⟨⟨(R u7 Z720 7),Z5984,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),Z6891,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z3413,(R (R Z5010 u102 102) u124 124)⟩,⟨⟨Z1030,Z6272,Z1030,Z1030⟩,⟨Z2200,Z7097,Z2200,Z2200⟩,Z3656,(R (R Z5354 u100 100) u107 107)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z5576,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1288,Z6632,Z1288,Z1288⟩,⟨Z2771,(R Z7603 u116 116),Z2771,Z2771⟩,Z4260⟩,⟨⟨Z519,(R (R Z5707 u100 100) u124 124),Z519,Z519⟩,⟨(R u126 Z1533 126),Z6807,(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R (R Z3095 u44 44) u58 58),(R (R Z4546 u102 102) u124 124)⟩,⟨⟨(R u65 Z845 65),Z6040,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1773,Z6923,Z1773,Z1773⟩,Z3471,Z5221⟩,⟨⟨Z1076,Z6360,Z1076,Z1076⟩,⟨Z2427,Z7227,Z2427,Z2427⟩,Z3733,(R Z5418 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5445 u100 100) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1128,Z6446,Z1128,Z1128⟩,⟨(R Z2584 u58 58),(R Z7301 u80 80),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3805⟩,⟨⟨(R Z294 u72 72),(R (R Z5603 u96 96) u102 102),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1351,Z6718,Z1351,Z1351⟩,⟨Z2862,Z7660,Z2862,Z2862⟩,Z4392⟩,⟨⟨Z635,(R (R Z5809 u107 107) u124 124),Z635,Z635⟩,⟨Z1594,(R Z6837 u116 116),Z1594,Z1594⟩,(R (R Z3261 u111 111) u128 128),Z4674⟩,⟨⟨(R Z940 u20 20),Z6148,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1893,Z6982,Z1893,Z1893⟩,Z3563,(R Z5301 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5502,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1167 71),Z6508,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2651,(R Z7453 u80 80),Z2651,Z2651⟩,Z3861⟩,⟨⟨(R u7 Z337 7),(R (R Z5624 u96 96) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1395,Z6750,Z1395,Z1395⟩,⟨(R u121 Z2954 121),Z7740,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4434 u96 96) u107 107)⟩,⟨⟨Z686,(R Z5871 u124 124),Z686,Z686⟩,⟨(R Z1627 u30 30),Z6862,(R Z1627 u30 30),(R Z1627 u30 30)⟩,Z3357,Z4947⟩,⟨⟨(R u84 Z1008 84),(R Z6224 u111 111),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1997 7),(R Z7020 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3596,(R (R Z5340 u96 96) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5527 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 Z1239 57),Z6576,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2692 u20 20) u56 56),Z7572,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,(R Z4082 u106 106)⟩,⟨⟨Z440,(R (R Z5662 u100 100) u102 102),Z440,Z440⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6785 u80 80),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z3029 57),Z7797,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4466 u96 96)⟩,⟨⟨(R Z779 u12 12),Z5996,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1723,Z6895,Z1723,Z1723⟩,Z3427,(R Z5034 u124 124)⟩,⟨⟨Z1044,(R Z6296 u80 80),Z1044,Z1044⟩,⟨Z2295,(R Z7135 u116 116),Z2295,Z2295⟩,Z3665,(R Z5362 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5582 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6650,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7621 u116 116),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R Z4272 u102 102)⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R (R Z5730 u102 102) u124 124),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R u126 Z1545 126),Z6811,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z4582 u106 106) u124 124)⟩,⟨⟨(R u65 Z856 65),Z6060,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R Z6934 u80 80),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,Z3501,(R (R Z5235 u96 96) u100 100)⟩,⟨⟨Z1088,Z6374,Z1088,Z1088⟩,⟨(R u57 Z2518 57),Z7251,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3754,Z5423⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5430,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1103,Z6404,Z1103,Z1103⟩,⟨(R u121 Z2544 121),Z7259,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3776⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5589 u96 96) u100 100) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1320,Z6672,Z1320,Z1320⟩,⟨Z2837,Z7637,Z2837,Z2837⟩,Z4300⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R (R Z5748 u102 102) u124 124),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1555,Z6819,Z1555,Z1555⟩,(R u126 Z3208 126),(R (R Z4614 u107 107) u124 124)⟩,⟨⟨(R u84 Z894 84),Z6080,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1822,Z6950,Z1822,Z1822⟩,Z3519,(R Z5242 u96 96)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5472 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1139 7),Z6462,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2611,(R Z7359 u111 111),Z2611,Z2611⟩,Z3824⟩,⟨⟨(R u7 Z305 7),(R (R Z5609 u96 96) u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1373,Z6723,Z1373,Z1373⟩,⟨(R u57 Z2940 57),Z7672,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4415 u124 124)⟩,⟨⟨Z650,Z5828,Z650,Z650⟩,⟨(R (R Z1604 u79 79) u96 96),Z6842,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,Z3319,(R Z4704 u124 124)⟩,⟨⟨(R u84 Z948 84),(R Z6176 u80 80),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1921 u102 102) u103 103),(R Z6998 u111 111),(R (R Z1921 u102 102) u103 103),(R (R Z1921 u102 102) u103 103)⟩,Z3570,(R Z5314 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5511 u96 96) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1175 71),Z6532,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2659,Z7502,Z2659,Z2659⟩,Z3868⟩,⟨⟨(R u1 Z389 1),(R Z5639 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1418 u12 12) u20 20),Z6756,(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨(R u121 Z2960 121),Z7747,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4446 u96 96)⟩,⟨⟨(R (R Z704 u80 80) u110 110),Z5968,(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R u65 Z1689 65),Z6884,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z3382,(R Z4977 u124 124)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z6244,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u121 Z2126 121),Z7061,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3616,(R Z5346 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5557 u107 107) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1265 121),Z6602,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7590,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4202 u96 96)⟩,⟨⟨(R u76 Z477 76),(R Z5686 u100 100),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1485,Z6794,Z1485,Z1485⟩,⟨(R u57 Z3034 57),(R Z7816 u111 111),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4494 u100 100)⟩,⟨⟨Z811,(R Z6020 u111 111),Z811,Z811⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),Z6905,(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,Z3446,(R Z5056 u124 124)⟩,⟨⟨Z1058,(R Z6316 u80 80),Z1058,Z1058⟩,⟨(R (R Z2342 u110 110) u111 111),Z7203,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3707,(R Z5395 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5434 u96 96) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1114,Z6416,Z1114,Z1114⟩,⟨(R u121 Z2551 121),(R Z7276 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3783⟩,⟨⟨Z265,(R (R Z5594 u96 96) u100 100),Z265,Z265⟩,⟨Z1338,(R Z6710 u116 116),Z1338,Z1338⟩,⟨(R Z2850 u56 56),(R Z7649 u111 111),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z4318 u96 96)⟩,⟨⟨Z606,(R Z5774 u106 106),Z606,Z606⟩,⟨Z1563,(R Z6826 u111 111),Z1563,Z1563⟩,(R u64 Z3220 64),Z4630⟩,⟨⟨(R u84 Z904 84),Z6104,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1843 u40 40) u44 44),Z6964,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,Z3527,(R (R Z5256 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5484,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1146 7),(R Z6484 u111 111),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2620,(R Z7413 u80 80),Z2620,Z2620⟩,Z3835⟩,⟨⟨(R u7 Z316 7),(R (R (R Z5615 u96 96) u106 106) u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1388,Z6730,Z1388,Z1388⟩,⟨(R u57 Z2947 57),(R Z7703 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4422 u96 96) u100 100)⟩,⟨⟨Z654,Z5834,Z654,Z654⟩,⟨(R u64 Z1613 64),Z6849,(R u64 Z1613 64),(R u64 Z1613 64)⟩,Z3326,(R Z4715 u124 124)⟩,⟨⟨(R u84 Z997 84),Z6192,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7003,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3581,(R Z5318 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5516 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1205 u20 20) u56 56),Z6542,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z2663 u116 116),Z7506,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z3935 u106 106)⟩,⟨⟨(R u65 Z422 65),(R (R Z5645 u96 96) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z6763,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u121 Z2964 121),(R Z7757 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4452 u96 96)⟩,⟨⟨(R u7 Z714 7),Z5978,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1698 65),Z6888,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z3388,(R (R Z4989 u96 96) u124 124)⟩,⟨⟨Z1023,Z6260,Z1023,Z1023⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z7074 u80 80),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3649,(R Z5351 u96 96)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z5564 u124 124),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u121 Z1274 121),(R Z6620 u111 111),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2767,Z7596,Z2767,Z2767⟩,(R Z4247 u124 124)⟩,⟨⟨Z493,(R (R Z5700 u100 100) u124 124),Z493,Z493⟩,⟨Z1497,(R Z6804 u116 116),Z1497,Z1497⟩,⟨(R (R Z3069 u107 107) u124 124),(R Z7832 u116 116),(R (R Z3069 u107 107) u124 124),(R (R Z3069 u107 107) u124 124)⟩,(R (R Z4514 u102 102) u106 106)⟩,⟨⟨(R u1 Z827 1),Z6028,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u106 106),(R Z6915 u116 116),(R (R (R Z1764 u100 100) u102 102) u106 106),(R (R (R Z1764 u100 100) u102 102) u106 106)⟩,Z3458,(R Z5209 u96 96)⟩,⟨⟨Z1073,(R (R Z6342 u80 80) u116 116),Z1073,Z1073⟩,⟨Z2413,Z7220,Z2413,Z2413⟩,Z3713,Z5411⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5439 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1125,Z6428,Z1125,Z1125⟩,⟨Z2576,(R Z7297 u80 80),Z2576,Z2576⟩,Z3789⟩,⟨⟨Z269,(R (R (R Z5599 u96 96) u102 102) u107 107),Z269,Z269⟩,⟨Z1346,Z6715,Z1346,Z1346⟩,⟨(R u120 Z2856 120),Z7653,(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R Z4370 u96 96)⟩,⟨⟨Z621,(R (R Z5788 u106 106) u124 124),Z621,Z621⟩,⟨Z1578,Z6831,Z1578,Z1578⟩,(R (R Z3258 u111 111) u128 128),(R Z4644 u124 124)⟩,⟨⟨Z915,Z6128,Z915,Z915⟩,⟨Z1883,Z6973,Z1883,Z1883⟩,Z3546,Z5287⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5498,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1161 71),Z6496,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2635,(R Z7436 u80 80),Z2635,Z2635⟩,Z3854⟩,⟨⟨(R (R (R (R u71 Z333 71) u72 72) u79 79) u103 103),(R (R Z5620 u96 96) u107 107),(R (R (R (R u71 Z333 71) u72 72) u79 79) u103 103),(R (R (R (R u71 Z333 71) u72 72) u79 79) u103 103)⟩,⟨Z1392,Z6741,Z1392,Z1392⟩,⟨(R u121 Z2951 121),Z7735,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4430 u96 96) u106 106)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5862 u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1623,Z6857,Z1623,Z1623⟩,Z3352,(R Z4732 u124 124)⟩,⟨⟨(R u84 Z1002 84),Z6202,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1993 7),(R Z7014 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3593,(R Z5325 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5522 u100 100) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z6562 u116 116),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z2669,Z7568,Z2669,Z2669⟩,Z4068⟩,⟨⟨(R u65 Z430 65),(R (R Z5652 u96 96) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6770,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z3020 57),(R Z7774 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4462 u96 96) u124 124)⟩,⟨⟨(R u7 Z722 7),Z5986,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),Z6892,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z3422,(R (R Z5019 u106 106) u124 124)⟩,⟨⟨Z1032,(R Z6284 u111 111),Z1032,Z1032⟩,⟨Z2206,Z7108,Z2206,Z2206⟩,Z3658,(R Z5357 u100 100)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z5577,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1290,(R Z6642 u111 111),Z1290,Z1290⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z7609 u111 111),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,(R Z4262 u96 96)⟩,⟨⟨(R u76 Z522 76),(R (R Z5712 u102 102) u106 106),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u126 Z1535 126),Z6808,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u126 (R u121 Z3151 121) 126),(R (R Z4547 u102 102) u124 124)⟩,⟨⟨(R u65 Z847 65),(R Z6044 u80 80),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1787,Z6924,Z1787,Z1787⟩,Z3472,(R Z5222 u96 96)⟩,⟨⟨Z1077,Z6364,Z1077,Z1077⟩,⟨Z2507,Z7229,Z2507,Z2507⟩,Z3738,(R Z5420 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5452 u100 100) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1129,Z6448,Z1129,Z1129⟩,⟨(R (R Z2585 u54 54) u58 58),Z7322,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3806⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z5604 u96 96) u102 102),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1358,Z6719,Z1358,Z1358⟩,⟨(R Z2877 u103 103),Z7661,(R Z2877 u103 103),(R Z2877 u103 103)⟩,Z4404⟩,⟨⟨Z644,(R Z5810 u107 107),Z644,Z644⟩,⟨Z1597,Z6838,Z1597,Z1597⟩,(R u64 (R u62 Z3265 62) 64),(R Z4686 u124 124)⟩,⟨⟨(R Z941 u20 20),(R Z6162 u116 116),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1897,Z6983,Z1897,Z1897⟩,Z3564,(R Z5305 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5504 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1169 71),Z6512,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2655,(R Z7461 u80 80),Z2655,Z2655⟩,Z3862⟩,⟨⟨(R u7 Z339 7),(R Z5628 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1398,Z6751,Z1398,Z1398⟩,⟨(R u121 Z2955 121),Z7741,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4436 u96 96) u107 107)⟩,⟨⟨Z695,Z5954,Z695,Z695⟩,⟨Z1659,Z6863,Z1659,Z1659⟩,Z3359,(R Z4950 u124 124)⟩,⟨⟨(R u84 Z1010 84),(R Z6226 u116 116),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2083,(R Z7025 u116 116),Z2083,Z2083⟩,Z3609,(R (R Z5341 u96 96) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5530 u100 100) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1242 57),Z6580,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2719,Z7577,Z2719,Z2719⟩,(R Z4115 u124 124)⟩,⟨⟨Z459,(R (R (R Z5670 u100 100) u106 106) u124 124),Z459,Z459⟩,⟨Z1474,(R Z6786 u80 80),Z1474,Z1474⟩,⟨(R u57 Z3030 57),(R Z7800 u111 111),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4467 u96 96)⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z5998,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1724,(R Z6898 u111 111),Z1724,Z1724⟩,Z3428,Z5042⟩,⟨⟨Z1046,(R Z6300 u80 80),Z1046,Z1046⟩,⟨Z2310,Z7145,Z2310,Z2310⟩,Z3670,(R (R Z5363 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5583,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6652,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7622,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R Z4276 u106 106)⟩,⟨⟨(R u76 Z580 76),(R Z5738 u102 102),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u126 Z1546 126),Z6812,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u126 Z3197 126),(R (R Z4583 u106 106) u124 124)⟩,⟨⟨Z859,Z6062,Z859,Z859⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6936 u80 80),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,Z3503,(R (R Z5236 u96 96) u102 102)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z6380,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2535 121),(R Z7254 u111 111),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3756,Z5425⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5431 u96 96) u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1105,Z6408,Z1105,Z1105⟩,⟨(R u121 Z2547 121),(R Z7263 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3778⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5590 u96 96) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1331,(R (R Z6702 u111 111) u116 116),Z1331,Z1331⟩,⟨Z2839,Z7643,Z2839,Z2839⟩,(R Z4306 u124 124)⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R (R Z5752 u102 102) u124 124),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1556,Z6820,Z1556,Z1556⟩,(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R Z4615 u107 107) u124 124)⟩,⟨⟨Z897,(R Z6092 u111 111),Z897,Z897⟩,⟨Z1828,Z6953,Z1828,Z1828⟩,Z3521,(R Z5243 u96 96)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5476 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1141 7),Z6466,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2612 u116 116),(R Z7360 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3825⟩,⟨⟨(R u7 Z306 7),(R (R Z5611 u96 96) u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1374,Z6724,Z1374,Z1374⟩,⟨(R u57 Z2941 57),Z7690,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4416 u124 124)⟩,⟨⟨(R Z651 u79 79),(R Z5830 u124 124),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1605 u79 79),(R Z6846 u116 116),(R Z1605 u79 79),(R Z1605 u79 79)⟩,Z3322,Z4706⟩,⟨⟨(R u84 Z950 84),Z6180,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1923 u103 103),(R Z6999 u116 116),(R Z1923 u103 103),(R Z1923 u103 103)⟩,Z3572,(R Z5315 u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5512 u96 96) u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1182,Z6536,Z1182,Z1182⟩,⟨(R Z2660 u116 116),Z7503,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3875⟩,⟨⟨(R u1 Z392 1),(R (R Z5641 u96 96) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1422 84),Z6757,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2961 121),Z7748,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4447 u96 96)⟩,⟨⟨(R u7 Z707 7),(R Z5970 u80 80),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1692 65),Z6885,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z3384,(R (R Z4982 u96 96) u107 107)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z6248,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u121 Z2128 121),Z7062,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3620,(R Z5347 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5558 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1268 121),Z6606,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2757,Z7591,Z2757,Z2757⟩,(R Z4204 u96 96)⟩,⟨⟨(R u76 Z478 76),(R (R Z5696 u100 100) u124 124),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1487,Z6795,Z1487,Z1487⟩,⟨(R u121 Z3055 121),(R Z7817 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4506 u100 100) u124 124)⟩,⟨⟨(R u1 Z814 1),(R Z6022 u116 116),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6906,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,Z3447,(R Z5195 u96 96)⟩,⟨⟨Z1062,(R Z6318 u80 80),Z1062,Z1062⟩,⟨(R (R Z2344 u110 110) u111 111),Z7204,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3708,(R Z5406 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5435 u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1118,Z6418,Z1118,Z1118⟩,⟨Z2556,Z7277,Z2556,Z2556⟩,Z3784⟩,⟨⟨Z266,(R (R (R Z5596 u96 96) u100 100) u124 124),Z266,Z266⟩,⟨Z1339,(R Z6712 u116 116),Z1339,Z1339⟩,⟨(R u120 Z2852 120),(R Z7650 u116 116),(R u120 Z2852 120),(R u120 Z2852 120)⟩,(R Z4319 u96 96)⟩,⟨⟨Z609,(R (R Z5777 u106 106) u124 124),Z609,Z609⟩,⟨Z1566,Z6828,Z1566,Z1566⟩,(R u64 Z3221 64),Z4632⟩,⟨⟨(R u84 Z905 84),(R Z6112 u80 80),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1871,Z6965,Z1871,Z1871⟩,Z3531,(R (R Z5266 u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5486 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1148 7),(R Z6486 u116 116),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2623,(R Z7423 u80 80),Z2623,Z2623⟩,Z3837⟩,⟨⟨(R u7 Z317 7),(R (R Z5616 u96 96) u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1389,Z6732,Z1389,Z1389⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7705,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4424 u96 96) u100 100)⟩,⟨⟨Z657,(R Z5837 u124 124),Z657,Z657⟩,⟨Z1614,Z6850,Z1614,Z1614⟩,Z3337,(R Z4716 u124 124)⟩,⟨⟨(R u84 Z998 84),Z6194,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z7007 u116 116),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,Z3586,Z5319⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5517 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1207 u20 20) u56 56),Z6548,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R Z2664 u116 116),Z7513,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3955⟩,⟨⟨(R u65 Z424 65),(R Z5646 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1447,(R Z6764 u80 80),Z1447,Z1447⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7766 u111 111) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4453 u96 96)⟩,⟨⟨(R u7 Z716 7),Z5980,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),Z6889,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z3390,(R Z4990 u96 96)⟩,⟨⟨Z1025,Z6264,Z1025,Z1025⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7075 u80 80),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3651,(R (R Z5352 u100 100) u102 102)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5565,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u121 Z1277 121),(R Z6622 u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2769,Z7598,Z2769,Z2769⟩,(R Z4248 u124 124)⟩,⟨⟨(R Z514 u12 12),(R Z5701 u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1498,Z6805,Z1498,Z1498⟩,⟨(R u64 Z3078 64),(R Z7842 u116 116),(R u64 Z3078 64),(R u64 Z3078 64)⟩,(R Z4530 u102 102)⟩,⟨⟨(R u65 Z840 65),Z6030,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,Z6920,Z1765,Z1765⟩,Z3469,Z5218⟩,⟨⟨Z1074,(R Z6348 u80 80),Z1074,Z1074⟩,⟨(R Z2423 u48 48),Z7221,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3715,(R Z5413 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5441 u96 96) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1126,(R Z6440 u111 111),Z1126,Z1126⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7299 u80 80),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3800⟩,⟨⟨Z270,(R (R Z5600 u96 96) u102 102),Z270,Z270⟩,⟨Z1347,(R Z6716 u80 80),Z1347,Z1347⟩,⟨(R u120 Z2858 120),Z7654,(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R Z4372 u96 96)⟩,⟨⟨Z623,(R (R Z5794 u107 107) u124 124),Z623,Z623⟩,⟨Z1590,Z6832,Z1590,Z1590⟩,(R Z3259 u128 128),Z4646⟩,⟨⟨Z917,Z6136,Z917,Z917⟩,⟨Z1885,Z6975,Z1885,Z1885⟩,Z3547,(R Z5290 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5499,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1163 71),Z6500,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2637,(R Z7444 u80 80),Z2637,Z2637⟩,Z3858⟩,⟨⟨(R u7 Z335 7),(R (R Z5621 u96 96) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1393,(R Z6746 u116 116),Z1393,Z1393⟩,⟨(R u121 Z2952 121),(R Z7738 u111 111),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4431 u96 96) u106 106)⟩,⟨⟨Z683,(R Z5864 u124 124),Z683,Z683⟩,⟨(R u64 Z1625 64),(R Z6860 u111 111),(R u64 Z1625 64),(R u64 Z1625 64)⟩,Z3353,Z4932⟩,⟨⟨(R u84 Z1004 84),Z6208,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1995 7),Z7015,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3594,Z5326⟩⟩,⟨⟨⟨Z87,(R (R Z5523 u100 100) u107 107),Z87,Z87⟩,⟨(R u120 (R u84 Z1221 84) 120),Z6570,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2674,Z7569,Z2674,Z2674⟩,(R Z4072 u96 96)⟩,⟨⟨(R u65 Z431 65),(R (R Z5658 u100 100) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6772,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z3021 57),(R Z7780 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4463 u96 96) u124 124)⟩,⟨⟨(R u7 Z723 7),Z5988,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1706,Z6893,Z1706,Z1706⟩,Z3424,(R (R Z5027 u107 107) u124 124)⟩,⟨⟨Z1038,(R Z6288 u116 116),Z1038,Z1038⟩,⟨Z2207,Z7111,Z2207,Z2207⟩,Z3661,(R Z5358 u100 100)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z5579 u124 124),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1302,(R Z6644 u111 111),Z1302,Z1302⟩,⟨(R u126 Z2803 126),Z7612,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4266 u100 100)⟩,⟨⟨(R (R Z545 u79 79) u107 107),(R (R (R Z5715 u102 102) u106 106) u124 124),(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨(R u126 Z1536 126),Z6809,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u126 (R u121 Z3155 121) 126),(R (R Z4548 u102 102) u124 124)⟩,⟨⟨(R u65 Z849 65),Z6052,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,Z6925,Z1788,Z1788⟩,Z3498,Z5227⟩,⟨⟨Z1079,Z6368,Z1079,Z1079⟩,⟨(R u57 Z2509 57),Z7231,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3739,(R Z5421 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5462 u102 102) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1132 7),Z6452,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7334,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3809⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R (R Z5606 u96 96) u102 102) u124 124),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1363,Z6720,Z1363,Z1363⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z7665 u116 116),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,Z4406⟩,⟨⟨(R Z646 u79 79),(R (R Z5812 u107 107) u124 124),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R (R Z1600 u79 79) u96 96),Z6839,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,(R u64 (R u62 Z3268 62) 64),(R Z4687 u124 124)⟩,⟨⟨(R Z942 u20 20),(R Z6164 u116 116),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1914,Z6992,Z1914,Z1914⟩,Z3566,(R Z5308 u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5505,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1171 71),(R Z6524 u111 111),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2656,(R (R Z7466 u80 80) u116 116),Z2656,Z2656⟩,Z3863⟩,⟨⟨(R u7 Z340 7),(R (R Z5630 u96 96) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1401,Z6752,Z1401,Z1401⟩,⟨(R u121 Z2956 121),Z7742,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4438 u96 96)⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z5958,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u1 Z1663 1),Z6868,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z3372,(R Z4953 u96 96)⟩,⟨⟨(R u84 Z1013 84),Z6232,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u57 Z2086 57),Z7056,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3610,(R (R Z5342 u96 96) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5540 u102 102) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1248 57),(R Z6592 u111 111),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2735,Z7578,Z2735,Z2735⟩,(R Z4116 u124 124)⟩,⟨⟨(R Z461 u12 12),(R (R Z5671 u100 100) u106 106),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1475,(R Z6787 u80 80),Z1475,Z1475⟩,⟨(R u57 Z3031 57),(R Z7801 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4468 u96 96)⟩,⟨⟨(R Z782 u48 48),Z6002,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1726,(R Z6899 u116 116),Z1726,Z1726⟩,Z3430,(R Z5045 u124 124)⟩,⟨⟨Z1049,(R Z6304 u80 80),Z1049,Z1049⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7150 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3672,(R (R Z5371 u102 102) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5586 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z6664 u111 111),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u126 Z2816 126),Z7633,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4280 u107 107)⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R (R Z5741 u102 102) u124 124),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R Z1547 u96 96),(R Z6816 u116 116),(R Z1547 u96 96),(R Z1547 u96 96)⟩,(R u126 Z3199 126),(R (R Z4584 u106 106) u124 124)⟩,⟨⟨Z864,Z6068,Z864,Z864⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),(R Z6938 u80 80),(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,Z3505,(R (R Z5237 u96 96) u106 106)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z6392 u111 111),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 Z2538 121),(R Z7255 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3757,Z5426⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22839 ok22839)
