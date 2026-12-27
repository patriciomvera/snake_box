import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s29279 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490125) (lf 7969759141945038684196) (lf 57349)) (node (lf 1368103) (lf 819749693805658152) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 9150593966940080570422) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 53332690018337) (lf 1103500668310323256) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 221195) (lf 981870486713761803) (lf 7969876246530466807864) (lf 221195)) (node (lf 7449485359) (lf 963886874261880872) (lf 7449485359) (lf 7449485359)) (node (lf 8707854109071898132676) (lf 8265096218100487585864) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136354878750920) (lf 7231862342004387381256) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 1237139) (lf 900825487650652224) (lf 1237139) (lf 1237139)) (node (lf 135802102669463) (lf 7896161321232462676012) (lf 135802102669463) (lf 135802102669463)) (node (lf 186922882998354) (lf 1035944470044786772) (lf 186922882998354) (lf 186922882998354)) (node (lf 7986667575) (lf 7010501415318493364236) (lf 7986667575) (lf 7986667575))) (node (node (lf 156132798865434) (lf 123153758814219) (lf 156132798865434) (lf 156132798865434)) (node (lf 106115691389105) (lf 1035945568885194804) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709622509769) (lf 1103473177566429196) (lf 123709622509769) (lf 123709622509769)) (node (lf 3440925) (lf 7969903249436533407766) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1204359) (lf 3490135) (lf 7969885242734605287460) (lf 1204359)) (node (lf 22542605918217) (lf 112155286732840) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502125765) (lf 900822187572265018) (lf 119310502125765) (lf 119310502125765)) (node (lf 6913040483) (lf 1103500669920936016) (lf 6913040483) (lf 6913040483))) (node (node (lf 95118293049477) (lf 125351036780555) (lf 8191246189211708604484) (lf 95118293049477)) (node (lf 16040583343) (lf 1026943867054456872) (lf 16040583343) (lf 16040583343)) (node (lf 14027448519) (lf 1008916276150272072) (lf 14027448519) (lf 14027448519)) (node (lf 15906676941) (lf 6789194527430081380360) (lf 15906676941) (lf 15906676941))) (node (node (lf 14228357252) (lf 1035937874518523976) (lf 14228357252) (lf 14228357252)) (node (lf 66524279136309) (lf 1008900882047959084) (lf 66524279136309) (lf 66524279136309)) (node (lf 52232641470535) (lf 9150611998930776129622) (lf 52232641470535) (lf 52232641470535)) (node (lf 16376496348) (lf 7969885229540465754124) (lf 16376496348) (lf 16376496348))) (node (node (lf 6375596059) (lf 8456634379) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 126452293746740) (lf 13624729795) (lf 13624729795)) (node (lf 1558297154224209946) (lf 134701180551200) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162411) (lf 8191183115727181119514) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630814725) (lf 3506533) (lf 8781478932684030279718) (lf 4630814725)) (node (lf 102815948431523) (lf 981884780365135912) (lf 102815948431523) (lf 102815948431523)) (node (lf 14564270217) (lf 9150611983537613340730) (lf 14564270217) (lf 14564270217)) (node (lf 195719848296484) (lf 6124994647185017716744) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1695889) (lf 112155286732811) (lf 1695889) (lf 1695889)) (node (lf 105564995960976) (lf 864785690750517292) (lf 105564995960976) (lf 105564995960976)) (node (lf 101553901283135817486237712) (lf 963882478899740748) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1657386792661942320) (lf 7969849198544423469064) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 2214780937) (lf 981901273039798283) (lf 2214780937) (lf 2214780937)) (node (lf 34638576050203) (lf 102262098051124) (lf 34638576050203) (lf 34638576050203)) (node (lf 122609976533143) (lf 119855224062042) (lf 122609976533143) (lf 122609976533143)) (node (lf 3187075) (lf 1071939182068498454) (lf 3187075) (lf 3187075))) (node (node (lf 1335331) (lf 900805692213329948) (lf 1335331) (lf 1335331)) (node (lf 125907840311491) (lf 8486367065097252634678) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101305037) (lf 1103490771363348516) (lf 15101305037) (lf 15101305037)) (node (lf 3473717) (lf 999890383049900064) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1122439) (lf 3473785) (lf 8781478938181588418608) (lf 1122439)) (node (lf 130304007577771) (lf 105560632983592) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535388921925) (lf 981890280339488832) (lf 44535388921925) (lf 44535388921925)) (node (lf 15504007367) (lf 738665108095631368) (lf 15504007367) (lf 15504007367))) (node (node (lf 2214731785) (lf 954863182198259723) (lf 2214731785) (lf 2214731785)) (node (lf 169328549208100) (lf 8412535047308448284716) (lf 169328549208100) (lf 169328549208100)) (node (lf 1728595) (lf 8265105231896812109908) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 6051207673089068548108) (lf 1859763) (lf 1859763))) (node (node (lf 50031738724379) (lf 117655261069319) (lf 50031738724379) (lf 50031738724379)) (node (lf 96114251522628260181950494) (lf 1026932871938015284) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 66526426882121) (lf 126452293828710) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326221) (lf 7305703369191469744150) (lf 3326221) (lf 3326221))) (node (node (lf 55528357404707) (lf 9150503880653881835548) (lf 55528357404707) (lf 55528357404707)) (node (lf 1630279) (lf 8043735279319965663286) (lf 1630279) (lf 1630279)) (node (lf 123710025195735) (lf 1103489672254357546) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195205) (lf 999906875724562464) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548871) (lf 3244369) (lf 7305703376888051138596) (lf 548871)) (node (lf 88859811120682653817520134) (lf 954857684640038952) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120453701) (lf 1035927977370370102) (lf 44535120453701) (lf 44535120453701)) (node (lf 53332287299617) (lf 1103496270666399806) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1269899) (lf 94560953106443) (lf 7969885253729721565240) (lf 1269899)) (node (lf 4228243495) (lf 1035944469373550632) (lf 4228243495) (lf 4228243495)) (node (lf 8707854107422429315212) (lf 8043744296414825070664) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040960171) (lf 8191093033839028895752) (lf 16040960171) (lf 16040960171))) (node (node (lf 10403111059) (lf 105560632983563) (lf 10403111059) (lf 10403111059)) (node (lf 135802505322663) (lf 954857686519414828) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564368595) (lf 1117009264277127252) (lf 14564368595) (lf 14564368595)) (node (lf 16577781975) (lf 7969741114352389636108) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537361549) (lf 1117018059967332363) (lf 10537361549) (lf 10537361549)) (node (lf 106115624272048) (lf 1008926169741606964) (lf 106115624272048) (lf 106115624272048)) (node (lf 136904298930389) (lf 1103490769752735756) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211553) (lf 8781623039076013375510) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335435) (lf 3539291) (lf 8191327236412815376420) (lf 1335435)) (node (lf 31339370061861) (lf 123151745187880) (lf 31339370061861) (lf 31339370061861)) (node (lf 14027399367) (lf 918836587021303866) (lf 14027399367) (lf 14027399367)) (node (lf 15369789603) (lf 630578716770140168) (lf 15369789603) (lf 15369789603))) (node (node (lf 7527046280383705464964) (lf 9329049640) (lf 8191291226307494019142) (lf 7527046280383705464964)) (node (lf 62126769446959) (lf 123153758814248) (lf 62126769446959) (lf 62126769446959)) (node (lf 14966972619) (lf 1035937872975020104) (lf 14966972619) (lf 14966972619)) (node (lf 69826572574823) (lf 7969786148149640167432) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 3691241495) (lf 1117002666804314123) (lf 3691241495) (lf 3691241495)) (node (lf 3825639465) (lf 1026915281496997932) (lf 3825639465) (lf 3825639465)) (node (lf 103367511432038939215151126) (lf 1117010363386036310) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14093884494345342271550) (lf 6125012669280108625942) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10671579287) (lf 85765396955164) (lf 10671579287) (lf 10671579287)) (node (lf 8338874188302428700867) (lf 7527109351664846848054) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 122610245066907) (lf 134702925594656) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375405) (lf 855774093314916384) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221568645) (lf 3457383) (lf 7969885243834116915238) (lf 13221568645)) (node (lf 12550758563) (lf 100063074762792) (lf 12550758563) (lf 12550758563)) (node (lf 12175202411205714526218) (lf 102263038017594) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15906676933) (lf 7010438362724686807048) (lf 15906676933) (lf 15906676933))) (node (node (lf 1302663) (lf 117653515960331) (lf 1302663) (lf 1302663)) (node (lf 3959857203) (lf 1008900880973856812) (lf 3959857203) (lf 3959857203)) (node (lf 123709085573325) (lf 8486511192379956658252) (lf 123709085573325) (lf 123709085573325)) (node (lf 811091) (lf 7969876220142187741192) (lf 811091) (lf 811091))) (node (node (lf 5972877321) (lf 1026937269984591883) (lf 5972877321) (lf 5972877321)) (node (lf 105015911276699) (lf 1116998268757737524) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076798002144061571222) (lf 9150612004428334268512) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3514795) (lf 6789140491931134230550) (lf 3514795) (lf 3514795))) (node (node (lf 11208532131) (lf 7084369465202851627036) (lf 11208532131) (lf 11208532131)) (node (lf 125908377215173) (lf 8265042165009354391606) (lf 125908377215173) (lf 125908377215173)) (node (lf 14832738461) (lf 1103503965503078436) (lf 14832738461) (lf 14832738461)) (node (lf 3408183) (lf 972874282441244704) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1122313) (lf 3416479) (lf 8781541988576371720240) (lf 1122313)) (node (lf 130304007577765) (lf 954873077803057192) (lf 130304007577765) (lf 130304007577765)) (node (lf 12248998395249496195084) (lf 1008911878103760960) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16040911015) (lf 855758700152094728) (lf 16040911015) (lf 16040911015))) (node (node (lf 5436088337) (lf 1008906381149601846) (lf 5436088337) (lf 5436088337)) (node (lf 65424633159703) (lf 8412553061706957799468) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430150867) (lf 963886876946251860) (lf 14430150867) (lf 14430150867)) (node (lf 2007269) (lf 7969669056758351577100) (lf 2007269) (lf 2007269))) (node (node (lf 102815008792731) (lf 117656804900950) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691372719) (lf 112158642372660) (lf 106115691372719) (lf 106115691372719)) (node (lf 66526963769429) (lf 1103472077786349576) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260687) (lf 7674674279463350894614) (lf 3260687) (lf 3260687))) (node (node (lf 55528894308389) (lf 963856090620674076) (lf 55528894308389) (lf 55528894308389)) (node (lf 98530627489893313900199942) (lf 8043744286519220420662) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123710025162911) (lf 1103512761998884906) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211591) (lf 972891874627551264) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548899) (lf 3391829) (lf 7231952429390097743908) (lf 548899)) (node (lf 127005875364007) (lf 1026915279751708712) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453641) (lf 1116992771602710582) (lf 44535120453641) (lf 44535120453641)) (node (lf 123710025179345) (lf 1103500669115629636) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 42334217805837) (lf 100064886702120) (lf 8191291218610912624696) (lf 42334217805837)) (node (lf 11879702695) (lf 981902372551442472) (lf 11879702695) (lf 11879702695)) (node (lf 6376005711) (lf 963880279876485192) (lf 6376005711) (lf 6376005711)) (node (lf 130857723248842) (lf 7305658325498614562824) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 14161240211) (lf 954873077803057163) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 8412679162496524402732) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564368581) (lf 981902374967394390) (lf 14564368581) (lf 14564368581)) (node (lf 1693419988264353848) (lf 8191120057635816423436) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 120956816408716) (lf 126451354222603) (lf 120956816408716) (lf 120956816408716)) (node (lf 5033730115) (lf 123152819290164) (lf 5033730115) (lf 5033730115)) (node (lf 1117015867454570708) (lf 1103472078725873686) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3309861) (lf 6272631660065350516762) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597603) (lf 3318163) (lf 7969786164642314584102) (lf 1597603)) (node (lf 10920724719606218145828) (lf 136347495333928) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 14027399365) (lf 8043744288718243676218) (lf 14027399365) (lf 14027399365)) (node (lf 1859779) (lf 6789032397843495747592) (lf 1859779) (lf 1859779))) (node (node (lf 647179) (lf 963864884028997643) (lf 647179) (lf 647179)) (node (lf 62126769446953) (lf 125352782102568) (lf 62126769446953) (lf 62126769446953)) (node (lf 16040845519) (lf 1117002667207360584) (lf 16040845519) (lf 16040845519)) (node (lf 69826438291535) (lf 7453313342881852227592) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 100615985488019) (lf 981896874993221643) (lf 100615985488019) (lf 100615985488019)) (node (lf 8120705081) (lf 94566456623148) (lf 8120705081) (lf 8120705081)) (node (lf 122610110881991) (lf 8486511200076538052698) (lf 122610110881991) (lf 122610110881991)) (node (lf 1040449) (lf 747680004065984534) (lf 1040449) (lf 1040449))) (node (node (lf 14966579351) (lf 1026906483658653724) (lf 14966579351) (lf 14966579351)) (node (lf 55531042054213) (lf 8486340043499488362550) (lf 55531042054213) (lf 55531042054213)) (node (lf 999920078253867162) (lf 134704670638112) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3522861) (lf 936838887815544864) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1351813) (lf 3482023) (lf 7969786166841337839658) (lf 1351813)) (node (lf 26941055131661) (lf 102263037575208) (lf 26941055131661) (lf 26941055131661)) (node (lf 120410282221763) (lf 900825487046672448) (lf 120410282221763) (lf 120410282221763)) (node (lf 9003074083391570215076) (lf 7969669054559328321544) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1695903) (lf 126452897726516) (lf 1695903) (lf 1695903)) (node (lf 12282388627) (lf 94566456131628) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556881) (lf 9150611993433217990732) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023669) (lf 7969885227341442498568) (lf 2023669) (lf 2023669))) (node (node (lf 5973155873) (lf 116556688949259) (lf 5973155873) (lf 5973155873)) (node (lf 104466155454618) (lf 1008916274136809524) (lf 104466155454618) (lf 104466155454618)) (node (lf 1777753) (lf 1117015860944175200) (lf 1777753) (lf 1777753)) (node (lf 3260681) (lf 8191093041535610290198) (lf 3260681) (lf 3260681))) (node (node (lf 11476983971) (lf 8412580074508629049372) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311429) (lf 7822338321638029361206) (lf 125907840311429) (lf 125907840311429)) (node (lf 69825498701911) (lf 1103489671985922086) (lf 69825498701911) (lf 69825498701911)) (node (lf 3440955) (lf 936849882931986464) (lf 3440955) (lf 3440955)))) (node (node (node (lf 79791760605864921497911300) (lf 126452897726475) (lf 7231979461982978293816) (lf 79791760605864921497911300)) (node (lf 1062946280693907620) (lf 109959619084328) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912724082885) (lf 1035933475868033088) (lf 114912724082885) (lf 114912724082885)) (node (lf 9076870067985174806694) (lf 936823494652723208) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14026940557) (lf 100064618741814) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091763) (lf 8486367059599694495788) (lf 105015777091763) (lf 105015777091763)) (node (lf 14698602707) (lf 981901275455766612) (lf 14698602707) (lf 14698602707)) (node (lf 8121147495) (lf 747674506507845644) (lf 8121147495) (lf 8121147495))) (node (node (lf 120409073885339) (lf 1026943869403299936) (lf 120409073885339) (lf 120409073885339)) (node (lf 7084410014100092207262) (lf 1026937269984591924) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 8120901717) (lf 1103486371437723656) (lf 8120901717) (lf 8120901717)) (node (lf 3408153) (lf 7969849206241004863510) (lf 3408153) (lf 3408153))) (node (node (lf 125905692565667) (lf 8412724189696705167388) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768159698950) (lf 963870383332311094) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8265145767599913156766) (lf 1103490772168654896) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3408201) (lf 6789149506826970382372) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1204357) (lf 3539285) (lf 8191183121224739258404) (lf 1204357)) (node (lf 1035927981531652230) (lf 94566456066088) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933166948361) (lf 8265006138411358617658) (lf 48933166948361) (lf 48933166948361)) (node (lf 123709958095056) (lf 1103503967784779846) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 81000834017453136398098442) (lf 116557292929064) (lf 7969876249829001691198) (lf 81000834017453136398098442)) (node (lf 12819226795) (lf 117656200593448) (lf 12819226795) (lf 12819226795)) (node (lf 6375989319) (lf 981894678385999944) (lf 6375989319) (lf 6375989319)) (node (lf 130857051963562) (lf 8781397851398063046664) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 116558702723204) (lf 1008916274136809479) (lf 116558702723204) (lf 116558702723204)) (node (lf 1515577) (lf 8265123224305089069100) (lf 1515577) (lf 1515577)) (node (lf 48934106587207) (lf 9150593984532266614870) (lf 48934106587207) (lf 48934106587207)) (node (lf 1121531563521802424) (lf 7453313345080875483148) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 4228128799) (lf 136348502524016) (lf 4228128799) (lf 4228128799)) (node (lf 13356277955) (lf 125351842578484) (lf 13356277955) (lf 13356277955)) (node (lf 1794139) (lf 1103490770423824406) (lf 1794139) (lf 1794139)) (node (lf 3309863) (lf 7969741122048971030554) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483101701) (lf 3375461) (lf 7453313359374526644262) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 900819985864507432) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13490495625) (lf 981886981804605498) (lf 13490495625) (lf 13490495625)) (node (lf 195719848542276) (lf 7969624018563054534664) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 1187979) (lf 94566456066059) (lf 1187979) (lf 1187979)) (node (lf 106114751766673) (lf 8456634408) (lf 106114751766673) (lf 106114751766673)) (node (lf 62127843418185) (lf 8043744298613848326220) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040911055) (lf 8781478916191355863048) (lf 16040911055) (lf 16040911055))) (node (node (lf 963857191810515078) (lf 1117004866834595916) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 136352328261814) (lf 981884780365135924) (lf 136352328261814) (lf 136352328261814)) (node (lf 135804250415255) (lf 1026940570264436826) (lf 135804250415255) (lf 135804250415255)) (node (lf 925793) (lf 891795194289324054) (lf 925793) (lf 925793))) (node (node (lf 6509830173) (lf 774704901304713244) (lf 6509830173) (lf 6509830173)) (node (lf 97926681115941660810297348) (lf 7822284278442500816950) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14832853205) (lf 1103478676735262756) (lf 14832853205) (lf 14832853205)) (node (lf 3309873) (lf 828753594659684384) (lf 3309873) (lf 3309873)))) (node (node (node (lf 73735) (lf 3252619) (lf 7453313364872084783152) (lf 73735)) (node (lf 1351104630041640972) (lf 981890277923356712) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14698537163) (lf 954868682575216704) (lf 14698537163) (lf 14698537163)) (node (lf 61029808136231) (lf 6051225685288554807304) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1140957193) (lf 8456142859) (lf 1140957193) (lf 1140957193)) (node (lf 1387139475112869924) (lf 7822239236948668891180) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 941365585509941392) (lf 1117004865827897420) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023651) (lf 8191291192222633558024) (lf 2023651) (lf 2023651))) (node (node (lf 1261056277933719560) (lf 1026938371845161046) (lf 1261056277933719560) (lf 1261056277933719560)) (node (lf 35738356244535) (lf 1117002666804314164) (lf 35738356244535) (lf 35738356244535)) (node (lf 5973401685) (lf 1035953267077333092) (lf 5973401685) (lf 5973401685)) (node (lf 3195149) (lf 7969741119849947774998) (lf 3195149) (lf 3195149))) (node (node (lf 15235113123) (lf 900805694897848348) (lf 15235113123) (lf 15235113123)) (node (lf 8412634141899923931268) (lf 8486421108292781178934) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 69825364418639) (lf 1103500667102363686) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277119) (lf 972881979022753824) (lf 3277119) (lf 3277119)))) (node (node (node (lf 109960357789828) (lf 900805692213133323) (lf 8781505964177399201848) (lf 109960357789828)) (node (lf 1433647) (lf 1026932871938015272) (lf 1433647) (lf 1433647)) (node (lf 130306155323589) (lf 918844282663174216) (lf 130306155323589) (lf 130306155323589)) (node (lf 16711983305) (lf 6125057697579801018376) (lf 16711983305) (lf 16711983305))) (node (node (lf 936845489248239752) (lf 954865381221548043) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 105015777091735) (lf 900814490990870572) (lf 105015777091735) (lf 105015777091735)) (node (lf 14698569875) (lf 1008922873220038740) (lf 14698569875) (lf 14698569875)) (node (lf 8523800663) (lf 936825693675978764) (lf 8523800663) (lf 8523800663))) (node (node (lf 8043618172539877081226) (lf 123152819290123) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 864796144030826654) (lf 116556688949300) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 8120901705) (lf 1103496267042521096) (lf 8120901705) (lf 8120901705)) (node (lf 3162395) (lf 8191237156723686408214) (lf 3162395) (lf 3162395))) (node (node (lf 1026915284114751620) (lf 1116978477548830748) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127008023044291) (lf 981884782781349942) (lf 127008023044291) (lf 127008023044291)) (node (lf 1004422578034032798) (lf 1103512762401538096) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3244363) (lf 7969741127546529169444) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 155653) (lf 3539277) (lf 8191120070829955956772) (lf 155653)) (node (lf 56628540153895) (lf 837764092583575592) (lf 56628540153895) (lf 56628540153895)) (node (lf 8486466157489772093574) (lf 1008906380545622070) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 6510338129) (lf 1103503966845255736) (lf 6510338129) (lf 6510338129))) (node (node (lf 352267) (lf 1008892084880637963) (lf 8191237175415384080440) (lf 352267)) (node (lf 3154468903) (lf 981901273039798312) (lf 3154468903) (lf 3154468903)) (node (lf 8117504253868195217548) (lf 954873079682203720) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16644882632) (lf 7305649318299359805448) (lf 16644882632) (lf 16644882632))) (node (node (lf 1269907) (lf 918839882200645639) (lf 1269907) (lf 1269907)) (node (lf 105015642841255) (lf 8043735273822407524396) (lf 105015642841255) (lf 105015642841255)) (node (lf 186922681647172) (lf 1035944470984310868) (lf 186922681647172) (lf 186922681647172)) (node (lf 16712130791) (lf 7231862344203410636812) (lf 16712130791) (lf 16712130791))) (node (node (lf 1279039888305635340) (lf 1035953267681312868) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115624272048) (lf 117655261069364) (lf 106115624272048) (lf 106115624272048)) (node (lf 136904298930391) (lf 1103478675124649996) (lf 136904298930391) (lf 136904298930391)) (node (lf 3490077) (lf 7969930271034297679894) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335431) (lf 3359067) (lf 8781559996377811468324) (lf 1335431)) (node (lf 31339370061863) (lf 116553870114856) (lf 31339370061863) (lf 31339370061863)) (node (lf 13490512069) (lf 9150485882748046737466) (lf 13490512069) (lf 13490512069)) (node (lf 15504023779) (lf 1103512764549021776) (lf 15504023779) (lf 15504023779))) (node (node (lf 112711552966797) (lf 126452897726504) (lf 7969930296323065118788) (lf 112711552966797)) (node (lf 1450033) (lf 1035951066443415592) (lf 1450033) (lf 1450033)) (node (lf 14966989007) (lf 1026930673720262728) (lf 14966989007) (lf 14966989007)) (node (lf 15906676909) (lf 7231916385199915925512) (lf 15906676909) (lf 15906676909))) (node (node (lf 1237015) (lf 109960223391816) (lf 1237015) (lf 1237015)) (node (lf 3825655849) (lf 1008900882987483180) (lf 3825655849) (lf 3825655849)) (node (lf 47834326425623) (lf 1026938371241181270) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523735103) (lf 7969903243938975268876) (lf 8523735103) (lf 8523735103))) (node (node (lf 4228112407) (lf 136348502573176) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 136347495825460) (lf 14161600707) (lf 14161600707)) (node (lf 1558295504352788506) (lf 134701314785312) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195179) (lf 747687700647411744) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9463472261) (lf 3539301) (lf 7305793449980110340134) (lf 9463472261)) (node (lf 11611234467) (lf 1008906378532012072) (lf 11611234467) (lf 11611234467)) (node (lf 7969930299079227113608) (lf 1026922978078392378) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15369789637) (lf 6272568599774962565128) (lf 15369789637) (lf 15369789637))) (node (node (lf 1302667) (lf 116557292929076) (lf 1302667) (lf 1302667)) (node (lf 105564995944592) (lf 900814488306352172) (lf 105564995944592) (lf 105564995944592)) (node (lf 101553901350691461298487312) (lf 8265123241897275113548) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 974947) (lf 7305793433487435923464) (lf 974947) (lf 974947))) (node (node (lf 3825475607) (lf 1008922873824018516) (lf 3825475607) (lf 3825475607)) (node (lf 1414164371814629418) (lf 1008911876090232884) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 135804653068439) (lf 1117012562812010586) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195139) (lf 6125057705276382412822) (lf 3195139) (lf 3195139))) (node (node (lf 2617548835) (lf 918820090991247388) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182403) (lf 864791191529979958) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101304989) (lf 1103492970386636836) (lf 15101304989) (lf 15101304989)) (node (lf 3506485) (lf 1071947978161569824) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1237127) (lf 3539321) (lf 7305793455477668479024) (lf 1237127)) (node (lf 95119232770189) (lf 1116998268757737512) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921869) (lf 8412724209487914467392) (lf 44535388921869) (lf 44535388921869)) (node (lf 15504007335) (lf 747672307484590088) (lf 15504007335) (lf 15504007335))) (node (node (lf 3288473609) (lf 963870384875814966) (lf 3288473609) (lf 3288473609)) (node (lf 1499191) (lf 819749697698054188) (lf 1499191) (lf 1499191)) (node (lf 5839167571) (lf 8412679184486756958292) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 6124994649384040972300) (lf 1728691) (lf 1728691))) (node (node (lf 85231410240267290920763402) (lf 117656804786262) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691405495) (lf 1035940071326974004) (lf 106115691405495) (lf 106115691405495)) (node (lf 5973401673) (lf 136347898544240) (lf 5973401673) (lf 5973401673)) (node (lf 3162383) (lf 7969786155846221561878) (lf 3162383) (lf 3162383))) (node (node (lf 55528894275619) (lf 8043744272225569259548) (lf 55528894275619) (lf 55528894275619)) (node (lf 47834058006599) (lf 8486457137089800208438) (lf 47834058006599) (lf 47834058006599)) (node (lf 123710025195727) (lf 1103490771766001706) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227973) (lf 936857579513495584) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548875) (lf 3260753) (lf 7674638258362913259556) (lf 548875)) (node (lf 88859811120685952419553286) (lf 963864884028997672) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933166964805) (lf 1035927978309894198) (lf 48933166964805) (lf 48933166964805)) (node (lf 12986944728738332016672) (lf 1103500668712976446) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 1400971) (lf 9060122664) (lf 8191246182614638837816) (lf 1400971)) (node (lf 7449468967) (lf 116555749425192) (lf 7449468967) (lf 7449468967)) (node (lf 8707854109071898083468) (lf 8265105225299742343240) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906660523) (lf 6494001586253917896712) (lf 15906660523) (lf 15906660523))) (node (node (lf 12013723795) (lf 105562176995392) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322647) (lf 954857687458938924) (lf 135802505322647) (lf 135802505322647)) (node (lf 14295916741) (lf 8265123247394833252438) (lf 14295916741) (lf 14295916741)) (node (lf 16577781943) (lf 6789167508031340363788) (lf 16577781943) (lf 16577781943))) (node (node (lf 14832345243) (lf 125352782102539) (lf 14832345243) (lf 14832345243)) (node (lf 12953518256) (lf 119854284357684) (lf 12953518256) (lf 12953518256)) (node (lf 136903762026697) (lf 1103496267310956556) (lf 136903762026697) (lf 136903762026697)) (node (lf 3277089) (lf 738675003700281370) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597579) (lf 3162463) (lf 6789167522324991524902) (lf 1597579)) (node (lf 26940786647049) (lf 125351036878888) (lf 26940786647049) (lf 26940786647049)) (node (lf 14564270279) (lf 8486457139288823463994) (lf 14564270279) (lf 14564270279)) (node (lf 1892579) (lf 6051162634893771505672) (lf 1892579) (lf 1892579))) (node (node (lf 7527046286980976582794) (lf 136348502523944) (lf 8781587036667273412678) (lf 7527046286980976582794)) (node (lf 35737416605737) (lf 1035953265466703912) (lf 35737416605737) (lf 35737416605737)) (node (lf 16040714443) (lf 1035937873914544200) (lf 16040714443) (lf 16040714443)) (node (lf 62129856897071) (lf 7010591485112017682440) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5838725143) (lf 109960223506504) (lf 5838725143) (lf 5838725143)) (node (lf 66524279119913) (lf 1035922479812231212) (lf 66524279119913) (lf 66524279119913)) (node (lf 103367511432038389123694614) (lf 117656200806486) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1040505) (lf 6789095455934860443670) (lf 1040505) (lf 1040505))) (node (node (lf 12819095707) (lf 864776894657396764) (lf 12819095707) (lf 12819095707)) (node (lf 1613893) (lf 7822257256844736544822) (lf 1613893) (lf 1613893)) (node (lf 122610245001371) (lf 134703328296992) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440941) (lf 882795691481792544) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1155205) (lf 3285391) (lf 7969930279830390702118) (lf 1155205)) (node (lf 6862972516324592599178) (lf 100064014286888) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12175256455500754599946) (lf 1116994970625966138) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906676901) (lf 7231799291609604079624) (lf 15906676901) (lf 15906676901))) (node (node (lf 1433735) (lf 117657073008692) (lf 1433735) (lf 1433735)) (node (lf 3959873587) (lf 1026915279751774252) (lf 3959873587) (lf 3959873587)) (node (lf 123709085573321) (lf 1008918474234003532) (lf 123709085573321) (lf 123709085573321)) (node (lf 811059) (lf 8191237149027105013768) (lf 811059) (lf 811059))) (node (node (lf 5973155863) (lf 1035944471588290644) (lf 5973155863) (lf 5973155863)) (node (lf 105015911211163) (lf 105561572507700) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076770979996205891734) (lf 1026943868799320160) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3178761) (lf 7231862349700968775702) (lf 3178761) (lf 3178761))) (node (node (lf 11476967587) (lf 7527091322972686172188) (lf 11476967587) (lf 11476967587)) (node (lf 125907571875973) (lf 8486403093894271664182) (lf 125907571875973) (lf 125907571875973)) (node (lf 1826911) (lf 1103512761596231716) (lf 1826911) (lf 1826911)) (node (lf 3506487) (lf 855785088431357984) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2751602697) (lf 3359103) (lf 7969930285327948841008) (lf 2751602697)) (node (lf 130304007577741) (lf 963880277192015912) (lf 130304007577741) (lf 130304007577741)) (node (lf 1495239061920104460) (lf 1026926275673751616) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16577781959) (lf 882780298318970888) (lf 16577781959) (lf 16577781959))) (node (node (lf 5436219409) (lf 1008906378532012043) (lf 5436219409) (lf 5436219409)) (node (lf 93696104730989123407855654) (lf 837764097147093036) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14698586323) (lf 8412697198885266473044) (lf 14698586323) (lf 14698586323)) (node (lf 2007253) (lf 6272586616372495335436) (lf 2007253) (lf 2007253))) (node (node (lf 120407194837147) (lf 117656200593419) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691372703) (lf 963886874261880884) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510288981) (lf 1103473177297993736) (lf 6510288981) (lf 6510288981)) (node (lf 3293455) (lf 7969822184643240591382) (lf 3293455) (lf 3293455))) (node (node (lf 55528894341157) (lf 8265123215508996046876) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217785703672605851654) (lf 8265105215404137693238) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 122610245099727) (lf 1103483075587145776) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227975) (lf 999917870841004064) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 7305739405685070168100) (lf 77978150488493595035746308)) (node (lf 819750800901554310) (lf 1035922479140667432) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166964745) (lf 7527136375461634375738) (lf 48933166964745) (lf 48933166964745)) (node (lf 123709890961617) (lf 1103512763743715396) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 80999653353768227677749252) (lf 105562176487464) (lf 8191327247407931654200) (lf 80999653353768227677749252)) (node (lf 12819243183) (lf 1008923970718318632) (lf 12819243183) (lf 12819243183)) (node (lf 7449747535) (lf 8265123239698251857992) (lf 7449747535) (lf 7449747535)) (node (lf 130857723248810) (lf 7674593206973476683784) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 14295474323) (lf 963880277192015879) (lf 14295474323) (lf 14295474323)) (node (lf 9076626847213796245654) (lf 8486466138791496826924) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832804037) (lf 8412724221582542372950) (lf 14832804037) (lf 14832804037)) (node (lf 16712130777) (lf 6789194529629104635916) (lf 16712130777) (lf 16712130777))) (node (node (lf 1302559) (lf 1117019160485757030) (lf 1302559) (lf 1302559)) (node (lf 5033746499) (lf 1117015860944044084) (lf 5033746499) (lf 5033746499)) (node (lf 1117012018962530504) (lf 1103478675795738646) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3162407) (lf 7453223280784909303834) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7158066364012550996100) (lf 3342687) (lf 7010591501604692099110) (lf 7158066364012550996100)) (node (lf 10920724715757726105608) (lf 8456142888) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 114912455598217) (lf 963872582355566650) (lf 114912455598217) (lf 114912455598217)) (node (lf 1859747) (lf 7231754255613330292744) (lf 1859747) (lf 1859747))) (node (node (lf 385055) (lf 1008900880973791243) (lf 385055) (lf 385055)) (node (lf 91880723694654925561987088) (lf 126451354222632) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1712209) (lf 954875278705459276) (lf 1712209) (lf 1712209)) (node (lf 69826438291503) (lf 7674674271766769500168) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 118209782145171) (lf 1026932874287022156) (lf 118209782145171) (lf 118209782145171)) (node (lf 8120639529) (lf 1116987274044571692) (lf 8120639529) (lf 8120639529)) (node (lf 135804653084887) (lf 1008926170815397978) (lf 135804653084887) (lf 135804653084887)) (node (lf 991345) (lf 828744798566613014) (lf 991345) (lf 991345))) (node (node (lf 14966841503) (lf 1035913683047612444) (lf 14966841503) (lf 14966841503)) (node (lf 55531042086981) (lf 837769593765707830) (lf 55531042086981) (lf 55531042086981)) (node (lf 999920078253801626) (lf 134705073340448) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178801) (lf 972867685371379744) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1613957) (lf 3359091) (lf 7010591507102250238000) (lf 1613957)) (node (lf 24741897609229) (lf 918839882200645672) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980291) (lf 8265060184905422045248) (lf 13758980291) (lf 13758980291)) (node (lf 1892455) (lf 8191029983444245594120) (lf 1892455) (lf 1892455))) (node (node (lf 1695919) (lf 7516618763) (lf 1695919) (lf 1695919)) (node (lf 12550824099) (lf 6863008545114027376684) (lf 12550824099) (lf 12550824099)) (node (lf 123709085524113) (lf 1026932873683042380) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007267) (lf 8191246156226359771144) (lf 2007267) (lf 2007267))) (node (node (lf 5973155849) (lf 981902372551442443) (lf 5973155849) (lf 5973155849)) (node (lf 104466155389082) (lf 1026930672914726964) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332287348821) (lf 123153758945376) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293449) (lf 6272640665065582018582) (lf 3293449) (lf 3293449))) (node (node (lf 12013854883) (lf 8486367050803601473564) (lf 12013854883) (lf 12013854883)) (node (lf 125908377182341) (lf 8043699250522946633782) (lf 125908377182341) (lf 125908377182341)) (node (lf 69825498701855) (lf 1103490771497566246) (lf 69825498701855) (lf 69825498701855)) (node (lf 3506491) (lf 972878680487821344) (lf 3506491) (lf 3506491)))) (node (node (node (lf 79174032212100) (lf 774704900767711243) (lf 7305766438277950718008) (lf 79174032212100)) (node (lf 1062946280693907596) (lf 954875276826345512) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130305886871749) (lf 1116998268758130752) (lf 130305886871749) (lf 130305886871749)) (node (lf 16711999717) (lf 972852292208558088) (lf 16711999717) (lf 16711999717))) (node (node (lf 11879456905) (lf 1116992772206690358) (lf 11879456905) (lf 11879456905)) (node (lf 101717107957927) (lf 864785694911365164) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430134467) (lf 8412724220483030745172) (lf 14430134467) (lf 14430134467)) (node (lf 8121147479) (lf 828739301008474124) (lf 8121147479) (lf 8121147479))) (node (node (lf 6862900449933387776138) (lf 1026943867054456843) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 864796144299327662) (lf 1035944469373550644) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 66526963769417) (lf 1103489669972656136) (lf 66526963769417) (lf 66526963769417)) (node (lf 3424537) (lf 7305793441184017317910) (lf 3424537) (lf 3424537))) (node (node (lf 125905692565637) (lf 8486511165991677591580) (lf 125905692565637) (lf 125905692565637)) (node (lf 118211393167559) (lf 963870384271835190) (lf 118211393167559) (lf 118211393167559)) (node (lf 1008928926708973726) (lf 1103492971191943216) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3457353) (lf 7231871364596804927524) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 7453340379872779288612) (lf 1335429)) (node (lf 8486322024707295297670) (lf 100059182432296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852041) (lf 8486367067296275890234) (lf 48933703852041) (lf 48933703852041)) (node (lf 123709958062288) (lf 1103512763877933126) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 95118293082253) (lf 117656804573224) (lf 7969885257028256448574) (lf 95118293082253)) (node (lf 16040452267) (lf 1008926169741606952) (lf 16040452267) (lf 16040452267)) (node (lf 7449731143) (lf 8486511190180933402696) (lf 7449731143) (lf 7449731143)) (node (lf 1941733) (lf 6494019600652427411464) (lf 1941733) (lf 1941733))) (node (node (lf 14228357266) (lf 1008916276754251848) (lf 14228357266) (lf 14228357266)) (node (lf 35737953558581) (lf 981879284283686956) (lf 35737953558581) (lf 35737953558581)) (node (lf 52232775721031) (lf 1008923972731666518) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007277) (lf 7674674273965792755724) (lf 2007277) (lf 2007277))) (node (node (lf 6375612447) (lf 136347495825419) (lf 6375612447) (lf 6375612447)) (node (lf 13624713411) (lf 1117018059967332404) (lf 13624713411) (lf 13624713411)) (node (lf 52232909840411) (lf 1103496267982045206) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326247) (lf 7453250302382673575962) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630585349) (lf 3391845) (lf 7674674288259443916838) (lf 4630585349)) (node (lf 10994466657705893576714) (lf 918834384642424872) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14564335817) (lf 1008908578629353530) (lf 14564335817) (lf 14564335817)) (node (lf 195719848542244) (lf 5682272789415183171592) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1187975) (lf 100064618266676) (lf 1187975) (lf 1187975)) (node (lf 864788446912544912) (lf 136347898544168) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 62128917192781) (lf 8265105227498765598796) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040911023) (lf 7231979435594699227144) (lf 16040911023) (lf 16040911023))) (node (node (lf 963870385950048390) (lf 112159246762060) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16644513974) (lf 1026920777309929524) (lf 16644513974) (lf 16644513974)) (node (lf 122609976631495) (lf 1035947768579670106) (lf 122609976631495) (lf 122609976631495)) (node (lf 925761) (lf 936831191234117654) (lf 925761) (lf 925761))) (node (node (lf 6509830161) (lf 7379472334386467536924) (lf 6509830161) (lf 6509830161)) (node (lf 117111478853827) (lf 7896071254737473241142) (lf 117111478853827) (lf 117111478853827)) (node (lf 14832853197) (lf 1103483074781839396) (lf 14832853197) (lf 14832853197)) (node (lf 3375413) (lf 882796790993436704) (lf 3375413) (lf 3375413)))) (node (node (node (lf 188423) (lf 3375481) (lf 7674674293757002055728) (lf 188423)) (node (lf 1351106279510409228) (lf 1008911876090232872) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14698504387) (lf 963875880890449984) (lf 14698504387) (lf 14698504387)) (node (lf 13208400242012121219110) (lf 6789095448238279049224) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 2214731789) (lf 900819990092513334) (lf 2214731789) (lf 2214731789)) (node (lf 169328549208114) (lf 7896026213243641315372) (lf 169328549208114) (lf 169328549208114)) (node (lf 1008921229322190992) (lf 112158642667596) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023635) (lf 8781587002582412951560) (lf 2023635) (lf 2023635))) (node (node (lf 1269787) (lf 1026938369496236043) (lf 1269787) (lf 1269787)) (node (lf 69823350956091) (lf 109959619084340) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332287348809) (lf 1117018059967430756) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244301) (lf 6494019608349008805910) (lf 3244301) (lf 3244301))) (node (node (lf 8338730055520019054755) (lf 9150485866255372320796) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670170696942895236) (lf 918834387058524214) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 105784551419033653416149022) (lf 1103503965637296166) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3350935) (lf 891820483057057824) (lf 3350935) (lf 3350935)))) (node (node (node (lf 109960827576454) (lf 918820090991050763) (lf 7305793459875714990136) (lf 109960827576454)) (node (lf 3288719403) (lf 1035940071326973992) (lf 3288719403) (lf 3288719403)) (node (lf 114912724033677) (lf 9150503904843137646664) (lf 114912724033677) (lf 114912724033677)) (node (lf 136354878750920) (lf 6272631650169745866760) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 1204243) (lf 981886979388424203) (lf 1204243) (lf 1204243)) (node (lf 135802505339063) (lf 900814491930394668) (lf 135802505339063) (lf 135802505339063)) (node (lf 8043744303020015894674) (lf 1026937270790029396) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523800631) (lf 972854491231813644) (lf 8523800631) (lf 8523800631))) (node (node (lf 1286173) (lf 1117015861950873696) (lf 1286173) (lf 1286173)) (node (lf 860289795624386718) (lf 981902372551442484) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123709622509781) (lf 1103500665089097736) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195163) (lf 7674737329858134196246) (lf 3195163) (lf 3195163))) (node (node (lf 125355399856260) (lf 85770363600924) (lf 125355399856260) (lf 125355399856260)) (node (lf 127008023109831) (lf 8412724203990356328502) (lf 127008023109831) (lf 127008023109831)) (node (lf 1843297) (lf 1103489673193881656) (lf 1843297) (lf 1843297)) (node (lf 3342667) (lf 8191102056431446442020) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 286725) (lf 3178833) (lf 6789194542823244169252) (lf 286725)) (node (lf 88858040197222780681601030) (lf 864785690750451752) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486466157489704943750) (lf 1026920778115612726) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 53332689952801) (lf 1103489673596534846) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 614411) (lf 85769423388683) (lf 8781532985775163473976) (lf 614411)) (node (lf 4228243499) (lf 1008922871206674472) (lf 4228243499) (lf 4228243499)) (node (lf 8707800064226900869260) (lf 9150539933640156676168) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16644866248) (lf 7674584199774221926408) (lf 16644866248) (lf 16644866248))) (node (node (lf 1466515) (lf 1026926277485690944) (lf 1466515) (lf 1466515)) (node (lf 105015642841239) (lf 8265096202707324796972) (lf 105015642841239) (lf 105015642841239)) (node (lf 186922882998340) (lf 1117009263874408532) (lf 186922882998340) (lf 186922882998340)) (node (lf 16712130775) (lf 7969732107153134878732) (lf 16712130775) (lf 16712130775))) (node (node (lf 156132597514252) (lf 125353386180708) (lf 156132597514252) (lf 156132597514252)) (node (lf 12953567416) (lf 1117010363385823284) (lf 12953567416) (lf 12953567416)) (node (lf 136903762043081) (lf 1103483073171226636) (lf 136903762043081) (lf 136903762043081)) (node (lf 3522845) (lf 8191291199919214952470) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597575) (lf 3440987) (lf 7969930278730879074340) (lf 1597575)) (node (lf 26940786663433) (lf 117653515960360) (lf 26940786663433) (lf 26940786663433)) (node (lf 110514274869385) (lf 900822188511789114) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876195) (lf 1103512765085892696) (lf 1876195) (lf 1876195))) (node (node (lf 6346382602072256233604) (lf 126453166161960) (lf 8191327254005001420868) (lf 6346382602072256233604)) (node (lf 35737416622125) (lf 123152819290152) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040730831) (lf 9150611991234194735176) (lf 16040730831) (lf 16040730831)) (node (lf 15906480301) (lf 7305703361494888349704) (lf 15906480301) (lf 15906480301))) (node (node (lf 3691175955) (lf 109958679560203) (lf 3691175955) (lf 3691175955)) (node (lf 8120639543) (lf 1026915280557473836) (lf 8120639543) (lf 8120639543)) (node (lf 52232641372183) (lf 1035945569556414550) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523604031) (lf 8781559983183671934988) (lf 8523604031) (lf 8523604031))) (node (node (lf 6375596055) (lf 136347898544139) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 8456634420) (lf 15235342531) (lf 15235342531)) (node (lf 122610379350171) (lf 134701985955872) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260715) (lf 792723697592205344) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1122437) (lf 3359079) (lf 7969876236634862157862) (lf 1122437)) (node (lf 12550774955) (lf 1026920777309929512) (lf 12550774955) (lf 12550774955)) (node (lf 1663051) (lf 1035930177333149754) (lf 1663051) (lf 1663051)) (node (lf 15369789605) (lf 6493929528659879837704) (lf 15369789605) (lf 15369789605))) (node (node (lf 1433739) (lf 116553870114827) (lf 1433739) (lf 1433739)) (node (lf 1466419) (lf 954857684640104492) (lf 1466419) (lf 1466419)) (node (lf 101553901350691461298454544) (lf 981896876469731404) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974931) (lf 7453367386077380771848) (lf 974931) (lf 974931))) (node (node (lf 5972959255) (lf 1008922871206674443) (lf 5972959255) (lf 5972959255)) (node (lf 1414164371814629402) (lf 1026926274868150324) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9076798002144061571270) (lf 8486529217773582450784) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3318163) (lf 6272631657866327261206) (lf 3318163) (lf 3318163))) (node (node (lf 2885984291) (lf 1026906483658752028) (lf 2885984291) (lf 2885984291)) (node (lf 117111747322053) (lf 864791192469504054) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832804045) (lf 1103496268921569316) (lf 14832804045) (lf 14832804045)) (node (lf 3522869) (lf 882798990016725024) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1368199) (lf 3187075) (lf 7969876242132420296752) (lf 1368199)) (node (lf 130303739125901) (lf 105561572507688) (lf 130303739125901) (lf 130303739125901)) (node (lf 42336231399437) (lf 8486511185782886891584) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577847527) (lf 792708304429383688) (lf 16577847527) (lf 16577847527))) (node (node (lf 5435957257) (lf 963870381587218443) (lf 5435957257) (lf 5435957257)) (node (lf 30239992635415) (lf 819749698637578284) (lf 30239992635415) (lf 30239992635415)) (node (lf 6107603027) (lf 963886876006727764) (lf 6107603027) (lf 6107603027)) (node (lf 1108019663920054450) (lf 6272568601973985820684) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 85232590831888008332066826) (lf 117655261069323) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691405487) (lf 112157702848564) (lf 106115691405487) (lf 106115691405487)) (node (lf 8120901719) (lf 1103464381204840456) (lf 8120901719) (lf 8120901719)) (node (lf 3211535) (lf 7010591492808599076886) (lf 3211535) (lf 3211535))) (node (node (lf 29140078370853) (lf 8265105201110486532124) (lf 29140078370853) (lf 29140078370853)) (node (lf 56630151028807) (lf 954863184077553718) (lf 56630151028807) (lf 56630151028807)) (node (lf 123710025195679) (lf 1103492970789290026) (lf 123710025195679) (lf 123710025195679)) (node (lf 3342661) (lf 972886377069330464) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286739) (lf 3342673) (lf 7969786163542802956324) (lf 286739)) (node (lf 100617059360931) (lf 981879282806915112) (lf 100617059360931) (lf 100617059360931)) (node (lf 40136939708425) (lf 1116992771199991862) (lf 40136939708425) (lf 40136939708425)) (node (lf 123710025212121) (lf 1103490773510832196) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 1663115) (lf 3489988619) (lf 7674755362948341383224) (lf 1663115)) (node (lf 7449600047) (lf 1117009263874179112) (lf 7449600047) (lf 7449600047)) (node (lf 5436465227) (lf 963880278936961096) (lf 5436465227) (lf 5436465227)) (node (lf 15906463915) (lf 6789149491433807593480) (lf 15906463915) (lf 15906463915))) (node (node (lf 14161207443) (lf 105561572507659) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 8043744281021662281772) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510599237829) (lf 8412697199984778100822) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577650871) (lf 7453250294686092181516) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506572230797) (lf 125353654730852) (lf 121506572230797) (lf 121506572230797)) (node (lf 1597507) (lf 119855223881780) (lf 1597507) (lf 1597507)) (node (lf 136904298930377) (lf 1103512759985618956) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326241) (lf 747682203089240090) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1335443) (lf 3244383) (lf 6789194543922755797030) (lf 1335443)) (node (lf 31338833158153) (lf 126450682724392) (lf 31338833158153) (lf 31338833158153)) (node (lf 119310502125705) (lf 954865383100809274) (lf 119310502125705) (lf 119310502125705)) (node (lf 15504007363) (lf 6272523563778688778248) (lf 15504007363) (lf 15504007363))) (node (node (lf 7527046286980775231620) (lf 918828887084204043) (lf 8191327255104513048646) (lf 7527046286980775231620)) (node (lf 62125695672361) (lf 125351842578472) (lf 62125695672361) (lf 62125695672361)) (node (lf 14966972615) (lf 1117002666804641864) (lf 14966972615) (lf 14966972615)) (node (lf 69826572574799) (lf 7231952413996934955016) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5838921751) (lf 954875276826345483) (lf 5838921751) (lf 5838921751)) (node (lf 8120639541) (lf 1035922480751755308) (lf 8120639541) (lf 8120639541)) (node (lf 122610110882003) (lf 1117010363788755030) (lf 122610110882003) (lf 122610110882003)) (node (lf 1040497) (lf 7969687076654419230742) (lf 1040497) (lf 1040497))) (node (node (lf 14966579355) (lf 981870486713860124) (lf 14966579355) (lf 14966579355)) (node (lf 46734412161093) (lf 7896044233139708969014) (lf 46734412161093) (lf 46734412161093)) (node (lf 120410684874907) (lf 134703462531104) (lf 120410684874907) (lf 120410684874907)) (node (lf 3457325) (lf 891802890870751264) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074117765) (lf 3309935) (lf 8191327237512327004198) (lf 11074117765)) (node (lf 1417261) (lf 864793387331960872) (lf 1417261) (lf 1417261)) (node (lf 120410416455883) (lf 7527172407557188288576) (lf 120410416455883) (lf 120410416455883)) (node (lf 15369543845) (lf 7305586267904576503816) (lf 15369543845) (lf 15369543845))) (node (node (lf 1695879) (lf 119852807651339) (lf 1695879) (lf 1695879)) (node (lf 12550856883) (lf 94565516607532) (lf 12550856883) (lf 12550856883)) (node (lf 123709085556937) (lf 1008918475173527628) (lf 123709085556937) (lf 123709085556937)) (node (lf 679987) (lf 8781532959386884407304) (lf 679987) (lf 679987))) (node (node (lf 3825475593) (lf 116555749425163) (lf 3825475593) (lf 3825475593)) (node (lf 102816351084699) (lf 918844280247222324) (lf 102816351084699) (lf 102816351084699)) (node (lf 9076798002144061472918) (lf 1035951067114553440) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3211529) (lf 7305649325995941199894) (lf 3211529) (lf 3211529))) (node (node (lf 12013838499) (lf 7896026204447548293148) (lf 12013838499) (lf 12013838499)) (node (lf 125908377247941) (lf 900819988549009462) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332690034775) (lf 1103478676869480486) (lf 53332690034775) (lf 53332690034775)) (node (lf 3359035) (lf 882806686598234144) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4899086345) (lf 3383707) (lf 8191327243009885143088) (lf 4899086345)) (node (lf 130303739076749) (lf 1026930672914726952) (lf 130303739076749) (lf 130303739076749)) (node (lf 1495237412451287052) (lf 1026926276613275712) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16577781927) (lf 891787497707929608) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731940489) (lf 1026920779659116598) (lf 9731940489) (lf 9731940489)) (node (lf 93696104730989123407855638) (lf 7896071249239915102252) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14295916739) (lf 8486484175180238897236) (lf 14295916739) (lf 14295916739)) (node (lf 2023543) (lf 7453178237092054122508) (lf 2023543) (lf 2023543))) (node (node (lf 102814874558611) (lf 1008926169741606923) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911309487) (lf 981901273039798324) (lf 105015911309487) (lf 105015911309487)) (node (lf 66526426865737) (lf 1103478674856214536) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326223) (lf 8191183113528157863958) (lf 3326223) (lf 3326223))) (node (node (lf 88253503491431971867082756) (lf 981870488190664732) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821732469624815622) (lf 8412679167994082541622) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 122610245099679) (lf 1103486374122078256) (lf 122610245099679) (lf 122610245099679)) (node (lf 3293511) (lf 1071975465952673824) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1106053) (lf 3473749) (lf 7674674287159932289060) (lf 1106053)) (node (lf 1035923583015338118) (lf 94565516541992) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933703852101) (lf 7822284280641524072506) (lf 48933703852101) (lf 48933703852101)) (node (lf 1013431976714764496) (lf 1103496271203270726) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 81000833945388945089052676) (lf 109960223064104) (lf 8781623057767711047736) (lf 81000833945388945089052676)) (node (lf 16040468655) (lf 117655261069352) (lf 16040468655) (lf 16040468655)) (node (lf 5302214727) (lf 981894677446475848) (lf 5302214727) (lf 5302214727)) (node (lf 130857723052202) (lf 7969741112153366380552) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 14295474309) (lf 963880280480464968) (lf 14295474309) (lf 14295474309)) (node (lf 9076653869361651826838) (lf 963864885774172204) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834406084) (lf 8486511197877514797142) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130745) (lf 7969786150348663422988) (lf 16712130745) (lf 16712130745))) (node (node (lf 2214846491) (lf 126452897923174) (lf 2214846491) (lf 2214846491)) (node (lf 5570617411) (lf 123153758814260) (lf 5570617411) (lf 5570617411)) (node (lf 1117015867454570696) (lf 1103483073842315286) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3211559) (lf 7969732114849716273178) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1089541) (lf 3440993) (lf 7231952430489609371686) (lf 1089541)) (node (lf 10920724719606218129416) (lf 837769590141796392) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14564270277) (lf 963872583295090746) (lf 14564270277) (lf 14564270277)) (node (lf 1876069) (lf 7453115184498247565320) (lf 1876069) (lf 1876069))) (node (node (lf 647215) (lf 94565516541963) (lf 647215) (lf 647215)) (node (lf 91882494649641645491191824) (lf 126452293746728) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 62128917192783) (lf 9150539935839179931724) (lf 62128917192783) (lf 62128917192783)) (node (lf 13503521126143398363182) (lf 7969822176946659196936) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 118209782210711) (lf 1026932871938015243) (lf 118209782210711) (lf 118209782210711)) (node (lf 136902151184567) (lf 900819985864507444) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610110881943) (lf 1008926171754922074) (lf 122610110881943) (lf 122610110881943)) (node (lf 991329) (lf 855766396733489174) (lf 991329) (lf 991329))) (node (node (lf 2214846493) (lf 85769423487004) (lf 2214846493) (lf 2214846493)) (node (lf 97926090784102505085681668) (lf 837769594705231926) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 990912328639266970) (lf 134706147213344) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211569) (lf 999889283538255904) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221798021) (lf 3391859) (lf 7231952435987167510576) (lf 13221798021)) (node (lf 26941055082509) (lf 954868679756480552) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698520779) (lf 918839885556187200) (lf 14698520779) (lf 14698520779)) (node (lf 61029808365607) (lf 8781325793804024987656) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 7600842271574581133446) (lf 136348502523956) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550824083) (lf 7084369473998944649260) (lf 12550824083) (lf 12550824083)) (node (lf 1008921229322191048) (lf 1035940071998275660) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007251) (lf 7674755336560062316552) (lf 2007251) (lf 2007251))) (node (node (lf 1261056277933719574) (lf 1008923973335646294) (lf 1261056277933719574) (lf 1261056277933719574)) (node (lf 102816283967642) (lf 1035937872303685684) (lf 102816283967642) (lf 102816283967642)) (node (lf 48934106603593) (lf 1117015861346893920) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326217) (lf 6494001593950499291158) (lf 3326217) (lf 3326217))) (node (node (lf 15235080355) (lf 864776897878818844) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172896167502018) (lf 8265060179407863906358) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 52232909938767) (lf 1103492970520854566) (lf 52232909938767) (lf 52232909938767)) (node (lf 3522875) (lf 999900278654697504) (lf 3522875) (lf 3522875)))) (node (node (node (lf 900799099506311300) (lf 819740897712504843) (lf 7674701319752812838968) (lf 900799099506311300)) (node (lf 1062944631225090188) (lf 981896874993221672) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 112713566560397) (lf 105561572900928) (lf 112713566560397) (lf 112713566560397)) (node (lf 15504023753) (lf 999873890375434248) (lf 15504023753) (lf 15504023753))) (node (node (lf 14026940553) (lf 100064618856502) (lf 14026940553) (lf 14026940553)) (node (lf 101717107957911) (lf 7822320301741961707564) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430134419) (lf 1008922872280514644) (lf 14430134419) (lf 14430134419)) (node (lf 8121147447) (lf 882782497342226444) (lf 8121147447) (lf 8121147447))) (node (node (lf 8043492070650799079562) (lf 1035951068658057312) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 864796144299327646) (lf 116555749425204) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6510288969) (lf 1103490769484300296) (lf 6510288969) (lf 6510288969)) (node (lf 3490073) (lf 7674728322658879438870) (lf 3490073) (lf 3490073))) (node (node (lf 94569074278532) (lf 1008892085954936860) (lf 94569074278532) (lf 94569074278532)) (node (lf 127008023060679) (lf 8265123229802647207990) (lf 127008023060679) (lf 127008023060679)) (node (lf 1008928926708908190) (lf 1103496269726875696) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162443) (lf 7305658340891777351716) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 7969876235535350530084) (lf 1597573)) (node (lf 26940786663461) (lf 105557411659816) (lf 26940786663461) (lf 26940786663461)) (node (lf 12101460473106039095364) (lf 864793390553235514) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 123709823844560) (lf 1103496271471706186) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 112710479126669) (lf 123154362794024) (lf 7674737355146901635140) (lf 112710479126669)) (node (lf 12819226791) (lf 119854284357672) (lf 12819226791) (lf 12819226791)) (node (lf 7449862223) (lf 1008916275210747976) (lf 7449862223) (lf 7449862223)) (node (lf 1941709) (lf 7674611221371986198536) (lf 1941709) (lf 1941709))) (node (node (lf 14228275332) (lf 1008916274136809483) (lf 14228275332) (lf 14228275332)) (node (lf 31339772813353) (lf 981879285223211052) (lf 31339772813353) (lf 31339772813353)) (node (lf 52232775720983) (lf 8486529212276024311894) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007261) (lf 7969822179145682452492) (lf 2007261) (lf 2007261))) (node (node (lf 2080595991) (lf 136348770959472) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 125352782102580) (lf 14161584323) (lf 14161584323)) (node (lf 1558297154224275530) (lf 1103500666028621846) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3408169) (lf 6789194537325686030362) (lf 3408169) (lf 3408169)))) (node (node (node (lf 2483134469) (lf 3424613) (lf 7969822193439333613606) (lf 2483134469)) (node (lf 10994520700901422022666) (lf 954863182198259752) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 119311039013001) (lf 1008908579568877626) (lf 119311039013001) (lf 119311039013001)) (node (lf 1603336999258325028) (lf 675614713043927048) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1302673) (lf 105562176487476) (lf 1302673) (lf 1302673)) (node (lf 105564995961004) (lf 819749693805723692) (lf 105564995961004) (lf 105564995961004)) (node (lf 62128917192777) (lf 8486466156383682871372) (lf 62128917192777) (lf 62128917192777)) (node (lf 131407076245678) (lf 7305766411889671651336) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 963870386419851398) (lf 963886877550231636) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16644571321) (lf 100063074762804) (lf 16644571321) (lf 16644571321)) (node (lf 122609976631447) (lf 1035947769519194202) (lf 122609976631447) (lf 122609976631447)) (node (lf 794689) (lf 972859988789952534) (lf 794689) (lf 794689))) (node (node (lf 6510092321) (lf 7895981168451274506268) (lf 6510092321) (lf 6510092321)) (node (lf 125907571876035) (lf 8265006136212335362102) (lf 125907571876035) (lf 125907571876035)) (node (lf 14832853149) (lf 1103486373316771876) (lf 14832853149) (lf 14832853149)) (node (lf 3391797) (lf 909818389160312864) (lf 3391797) (lf 3391797)))) (node (node (node (lf 319495) (lf 3408249) (lf 7969822198936891752496) (lf 319495)) (node (lf 97318390292645) (lf 1026926274868150312) (lf 97318390292645) (lf 97318390292645)) (node (lf 8043708269824413548682) (lf 963875881829974080) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13208400238163494748198) (lf 7674539163777948139528) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 3288473613) (lf 900819985864507403) (lf 3288473613) (lf 3288473613)) (node (lf 1387139475112869924) (lf 8043600165833586163756) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1008921229322158224) (lf 1117004866230616140) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023603) (lf 8191327221019652587528) (lf 2023603) (lf 2023603))) (node (node (lf 50029859676187) (lf 1035945571099918422) (lf 50029859676187) (lf 50029859676187)) (node (lf 69823350956087) (lf 954875276826345524) (lf 69823350956087) (lf 69823350956087)) (node (lf 66526963769431) (lf 125352782200932) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260685) (lf 7969759134248457289750) (lf 3260685) (lf 3260685))) (node (node (lf 1351717) (lf 8412634117704157593628) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 9150503894947532996662) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 105785658228184424664121374) (lf 1103512761730449446) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3547567) (lf 936856480001851424) (lf 3547567) (lf 3547567)))) (node (node (node (lf 109960827576452) (lf 954848888546885643) (lf 7453367412465659838520) (lf 109960827576452)) (node (lf 3288719399) (lf 112157702848552) (lf 3288719399) (lf 3288719399)) (node (lf 130306155323533) (lf 918844283602698312) (lf 130306155323533) (lf 130306155323533)) (node (lf 16644882660) (lf 6493992579054663139336) (lf 16644882660) (lf 16644882660))) (node (node (lf 1812127763) (lf 102262098051083) (lf 1812127763) (lf 1812127763)) (node (lf 101717107859607) (lf 7896125292435443646508) (lf 101717107859607) (lf 101717107859607)) (node (lf 1744981) (lf 9150611997831264501844) (lf 1744981) (lf 1744981)) (node (lf 7986798679) (lf 6493992581253686394892) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143888236557) (lf 1117015860944044043) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581121) (lf 1008923970718318644) (lf 1581121) (lf 1581121)) (node (lf 119311441764553) (lf 1103503963624030216) (lf 119311441764553) (lf 119311441764553)) (node (lf 3277083) (lf 7969885235038023893014) (lf 3277083) (lf 3277083))) (node (node (lf 1026915284114751620) (lf 1116978477951549468) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7896134315035445444742) (lf 8486511180285328752694) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 53332690018385) (lf 1103490772705525816) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440973) (lf 6789167521225479897124) (lf 3440973) (lf 3440973)))))) (node (node (node (node (node (lf 548869) (lf 3211601) (lf 7231916400593078714404) (lf 548869)) (node (lf 88859811084653856798556166) (lf 918828887084204072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 1026920779055136822) (lf 1646665) (lf 1646665)) (node (lf 6510288977) (lf 1103490773108179006) (lf 6510288977) (lf 6510288977))) (node (node (lf 1155211) (lf 85770362912779) (lf 7674737348549831868472) (lf 1155211)) (node (lf 7449468971) (lf 1026937269984591912) (lf 7449468971) (lf 7449468971)) (node (lf 8707854109071898132620) (lf 954873080621727816) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040960203) (lf 7969732104954111623176) (lf 16040960203) (lf 16040960203))) (node (node (lf 1728659) (lf 105562176880704) (lf 1728659) (lf 1728659)) (node (lf 105015642742935) (lf 8412670155297269645356) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311307530437) (lf 116556689178708) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130743) (lf 6789149493632830849036) (lf 16712130743) (lf 16712130743))) (node (node (lf 156132798865420) (lf 125351842578443) (lf 156132798865420) (lf 156132798865420)) (node (lf 12953567408) (lf 117656200593460) (lf 12953567408) (lf 12953567408)) (node (lf 123709622493385) (lf 1103486371706159116) (lf 123709622493385) (lf 123709622493385)) (node (lf 3178785) (lf 8191327228716233981974) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1204363) (lf 3473755) (lf 8191291207615796346916) (lf 1204363)) (node (lf 31338833174537) (lf 119852807651368) (lf 31338833174537) (lf 31338833174537)) (node (lf 119311039013063) (lf 918836586081779770) (lf 119311039013063) (lf 119311039013063)) (node (lf 15369789635) (lf 5534653800828964536328) (lf 15369789635) (lf 15369789635))) (node (node (lf 7526974222789667537028) (lf 9060614184) (lf 7969930297422576746566) (lf 7526974222789667537028)) (node (lf 62125695688745) (lf 1117015860944044072) (lf 62125695688745) (lf 62125695688745)) (node (lf 13893198023) (lf 1026930674659786824) (lf 13893198023) (lf 13893198023)) (node (lf 1957999) (lf 7674638242969750470664) (lf 1957999) (lf 1957999))) (node (node (lf 5838659603) (lf 109960491827272) (lf 5838659603) (lf 5838659603)) (node (lf 4362543157) (lf 9150611975841031946284) (lf 4362543157) (lf 4362543157)) (node (lf 103367511432038939215151174) (lf 1035945570495938646) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826438225983) (lf 7969930265536739541004) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6375858207) (lf 774704900767809564) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 136347898544180) (lf 14161633475) (lf 14161633475)) (node (lf 122610245066955) (lf 134702522892320) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309867) (lf 828752495148040224) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074084997) (lf 3408231) (lf 7674737338654227218470) (lf 11074084997)) (node (lf 12550791339) (lf 1035927976698888232) (lf 12550791339) (lf 12550791339)) (node (lf 99739700883462732043010058) (lf 1116994970223247418) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 125909316706469) (lf 6789077433839769534472) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1695883) (lf 117656804573236) (lf 1695883) (lf 1695883)) (node (lf 3691421747) (lf 963864884029063212) (lf 3691421747) (lf 3691421747)) (node (lf 114912858317001) (lf 8412724216084984234060) (lf 114912858317001) (lf 114912858317001)) (node (lf 974899) (lf 7674728314962298044424) (lf 974899) (lf 974899))) (node (node (lf 3825393673) (lf 1026937272333533268) (lf 3825393673) (lf 3825393673)) (node (lf 1414162721943142426) (lf 105560632983604) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 8191327264458147414166) (lf 1026943867859796064) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3350935) (lf 6493992586751244533782) (lf 3350935) (lf 3350935))) (node (node (lf 2886000675) (lf 85769423585308) (lf 2886000675) (lf 2886000675)) (node (lf 125907840344261) (lf 7527172402059630149686) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832803997) (lf 1103500666968145956) (lf 14832803997) (lf 14832803997)) (node (lf 3359031) (lf 828759092217905184) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1630343) (lf 3219847) (lf 7969885249331675054128) (lf 1630343)) (node (lf 97318390243469) (lf 918844280247222312) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 1008911877164236864) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911047) (lf 828737101985218568) (lf 16040911047) (lf 16040911047))) (node (node (lf 3288604689) (lf 981884780365135883) (lf 3288604689) (lf 3288604689)) (node (lf 34638307581975) (lf 7084387488397454164012) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107619411) (lf 9150548947436481200212) (lf 6107619411) (lf 6107619411)) (node (lf 2040053) (lf 6493929530858903093260) (lf 2040053) (lf 2040053))) (node (node (lf 85232590957989897477251082) (lf 1117010364392734806) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691405471) (lf 1117004865827602484) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332287332425) (lf 134699301470216) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244303) (lf 7231952421693516349462) (lf 3244303) (lf 3244303))) (node (node (lf 55528357437477) (lf 8486466129995403804700) (lf 55528357437477) (lf 55528357437477)) (node (lf 56630687899719) (lf 954863185017077814) (lf 56630687899719) (lf 56630687899719)) (node (lf 123710025162959) (lf 1103503965905731626) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162439) (lf 999907975236206624) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548883) (lf 3375445) (lf 7010591500505180471332) (lf 548883)) (node (lf 127005875298467) (lf 1008900880973791272) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933703852103) (lf 100064014762038) (lf 48933703852103) (lf 48933703852103)) (node (lf 123710025212113) (lf 1103496271069052996) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1155085) (lf 100064618266664) (lf 7969930289725995352120) (lf 1155085)) (node (lf 11879702699) (lf 116556688949288) (lf 11879702699) (lf 11879702699)) (node (lf 5436465223) (lf 9150548940839411433544) (lf 5436465223) (lf 5436465223)) (node (lf 16040681643) (lf 7231871349203642138632) (lf 16040681643) (lf 16040681643))) (node (node (lf 12013756563) (lf 954873081225707592) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 8265105209906579554348) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832836821) (lf 981902374027870294) (lf 14832836821) (lf 14832836821)) (node (lf 2039929) (lf 7969759128750899150860) (lf 2039929) (lf 2039929))) (node (node (lf 14832345229) (lf 126452897808486) (lf 14832345229) (lf 14832345229)) (node (lf 4765294659) (lf 1026943867054456884) (lf 4765294659) (lf 4765294659)) (node (lf 1008925627905638600) (lf 134700240994326) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3195173) (lf 828746997589868570) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597587) (lf 3277151) (lf 7305703377987562766374) (lf 1597587)) (node (lf 31339370061833) (lf 7516618792) (lf 31339370061833) (lf 31339370061833)) (node (lf 13490512009) (lf 954865384040333370) (lf 13490512009) (lf 13490512009)) (node (lf 15504007331) (lf 6493884492663606050824) (lf 15504007331) (lf 15504007331))) (node (node (lf 647185) (lf 963864887317676076) (lf 8781650087062056714310) (lf 647185)) (node (lf 62126769446957) (lf 1117018059967332392) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040714439) (lf 109959619412040) (lf 16040714439) (lf 16040714439)) (node (lf 69826572574767) (lf 7305739390291907379208) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 84023517546408279781031942) (lf 963882476215304203) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362543145) (lf 1116987273641852972) (lf 4362543145) (lf 4362543145)) (node (lf 119311441748119) (lf 8412724223781565628506) (lf 119311441748119) (lf 119311441748119)) (node (lf 1040481) (lf 738672804677025814) (lf 1040481) (lf 1040481))) (node (node (lf 12819095703) (lf 1008892084880736284) (lf 12819095703) (lf 12819095703)) (node (lf 55530505183301) (lf 8264979114614571089974) (lf 55530505183301) (lf 55530505183301)) (node (lf 999920078253867210) (lf 134704133701664) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3506477) (lf 909817289648668704) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13221601413) (lf 3408241) (lf 6789194546121779052586) (lf 13221601413)) (node (lf 26941055131685) (lf 102262098051112) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893214411) (lf 900825486107148352) (lf 13893214411) (lf 13893214411)) (node (lf 130307497435301) (lf 7674521149379438624776) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1433759) (lf 123154362794036) (lf 1433759) (lf 1433759)) (node (lf 12282388643) (lf 1116987273641361452) (lf 12282388643) (lf 12282388643)) (node (lf 114912724066449) (lf 1026932872743518284) (lf 114912724066449) (lf 114912724066449)) (node (lf 1666396739890462770) (lf 7674737322161552801800) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5972959241) (lf 1117009263874179083) (lf 5972959241) (lf 5972959241)) (node (lf 104466155454634) (lf 954873077803057204) (lf 104466155454634) (lf 104466155454634)) (node (lf 9076798001593970114710) (lf 1035951068054077536) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227913) (lf 7969732112650693017622) (lf 3227913) (lf 3227913))) (node (node (lf 15235063971) (lf 7896071240443822080028) (lf 15235063971) (lf 15235063971)) (node (lf 117111747289221) (lf 900819989488533558) (lf 117111747289221) (lf 117111747289221)) (node (lf 69825498701915) (lf 1103483074916057126) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391803) (lf 891813885987192864) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4899282953) (lf 85770966892555) (lf 8781623053369664536624) (lf 4899282953)) (node (lf 792728653582860428) (lf 109958679560232) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1495239061920055308) (lf 1035933474928508992) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 15503777959) (lf 909801896485847048) (lf 15503777959) (lf 15503777959))) (node (node (lf 11879456909) (lf 1035927978913873974) (lf 11879456909) (lf 11879456909)) (node (lf 93696104703966975552176150) (lf 8412580083304722071596) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14295916691) (lf 981901274516242516) (lf 14295916691) (lf 14295916691)) (node (lf 8523817079) (lf 738667307118886924) (lf 8523817079) (lf 8523817079))) (node (node (lf 120407060603027) (lf 119854284357643) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911309471) (lf 1008922871206674484) (lf 105015911309471) (lf 105015911309471)) (node (lf 5973385289) (lf 1103483072902791176) (lf 5973385289) (lf 5973385289)) (node (lf 3227927) (lf 8781478923887937257494) (lf 3227927) (lf 3227927))) (node (node (lf 88255274378863047984037892) (lf 981870489130188828) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821735768226848774) (lf 8486466144289054965814) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1008928926708973774) (lf 1103489672657010736) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3342663) (lf 6494001601647080685604) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138821) (lf 3490133) (lf 7969822192339821985828) (lf 1138821)) (node (lf 1035927981061849222) (lf 1116987273641295912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120437257) (lf 7896071256936496496698) (lf 44535120437257) (lf 44535120437257)) (node (lf 123709958095064) (lf 1103500669249847366) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 81000834017446539126980612) (lf 112159246352424) (lf 7305793463174249873470) (lf 81000834017446539126980612)) (node (lf 11745452199) (lf 1117010363385823272) (lf 11745452199) (lf 11745452199)) (node (lf 6375989323) (lf 9150566955237920948296) (lf 6375989323) (lf 6375989323)) (node (lf 129757540335786) (lf 8191102041038283653128) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 10470178948) (lf 981894675969933323) (lf 10470178948) (lf 10470178948)) (node (lf 9076653868811560468630) (lf 963864886713696300) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 1008923971792142422) (lf 1761367) (lf 1761367)) (node (lf 16711884985) (lf 7231952416195958210572) (lf 16711884985) (lf 16711884985))) (node (node (lf 2214846487) (lf 126452293746699) (lf 2214846487) (lf 2214846487)) (node (lf 6644359235) (lf 1035953265466703924) (lf 6644359235) (lf 6644359235)) (node (lf 1117015867454554312) (lf 1103486372377247766) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3227943) (lf 6789149501329412243482) (lf 3227943) (lf 3227943)))) (node (node (node (lf 872488965) (lf 3514795) (lf 7305739406784581795878) (lf 872488965)) (node (lf 1400875) (lf 864791188308672552) (lf 1400875) (lf 1400875)) (node (lf 119310502109321) (lf 981886980865081402) (lf 119310502109321) (lf 119310502109321)) (node (lf 55531981545509) (lf 7674476113383164837896) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 81605370723245044590002182) (lf 1116987273641295883) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751783085) (lf 136347495825448) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750395977) (lf 954875279644983372) (lf 53331750395977) (lf 53331750395977)) (node (lf 110621361578709332299202606) (lf 8191183105831576469512) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 819742003734659206) (lf 112157702848523) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12886417590) (lf 963870381587218484) (lf 12886417590) (lf 12886417590)) (node (lf 119311441649815) (lf 1026940569324912730) (lf 119311441649815) (lf 119311441649815)) (node (lf 991297) (lf 882787994900365334) (lf 991297) (lf 991297))) (node (node (lf 4362346525) (lf 85770363011100) (lf 4362346525) (lf 4362346525)) (node (lf 97926681079912863791333380) (lf 7527136373262611120182) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305051) (lf 1103473179177041956) (lf 15101305051) (lf 15101305051)) (node (lf 3260721) (lf 792724797103849504) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1105927) (lf 3506547) (lf 7305739412282139934768) (lf 1105927)) (node (lf 1351106279510458404) (lf 963875879145439272) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 120410416439491) (lf 954868681635692608) (lf 120410416439491) (lf 120410416439491)) (node (lf 56631493189671) (lf 693629111553441800) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1187857) (lf 9060728884) (lf 1187857) (lf 1187857)) (node (lf 837769598262853778) (lf 7527091331768779194412) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8265082710607389065360) (lf 1035940072937799756) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007219) (lf 7969930263337716285448) (lf 2007219) (lf 2007219))) (node (node (lf 1261056277933637640) (lf 1008923970718318603) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1564735) (lf 109958679560244) (lf 1564735) (lf 1564735)) (node (lf 66526426882133) (lf 1035953266137808996) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178765) (lf 6789149499130388987926) (lf 3178765) (lf 3178765))) (node (node (lf 12013887651) (lf 864776898818342940) (lf 12013887651) (lf 12013887651)) (node (lf 7822338331541218279556) (lf 8412634131997808754742) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 69825364451415) (lf 1103496269055787046) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211583) (lf 1071957873766367264) (lf 3211583) (lf 3211583)))) (node (node (node (lf 900799099506311300) (lf 837755296490422283) (lf 7969849224932702535736) (lf 900799099506311300)) (node (lf 1062946280693858444) (lf 1008918473160097832) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510062301381) (lf 1116998269160849472) (lf 121510062301381) (lf 121510062301381)) (node (lf 16711999689) (lf 1071931485487104008) (lf 16711999689) (lf 16711999689))) (node (node (lf 14027202705) (lf 900822184887795723) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091751) (lf 7896107278036934131756) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698569923) (lf 9150593983432754987092) (lf 14698569923) (lf 14698569923)) (node (lf 8523800679) (lf 909804095509102604) (lf 8523800679) (lf 8523800679))) (node (node (lf 8043618172539944263818) (lf 123154362925152) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 864796144299262110) (lf 1117009263874179124) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 8120967257) (lf 1103492968507588616) (lf 8120967257) (lf 8120967257)) (node (lf 3522841) (lf 7969876227838769135638) (lf 3522841) (lf 3522841))) (node (node (lf 125355869642914) (lf 1008892086894460956) (lf 125355869642914) (lf 125355869642914)) (node (lf 118211393151171) (lf 981884781841825846) (lf 118211393151171) (lf 118211393151171)) (node (lf 1008928926440472734) (lf 1103500667773452336) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3195211) (lf 7674593222366639472676) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1138823) (lf 3424599) (lf 7674737337554715590692) (lf 1138823)) (node (lf 31338833174565) (lf 109955995041832) (lf 31338833174565) (lf 31338833174565)) (node (lf 12101460473106039078920) (lf 7527172404258653405242) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1859683) (lf 1103512764146368586) (lf 1859683) (lf 1859683))) (node (node (lf 112711552868493) (lf 125353386082344) (lf 7969885260326791331908) (lf 112711552868493)) (node (lf 16040452263) (lf 119855223881768) (lf 16040452263) (lf 16040452263)) (node (lf 14027448523) (lf 9150593976835685220424) (lf 14027448523) (lf 14027448523)) (node (lf 1941677) (lf 7969759126551875895304) (lf 1941677) (lf 1941677))) (node (node (lf 116558702723204) (lf 1026930672914726923) (lf 116558702723204) (lf 116558702723204)) (node (lf 3825655861) (lf 8412724198492798189612) (lf 3825655861) (lf 3825655861)) (node (lf 48934106488855) (lf 1026938370301657174) (lf 48934106488855) (lf 48934106488855)) (node (lf 1941725) (lf 7453340366678639755276) (lf 1941725) (lf 1941725))) (node (node (lf 4228112411) (lf 9060728944) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 126451354222644) (lf 15235326147) (lf 15235326147)) (node (lf 1558297154224275482) (lf 1103512760656707606) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3457321) (lf 7674674281662374150170) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630618117) (lf 3457381) (lf 8191183122324250886182) (lf 4630618117)) (node (lf 10994520702000933650442) (lf 963870381587218472) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14027399305) (lf 1026922977138868282) (lf 14027399305) (lf 14027399305)) (node (lf 1603336999258325028) (lf 6051207670890045292552) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1433745) (lf 109955995041803) (lf 1433745) (lf 1433745)) (node (lf 97318457409680) (lf 837764092583641132) (lf 97318457409680) (lf 97318457409680)) (node (lf 101553310987325458780586000) (lf 963882477960216652) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129856716849) (lf 7674701293364533772296) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7896026205551422750854) (lf 963886874261880843) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1531963) (lf 100064014286900) (lf 1531963) (lf 1531963)) (node (lf 118211661586583) (lf 1117012562409291866) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162371) (lf 999881586956828694) (lf 3162371) (lf 3162371))) (node (node (lf 87046201075363972919820304) (lf 8412490002516081475612) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 117111747289283) (lf 8412580088802280210486) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101305045) (lf 1103489671851704356) (lf 15101305045) (lf 15101305045)) (node (lf 3424565) (lf 972868784883023904) (lf 3424565) (lf 3424565)))) (node (node (node (lf 581639) (lf 3449251) (lf 8191183127821809025072) (lf 581639)) (node (lf 97318390292621) (lf 1035933474257109032) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 981890279399964736) (lf 1679437) (lf 1679437)) (node (lf 16040911075) (lf 7969687068957837836296) (lf 16040911075) (lf 16040911075))) (node (node (lf 5435957261) (lf 954863185621057590) (lf 5435957261) (lf 5435957261)) (node (lf 169328347856932) (lf 8264961094718503436332) (lf 169328347856932) (lf 169328347856932)) (node (lf 1008921229187940496) (lf 8043744303011894837332) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1859795) (lf 8781623031379431981064) (lf 1859795) (lf 1859795))) (node (node (lf 50029725442067) (lf 1035945571368353878) (lf 50029725442067) (lf 50029725442067)) (node (lf 69823216705591) (lf 981896874993221684) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510288983) (lf 1117018060370149476) (lf 6510288983) (lf 6510288983)) (node (lf 3293453) (lf 6789194535126662774806) (lf 3293453) (lf 3293453))) (node (node (lf 29140078338083) (lf 8486421093999130017820) (lf 29140078338083) (lf 29140078338083)) (node (lf 8412670172896167501956) (lf 918834387998048310) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 105785658228184424395685918) (lf 1103478677137915946) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3178821) (lf 972885277557686304) (lf 3178821) (lf 3178821)))) (node (node (node (lf 106507) (lf 963856087935844363) (lf 7674728341350577111096) (lf 106507)) (node (lf 4228259887) (lf 112158642372648) (lf 4228259887) (lf 4228259887)) (node (lf 130305886822541) (lf 7896161336625625464904) (lf 130305886822541) (lf 130305886822541)) (node (lf 15436906696) (lf 6789140484234552836104) (lf 15436906696) (lf 15436906696))) (node (node (lf 3422773267) (lf 1116994971229945914) (lf 3422773267) (lf 3422773267)) (node (lf 135802102669479) (lf 918828889500385324) (lf 135802102669479) (lf 135802102669479)) (node (lf 1531272257522516036) (lf 1026937271729553492) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 7986798647) (lf 6789140486433576091660) (lf 7986798647) (lf 7986798647))) (node (node (lf 1279039888305635340) (lf 123154363039840) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35738356162593) (lf 1026938369496236084) (lf 35738356162593) (lf 35738356162593)) (node (lf 136903762043093) (lf 1103512759717183496) (lf 136903762043093) (lf 136903762043093)) (node (lf 3326235) (lf 8191246163922941165590) (lf 3326235) (lf 3326235))) (node (node (lf 125355869642884) (lf 94561490010152) (lf 125355869642884) (lf 125355869642884)) (node (lf 8486430125394151096454) (lf 1008906379606097974) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6510338137) (lf 1103496270263746616) (lf 6510338137) (lf 6510338137)) (node (lf 3457357) (lf 7453250307880231714852) (lf 3457357) (lf 3457357)))))))
set_option maxRecDepth 524288 in
private def p29279 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18c09c46518dd2194228ac6eb0a2901de03080768e331b9c38c50b3811242ca0bac08902e905ce04481728803019c200440380ce100a1fec06707f9438e1d090e2a19b011c86650d381ea434a10dc065043547c615091808f431e8411d51ef8c6200ca8b4c69d0e411f663e087ad90a21eb23d2c6a504e11e8e13f80e706fe0aca11fc083033e0d0411f81628efb45a43d145d58bae17543ec8360880b019c202423f847e1e943be47fb8fb61fea3bcc8650ef147b603f80dd04aa00f4049407380c201ca8ecc29f00ca47628f5c3f50a9547a6030804700ed1da62568670816f1da405b514f808601848a751e781ee128406a51e58e6635028f1c0f723c3128c06a51df8f26025a8eec0f300c601ca03ec04900f9476e35f84c0a3b319a410a4179811205e28ebc7e70e95475602c80850e8e470a42ac855108d082e10580b6a3a7101c26e51d18fd21fde43387f6a39f022c14780d4a39b105c25f51cb8182034c15f51c9894617e28e3c0c10581470e24680590726470a8e2c059238710441f547678ece02da8e0c80509811d9e3b3874f00e11db63b680b6a37f14442cb51bd817a033c15f50c58c0a43123b1c763016d21a6393837f0b3631820ffc1ff040d1f663ec80b690ab21a442a86cea3770d6c51a51b980a2045a8dbc05103e9459630284c48417459410547d98ed2212c3ec51b5817a033c1605155802602dc8aa87428f4f20c43d351b3820221628d8c0d309b9216603181b10a6a04e23f1c8590fc546be0e58272a35b10d41eb47ef8fb61fba3c9c793016d46ae0e581f48ecb1d9405b5157868202dc8ab8162a18b02dc26290c50ec546a60e4915ea34f1cac6ae51a58e1e0cea89dc10100c644ea11cc3410471468e2e68d4aa343020c11c47cf90d21f3a3d2c84b0f491ece03087b2a33f0bf41c2519d901a1f6c3b0519b8f4e20c43af5179810e03bc13391788e8b1d14406519985ee0e1a8cbc291042546563e0879f90a21e7a8c9c0bd019201ca8c8c33b07091f3616483450f9a21b48c7c7bb05b5463621484d88ed71dac05b481190d220428c5c2c905b5462616483448f6703cc03947a18f421ecc159518785920b628c2c1ab06f5460e165835f0689460625280d4a2ff12c42fa517b859245ea8bec8650f4143de02390f6a29b018407a843f00f51e5e42c87968e9f21643a750f580c6453217cc063035e0be48a6476f80c2011487a412f80b602dc3b7812ea2f70b6488d8344a29321b43e6475990ce1d6241cc6cf229220e28bcc04d014945b6041805d038e45b411d879522ef219c3d15165a2ca1e5a8b0c05d22d91e660ca817d016e02543c9c76310ca1d5a3a3c7ef0e8b02dc3a3876c8e831e4c3cc87410e8a1d2c3f69160a2eb1d9c05b5161a2c201c28b9c0b707d61d9c3f5c8590fd545c63cc88310fd945be25485f8a2db071c10350d3808e434a8b1d163016d45ae04982b30eb245a643387b480e701140395167811a127c06a476f8ede459642c8766a2c71dac15a87b98e8a1ee28b0c00707d5457e14e806505ee084a8aec84b0ef9456e0f48d12a297452c3c9515990ca1e4a87cc05121f11dee433877a8fcf21943f351578ef64556433876482ef02240bb515386f60a4c1c55151817a0aea8a7c0ed00e545360808136a29721943a5514990da214a8a3c7450f3105e60818178a28b0a4c07782be83ff1e6405b87450ed507de0fb801b03fd450e21b8078a28302240848178a27f02f405f837aa27b019414e81c9042544ee0d7813680f3018403c51398e5a286289bc065053a072410a5135803a00c40fa513386ea44ca03ac04900e944ce599872d165d44c607982bea25f02240bc43758e561ccc598437386ea033c1b9512d8dd60f142e28514a237446c3e6512b8dd615fc38c512983a60754372409d813a122a893c16103011ef643487bca24b1bf41f38526a2471c1c37383350e3144868728032a23f0ac459247c790da1f1a88ec2032095446e43687baa23313942805117825a0bb2409c7810eeb217c40947498e921dd288ac06f0ac63942889c38b0e2e1872888c80f104721b4411510f8b860642886c80f103721b440d510b85b644263c087bf90be1efa883c72d16514416273859ea2071c042af9101825a14a287fc2990495137e1da80130fbe219439f44818d3a16ec22a848089ab135406084dea1fb155427184fea1f7006401783d6839b07340e58354a1f301840798072a1ef018487ac44100f143ce0828116a1830e8486050f18202045a877c6610dc943b608b802d03f51ece43287b2a1d7019c1ff870907f943a61ff86610cd61b92873c0c7019a00ca872c1cd039e1b922a3c7090a8e019c25383fea1c7019c25383fca1c31c1421950df8962035286ec5c1090d436e36c86df0a91436603080729057219441550d78202046286ac5c10915434e030843f00ed43463528720a19f1a1433f87030e31433603080f300ed432e030843900ed432625f90c78fce43164328804a1870a5435e50c1811a129c22e454d8a9a1b6c2a345f38c1e1c822f7c08d07364302219c5f301a217ba03ac06101ea10cc03a50c188e2127c22e50bf8b921c8285ec1d1049520ee434883aa1771b5485cc6a5216f170439050b58996134c06a486b90da21aa859c11102e942c627684ef0065086e0e88297043516762e684e70b39) (ReplayFast.packedGroup 6 0x1b3a98ac5c9090d4c4e35e8698a5df4bbc3e153118912121c26683daa61f161c28a530d8c764c2e41f87c0a6130b1c16d5307810e022488751eb8e1247aa982c5710e214c0e15f8386a60343b497f52f3811a02242dc92f2a5ff009c00b8116a22f1c0488b52fd89c6156428052fb89ca15ac97cc50125ef0b6c97ac7c5103143b60438027002e022487652f389d616d232fc65f0dc94bc60f392aea5df205c28052eda2da0bb2975c71f03214ba638287188e8f1d1c1f452e7852e074410a52e185224b82972ca8714e60ebc53452e383ae076437252e183920852225c49507260fc48e8844aa5bf03dc26d523b873248ea96ec0dd01ce38a296dc6010c123b6296cc221038607b296bc305026d4b5602580ef04be02a2969c1ab069605ca968c5c108e61c82967c4af08054b3614782bea5970a3c12e81cb049531de399872b195d31ce39b8c770e5a1cc46394c779ac61cec63b47378e661cac39b8c74a58f018c963528d89e24a32964c6990d3a1172963c0670a9949a6247841124d20fba962c1c51e854b0e2cd8446a583106c20b8f76a57f014408e52bda2ba1d7404a4163833a03f40b1429981160a6406a51a1838a094c8d052bb8c5a1c2c372409f85721a9404f82728efb09ec159877d234108ee13d81c5049e08ea95cc4ad08050f7e25383dea56f0d2c87f52b584d60b0e07780a8857b0b0c05f82bca5670d8c166834ea5630e2c8f1861ca55f188431d52ad89c6154c28052ab8b7e1c82954c5bf0a294a9e27885b08243040c0b9411b8242006408d52a590260612951c4eb22594a8614c8378a53f13ac28a43df87420ffa1eac3d5003a0f7a94ec0f10151265e3e282d89323265c3968990a537204441d86390d9213fa94cc3cd0ca14a5e88d918aa52b09141aa52938c4a1a42948c5bb08aa16ba947c5bd251b05c42d8528b8b9e1682944c081010a49e42729287904a1dd428052858fc2201a941c6290c4e00ca940c4eb0b5d49fe1228692a4fb09141a7434785920d1a93dc08500fe12ec235527989ca168a93bc2990696461293ac01903e949ce2dd85b488430e6421083fc90ab215432d5271809e029a1b0c34106c149be02881faa4db1d643f4526b87d649a68eb8070a4cf1ba40fd52658c561a422f5c5eb09e216ba931c1a9021205ca930c6a50911497e2d490b2a4bb03043159204a19703cc02490caa4b706a409b525989e216dc2f085aea4af0e642a09212a3bf0a0c0e391dea4ab037c01f8467012d485634d921482ef05cc0bb81110b5d494e15f925181a6136221ec43d00f5493e07b82bea49b00e403851ef8c6647ba925c5990bf149262e292478dd61c82922c5c70e410e961d283a30dc9490e23c8720a2af020c1429156a3f709ac8fd5241a29608128b8d171041148fe07b82c0a47b12b4202523b88460ffa91cc4910ec548de14982bea46b018c0d780d4a46703bc1605231805a045a917c1b1026d48b634e8696a44f0ddc913837885770a5415d522b852a0afa914c0f709b1489e1668354a44b0d9c06a51e3852606cc8f152238366437a910c6bd243f18ac34b521d8afa13a4896521b8c1212fa90cc38f07d147c60d7806323e1485e258920486170c2c18286e4a1bf0a8486f52158c4a1a5a8b8d17107dd484e25683fca4230b241a1520f88ce0252906c3d9006207ea905c4a107f9482601883d8a40f1b9c39051c18ec64702902c2a10d79480e1cc8404a4030e641ff51ff8e861eea8fec38f07d547ee23e80a8a3f3201425f51f785420de28fac5fb0b2d479e078847b0151477e049919b0475475634f82728f43020c12781c50f4147361cf839d0dc947160d08762a2db1f1c3dd516b84da1c828b2c27d043a43a2876c11d0b8e0642874c0dd007a0954432486d862a04e2433c04721b10c56386830e861b0c3436e83148f4309ec3d0486580fe45aa42fc07f23bd07fe02e81fe84170174105479981b61e6242bc06721d1214e24a91d48e83017c3a045478a8e152211fc285047d08e6041823890a303948e6484d89224592425c05121d9212603391e6907b123c8e24837850645b2038c05900e1058e0408162840b0174102409780fe025a11ec083047908ee041823a82cb02040b243ed80be0fb21f5c05f07d5024e03f80928893021422443e980be0fa21f8c05f07e10fbe02f83ee82cf02040b3420980ba0822103c05d040d111e0428446812b01fc04a409980fe0262225c0850895207e42f881e8ee7217c3b947f590be20f23b1c8650ec51cfe432873e8fbb21943fa47d58fba1f523e2c7dd0f891ec63ee87b08f0b1f743c247778fba1dda410c8371041205e41b8816900320dc4004783906e1e0a422c85110911ffe42887fe8fe721443f9483f90a220fa3a1c86d0e8520ce43688448fb71f6c419480d8fb620323f2c7db0fc920c6418884c8f2320c43c8482f909620ba3c5c84b0f15004e43380128fc3219c3f0478f90ce1e3a367c8570d9d1d0e42986ce80271d0c009473f8e7e004a8cbc065232d44ae382912aa1ff022c87f51f380a243ca22ec08d08b902b604380ac8153021c054421380ca084a10bc065042d085603282148433019410c424b8116092a85ec08b21790ffe03383fe826f018c09b413d80c604f209fc063027d01ee030807a814f021c05340a5810e0292055c087015504ee031813a8273)) (q (ReplayFast.packedGroup 6 0x148e39c899e8297052c38b8f3b019a03242bf858b0bee4e1c2918061082210242888eca824b04a40929154912b008400a811c912749b404a4821804a005432483da8a47019c031806121163b4c0a38f7e85cf1a8c390414b8a460b9c891814b1e7620849be93a29043148c46d814b002a008c0fd93a304424e92291c8df02963cec259806700c2227444a84430cf219dc1d588a7113e228c25d8621112e18e41e288411132205c28242e782963cec06580c90176018c2918821111e4e8c4498f3d0582229c1738fc90d7e3f648fb8fec9043236c0a580cb0176018c16093a3044a3d8c0a08fc88a47236c46f814b1e76148c05d80cb002a008c9d18221044a4e940fd867910420b047e445238e0e019c0318021002a224c79e8fe5273e148a46dc8df0296032c05d806500c200540118edd1d2a4e347f588db1ce6208433c82c11d5207ec743821d1125236e03180611ca2008400a912311b64e7c9bf48dba24601940308e9500c6394400a802311b607ec743821d1d520e0476082e7117607a447648df82963cec9c4806700c23b7420890ac919f019c031841111873df40a08fe48a4712cc0338061113a226c44a8523088619e433b83ab114e227c45184bb0c42225c31c83c510824c5c44c414b829622742af93910e0a226a45ec06500c6181e0a4814f1e61052e303814b1179181e303814b91861c540a548c3a246243c47488df0cee4e549d588e28c0f3cec00a80230c0e1c1c48788c3126619e40fd902f2731230e467855f0ad6231c4a188c2926712cc0338061088619e44b88985097624cc1e2856b128d40be0f480bb01960b040318061205e39f40a48f46a05f018c03082251c7e246e0a28e608c0f40bc48d86771e76181c9c9491ba05e3cec06580bb00ce018400a802326fa07ec48d840f08363a0c10e82c11d494df633988db272612f44788203131d40be79d937d0cf202ec06582c1002a008c0fd902e9e87147c7a1537da752246e303891aa05f0cdc9be4ff59fea08ac81753ab8e0a250a9d4c06700ca0184207841b1d2124569d485530ace24529d4c91b0aaa255246dc6730cf2236a9d3c21d04423aa2994d329255d243e4a58943121d4e96031806127373d3c74381411f654e4644e93910abe250c44d5399802a008c0fd802127464e6408e89432736157c44e88cf03d225c29d1c06500c6018474a93a19eb205047df48e980420054474939f928604729ccc06500c601849cc539d858e07a431092af0dfe20e2474c94b0cf24e6c00a802303f60194031855f11d222744678971025a07a47a1539b802a008c0fd806500c6018444d88c712b207a49ccce79272f05247a1494b929625542ba89149297157c2b1891a9287019c03184e90a95237e46f8677121f243c2b7856b1235243e4a18575121d237e9c893930ad6252c10188dea72723a41018974a72322742b588989fd7033406487050bed3cee7f58f3b2713033406485f700c6033406480670e0a152c27885f49fd73cec9c980631f0e4e249c881411fd54e4e79d938927264e44031814f1e7d4e562af88e912ea080c44e53939e764e240a4939180ce018c0308edd1ca6147c769538980c63cec033854d27114e3e383871891c72574471820311354e3606680c92719052e06680c900c6052c9c7939102924e347b65391a71e0334064938d21254e3e0a580cd0192018c0a381531f0e4e3697485f682970334064806300c24ba42fb8edd1d6e052c7294f859c7a052c7334f3b9f0a3cea9c5c1411fa93cee38b80cd0176137479d4f85819a03242c285f71f09224e44e81bd11253e1603180610e2e10ec8488f85028e3b629c4c9690e5e25529c3c92b0e5e246a480c7bd05b5208648d81bd12011f2e41087caa70b16f43905383a3161f0c40b92fca7034bd48c5537f913604b4447537d80ca0184746902d04563fc2490c2250442401246dc8db040624829bdc31f0646222a45ec8bd11260c9c44548bd865e0ca445e4f3b80c6018479d8f691d6605047e84f3b80c6018479d8e4f028639c279dc14d028e3cea9bcc22520ad4dde32c8ea4a6eb033405d84dca21b138c956910d22054dce220807aa6e3006c109536f84fa07fa3a0c741040d4db636f86e303b54dae0d493698a6e04e23fdc38f08160fa23fcc0d9092e166c1c88465088e1fe43fd874f0fc61d8403883b703ce025a9b3c5c70a2902d61f580b5040d4d560219354a28701248a15365891a118422383b50fc61fe29b1c4af07fd4d863158698a6bf11d49aec39b08b94d6e2d4912ea6b344a4109535783120482226c5bb089a17aa9aac0ed00ed4d4e197832714614d461e980510ca14d3e2c08615258e42d29a6c4d10c3105e60bc8190a6971f144318710a69313a49a3c70d0dc94d160228078a687162c89653418762141440a8819107e1f1431f933f8d960b7299ec6c50d8e4be299dc5c30c314ce60f482dd0f821f0c41f88170c761b2428053378e3e4cd60c8804b01514cce22a8488a6632004420532f8d4a028c139532d877a0f2c019521f811a022c90f532b9d1a40d42069036a653265c421532783ce1902992c08d01161a5406380c5011a022c91053238b0a4ba2990c08d011216f42d9531f85061d8a98ec2bf07154c6e2c192e8a633133430e5311811a022c90a80870056005c34e9310a62f205c27f46cf902e) (ReplayFast.packedGroup 6 0x1dcc20684112146412c7c18f670a4a4094110889a91af008400a88cf8b8616fc08c48c38822423a2b9c41b210d0f9605885cb0c2e101c9ba85cb258e0f942b9894b0ee7172c963806300c239cc76b8e510c0a14944aa457380c610442098fea87cb101c9ba85cb258e019c064894b119e429a064c5cb258e019c03180611cda3b4496d8e4d0a3a2552058c4070ae602c43b980c90822103420988d707ca18742038411081a104c46b88c3019a032c05d893b09b1235e46b90a50c1e428a1f2c773019202c41f249439f3205f4784493983d6235617088afa61619021f2c407081a104c46188af07c9230e46a8e10915f101c410c0cd01761c8433dc69d09b10f96209840d0822101c032806300ae009400a8023209638848518f8320d61c847b380e3044a1924410902507b219ec01c845f0d4a11fc7938255115e0f92064c57301621dcc03380630192230c20d81491ef5230e0338407214e105c49c909e85070a0c8b040c98ee602c4031806711861dcc20c8067019222ae4558fda9277434415f48ab80ce018c0a08f72819302ec20380cd09b215cc05887730192183c46a92428193101c06680bb00ce42b470c84190836428485488ab01911dce0588573080e019c030877312763b44767841512723b0a49dc061080e24ec76b840912723b22457c12b115d24ee0308407081e102c76389398c3a235e01280150a2617041eb47738ee6235a3dac78f0f69235e05d8407019a13623b9c57301621dcc46b893b12710f9613e81c304aa217c04b83e50eb61e5c103493b80ce01846bd8d75081635ca49cc60f22d1246e10e936e91ff38fc48d8e8691e7051472048d7880e235423c8573016217cc3b9467b92864eac33d48d5804a005437586e907b51dce203806700c23b74769840f08163b6476587731157009400a84770a260f5a3b9c06100ce3b4c76e840b1d96103c76c8d7d080e033405d80c98e4211e426c40b18ae6101c3b980b10c22184c06680bb09b201846be916881631dcc03080b101923b6420489671d9503262b987730162101c30680c90812018445589671d5922ae09387170d361a12293c021002a0492093c021002a1c84092c6eb023903262b9860d0ee601846bc87210ee601847598717080e236c3b980611d6622542888ec70e2e03240308021002a045c09281270b56062411fced508ca38da093c0bb0d3e4cda092c9390e5624ea064c0c90ae502c63b9806700c23b3c058877300c2019c2b98ed3019303340648021002a17e42bd811c81631dcc03080671d5e1c5c2b98ed30bc208fc030877300ce018c7268eaf0ae63b4c73680e90e2e101c2cc860d0162049c096852711e60cf4030806700c639340cb80651d2235d4010801506fa22ac46a811702f606fc3908789024a1dec752838702ca08741ab836322f623fa293c5510de61c4442e885b0f7a206c293872b05b6235a3b9c5730ee6103420b806700c625a43088f7f02823f9a4b4c06700c63dec0a08fe28ee71dcc2b949678a222252487c4d911b71a843424773880e009401080150ee614441ed83d70232227637486a1217d1dce03380630ee610444878f728ee71dcc41acf7502823f723b9c6111ef205047f0460b844240522b9c0b102960e561ca897a87e302ec8e942e99ece0ba41f8444b80ce019482493a9208d0fc6810841b203d0e56399897685d3088444e42e5819a02ec26c423f847e259a097c659051645d43f583f1001e0e5c1ca812f05d20b94388874310b508fe3958968816317ec2b988db0162018403385fb080e4dd476740b18aea02c20e3c7c10f3e08ca058c0b10ae6236c3058773080e052c06680c90176019403180610042005401184dd1af23b647498e4f1d0a3b5c76d92bf0b2a142408b85170a6605ec0fd833b0d06191432986e50bea0bc42cc8ebf08963b542d5868f1cba3a7407e81c7047d1dce353814b11b615cc0588407019a02ec033806500c2005401184dd1db23a1476b859503f61a0c29986450ce1182e46d8573080e033405d806109ba3aca058c57311b602c42ba860b106a1dcc0ac486f8b8a2252102c6df0db2152a058c407019a02ec2b984dd11b6018405885751dad02c603088db1db235e4203814b237e3b1c2cb838f0082143c10280b11d4e049439047958d0a1a0c3118650824b032c05d86850d460afa058c06300c2393c0cb80651d26070c10e80e701620492102c06100fe020471b8e5d03720624437412584fa015c3b59147024a0812058c06500c23a4c13e80631c9e0334064805701620f9424a82071daa1e5400980fd1cba40be2d585f48ae7236c203814b00c615cc8df902f081a49ac98bd37502823dd23ccc0810f3149ae0a591bf22ab033405d84dd1fb940be06680bb00ce40bc26e8fe2a05f033405d806700c613740a08f7a8ae71cd42b98413081a236c203814b019a02ec032802309ba412c8518f67204a08844554feb9f0605047f44f678c9a49ba2b9c14b1ece15cc39789a29ecf236c20380cd0176019c26e90a692871c244a14f3b8f7a0b824c2c1971f1925c67b381411f99251e8438933881a41fa293c6cd0d8e149a487c1411fb523a6324872091c71a94051848a91b712f40a588da91bf0e4c22348db8e6a2662008c8971d5d0016008800524d522663108638912f104420b907a8297008400a814b0239))) (q (q (ReplayFast.packedGroup 6 0x323a4c3c72b172925e62b48553170905e62e181788ff300e43fc4973833e455a432c0dd10c925be1c89364929f03949344361850a0d82429c0e510a5251e0438946812f00f404b4921844e2482198c33126a525362dd933292531bac9a4492580724b6248fc0df241d08e61428238909b03a442648fd8b7e4c3a471c5bd1251235e2dc8e4e9173074c4c948b5891a235a455c1ad115522ce2e488e2915b1704988488582124daa400c0e325b91ec60d991f68f5316f494647238212496a344c0f123f5184e34d9292822306b408845a18cc6184a259c57f275511b60d6925e839b0a5c85e418391a60204042807f01061ec434f869b116a261c0f582590f52452448e88fd039a060c7868eed0d120d2c79284b31e3d060e0e687b10d36261c46988ad00fe0214041869f116a07ac12c87af100211b41d78925076625343d49149123a23f4411845f01021c8c7cd8fff030601342e580ad0b4205c44b74723839a1ec434d898711a601fc04280830d3e22d40f582590f52452448e88fd01021a24124888520463e4c1a5901b09671c8c4d041cd8f621a6c4c388d3115a01fc04280830d3e22d40f582590f5e200423683af124a0ecc4a6846b0f52208c040868d039a3bac25985cb0b5616844b744b3896601fc04188b91e22180c45941cd8d1a1ec434d898711a622b403f808501061a7c45a81eb04b21ebc400846d075e24941d9894d0f52452448e88fd104602040c185cb0b4225bc2d58f91039a221602681fc8307021403f88ad010622d412c87af100211ac25987a92292247447e87831046117c04088b91166060c48f896f0c0616820c1c08100fe020c44280ad030601343029002928b020403f8184926b25e439789a0925305c42d9491f8e3e05c42d886e306a924760408083068d22e638f8e5c916f12b4298842090070d2c1c347b18d361a7c46988b710061ec439688b8916f1c7c46988ad0d3601fc042846d24f622cc23584b3097222dc30e891d126a1ccc4a748b7810a01fc456846b096649ec459871f116e1872486c72d0e76243248ec3b3123922e603f80831172262c0f58258923b1544042807f123a247c25c87fd875a1ff4235491d8b1a24723fec7fd0eea141245bc8ad010a01fc2c385890d36247434f892909720ebc23587fd0fea22da494c733125122de32081eb116d24763998988916722b438f808500fe020c34f869b116625cc0f582590f561ea43d787bf1046200423683ab075e0ecc4a28e9d0a2a24744be832d05c13a76040808509c213ac2d1896c9cbb161c30a4e4f82e2246a71bc1c90425247649a8973123a0ecc2c58944926b16342c4891f07662442456c69b115a1a7449a48b78e6622da710c1e90c7522b6710869f0d3a22b2710c07f010607ac12c87ab0f7e1fd431d86cb05bd23662c4871891a723644694e198e72234a533c57d0a29271618c838a91b31cb446c49bf852208624dcc1e704664abc4d4c83b0f39269e016801903f5264e179821692f7072410b4975a5921a4a002c0e300090fb61c783ec8e8303c40554005800a1d024b4c4b112cf06cc2fa495580a2047a4a5c3b30762299a088c11126b5251e03080ed21bd24f602290d683f319340e581f8923713ac2d8490f8dca473446dc62f0065235e1c88461088d233e33393628b5b04442d6912e81633fd411280b0915712a481748718d3a18c42298690906b20d443889b903d226fa438c1e503ce271241ac9a7136207ac4d4482182020bd409b46138db21b4c36f9129052208522f8c41508ce00fc06f848f071e17c43fd87e90fd61f8440483b50ad612fa2f8c41508ce00fc06f85590abe0ed494284be8b2b15642af856519ed04ae1c7848f08ce00fc92a885f0eb604ac3f583e88a4f03cc9b9448789ca13fa225c1c312350fc68a38206872b16642f841bb8b5605d2097c6130e41049e36d86e3062d03262dd8486816308848044057819a149c05d840709ba049c225806700c2015c7578ead08123aca02bc44b024e149c06480b100ce018438b882100ae3b3c302839480af112c09380c90e2e101c05885cb00ce018c29385950b2e14242a78709106a208428b88cf0aa20194030849907e2015c20486051d1e3b3432c897480af019403080571d263b6c32c8975132621c40dd812e906b033406586bc9043019c030867b9cd639c42048e6c8a4f02c4203852711ae172c410861887e3018c0308e4b05cb10247274127819219ec17283f10c26049a1f8c0cd07e20b9641a841705ca25a233dc8ab106a105c2258407019a02ec033867b128d22ae0648835082e0b94203871712d2033405d890e812f095404b483588960b9403388aa85cb112c031840d12e2032441a82e50b82101c38b88db024d20d6208840d0896101c031931722a90b9620382e50822103422580631069245628883d6919f018c030819b034a38f23a2c7450985226e203868490df20643b9c7c505c1112e44a851101910f9637186dd0a9d0ba61748eaf083241ea174c41308163ab2064c3e50042005446783e5080e032406680bb10de135a064c3e50162172c96380670046235c3b980c90896226c8538fe5082e1814174909e9137101c0338063122a106420d909d1ef6144c28e893c8ee7172c46b92c7080e01843b989150826103c28d840b127a144c76347738b964b1c03280630046) (ReplayFast.packedGroup 6 0xeb42b390a2804b4cbc0128c8ea65f1ba4a2640258d3e063401286e9289a0914312869f0d2e1a4c2559449014617249978275218619d432684dd091506363749384804b0914312869f0d2e1a4c255808d0dd2117401282450d3e5124912835302d2035415b8273031a1c82912c3652449513634f944b8b861c82a24c09b057209caa23c56f193151167bc859ea84b2bec3968af8960334142ac8d2895ef009ca124af595ea15b42ab8af695eb2c042b08af4a88732343968c90a88322bc16c4f758e66303a7b9cf751c9610447b946f38a9648bc2a246ef8dde1bcc695543f8dde1bd4607543d8e1e1a12a1dc1710b6950e605f80bd06f150de0f581e9142d50d62e1861687530ea49c9543388c641faa18c399080144062eb9100a85f13942718d0ea85b04b47b5542b85260de2a14c85d0e214406273910098f70ecc63d54278b024c62a12c0170239508e3968b5aa84332bc3988c4e8f5317843d444c3a33a130aa0fcb2f03d62e8a658ccb10e5a32b2a0dd41b1a8550762e1861ca50f4a1c2cf541b8e5a34faa0cc7f7100d505e9f88b5a9feb175c2738ff4a82b163498c5413818217e2a06d40d28231cc4a07c73b1a815036630872d18bd31ee1d88c7aa8170ebc993540989a2132406a432186420c9459d4ce38aba338a46dc7090dca18b631688da96930cc45a452bb89e64aeaa03c839255d50168ce84bea8073e6424354018fba1d5a7fac7011fe94ffe97d8d36a7fb393c9fdc72f0e7235729fccc030e5a2ffa9fbd2f50a054efe9df87ba9feb04b47fa52c983d64b229fac3b3076231e263ec3b118f94fce67893f1858e4fbe18f92429feb3fd42cf46cf8d9e140a40ec0b7105e176a294c81d0a514fb6163831f05b54dce0f49372a5934b2456853eb8b8e4e1a9f4c5cf0ba2343a9f3c1eb04b21f663ec82e0966b0c8c59a53e5840626e29f1c7bd0ee14dfe101865a9feb4dfc29444c7898e3fd227dc03109f54bee163831f25f54f860f5926aa7bf0e9420253dd9f3219029edc5490a9612b42fa53d9803600b408e53d79a6a4f563968d32a5f30b1c27292f8a7a70b1c1d692d8a7a306449e7c04b023931fe2ba855f18fd4f362b7855919154f2e06085f6a79315d464244d781a2135a9e3c56f16a14f1625e806f1dad4f0e9bf859ca78313cc37253bf9046167a987c2c703ca4c3a9dec4bb096e320a9ddc4e70b9a440a9dcc2f7069d4a861aa92a106a14ede1d690fca76b0b1c17653b3803600c41eb53b18ad615bc64f4257855a095a9d6c7090bea14ec2588670a75712a42fb401f8112007c9cf53a9a7260d3a4c4d3a9131215dc2ca8ce6a7534eb49d593a8a75f174488653ad99c233dc2b08c80a757155c2b68c8aa753327c2aa8d188de31bbc37a86f118154e9625d84bd16994e8e9d18b8d0b9a2e1a9d1c5d10b9e2dea9cfc35106a6022c9c953998dd223a29cac08901160d4a9c9c2d305aa00ca9c8c3370e314e361d48032a5b708dc96d538983ca0b629c3c4e90afe14527eec4e91fb94dfe40f8824a6fb012c052537583720602686c5cf1a19283e0f58a0e9fbb15fc7ee462f805e007408b432b8e1618bc372415980de0562190c321065629129b9c1eb14194dbe2eb8d12a6d71b841a7510b858e0c7c8858184a6cb014c1ec535b8e121b929a9c2cd06da0d3a225c0e7089526a64d48230a6931b9c16687070dc94cce0f581e5150d4c5e0f581e9140902762e4809ca6231cd46a5530f863a0b6297bc1e926814bbe11b8354a5370ecc94d52dd95ca04b458b52db82b60d4a96cd2f70a094b260f48a18a58f1c1c19a830ea5270ecc31c528d89c64bba942c7c1107e4aba93dc2c70dfe1d0a935c2c705b149a698582e0a4bf1c2c189525ba5de4c22921d2f725f9483e38483f50a8947ee18e8b84941f07a450751f78aae15a468949878e6a261a8e9cd5f0e5e35228e0c2cd06c60d428dfc04d014d45861759157a2da4c228aac84110861f1440b82df0d9a140a8a3c0f1014d446e0ad92a6a22307a495750df893e137286bc7030ce142f63848670a15b044c01950a583722742850c0d106f134362e88d0ca0d7040c08b4963933e25dc2e88962a08f411c39c873319ed411e67a87351a0940be684872d0e563412684cd070e66342267cccf90e5a1cbc67a4cf99a0e1ce467c4d55a05e3554396872b1aa135568178d530e663552817c72f0e721cd46b14b91a0462e443968b94a0471cbc39c8ba4a03706ac1bb5003805e007408e4fff803a07ea7fac4cf01a93fae27980329fcf17049034fe18e1215127eec7050a893f6e88d92109f37140c7ccc81710813e4e0d4810902e93e4642e87bd10220b6c7bfc6cd0a013de688885029e4f1c5c7334f25825a445278fc03305aa3c4627a86e49e1b03ac8e04eeb8036047276dc2b904ed3b661a3911b230d315e76c8c590e5a315a76cc7310e76341a647ced90e761cf46474ed99db21cbc3968c669db331d439c8c689dab0ec487e4ed39da61cec39e8b909da72d0c39c8b469d9b032c0194ecb899a163430a4ebf86424c221e8c3d1134707cc328499993321cb439989a29333267c39589989d4f3a9c396873b16953a9e5d28731168d3a763958733174939764c5872d0e662e9a727cd4b0e5a351a647cd530e62319a5c2c86f0a09264e21486710cf9262e5d2872b174526262b385690aa6)) (q (ReplayFast.packedGroup 6 0x1e2c3db40b381b600f404987570eba45f43c581bf032602cc0cc8195032e38ec0818121067e4684323814f1eba0d2c7b846479c924b4c7214151a9f605440a281431d690546a7d8e4702a239422f7c5ef0b7e144430b861d0dd610c47b045ef8bde0c042df85110c3a397c21b91f30c8e52ac12a84311375191e02994f88bdf036c21b8511060216fc30e86170946142c72f837d0bf61bac20385ef222a26f41cc90eb23e648340cb81bf0f12191c3ac91ed295548362fd8407073243ac9068647295645949ef8e40a41b01bca808647295547ce8f9814f02823d8a8f9d4ff1c89191e8f990e50c8e1b9288ac4071ec3128ca7545ef81b610dc28883010b7e185c30e80531cbe0df42fd85ef0b3216ac71d8195037e045c3c480fb0ef605924decf61080e185c30e80db06fa17ec3908479070e48340d994ab23da0954a80875d0f1606fc0ca81971c764454081817524b226f2a55d4fd029e52aaa80c0db23da43a43ae80b30f1606fa7b0cf61028253fe0a28ea8a9fb3a1c0a28e3ea9f7053c0a681411ed553e693a81169ec33d8c72284131ec14836029864f241953de395873313f553a6218861ca45f516c08b43018b7e144430b850b011e1baca7481b10202014c91781390602178408b94f7032153a62df85110c3a185c25186eb0e420e2c23c94e8a5c74b8c12554f780c602248a0817525660d8c16692e3239a51ca968d2d1095216ac9ae417783560d2c0bb54f589524d72a79c59902e953c697190fea9df0dec05f84d885ff0cec34082f305fe198c37254ed87b200bc08b54eb8e4211e491454e981ee10c426c4e5f8a22014c0bd843720d6397aa73c2890ec5397e0298e5ea48f16fc9234e5f82fa05ec08b81011c7738ec72f4f2d872612541f54e3b829e051471d4e5f9cbe050479654e5817a034426c54d980325362a71d1cf25660ceaa70c1ad02e5537e0d8813ca9bb29ec0488a12a9b7015401983c3298910de2df8049086e03d430e858700f1191e32394c48efb0714127877ca9b300bc1ec54d7806200bc16b91cc886f16fc024807500ee10dc30e47e58fca1d8221ec0f5087927ce34f945c93a727cc0de89d287530ea41a7429783a20a5c10954858432033c09e410982125212a6ac0450239534e25383a108095346274854893af534463481b913ad53460de81b713ed533e14a91c72185486e207921aa95b1a6ca5654cd88aa49caa65c1010275532614f8218a98f06bc09e54c580aa07f2a61c4a908b9530637186dd0a9152fe34e9206a97b42c428a45d98bb202daa5dc4f50a95400602a9000800b09f400254b986a21b5ca5bc69d217d476e07591daa96b06240ba476780b21d9aa59d129042d4f7e337923a917322e420293df00620bfc10b47fb89321feaa58c48f0a3e1fea8f0c0f500c206cc8f054af892a0e4c1f454ad8c4a1a4a48dc5b912351fc640887f0a95705047a754a981c601c2a52c62b24fd148e4bb94a50a45529e0b886e306a152963978976a94741e432c9072a9430b243a1497f9d1a1964757497792ee1cb44bf549fa4fe09149b5527f8d3e49fa765c5c11d950d860cf8360a4c3028c93054158b825052a1dc5bd28750f4635283d0a5331a8494c49478366251a04bc0dd012d253634e894c82df16f40b7529f8b724a7a095c05b02551216169834e8907121438f8482a93b0ae415b80d4a937161c30b549982823df2a4bc1610b3d0f5e02983d6a92b13942808813224d3b6e04d8edaa927021c0468488a44f04cc2a58c150a913c469e48f1085f70bec372401f8112022c06180c5244e007aa48c0ed015117ae2de85ea9d9b0314766548f89ca140aa46c1b306ed17aea2a85b50bd606b406a548b89d613bc897547f8322040c95f5473806605b49cf53c189ae17d2531c70d27810cc6531833128e5413e2f086169ffb022404583549e17413c7fe82551e15414683890830e4e4212800c08d28fd3c560d983509e1f3c3c8288f1504a64032787d001049e095478750019e0a09448004ad386ba0d6c569544f894617da0b7c16f289d4d1e2789346a9130a3c14a8692a90f012403c44d7817a135a78ed0171e3a095482e5485835204e28a8c0cf22a1247e01f891ea9071caca3e5481835644ba93ac02d24e951fe1cd8032a8fb0cb41998a32a8f70e9c22e547986260c3c0d7813887531b8c37083a8a8ef3ad482e82252079504e05e9412a8eb0a7410a5473865a0ccc50e51bba75616d260ac4ad07fd0c6e37d831a90db21b4186416b82d616c2526c70b27921b9251bca4d237628da490cc151cfe24847f8547183ca08c2a37c313021b0434372546d817e02f41bb4f118e1a3c42a35c48716314f2616793c8a3cf013c8f354698a72519e29786e4a8cb13c4a2a4c15a8ca30529e4c2d1006529361ae835f14994ec614f82148d8b15c42bb8c8089ff1b1427f538b9d6e4e2c7b64cf7a7624f2467b5465845608747465463896e107aa30c70d09ea0b443725433a86641f298ac0a326294ed6371830e975b0d6c1ae8bac86370d7418d93b4a8bf0c9c5194c7f8ad631fa60ad02d12423a825a4c0530239298e5a483310652298a5dccc1506be2ee2a2ec5c3240d516e08281070dc9516634f8720a8af0b4418752618b924982a2ac5bd0b5d514e38b907e8acf12dc2b3545181360642a27c4f90b6151263958c488acf) (ReplayFast.packedGroup 6 0x4b944a583ad14d9252e4a592e4aacb43042219563893e1172961c4972585558602581909fd7041c7f5555f8d3e481aaaec10302e9451e0259146aab7012c0534155863e05549f19308aab316fc6aa4bbb975a2eeaaaac0d3052a0a3c4ba535f8d2e09d4255935e8bcb17940b552bd8da24342438c03104960a6c4384fb783d255541704e65a57a556473282211f6d5566115821d1cc54af67d28e61044a3e8a06dc03f01b605f495e8164aaaf1a7c1228274a8a7514c8515555a61618f268cc6a504ed339e2df861c8b2b165467385710aee3382673c59519ce3462a33c4cd21a9339e2ca856b19cd4e2e2e68d2a9e7f34cc9f48d409ceb06b48974e53a716394c79f81471ce9394e0a681431ca50b9e37482e6a58f2b9c20b8ed08b431b9c3839123258e0c441c185a128ce04227c2c6a509b105460a88f84aaa713a487553ab8d461942947d28f28763c549d55551836617daaa7c69f048a1a5aaa6c45524594c563529314aa971b8436c830ea2f303bc02680a9217e45e2a5ac103296948e60749238aa931af42558696a59b03bc12f92cc8bbf18142ef554787320ff23d1c667259d16962d2817484bb0a3c12e479188221e8a0f7c221038600e43d181ef0f221d4aaa2c209229700e48a55543a2520852aa0c04700f147f6247840923f954fe312865097630e645d8493b81ee24ea8c0c0f7230154f639685dca18b066c862553b844a52a28c0c295230154e6204921889af11c426b55378cde0852a9ac52507dd097612e82be8ecf03943b35533835e04faa98c48d07221122786c6bf1e190436085810ca297452c03850c589224312a97c06101e603527e9c19904fe1d8a67bc083050a45d2622c1b1027120de21c94868f4703940384665843a093c41b41218f460dfc0cc81208cbf199432f4bb18846233a573cae71d9210448514ae78812103476b46c599ee15e43624ae58c1217f47da47b78f6e31141ac8c0a95ab1edc1ae835b17612b4e5698ad515ce0d7c5794ad395a62b941ac8aea9f0b3e147398fd3028e3cf27c2cf850292054c7994c19977a0d7c60c552d817a4362a95d52b04a6093c773552b9dc209447a355298916172408d5527826a1c342a4416b8b7a05aa4b8c971029a051c79b55258e3a1b9c37586190b2d548e6b984751aed540637481c903f535262478609081e131208fc04b023d11d602786e90dd60e6c23a4b8f8dce1bac5c78d490aa615745bb4d49971e1b9ca919500971f1ba43738b8f2a02155c6a481e9154d2e3e37486e70dd6154c2ae8b8eaa47155c5c94baf86aa06ac1a749af86b60d745d749ab935e06f40dc89aa935f296c0db89aeaa43043c0b94c5981ea01ea617cbe7185e0d6462c4c35986a2fcc1ac8c5caa3f287498b8a5c80fb03cc03e551d81e601eaa8dc4e926b5546635085c5079a524aa8bc3c91379545600b802903f5487e34f921eaa271a9485f5511a4421a527e5cfcb02823d92a87c03710c94bb6380812d25d95436273927aa627021c0458273010e005c04580290d4607ec1374e2fa32a461a716ce2d262638ac1278e2ea62709441298e7c818b031c062808d01164c4aa85c4e90af6152a74dc51107b539ee3f7864e9c5b38b473d82551d35071e0e382dcaa1300c401782d6a4e700bc27b927329c216baa83c08b011a48524d1c6a307a6268aa82c0ef014d2c1e3748b06a40b12ac90255038dd21b9c34253338e562e92998c0e501c637d2104c1c3044208225c7ccfd03d22a32564ca29171e079c5644b1f941e2c7c0f28aa0a2b7456c549446f88de4cc43204b0784ce07da504d3330dd21bac5838a08a6671ba43759332960f07a45834ac583ce2b12a80c6e90dd633cc54281e916dd53fe0b891c0a9fb52741c34839848a4aca31cc8390c714d3e38e934f01a90fc63f681c304fa0fc2a7dc28b04fa37e2a7cc1c304fa081aa62c7e70fbd11d623a83dca4e311ec93854bd8c4249eaa48c1b30c2d4d3e2f3934e87f70fec2a653df8e160c5a9dac3f50d094dfe34f862b0d254b4637f937ea4b34654a3852458dd64912906c53121c54826a2d8032a3db09041aa501f9d0a104c80f51a180364822056c04b015944560258033022602b2875c5c5079a1452788cf110065238e22a88e29e2b06b478a506989e251ea7b0c20305960baa72fc05900b6017c72647b5891e124c83441ed81c609ec0e28039049e08ac15987b503d938ee30281be98370164071827b016d2f061bf827f21d12cee0e4926e95d31bac2dc872095c31c7c1394abf8b8e52f2021c04329212af6026929c94072ba455f81e91405299e2df857b142f014c28a434386be0b2c1a149bd89d2299a4ddc6db27691ede6388c1b06be2f023c4c29d0425193e0cc80e90ed9191e25084028bdf007403b4437955e28c40f58a16860307940f38b9a85ff0bfc59d81e515c10bfe0f481e7157902ce1be85bf0bf61bac04780db086e397c288850b0c3a185c18081510166064439092d10bde52ac323838123e647b48b295010eba08ac3c581bf032e390421886490cfe0bdc14e93590e060bfa323c5110b7e1bac30b861d09460e1c21894ea8bdf4c1c32785ef070e09a40fb45ef8c3a185c029869f0c9e11e4a6280230062073c0e583d909a6488c34c40b3886e144418085bf1cbe0df42fd86eb0bde093439086a30166212ca554121837e)))) (q (q (q (ReplayFast.packedGroup 6 0x72c5704f7980a24482767c1170236014c94f4ec784ce45e224bc49708c2181445a941910a13b0e2e0861c9c87016c0d1876a83fb01440198117257e07f41e18abe8b4b06b4081818b0b492b9e7218ae70826103c2058ec69c87390c7618419082a3b3a761d09d08363b0a721ce43213d004600890869edf0a7410c4f618afe0e7c8954f5b8dfe3d827a9c42b119d3d2e3d6825a9e8b162c9514f038e2e3f42775c2cb222d3b9e08081389dcb170c95883849dc7188c94c4edba8fe09da74dc62125a1393e2b2942c9c874b1c8534ce9839e19149374ce187aa0f6c02790dc99a73f2c7554cc19fae3dbc0a08eb8996f1c242a54c81835e0c1c87a486d90da04da2f6c5ed02d531fe0f281e7173131f62b88ce898871a5c3488c3385361af2591cc7f279a32042b18ce095ff171428a4afb8a2255a2575c0531d3529b67ad952b1dc9255693a89549157188c9ad486b8a9604043794821840604b41774155825a05520edc24903b51f96029851121f604723e8c2c905bd1e560f48729a50a0b822cfc31106260a74aa145459f723d5c0a08e8c8a7b192433f452d8bae525a1cfc4e90a2a014c1ec802f073e0e642a2854b036204dc410892887c313c4a5943458d3654fa181c3e10a95044624784c081f300fc1da87e5012903260f5883b0f7a4cfc31d406782221bac38d853d22fe0a840d992230322040c04484b100ce032407c88ab1692122207cc6e90dd61c6ca0494272ad2122a064c08903665544a0994090b560322033c1110dd61c6c29e917f0542488c0c88067020612c407c94130b56488408e92bf00363b6c95b40f9868a485c08886d10dd61c6c36a853d22fe0a840d992230322019c081808909620c0c1fa88ab244203e4a4e8eeb256d03e61c582f90a9653543cb80f8868b044437486e70dd61c6c911819107aa040c95f879486071bac38d810303660a8425885e1225e0d2cab69220822314f48bf82a10366488c0c8806702b60d5c25886a70b9604441bd927702e20d242fc8969242e1c84384869d24ba1b94a8d84e10a5a41a430e80f709a60e2caa7869b06060d143968ca719fe334c3948d38868b1cb488783450b3e20943fa87750fa2321c65b8a8f28162c2a3e8c503076631f21a2cb1d19e2511c787430386060d146678ca319f634dc394c3ad28890d161a2846fa7ea320c1d78cb2868b0c641a28b0912722dd21a2c34515fe31e4887856f1e1d0d162818815101e20fc43592930d861ca2181cd41195e336c6ae8d070b3e0ebc7bc41118a7a45fc0d992230322019c081815b01120d5c25886a70b960d8c08894810b5611bcaa892170e421c2c34e925d0dca0b14182830305e20b3c1c580f301ee527434d861d0aa2199c33287d114da0d146b18b3119b635745d28d0718922ae4a3e81e7076650ca1a2c72b165e2e8c1a28ab694db07dc33b956915f629b45178a15155a252c5754a6d94da2be45668b2516120ca497b4a6d868a2d5c5b28b99075e079c5368f02868b079416f87bb10d6452439483450df230ca57dccaf1662336c6ae8ba515720ebc19489388fa307dc1b1872d164619dcab487d1129628645198ab115d707ac7a547d185460d5c575884f0d82310c1a287d10f7e1dd466084b916b62bec0f2832905b9330666092fd196d310e61484b918492bae41d87cf068a30a46218aeb28163092591c72d0aa2197c3998e5d205e357c590c329267125363958ab88cbf1ccc2d4c72d157511be38681b324460644033810306c652042f085ab022214f48bf815b011212c490b925d0b52199c334865f060a0b3c2a5866529aa4afc5a4894d0f2e03e4a4e846e8f631c3c6aa446f8e421a6c1ab846f0f6235745d28c4915724b24194917a8f631ec42c28d548f631a6c3978b911c9e33e464e8aa518762c840f583b1065250ca237cd5526461cb439c8b911c9e33e46508ccd16462aa40f583b1097229b4237479788761352332c1150a224e3229ec0670a7a26622d4c1b3054216a40b8865f05e20dea29ec0bb244612c42e592070296485c33b869d0d3e48ac26c9112841317e40b8837a80cf0a840d99223032212c43d8837702e205b42fc89690e1a082400a806300ce542c08e42098412485a11ed52908b908268bf87b1096206cc150922303220ddc0b885f90e1a0b34ab7871b24ba1b9491182a10366064404487b106ee05c40b6834b096217e44b4917f2ade0b3438d92bb0d3a035c19f817b0a5a14f4274861d23c203dc2698b490d3655c4019803500a219a432982e30cca082411e87970282051474f47979cca252c7e2423d847a1e5c8ef825123e63e923cbce7902823e8a11ec253038a024c8cd823c84133d6c049875b0eae1e5c8be820923be4b1411e42099e8a390c1048f528ccb55d4ab98ee31dc23b9c3328ee4aaeb39944a58ef4aae705040a28e38aae3083c95f936caadf0a840d9922303220ddc0b889690f6212c42fc834b02da0b34044862b12521a5cab694091692122aab6d00308b9488e2de85c312d145fe0d992230112064498385bd22fd55ae29a94dea8670b24a204ff38cd25322536cec514da50ca762cec708c63b12536c22d044e3fca4a5c94b14da29e2ab4c05320060f6a7adc08f2a563d1412a8f5aaacf023c1288f0a874b0e941fe4f4b9d023eac0a08f4aa21f4afc08d8103221d4b961d98b4e94db) (ReplayFast.packedGroup 6 0x18727e4d1f31f91463e138923304e946060d58959267611f497540ab81de02aa00ac0152a35357e00a8d5ea2cf00549a64f79802a3de217dc01505f53b9600a8ee483fb00540fe4665802a19927f5c0151fd518b600a862c91b7005446d511d802a459a800c0152001445600a9180a1af00549a750b5802a53f2526c015149942c600a92829e3f005478f50ad802a538a7fdc01522293e6600a94da957f005455f4f0f802a4ea21d4c01507513b7600a949c9d8b0054a3945eb802a17aa719c0152449338600a90ac994b0054a044c85802a4f22263c015098d31ee00a9392933300549cf490f802a243a4cac0152659263e00a91ce8533005414c4983802a478a06ac01501a925de00a90b4806700540194963802a42c2437d2fd064e21ba4aec6210dfa501a4acd4e5267524ae94d942892471a949034907a6164bc247ac4e523b61402478c357231123be2e494be91db3e6497e48e38d4a028c13a44fb805a13ea468c16101220612463c24526d6553a45ec68d06a522eea53943a8903338424046958d2a0d2ca6646958d3a1154aa686950c56485a453d29111c61b7c0bbc5bb08aa55340bb85b29147321463d8ca4913f223c372489585aa045a447c01523dd222e35090d48c070bdc14b43bf877e2bfa2ffc03d04a60714049919b0471148e292926c89b72abc1968a2a821b043409c44b38c561a7c34c81cd21ad052e7628e32819b0e3c1da40cba11240f432c9094817740a476e82212099019611682271ff5018e10e8d6a80c3399c75b86051d65008e34f86928043163489140158a46241c01080150046266403091230b120472030d56d11e9008e9bd802280af024412d402393322254259802312ee052c39c89628047015c2df8679120e162c89186770966032c05d806300c2005401181fb019a257447788a31306234403281e9025a38fcaaf8225057e3c3a066c90700ae19e42c59123019a136c44f888f11161884163927b231d136e48380570cf2162c89180cd0966136c47687951175136e101806512b24e74463406580ca018c0968f5900ca018c030812d117a390202bc0571245033602b80cd124619dc4c7872d132903362708057120e033405d80651246162c9a19123125625dc0a584db0e7217fc30188a7223a23c2495c4e100ae248c47e85bf0b1653a2491c9230e5a24aaabcc69b0e413d5673291f3029e0514a55821d1c813c3e03280631e8e38b61108f5494db38b4787814914d955de18b86e30a9555c607e9570aaeb166422e55718b320592ab7c6a324894cfe41d87bd267e388268cc0a31a31267e351945c92e325c47564907920e1cc4483873b133d55b639688f0aad3088c73e553f8e061c62a9cc9711c96242e0a18e6a8c2b16fc30a4907920e242aa9ac22b1d29241e3968906aa6309241aa53a38dca0d3497153118e661cd45524c278d221a5c14d92e2983f309c60f84bb1841309e25b84bd184d45b68b682ee95931cac98849f7963e2b224f2c9eb13ca175c4fb4b95a7462e545c45069894e41a4871552b849e3bfaa94d1db0a0932b63958caca98b119c01f8409071e47f4a6283b6aa4f1d6492a4eed80fe021477645a78b4e12a4a3d4b3196620aac63a517389360fba35bc49305021afc35b4f1186be30721b0c38f06c1357e5318f108faf357c3968d5a86c3017c24d9172833f067c1b083410fae1dec0b34cdb8e561ccc66d551b89f213dc01954b38aae15a45495497a0ae147c7af548189261afc262547d8202464c09c546fa47e034c9f15447aa9e12ac93f4f298a22046a4c2c985032a06747984985930a3ca2a22c69f0c66090c3494fed82923fb27dfc1491f7d475612291d4a4db443c9369254a38b02048e2542d83560d24a904005882200129b7c0bd01a2137231ec62103d218f25cacb950bae2df286dd36f1a9532462e785cd1921081610290daa41301840229208a84f4b2451981e703d22b42a08c4f10a91502e18f938293fb27f439689f89a5b34a43968d2c9e1b124c78642fba7920bea8a8c1af070a45429fac08304f645d29f1c0f709b947460f59328a32b12548e894aea1fb465411a441d8aaa43f43f8841ca78f13bc08b538da1d61b7c94c43c7878e1a0a5a7c1b906524e322b5c56b278e2dba2b5c5750ad62d3a9e6c57f2aa5449e8c587c30f0606e489353ad8e7247829c6d18b27c605662ba8158a703522491f534da79200cc3198928a673405c82e821d20794ac606f92b0a5eb12ac22e52c78bd2549a102cc1504094b16860947b0a954ac623192b0a57b13a495452bba8223182958c48d10bd4a062038070a4e7198491d5271a702446292ed33d0e21488e370859ea0f341d482986bf20f1488617a854aa2ff45fc5a2832914b947868f08a6106522d1a8f0c32f064e28ba8c1c15b23050a1614482852055477e28292f50fa1476e97a82dea2ff0cbc1938a2aa2fb042ca995179893254d26a4c0e91a914506375951a88a311449394c1b8106306a46fc49323b5125624a88dea2431184a9851138b824af2887c48f2a711fee28d87fa803f00ac00f51018b824d3286ec5b92501299e2748a66a14f06a48a0509d81e249c24c9c9930d093f5e27893ac8257102409545eb89e217aa7e5c2d128dd3f1637c9100803f005c00f4c938b82509a195c2cf065532266448c990ba2324a570c1f703f6)) (q (ReplayFast.packedGroup 6 0x114c91655b38c621a628ddd1bb0b6117ae67d91191a6d115e2f684570bd556c62a4842b0a9d56be25e8bdaab5b01bc53a52bd8af648dc1cc92bc9fef114c90a4e93a3964f8a113ce93045a089c7fb55ab94921ce45214f7380220b967b982e4aa6b30541ff95350a913a4e742821f1d2556a630e86172b4f03dc25184d8a7434e6c11093a0a1df1c24877886aab4b1e1c71d536387be4d8c30955a3a6ba310a8a0c62b228154d606890f4a5c300bc1ed51818366460296ec64b0e414b067c192c11ca13bee77495731df5167e311859e9c6b1cac96e48c3a9ca38d22b9c573118544de87192cf0c25322e14b8ff32959115e22b80d4921754d4746467ba26e4b841c142e58cf6242c0a182e51c992f3e6458bceaa332bfca8c8962a41f1ccc90755a18b8a1222acfcec91c72119c76b415382a640f40a48f5682a7054c0a38f589d1f3a442058e8e9c6b1364252911d018e38d2acec01d0801230e84488c31d6955264a685a98b522adaa9ad037082240ea74bc21f1d2d2f5eaa4869297a32f445eb429b8536092a9d3d1970f120e1a818d031274e3a1c112900ca06340c4a9a8ff8ab373a1c8128411204151de02983da845f3fc478382532055088ea3b822f0446089c754422f9d2a08bc8185597ab2e3a52727c7330e56303c7278d2aa9df539425194ef070d566633583a4ab2f41142069048ab2b011403b80f30715564ea6581509fdf08bc11682271fdd3246929838a99171cb45e64c89991632246488ca0ab231cb439c8ca09ef729bc3968a709ee7051c7bd8f729217242c7b94f7b882e10347bd558f8946185aac6c4ad2a8d494e07b925292671cb466e48979a5234fc2eb8d628023004444b89331d6515ce2b98eb3081e3aba2b9c4130ae5562e3509248ab131354573531d81a64c72ac3d58119394c76060931ca7171ce46014f3fa7163cfaabfd57f210156160378156947b28f40968a80ab071cb460353e9a68a391a79fcd171aa6175c79f538ba7d24e2c79f4897912e102475655818e5e32baabfceb5081a422276ac3b127ba3b5220fc4b9083d55f625c806f083d1fc62df858d09d21c149c3842310d5107e1d6841f0fe21412793cf271ce510761d683e708393c8e8588c8512512dbe23084671e4529060f28a4096d71b2428142758116021c13a45698d4606322aec56916d615745b7516f8b5606b48b755678b7e545aa40cc4f0e5a3142a31c1e924d5504616c86c70e2106de0db89d4a6db0aac58a4aed855a2bb298bc01b00f13f1e1128fc6a14b01bca314ac1a62e547c0f38ac093eb12f4663424192c609049b649d593aa06f44fa49d193a206dc8528c6287470e8c28a53958c4650428e9c0eb2901177e24885de9e1f03a47874e3b81d238ea564cac923a511462dd84509ddb0204776517d860a45f2332c5090cc94d7e9af86928b430cd42d04f618e0a3d82786c2811e190ea69ca83a89faf1b7c7eb412b81be04aaaa2c2a32acd3f4e0738fd2a473066c91c45df8336177a90dc2212a89048607381209ff7021c7fd4f0f891e486a71dc19b1c7527c69ca8f0e93a327440de89f087bb014c1ee557b8dca473428583d697a30ec45e84c7d8e5631f2ab6c3f50e12552a9e5c587279533962c08ce4a54305c495053cb86763b92907c325241d0b0e13382c2a41f0ccc5244e4f864a393a8fbc57117c9339627885e1241d2df62b2857119c915a62b4855716f93f560818ece9de7475c79645239faa3f447798fcd1f9e148c7994d0d9a1a4f2a56ac43321251ede56a87b699c747dc671554d8ae233faaa5c4e910d531561968325143530a662a83591851546e1c381b3035e1532a7ec5e1030109ce1398270a9c71a9492454db8bd20602a66c73118d552f60808c4485234b9c14854b3a8b6046267ac70f205d15de2b8857719e9529e30e84d300e5260e1c28617130618724a6c733129950a606984048b3f1b6437086df0dd2167c0808139019e06bca144291842a0a441384a85a9662a1296fd2df07154b1e274857b258d50ee4de857d0b7250ec2a4549d8dd21894a305473a5ce4ec4349543b83664f6aa14c629042a552a913c70d244d46fe0db89d284e746fc13954118c4e0812a04c3bb19c1501e2db87208153006405453cba1b634ba2f6c4f10bd94f2605e80c10be94efe05e93ca89b71c3c19984daa7531bac27586e499e71bac4b18a4c99c7338c6794a8595021574542436d86da0dbc06a539f8bee06b42da539d9ed20504759539384e247cc13952bd94ce0f6495e4c7d8aca31f29bdc4a107494dae4bb861ca3c7478c8c5535b86c60e126acc72d1ab1178e39991a688b3178c22c85aea69f042418b534d82020c4a996cfcb28f14a6e7f5935aa50738cc78740b38af602cc95e525189ca4fdc8c541818b7e060291bc57b257906062bd8616816706040598184a4671784a084c8b9912173c2eb8c8a8a8f15342a383f907bd489605185c9032132c63978c9c98ef31dc6584ee5a60e3b94a1a52178d721aec06a4fd99ee23b040a08fd8a3e701340fd51ef858e4ca20aac1b90abe05528f1c161277d476e27394bca39f1c7c13b507d817e49427d9d4ab11fe3ecc0a48f2e9e3307940f38b529e2f0e2c91b83849c6b223c34c423f847e118c2308f16847f41f42338f188297052c11f846108ce38d27afcf5f1e9208ac723519ba53a) (ReplayFast.packedGroup 6 0x612907c5d113c513fe66d920f0e1e3a746aa90ff09fe1b1c0fb44ffa1fe077438784fe83b70b4c0ed51f78766140a526c62b149947be1d98938a37f166486050ff8e1e43fc63951a5875e50ca87fd48308b1437e0488ee89a571cac3998d2a937b161c2df81b30c3a15dc26589bd2999431650b94ed0a2942962df949a88af00ac22b41db8c66076a00ac5bd002942861e695189f230c74a314005844a00121dfc4ed077d3dd6274943a8ccb044c3324ec781d24312453c37d237d12ce25992648d2b1a544534005891e001206dc19501b52b265838ec691ab05e4135944a89ff40bc1d988d488b31ec422c872b1d3a13fc3638ac9242a336c4a6870f03d250cc1d9902e95931ccc27f88390d8e11643878f7488b302ac3878ac90e5602ac27f869f1d3a491c7c840d5a60e170c22c80d49eeb50fc91646c78dd61b1a495c3ad21491b1e34f92aa89ff1c3c6aa8f750e5613fc74e92c906ea032442e873324d2190431d83ab0d8648dc695871089ff336c49592c90e1e13fc85088430f8a0b64363922c89ff2c2c1d984ff0c81428632090a107662a3a850d327076633d2495ca3316f22b445b483b3264e13fe42088170ae20ecc27f892a9f2333fcaa688629eeb02ac2f14f2383d22b3273dc3f50b0232da727c3b30c8138d673d83e89abf07a48f74c8d8ada40ba63ec1eb142531566228616985b0b349a783509713563c30e47cfaa0e0d14a4e87ce815702ac39b4b1ba60e25dc9dc4b058dbe488a4cac4352755216e1c3941d2b4e50d23e7c3d307863c8a2a7c4eb0b7232349d440a9815205e227dc5c32669121e2df86190c3a15eca0943cba53600cc37183f90a9d0bee2748a170c5e489c08b420da8ae311418641b18362246a062c20d17ad02ae3d8885b0f9e1a6c3748625068a541c05580c5280e428417d867525e50bee374870f0d062654a308c7c818b031434d86e90e410316055869b0c4a0314387935b068a16dc24386750b6e4c74ad140c581561f3c34d86e90c4a0d14a838b050cea0f2c1de8c85280e0bec85080c518f90bee34d8b050cea02ac3e78625068a1ba4a0395a301a62f5c8e583cb2a0e0ef42188551070e186c1b182fb21fe179c27d4b05a5e61f3e3e7885b8d361ba495547cfa9061bd63878e5d10c640ba2bbc43529d1121e312869b0d064ecc86f86b90d764d7412586968157483c0558f74831b4ecc6af40ab8156063498840ab890e02ac2a88737234a3b92243c6f50e22217439987bd031a4c24517418d8f6202ac39b818d1d3a0b1c37a870f06760e1477283570aa215ec3888e4f2ade216c3e38e3505d90d0e5408d54831b0634055932f0aee2c14055818d0d4618941a2935f004a1ccc37a871110ba20443e7823707562c6c1a18d41090e341a58dcc37090e30b2582c18d0ad202aa0c6c0ab15020d141d58e9d031a15dc582418d8d360632582c6f50e22393c42e8811160a1ce4584848716352c16a358b0495031a6c374944a94d32e2c39c8b88815702ac62a833301551586534856115013dfe1018d0290c74cf47c88710815702ac3998863167a50fc8fb871110ba1ef44088f7e90c702ac67a873326661bd498487c510c64c128a3d3f726113dd63958f74a09f16dc8274f4b81e609da75fcf4b0f81393e37a934b261d02ae05587b096a312e42b2d3a516a102ae2df80ab0b0e545c387833b2996393a055c5bf05ce483c39986e90e1e56fc055951d2492188ca1f894d06763afc3e288630e2215945338709245d3afe75f914703ca0b828a3c9c716ca2d5c0489146ab7f1cdc38795bd86760e2aadad0171d6a08ac82e54cda53e17e27bfd30905b63dfc5f24ccd994212e46664c8daa4246ea2b2c5790aca323275fcacd1d7e2b8aa46c6672182184a7cdc0cf1f354ee62c0941ca6434b9c9dc52f38e5615e42b88c86a4931c3c341522d8e5640bc2b887331a0e24ac66d432586660c9452552158e663122770c0911dc1451e0378e30a1bf52b4309824b01a64d72695c5651a554286121935e898f131c245501b8e7628127e4d14d0c391d063a0861c9d2302c4748821d1d493e6e05e930285870a5c7ac404d809a0b0a2bbc7330aed3cd634d867c888b08dc22292149abb203c3e382ee952f0d141e48682878f0f1c1a24a85937e086414e83868aa72a145538a970aa62a32668c73b1ab9204e40992fc985f0a8466849f5897227d2451cc2f1145357e6af80d32b45318e631873b0e7a351a631cc630e7231aa734c62116f93926aad9147018256da3c8c0390f21334680d948d0b6132d621c851498274bcc6094c198962310a4d7c69d24910d661ac89af1831304e44793a896fb0ecc7cd92928bcb17940a781451c91179673481491e6903562f280d486f30d3c5d7837896032df45804bb79df64e6c12a8fc897532ea41af835d18252ea65d4835b176d122686f848887ef0fdc6214015a64200542d84c3582e216f427b845b0b69305e06990a090e318c443895b486b330f4634835918052eee05f80c10d792eb661a8bbb06be2eb460b4c2f996a334467e4bb98e5a53325d5cc2f17720d6c1ae8baa85371a74916829b0d2133461d683b119a132d61d783b1196956ee39d8731195d334e66995bb029a050c72455bb9e6a051c73455b98c824abc1d98cd4ab6f101422151a3a34634e26afc24b17ad03160628d5eab6b))) (q (q (ReplayFast.packedGroup 6 0x2b1600c92e0954f290c0968a92950f453c7a5807a94e351ec6214a6b8d4242da530ce91201127f6158936c8bdf100c20080c10bdd0ba6174957e938f18bc08b8c852699271625286bc93471a6c2a74933888232d2424c8490ce11da6258876891e353dc4fe44dba06e126481f433186620aac88f433194220abc556417787ce024479041438aca14a447e402182ee00840a1917f0cf20cc2010d25f02ee0084114d483066505de499925f02ee050c26d82290dd21a8ca25817724be1b1c08d44db828619cc478872d09b524ce341817724be27cc18c8a7124bd06860d08ab691e32ab41948b988e6b162c891467b8cf60a42314c5cf241d16a63968ccc8acb1a8c31481f10ca114a636f89a312c5136e5588329173908a626d822882ef520c294817706670ccc2d4872d034105de0bb85650dd20c644e28a6b0d364e122b2c14311e2159433b82288acb1cd40a1822902ee050c89191450aa2271c2b2893306522e645a9957d16c1271e47789c582ee451408d4933955a1cb455848f182ee19fc39a8143004208a239ac14322fd1596543832916e10cb62bd955285cb1c1c46c418d926633620bbc18d065a05da0c6c73502ef06340bb818d0e720b9455b433395760ca45d3422984522aba196c32d0665153e3128bd682ef05dc55342e5831a0682114c329173506360c68b42844f172c0b78b94831b063433988f0831b063418c85a103ee1914325838b070a4b2c1b48bd6831b08a42d0822711e219e4373869b11de0d1431293850319089e18c8229204e448c38386e70afe162c2e3867f138a472c2938e9308060e141b48ee70e42144428486a12a861ae41138f73065215945ab422982360c641c2836b0b42448c38386e70afe08a40d88b050a9d08a618c931d070a448c2bf9551045219e420189c51d26149c4e38e530a220b924e3c319070a0dac891857f1dcd08a6625912280cb08a40328e9691e3050c9fe48118c6a19f2259c70b102111468aa8640864f44240c34143828639741948143290616a20d0c329174505de1948b92828714a492f81430b6e557c18c925f0e0e1c642c686350cfe168419381430b124c6c373817728960e141c58369057e493c077933b25d6019c2d59003034212ca0bbc8f106320ca40bb8a1516ae3b545c141778aa218d40bb94232afa2d920bbc45102ed120655c873114c105de0bb861109010c9e193925f028616dcaaf4327864e497a4dbca55151514b60f481e71585050e92f8143158a0c6438387190aa24c6c37389b716f247842d0852d204e23541c5452d98a21404407882306522e2c5c18ba5168214b44e34b79a4be050c5bc89b698a31394271832916f52de656283190e0e1c642c685510e5a2de41948b5a96f31cb418c931b1cc207a4116841f2abe17045b249b7a4be0c6438387190b1223c647889b6958b0c645628a6b0a512b1618c8a718e0e1c64528c589023526de1948b7491e31cb41948b788adb07a45624143a4be0c9c4f981430a534784396832e8287497c18c87070e3216242c68551263616844788a8b153a26d45279327152a2ae4a1794950ada1be42eb81430a5123c652a872d153e26dc5198a5122320584407914911e20e12535c5a114e10c9e18c87070e3216242c6931b14d64784193872d0e7631445608f2294d71c1c38c858d0b12154498d85a114d628545178a8b149e4c9c8ef4a6b8e5a509c5354a558e5a2a3a193ca23064e2952552cc8915490cbe9308329065e2d2a930d45f14c9497e93086b9a4be1ae2791ced514ad2b3615882ab159928569488f2314294a460f381eb145d2d0e9d68a2994520cbc1948b42945328a41938a5a8913122426a4e6187623b5432094031a21053639c872f1571051e0a68e61028e3cba744c9b50e5a26da114c0651d11087e10f82289fdf0c64a9c414d8286053471f42299fde55a473c421f8452087c1168e8aa4c30ca45c8430b8a5e0c2a92fc73919131cb45544c4b8cfe162c08d4b6998961cb46234b6596ca1cb45b443118e5a340a0bbc4550b764a442d986db0dbe1b8c08481770621168616683630b424702172c2e5191145162c49122a04f0dac1c24b778e0e1b9c36f86e3265906c608481b1204d114e2299260877f0efc08a8ce0840b18c41024979972625e45bb50278b724512572cae5204d451627591ba94e30e2c1c2836b228a05e2199c333145129ae5388a8f1daa2a62408d25f020251e22b6c8110a0915862b085570ada29aa267c0c1099e56da560c63515814c9e53783b115151ae69118ab887b74dfc34b86b928f500ae00b802b07b6524a988d409157d44b69e3912ca60b1ef48c552f382823652471c24311c54b262668ec2a2a705b41aa448188aa1a742404c1998321a427d0c42b0ce13db68a983849e5711e4a2541a187fa482c256933a833b067479581a51f4106760ce81a11ed94aae7ff8f78a53710d421d88b2a4fb04049e852498c0a27da7ffc0311ffd13ee8b5947e835b06b44ac40d589d60352054c4fb015244ba916c4310876145227fc1f708b10c96395832509fd489e26685c10b0e187227fc4ff244d22b635285c1115a1c8436b86d3013d489e387902f0ae21bd227fc9af09fd47e63ee91f88d2b1154aa788c70dbe1a5204fc24524fa511c04f8e3289ff18d427f4379848a529435d8378a4471cbc55252158f06) (ReplayFast.packedGroup 6 0x2abe19d8dba8c7f18fc51cc81716d5265e42182c7063a265a50fc02114660c7c52544fb89f607da4f8cbbb00f5276632683d4928f02c481849278ac6449247ac5ab298522f61c884652586500404a48bb8a222d2241cc2e3025a1c5c2f794cb0fe917be20385ef28621004323802f02764b023fac7171ef91bee00d92308beb251c03344878b3210ca180d21907de421432c903482eb05d42d08301086f1ba433e423d847a10da180c7f50e4205d42d08f3482eb0d8c8e088391f3605d445e862b0e160b341808f9321660c5c372871b0cd24992180c363238220e47cd88bd0fea4acc12382490b4205b445d8387057e03dc2438619236e2d24a09834516361a120bad2b3048e20e41b18175260508f637d8301286e2b3a0bad2b30d1a22f43fa8247018202f495982cd1ffa47041b185a10e421b5437586e9047a3e4c0ba88f5005e504c2fa845d1cf632945628387259a435211ec0c102da0e1c96680f720062d2411e48f5818202f40ba802f08ba44046aa48bd8e160b3431593a929fe046a3fac7f50b6e22ea3fac7f50e3e1c74a2588bb8b4235523fac363238220e47cd955c8df72abc1808b268d2b008434a8b35143d1a560108329063e28e22f9c5c328fd11460d9829885db32bc1768cac86f33f6c8c5409f8c4a0f443748695048a49fcaa78ff713e231ec9029295013e2ebc1bc90b314990bb66578cb108a256ec6278b57117a2f3416387f5063617cc9f687bb0f8e445ca21867f05da450453390f285db56ec6278b570636328c45e8bcd0fea17cc16393ed0f761f1c88b944311761c1465786fb05da048c9198c950dce320c272914716ca11ba45dd5bb189e2d5c45e8bcd058e16242c18c83288617cc921445191de508418d8ca30b862d5caaf8af903d622ec7b08c8308de114245dc8bb16ae22f45e682c7124e510c47a858927de320a47ac5c3283a50d4ad484a329ca47241c38e3302e203c40c848bb8636328c5ab85c3117a2f34aaf8af903d6308445d8f61263611bc18c9432917b319c2d08c209177510c45d941d286a56a4a7748bb8b12502c64148ad8b06413a3faccaf11761fd4a5f85c119611fd64ec88ad15f232bc3fa8bcd16ae0d7c61083570636328c63c8091063e442c96d93e6917732bc3fa8bcd06be30841ab8ca9240e23d464a88bb02e222f247acca90dce0c6ca5b88f509ca139c6418f61288523d665486e70636328c65787f5179a0d7462794b7115a2be45ab835711ea320c7b09443063e175c9f087bb1036440c7e28c9d0aa23436ad4838691eb32a4373831b194632bc3fa8bcd06ba313ca5b8b57115a2be40f582c706ae1cbc64e83872b52154447a4ca9995e170c6584a6f8b8e3d82456c8ad195e1fd45e6835f18420d5c1a9815b069e1b8453789d906362d5c3978c9d2216023caaf9557288e553c2db85c11ffe1172537ccaf0dce1cbca268c9c915b32bc3fa8bcd06be091461047f598ce22b4610431b96ae32bc2f9831b196117ce010831f17990c6e3fa8c210be64c6ca218caf06362f34456c5a128410c6e163812d12021f2488b831b06ae0e1462747f58be632bc164958718ce4c6c5e69443063e0d7c8ab91168be717cc19a94208be73434a2185f315f21a8c382867319522d5c5e682c7063232bc3738a6f066e1cbc64e8583280e4fb410186fb0f761f1c3fa82ef05d6308409183570c4a231ca2386c7115a4b122f9cd0d28861b9c7908f232b023274a0e94350d3617ca791cf23195d3c86790811a9e47160c6584f2186322d5c5e68d0d28864c243e18783049a19cc6548caf0df615fc9e68c791d62276404881870e5e327453785bf0e823f24ab98e5a9d6313a42bf870527d60f0ca9a886a9cb70b1c101916d261d34365e6812d0ce632a465786fb16ae0b1c18c8d0d05de080c5374d0d979a2d5c3e487bd27d9319e657802118ee56ec3978c4f193a0cd48a2931b16ae320c9c19442985b0ab41019259261d1fd61af8f5a8f570b349908c2c84af07a412b87ab0f7e1fd49c48a5d8d963882198c33114b92bbeacd901f0836103c7414a5d98d629741568aee83e717cc9e041f183e607c40194b45866e1c1c19e48118dca43940879000876f119c20483b68eb71c34abb43b78eb61f8c3f5838f23fa0edc32988109583064408194d4837b27dc0de89d79582547c5a281e515dd274e2a5854d09e24f22453c9d3114e06e463249d594c2161403d8079017a006409b41b793ae27540dc81b718cd248629b813a843f087c4904ca7835e3b9a335ceb11d6e166c72d453b994e343469143a587fe19ac42b853b074929ae3748a6a9dab4f8c13b4e979c7e506445a4e9188ce43248fe4e6181ba4fd2062d2e7018a51ca722d45b257d38fe246846110a138b61a482d6999b47f43f4875924aa079ca6241118812044265ac083263d329e68691a294c304ec09e80192a5902c653080b1194e0874748851f1c81329e741851f1c7d02c6058822b044a3d0a644d02920da08748264c51a54217e2530ca610a3e3d1c7168e448bcb17947ec4c4b8e5a2a62621cf5520612bb6651872d194d275e39689d693fb27f45058a57055e2a524fec9fd15da316a5d2c07b00f202fc9b84a37946e2e8e532873b15712e4ea6f861696830af491f80f716812de606991c696cb17048b44b53ab7652025a1d2b90c8e186a5a0c0d31f09)) (q (ReplayFast.packedGroup 6 0x40ec247823f01ae02f49df94130bf6166425f88070ef61fdc3ac8393092a000c81c85ab037652f47cb898502c9111e59a800a8727035c05e8095092a1d3a11dc00b01da2cd20fcc53502823d5a0d2c00b0182373c298842b2b324ae2005c00b03b240ec81f86051f71002e81f81a5206e002c7838fb903f201fc02f81d92076124411f80d703360e4c91c91750eca20142249177097e3a3422f846308ce03cc81c9035205a012421c823a872707e40ec903b092208fc2618e8d01e640b413f827b206640ac2628809100e1fac3fb868f20720e4c23194af2586111c2928f970b323d5c1a590a6898b08fc0ec903b01ae12fc231868f2071130e0cd81d92076124411f80d701821124404882d097e131422f846308ce40e481a935d0b3254f2224c06903b240ec05e87eb029e151481e81011dce145c8878301917640d20fcc1d92076124411f80d703f240e41c98463097e201c3fb844883f341040fc902d01e63ee402f823f03b240ec05e83010a3a21344048805098620ac35985df0a8a145c773451d9f72066c0ec903b092208fc06b80c10d561abc74890350986202441684bf0bba117c2cc935c898708fc05e87eb22e645e428b82a686033a347dc819b00fe076481d8491047e035c05e923922ea20143f5814f097e40f422f830100a614441cd91ac83f301fc02f81d9207608fc14086bf1d8e3ee2005c1a5206e017c81f823f03b240ec077902d1f72002c81c808503f2410414086bf1d8d07e681c80ed1d1a076481d903f098607e481a44c39c7e201c3fb912083f340e47dc819b01de40b40768e8d03b240ec0fc902b04f6130c42941f9809e40e407780ed1d1a076481d851d0e8a098c0fc47459d1a087c3c88ff08a3b076481d874b0fce130c8e1437b8d1e4102005cfb9033603bc816805f03b240ec248823f01ae0dec25f91d308be4104347902b04f64fd400587eb0a39002e7dc80ef205a03b4746805f01ae002c1c78765029e40d48bb903d009e10d411d451d847e076481d80ef205a474c82080ed1d1a20f4261c65317750dee7dc80ed00be076481d8491047e035c40488050fd60dec91c91c5001615147cb83e90843145c084437b81de130a0d2d03f034a0dec81c84211d1a03cc261d02d050209ec820868f205510867dc8069017a130a1bdc1d92076124405e837b100e1fdc210902d01e63ee474684c3829e151481e85371dcd1086140904103b240ec5d8912120690dee11f81d92076035c25f846308c23c1c81a80ef205a0a041bd41a5a07e002478380ed01de40b40d28e8d00b23ee40ec903b0922035c40291c5029e15147cb88852079069611f81d92076474c8208667177500260ec903b207e124411f80d7018201fc0048f5700b606943b1876d100a1f6c25f845f08ce118c81a9039218216642ed85170a3a108481e400980123ee21bdcbb12081002603f81d9207640fc248837b0a2e130c3ee923900121d1481c846308911d1602c8e8d085e438a261c23f03b240ec06b80c1100a12fc2338463206a40e421090e3207a10944d4437ba07e066c03f81d92076124411f80d706f61d8c40e88050b3212fc22f846309850dee11f81d900b23a342178913123214dc30d423f83b240ec0608dcf080e08fc81e841b082a103c7469035206e03cc0768399176240b47838fb907fa410435f86090a2e0a0445b903f06f6066c42b87450a7e245602d8f56916f076481d823f207a103c81b8415206a101c7dc9257104705147ab474f837640e21bdc1d9207608fc81e8415206a106c7468049081e40dc1cc80b9190a31ec7dc860901e6186c1bd838906b240ca3a2c1d92076124403f80d70e8a207422f84630b32130e8609038847f245420381d9207603042618bb10cce40d441183df01e603b481c823f205a3c1c04b87570fba4482261c915080e030482088b7207e130c81a84210a6e3d5c02d81a50e9e15121bdc0bd017e02e463d8c8506f51d3e0ec903b0926035c07980ed205a3c1c140807f0f261d3a261c8b7207e076481d849301ae105c74680f301da40b47838fb90d7e119c04b8605098522de0ec903b0926245420380d7018202f445b920d0a6240d481c83fd082e0214230802f1d1a03cc07693691f7240b47838f57012e0a0402d81970f25245620381d92076242c81b8409290e40d211dc39b0d1e0f64815864d04763fc23a7c049012e117c23190390736245204bc09721ee3fc2185cbb1206d06ee0bd817d1f2e040c0dd42a79dce3d5a0ecc0f51d1a01640788f07006e01fc7dc80f7205a02f405c8dcf029e15142b2903d1dce040428b85370a6a14bc29c903709b640fc0cd8b65054e1d2c3a787e71fa6398490c83e9206640ac81a838d06160764029803296cb03d47468fb9029e40f42a280bd1dce14dc0808b5791764caa153c05901ea03dc06b80b900e2087c21d8f7905da0e341538746966b46cc2a243018a8a3b9c28b8537060240da593c14f1f7126a60a78e8c91c7053c81e48239d1a40ec4858417247640d22b2d0f50a890c8601083250641114e15681e70646080c4d492f0888b1c5c83343d18aca19e49d940a1814209da18acc8506290f069128103078218941e8950703e2238c01943c18782114a04fc025013d0d1e8c587bb1046452493c8445068d2c6ea448272864f4fb40dc832695f30ab498781e51d7d) (ReplayFast.packedGroup 6 0x40dc040902b050a25cc67b876b001e00343f587a704720fa4126890b23ce4caa005c1a91f2e02040d79033019e012c043903f0336040417182cd059e321409a8117023a0e340bd80150a22001c815828506820024618859b20720e8481b84db26561d1a004c341010217541a0808102ce067c8ae85d8800f40cc125824d04be098c8168389043e0dfc0908a590b9a295a001c04b010e1b8436e8b350a8a04046e78565021a0c1416682cf062a145c29b903326ae045c08e838d206e136c7cb85110cca020499583e90fd633dc8ba902b051a0dea000c0b9017a000c36e80011e0e03b4003817b0aca012c4e340078006000478380ed1d1a03bc81681d92076001c81f84911f72066c004878b183640ac0eb8049021602f405f8565059a012c125809b022d00260008f07009203bc81680ed000e40fc7dc81d92076000c05e8e3b06fe40cc18285648003001c81f8fb903b240ec3028491047e035c03f800b097e201c402880b0eb21e2c0048e3b012a000401e803724723fc474690f9205a0a9404c40099f72002405e817b02fa036a005c1d92076119c81a800903b240ec060845f08c64d7481c40098b32017c0048f9700163c1c0be8fb88017001c00185990012246c02f817b020a047a004c05f02f6000c05e810f02e60b340048f0701da1592004c00300be05eca169033021e02f40b9834d050a40ac003903f034e076481d849101ae002c81680f31f723a343028059001233dc22490368017000c02f817b021e02f40b9834d2056020ca169033050a001c81f81a70546094404b800b1d19025e0ec903b000e40fc24880030dc21b74371823f01ae373c0348059006e1d9c958885f043e40e423388112069017e7dc809d1e0e076481d8007207e1244001823f01ae02f4302805f2066025c7ab80b7206a15140a280fc816f119ca02891e80bf001c81f81d92076181404e8f07000602f402f8e3b06fe40b40798e8d0a8a053c0858139207a14dc261903680bf001c81f819b03b240ec302807f092208fc06b87870f1a20ac40685dd097e1c9c231904120721a3c14280090ec6017c81b409d83b240ec003903f0922000c06b80bd01da03bc746902d1f720164302819b0092025c819837f04fe38ec3c3882b238a176c2108f96812f042c96b404981da1512003c09700923ee400180bd01da3c1c003817d1f2e5484005c0451129001e005903503b240ec0768f070092000c0038fb90232247c3ab8779013a45f4a1694131eae55c47cb409d81e640b40248003000e3ee437086dd017a373c819838906fe273c086820d1eae04b44e44049801640d400180071f72046411f81d92076035c0bd80491f2e025c07980ed205a3c1c975803f08ce247c04e875d0ec21e2c40688df208217d4819838906fe09fc48181bf189a1e64304848f207a10b481b4049812e05ec00590350006001c7dc81190dc21b7411f81d92076035c05e8dcf01e603b48168f07007e119c48f80490eba1d7c3b0878b0f72203446f90410bea40cc1bf827f037e0ad425a810d122a217a005c0b7001504660cc8197206645f47ab40b79f72001c00186e10dba02f46e78145021a3d5a04bc00700061b8436e80bd1b9e04342a2404980061b8436e86e3017e373c12682510091001e04b8fb9000e40dc2988541104640f2003c007206a03b4783803f03b240ec2338517221e1fa43fb87590231025e003903503b240ec74680b7206e151429a903d0be2025c78340b78a6215040a9400783b240ec0038493091e0c2c8204049a74640aa003c007001740f48a18b34800f002c003855100061b7437180b9009202dc2a5839918f6321489f40b780061b74371830502161504379400b9f7240cc0058e8d009202dc07ed143207902de0058e8d01e640b413f80971e0e01fc28b8003047e076481d80bd017205147ab854121ea40dc642805f071a38d204bc0ed1d1a3ee4005c1f911c5001e5938e8c80073ee40038e8d0006238a003c003207a002c11f81d92076035c05e80ed1e0e3ee43048097206a119c003817b02fa3e5c0dd955d2072166424691f91169001e0768f0703b240ec04b903508ce001c81b8003207a3ee4079902d001608fc48f8761101a237c8208145085e1e8c2a08f56812f001c81b800b0182373c1cc84250749001e0768f0700fe3ee4079902d000640f400581d92076035c05c8dcf012e40d4024800708be118c81c839b0b4e53d447a85991f2e05f40ca80b702ca03ec07e889f1eae150c62240b7891e017c304877f22ba1de440680b70f0e352415481be800f076481d848f1f72000c81e800b047e02f47878809100e1fac3fb87590232001c1f485170a3e0a9a08cc0ed1e0e3ee406b80bd012a0e4c0bd817d0b32036eaae8f96812f3ee40768f07047e076481d80d708ce00fc7878809100e1fac3f187592962033404a8f5709fa05ec49e40038016069481b823b1e0e111c24a903503b240ec23380f3205a08fc001904111be201c3ac80968007017c0ec903b091e119c06d9033047e035c0018969282617ec28b84bf218e443a06dcfb901e640b403f8fd30eae025a001c1d92076119c1c7848f00be08fc2cc80db1f2e16ac81c91950a2e000a06dc03f03b240ec2338fb901e640b411f80d702fa1e6406d80f904fe03ec27e90330bea011408c4495a286111a001cfb903b2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x145479585770c9214f4ad4803d0476243c1a48386816728bc1f483a502364514524831f26121eec3e382c701662a5488b83570b1218bc94f82631572014c1af8999149d0fa61d2811b228a292418f93090f761f1c16380b3152a445c380812d05de206c54e84e70e862ae43928fc50a56158c32b8f7b0cee2aca059c9b5074a046c8a28a49063e4c243e187830b1218bc37388a90e0a13a45339237071a53f443581170bce2a74939802d1e3e02cc0b08a4e878f0e941f48a49058e13f49218a95078e046a1f4c5a1066a293c98d938315290f1e17183b983f22a2c1d285c30b061874456943509462a742e584e5240e0ee433b8679282a2acc5568e6914f90ee62728f7b007a15bc0ad928683f3170c375857b246e536c0fc8ee521ea3cac19d87050fe2481ca85864925790e964a68ab68743170c2c18d0c87270cd4895438d89d215ec533943521e215221c4cf6f1cc63a540a282f91c810e0e4df8f6f07050dee39c82a886db2cc455c4351855a0abc532434d96f248a21a3c56f19f50c5687e9186861f0ab4185c1e521fa4e22184c67919350c160f49440813b080c04e43018e2e3a8215dc1e9056208d499f879c855330f43968c3a854f0ebc0f488af1f210a964378cf8850f241c7c84285a83a512c344838684f3053c71342638b123f5212fc5870b163552128d3c3277508fe94c80aa8477535c9b242398b7e3d82117c3c90b7e161c0288008841b531c1c34209a5fa14141d6944283f316fc2bd861c83cf189c32841d982c20d1a0ebc367070d070637488aa83770bfc50d8a0103d629120d2d42715622ca40f28b9c833f38cc1a7419b8612550a0cac6f909c61b3a0b9c09100ae06143c187ae82d7485ca52416780422cfc1948a1e82cb12dcad741538e5a2e0a01ec1912ac203c401e412183660822021c0431581047e9aa8ac082332cf41018a2e821b1c3c1e380aa820f012c0818189022d03fe39d8c0e81fb3fcca22821681b73ae41129060819b25fc75c40b7aa822a1a04ec323000102667df8e62812f123c7484095884650c2043ca2503ce2b1a02fcf491cfe05047d34049951e3dfc5f3403d88fa3e1494e4015a73e10ca009c4a12319003e2ae8978801b19dc91e400b8c86516a000c0011f71002608d8117020e1452003d5152555000e08088ba8003000400180731d19000e034814f0a8a40f40808b35207e000c0038537124204e408484b301a23e5c90194d3080640d481c84270b36125c81d4007800601a40a7903d166a40fc2a2810101c240dc00a8f97001e001c08d84fd0a22246c81a932b00760e3c08b862f00963c1c0be88bd01f2119c81c845f2ac640ea003c1af06a205ec06880cf01863e5c81f819b0202038403488bb206a4cac01d800b02760b8c4dd830f02d61bb4383800720064f3c2c885931e0e4baca3388bd08ba40e2003cf9709b640fc287819109fa05ec0d79033019e40dc0cd80e100b201a400685210012001c1c7803b035e40cc06880810336038402c8069039600f41f580130e9a01c410f825f22a1004e0e58ff1038200c41c7903301021f8400980cd077203fc22f863708ba4b5442a9039205a0e24434403d8fd21fac3f09175019a09fc22f92d52059003627e9037071e00ec819819b01c201640349443243200342c387e90fde001c5ca87e10eaa072c1dc807103d23fc2005c069265640d426d90370202373c28b852f0a72002c783804b113d003e00a8069029e40f459a80030a8a04046e781390a5e51a40078f07010e012c46d90b1279e15f47ee8680801f3e5c26d9037207e066c070817d006e040409c85170102016400088bb007a40d490c88bd0fd21fac0079038802b01a40a7903d166a136c001903f0336151408080e100b2000404481a90e460424436851700923c1c03f801502f606e47c9817325a616641b6902b103a176c143882f2082202c8f884ab2076242c81c8463097d01260449357031252d41b6844d2ab500560848517206e040401b8015207222ec01e9035295e1194449401580fe042428b81a90202016400088bb007a40d490c87e90fd6003e3ac9175123e09e488e903a800701a40a7903d166a40fc0cd85450202038402c80011b9e1b8c36e86e100063c1c03f8037002a0b8c18282cd059e40cc45d9035007a012481b84db012a003c7cb8089214e498c0d4810928ca05ec22b911d0a2e017c7bc903b045e49b2007c037207e066c070817d117a003c81c4095819e09e408691750a2e1fac90c400fa06600dc81f8059001e017c004d02b050a002202fc07f04961a3c126904101260a343c940498202373c29b81390212030c7cb817d117a40e41d094d321c63de47d08ff10d1e17fc815403d820222ec81a803700d2101c99584170a6e438c81d920b021240e43178f9702f622f200ac0031e0e01a40a7903d166a40fc0cd8545020203842b2913b0e46532c49080cf1f2e145c81b84db02fa2d5c007c301001740cc01b807f00b2000490c87e90fd61d648ba809304fe093415f902c80071b8436e8069029e40f459a903f0336151408080e100b2373c0258003035e06a47cb800b2996248400794b30a2215f47ee932b18ed003e26d90370a2e0204819804b010e00040bd800d03ae00cc1c6800f07d21fac8ba827f051a40b4820825f070a0aea007c40712164cac23d94e4801b) (ReplayFast.packedGroup 6 0xbae0f286530dfe080c9878e5b0f821f0c41f879f102e4bc4a388233054601a40a4903107c217aa143c2eb0bea2fc41438d1e8beb10b43968bf285d72b6c6af8b10846341148258f0924da4122035c119045a0c6489186e706fa19e42fa855b0bf618f4a89806b025307a43138be480d707a4310806b17b64abc98584da80d7093410182c70dfe07a43108f3b24d6071c3ce87c9108e1f0402c806b04620bbc1758e9b0cba20fc13f812909364a4c49b91628c7b448c67d8c052abe27cc2de93ff1a8d17ee891822d0bea156c33c8119063217ec6af86e70c7a16f4a2c463d8e5a34e467f89f325f6352a2fdc9f3224617ea2fac37d224608b418c8119049a19e42fa872d0dee2fc44b289611a3e0b1c101862103d23cec0e3879d0f92211c035823105d60bbc32d827f03461ac48b14627932e4aba2fad1230bea2fca2fdc73927f117d608c822d0632357c69141198232054a2adc7050ab5046632983830232109e2138b9088a7269c95f44278e0a448c2e19307150227cca1a941d0bc219fc0fb85e9229a10a49b581f910d6400c81886df2aa904668918119084e1aa459f8b91150227cc5ce845315a104663298383224604645c88a8113e650d4a0e8b9903ee17a48a68a1521ea52ac7d14427884e080c329838322462e442e19307150227cca1a941d1f9219fc0fb85e912ee17d487a82951885109e89184268beb3f0c0a78e988ab74fac211954a8707448c542422d8ab608b48918383084f1cb459f4383884e08b4a9f9123070616ae2268a328ae704b418f455b845a109ca9f9123167a02cc1c1c38301390c7e1f385630bde532c7be422d845a0c7c21387190dba1b6c97491230166156c2b98203181e2fc419485ab17ca046c7728bff270617445d99093251e43822d5d2a9253e3cfc56a4573a24654fc18f80b307060ca4000455b863e08b421387190db654fc97491230ab63b94954811a8ab702cc2fc8bf10abe2ffa18ec203063a000218dc5f513ed08b631e831f22461acc60285ab0cf21924326831b0bf602cc1168ee5248e046a116d2e92a7e50c4213912317e20f9c5ff86270ab62bbc2b9822d1da11ace18f84272a7e448c2fc80b28b5718f418f953f25d2448c6028ae30cf2193418d9431016616ac0f28329202518f618f83ab084e02cc31e868183d2210c3e2832905c117d639781a4863f1cb4213831f0cf2448ca9f86810bf217d41d5847795624fb49858898863f1a042fa84272a7e4ba489194310d661bb423b8d1b07ce0c7c2b1908888ef448c97486810bea1acc37684bd063e15d484784d50d9e11dc90346eda8861a54650812d0abe532c7b546cf88f21352359cee50d663164673811a8d674ba489195928d034ba48918bf30d6619e45e78563084e4ba48918bf30cf22f3c1f3953f0d011ace8918c07084e448c52581e902ce1ca22fac4270e321b6c97491230bea1cb45f986b3180e18845258e211082205c9c592a925fa2f9a359c5f525d2448c3968bf3084e1c6436d953f0cf22f3c1f386b30d03059c34046b38ab6155460192a917cd1a0689b90888bff06ec39445f5884e1c64a9f92e9224617fc33c831f0bea1ae436d92a9058e1cb454c8a8f1562138c3108b7d23a229fc8898a188bff0c7c2ff460bab2e3a3c20c8413208517fe37391232a7e109c2fc90cf2a7e4ba4aca8f7b226e0ba2213c4272a7e17fc305462789aa11dc491406580ca000480c82211d6d109e38c86db1dca189c95485bf00a6045c01384268c4f54fc3408d010d02189ca9f92e9224634949f88c088d57349c6058d0319562ad42718555063a496a340c6272a7e4ba4891872d1a4e302c9f88d0280af0ab402b4627aa7e189a332cd270e5a349232bc3b327ba47da31bc4fd0235189e5d0872d173d182e6a787391ac117fe396872f1a9917ee865838a82a7054c5c345f5840617d22fcc203063a17d61c180008bbf18bc1fe45dd86b62eca2edc1e5162117662e689ee8bab0bc419d45ab98120f9c5f84591980a4bc460445658c163aca2aec20317a9151650382af14a5026604c8f308a87053c0a28e4a8a733f7c73581491e6d037e73b8fed1e81036606c80e501be38a206cce7101b23be2230cef51df2118477b452b9fde25c2290c06f153514769a28ed6898b19e42628bfa89b70b743668b7c898f101c33f44c597220c946008a430cee0ca40f4872917f9008e31280230a9e2eec58d44c393864d0c4e044b584d63c5a259c2c722c1125e014801703e912563108f9103d24c32240c1e905c23edc51c87c288f74e3405544638ade33e222bd38d0cfd002e029862f022e002c9b2444d8e5a02ca224ca1d145a0cd41f388391435111e33c8f7a81672ae40599222833f3ff40cf442d863a30b21e4c05d1969043e0878e2c82870f240a142058c560812142c6d905090f2e38483ca884f260c1c5442580d24e82210c10118a90fa62ba892a878f524c26343b9a46e3dd2142c6d3160902ce059848084c7162430b861d257253947688fe51dce5262059cab901661cac55b40b381660a1489183b904c50a162c48a8b145e0f1c010831f1491098e05988a91dca0c6451783c7151608eea1a941d09461b9c2e18113022a517411d86e309d6098c73a8191007a26f41424263a86a50742518f150bf108eea2e811502263b9438a9435283a128c89186e70b86)) (q (ReplayFast.packedGroup 6 0x46c2df8119158e26e4abc8b7e8233046c2df82e70cfd0286012811b288601bc035822d0632448c08c81c701422b6a0e3c5bf2abd046611685bf00d60c64aaf82c7288601bc10181c70b7e046434d920680d7510c012822d0632448c4f38b8117de4fb43e18749023607cc68a85bf268a01aa0f9c1b902b101aea21802500d6046c1168b81004a448c5f78cbd054e3474163806f063207cc02981172abe32f45c089e7015a2c4c93a81e5012238aa0f9c06f12be2e040048515003614a41c48d2480d708b4012811b0b8a01ac004805108ad01ae2e28b8106320eac1e68d1d1272248c589406783d20ecc16e87c10f8620fc31f4025804a01ac0fc81f311de019a143c1e927f9095e315866721821a42033c6770e0a19cc537862b00ce13541ea82eb045a0c6489186e7268a516c95f93cf023a006c9d382f905ae43bc27882570d3e0f6c13b82a3050e4994353866715ce2bb40f48f3b109e1b0439c85a8850f18ac834868f0ce1095e373822d0e0a448c315945b0cee19cc537811d00360be416b90ef09e24e9c95f9003268a019c26a82eb06320a1c12b8c43046e472caaa82bf12ea199c4e942f9a24608b433b87050ce629bc373862b28b6047400d93a7279e4afc03384d505d60c64aab82f927a216f418890f527b6095c37192ee862346f40eb42f98e0a1b9c315945b257e4f3caab900309aa19cc18c872302d205c49ed8fd70a9a0fec3338975046e095e9a2825715da27d420f425783d2095c47f806f2849019e89185c3286a50742f392070742136401e913f200603c447a834b00ce1a62175c6730cee0bac2e19435283a179c45685e905f229bc26c80f701e20e1c0bc819100ce400c47a834b26c10be6a1a85e9268a507417691230dce3caca8993eb03ee01bc17c90f5068e0c260f488fe85d723bc17542f9a68a10b4a8981f7164a079474342eb8cee0bb4339822d063229bc175867709aa19cc53782ed0aea0be467d8cb3277a0f8217cc2ed0aea0f542b392f7199d0bae6a38cf908c64bda0f9c02500d607e41168319224623bc188867f1d6207cc1768c091a0233542b793d283e700940358311224619fc75888ef03e61ce418441f3845a50744778311286a179c26c80f7070e0be44569123150a4d1433f86e705d607ca184c67f19920c2426a84b9083f01bc231851c862323bc0fc91230cf2156c20f83111ab1109e39c841e8623448c116855b063207a41888be317b20ecc182c6570d9a0c12188d1230ab60c441168319058e0c141d9872d19ad107e6048d571a0207a44cb95b8851f453c56041f991de07e4891828f0ab62dcc33c8b9716c60ecc20f8b910b8650d42bb94a70bd243d42a18538883f07e41c18426851f2e7c5aa867f00de3ac45b9856f113a107c5b141f98cee19cc14782ed173201bc0fc8a6f07aa2dd4237856f09b507e65cc82ed22461b9c216856f03f22dd2216d3452a2607dc50a8e86851f19cc33b822d063210b4576806f09e613ec147941d172113ee891856f16e207e60fc8b90851f17249a28aed00de1b9ca89920703ee2b2c23e8e87055a38e4754825312760a3c74f44f38ce619dc5768a6f16c20f545b884b90ade0eb4764914d28a510b63398677045a448c37388ef14de10b427985c3286a50742f38fc9115a13ec2f484d9200643d407b94c318860e1c7f986030cc61a62279c6730cee29bc1ea84d50ad62d441f092e5214510b6339867711de29bc1ea8b4d085a01bc2b783b109b74d14764442d94de2d721f0c6730cee117c1d78a6f09aa0f54851406b80d6009433b866487130c3c589406b91de01aa181c119010e2dfa08cc1e90bb501ae891806b0b8650d4a0e8b89016f481cad4803d09b20e1c05f812080d70094116912300d619cc116934509aa510c18c912300de02dc5c88d1319760ebc5f582c7060902de2ba8ed7097a12dc65f406b89aa510c18c8b811a4a2fbc65e867f1a2a01bc16384b90aea0c3c76b8b130d4602da012c65300d60094a21867f00de046403580252886194c89186e707821a8c92280b728962c8c1e884d5042e3b5c74a820302ca2faa175c64b1885046603580252886448c116811900de194c18c934501422b6c16382030712071c0f48b11113a216c58a944315fa12e458784d50aea1472050c1e505c21f043cf8233046a080c1568bf0804b01ac32991230e0a19fc75880250142400c43582eb182a43d42a440a180d60282175c0d1237a0ffca8d428789ea448c29f8137237a546a050c6530cfe227437186df22463ac434d87050dce3914abd8650804b448c32987050cfe3ac437383c107a215a435180a1056e1894012854f050e29c496584f309ea439c0d7c0530ca10286329867f0782448c75883d1262602840d742878c4a0094372950905ae4d8c08594ba81431a8c27984f503e2028401941af8e0a448c143854921ea06bc1c342878ca61c1433f899f22460a1c256886a850f15a44b3838680d704641168319224601ac38a867903ee0a1c2ad82eb07c22b8c59282030c42285493583030f750f8608c8679045a01ac0fb912306320a1c2ad82eb0dce0f848834303858e1bfc3e3883324f60bbc32e84e102460c0a1f0c62103d238846af884315b21f1426d94b715ad0bae11687150632448c37381e505d60b843e0883f25e210b4ac142eb83ca194c17592690b21) (ReplayFast.packedGroup 6 0x21c50d8a2d144604b433c85171ef60eb42f783e7213e3df487d813a810f448c01b8673010e2a240128517147a039a043c22d2246009401b86730a2e0c6492182c7148e021c073c31f088d021e01b8a81010d036637e8701148d028601b867311de009428b9123147629ec2b98446806f009428b9123299603e411688ef006e009406c83190dce028407385c728b1039e51082c7248629ca050ca79144207dc50381eb1e9d026e28b85730892024e63e8aaa806f009428b9123299603e406c817b045a009418c912306fa3cf4049835707023d8c0738121006e3d3c0a5914f1ca2048c1328f5d0efa07b401fceeb260a1f2201bc37d224608b406c83811ec600dc126817b227a219c7ac8e51024609f413680a0806f09347b1817b017e026c774814b1e9e38dc7ac827d10ca00fc01b8f77106e39420a5cee91ec607748b282c304dd048606c822d01260e047b180b302f6448c1be81f702963d3c09080f11dd243a48b2827b1eb20a5c7ae412181b207dc7a780930636036411681f71e9e3cf41c08f6301ce0df42e19435171206cc14c87a11eb9024e05980d9070e024c0a580f700e603641c380b3012646f4876814b222a3e244779253239619dc07b81f71e9e048c0908a130d5228620a5c1f71e9e50747c184bb13ed04864c793371eba06241298ee881270e1c15c807301b20e1c15c8121049a3cf47b8819902f60df472880e1024609ac77480930eba1e2c39c81be8247036447786e7248a481c9c2900307ba063c7bb8ee912961194ab28f80824300d486c8e51007200dc7a782671dd103e606c9123004a145c07c814d13e6290a08cc517299503e60fb81bb29963d3a06cd0ed004a145c891812d01b207dc07c80bf017a030485a814d1486170ca1a812128a103e611680d91ffe269c0fb81dd224600940968a1b21da0c64373926f00a24afc0e585c7248a45ac97582690166056c1c383570e7245ec9fc8a3517124a0a06cc0252246021c07c89f301b103e62e18b89283a50d40128517224602fc07b80f1070e04840c84087804a448c04340d9825a048c0dd807327350286a878ee8810f145c0a68aa6804b009405980251896013e0129123009e028404340a58e5a11dc55a40a18e0a1b9c08d811909d2487457f83cf01b20282043c14d0c6e021c33c80b3154a295438286e7001648da043c6370d72448c04387f1136d021e11c89b6809f013c01288ef010e1ae411680b306322a044f991390e5a29fc8f78ab0810f448c4db855b14de19cc758404f8b5600960278087004a029206cc661245d029689187030dce046caa584e90cc2516c08b8ecf00a6285c57f871f04ad021e0a9804f0cee510c3398025045a0c64891862f0236021c289936500de02945f68d1f058e0c3c4918b10814b448c027867302a619dca21802500de212c9a294cb0611021e012804f0ce6212c33b93450c5e510c052806f010d029602781530ce607a468f872d1a45021e7438e8108161054741920b1d09013e07c804f004a212a027c22d0632448c06c804f17de2e0401293090f8220fc07c8d1d03d2257c37d862f299618ec30f8fb30dce1c54904404f81f2036411683192246013c043879517d9021e027822d06321bfc10180870f660e1c1ab84b2810f080c89180250df6085c06c94cb013201ae05288f31d29013e1169123004a1bec10b831900d6036402780f929962cdc1018087049a02940a5815d1c82051404c415d81b208b40279123063203e401294cb00d61bec10b8b370406021c465811b008a1ecc4b182770e3e24ca0a5ce95106e10fc2178230814b181c212408796fe021c05293971ff103e633c806a814f046c022912c814b2cdc5c08ac727ca2dfa027c06b004a448c33c804f0436085c4bd8219137e006c05f80a4809f0094425806b004a013c053804b2259013e06c80252246052c8a7802501f2013ca828c4281f3453c06c806b004a03e20a5c13b041a0064a8240f98c5e392206cc06b004a448c3828679014e4874aa586fb109610bc10b80f9224601ac38280a709d2552c211938701b21c8c2d295b081f3012ca8290f11885036603580a7243a1c1489180252a96108c94f862f07e6117437d8217085210bc33c884b0fe2101c0af80d9029603e40a78fb11f56119c23040f9a04a2dbc80e40d9845a009403584070cf2029c89187f1243a1c14aa5842f084610a437d8217253e18bc1f9845d02be212c27484fd063203640ae80f90986272c4ee8d5f13bd0576715814f1e0903e60be8e59029e3e5206cceed1f4603647d88f8b1f5639947d78eef091a00fc1c0839112de3ea41da80f902ba071c3ef415f89d213f40fc82dd03e606e416b815e85bb2e440f48cc682bf3bb47358e631cae39c47148e6f007e01740e1896f0722057c26f42d784420b5c7dd8ef11f1a3ef404c87f90a823f0216bc14f128507e60a5822103f2053c7dd8ef108ca3ef20fcd04516de412a0f9c4c303d227720e3c05d29cd029e012811a814b02943d280a680d701ac3828025224602860508119aa96046a050c62f07fe3054068811b21ea5342035d44300de01ac012822d224602849a2862f08021bec10b8119040627345f58575037239ca08cc6fb0236510c373860b1d2a1c547b38575001639e45c8938d22b50286050822d288601bc891806b166e080c01283190dce))) (q (q (ReplayFast.packedGroup 6 0x3ed20c3c119068a009428b9123299600dc0bb8fb303d2004c9fe40bb8a2e19cc33b853b15da158c05d417780262e4208cc013006e0094891883702ee19e408c8fb3050e2e420bec51713ca17442ec417780da1b9c317851311d24d920aec6e70cde05720afc00d002600dc012912302be039c0bb93f9025a3d4428d8f4c82ef1804572415f93ee06e441a40e799123d3c2929020801b004c0128517001a16e4219400d804a145c009800d09d610ca05bc4232425003604c80250a2e448ca6f801300da00dc28a8a170c5e045c37d80b70b6a557c254927501ce00349a290c52a8e322c4a3400d8a2e19dc00682171266251a073d55f237a46ea05bc0250a2e004c219409988da285c835406b8b7e185a009c06b0b7e185c03586c700d616fc30e8013171201b426c80bf004a145c89194cb268a02642ef95a9006e02dc3398219128e49d48dc40b780d616fc30e8013171201b426c80250a2e026486284eb28250266073806b8026046c2e18b892246009428b941d286a01b405b4013802616fc2e1811a802719e400989a7257e185c33c801303ee481c13489bd070d004e7e486790026185c30e80250a2e448c5c98677006e1b9c2bb815f0706251ca2c822d0702009428b91bd23924a7c08d819102e202647d98037004a448c17f81a500d61794043820306be15646154099806e00948918fb305fe026409682211c79057e33b9123150a3f24009861d004a145c8918b93006e1b9c4a3872100961a22009c61d09a601b4009415d8432034c45c406d82ee17047e49123004a145c0bb85c11726057c0ae806d006e50547d98a6b05fe3c9478c8ac282ef01b45c8415f80da2e4407cc6a51fcd01b603685c11246448c012851700da17045c9815d02be50549a280f9006d057e535806c82bb29ac0fb4153906a0bfc0aa8b1e82970a5c4df82708277156467c406d80da23bc08d4123851e046a090c11b257e49d41e089a680db23bc37d806d214201449c6406d91de009428b9123299617140369345006e212c49180f99f66079417f8f2528490366871920b0905029e05f91b080db23bc03640a5858e1c04410409ba29e464ca4581908127009428b912329964e6a036c6790b8a248c0fb80250a2e448ca658677006e029c036809305fe157c9cd4093804a145c89194cb0df6085c2af81f7006e0094043c12d084a3942036c67903ee448c4fb84c5004a52ac0968f2e806f009411683192246021c036855f0ac63dec33c867701b200dc95192271722029452140378b56448c1168025010e01b42b18f7b0cee036433c855f006e145c18c809301360294a6585bf0d8e07dc9f687410f7603e44d889b323b626b207cc7c30f061eec09681210246024453d80f914f1048e50880f9142504860c38fc904f103e6310950d26e628347708a74814b0b1c54d8aa315424c24273862123fd026e0498087004a01b42b18f7b253e0eac33b8679014a02ca049c087045a009403685631ef619dc33c855f0632448c5218a47148a1b1c2ff406d810e01b436380f9045a01b409080250632448cad58b9102aa4c2454d87bb10363f14554406d81f2021c01b822d004a145c18c912306fa532c37d862f236e048c09d8701025a3d3c0498f7b268a026c728865300da054c4ff888914220b1c0aa9309163e078c3dd85bf0f8e052c177415386fa448c1168025010e03e428b94cb006e1bec31791b7024604ec0968f4f01263dec04d93451ca201b4329870106323cf40dc815313ee28ac45085bf058e4c240ef814b22d9054e7bd806d010e448c1be81eb03c222345c885bf02963d6414b91971eba07b47b1414b845a3dec07c80250a2e3cf45c481b507fa1fd41f181ff08960a247b183811ee1024e37d91b70a2e532c0968f4f0c5e048c33b814b012628b20a5c517299604b437d8677042e3d648db8f4f0c5e048c18c814b13fe28440aa9309163e18843dd85bf24f615dc27092a882971bec8db812d1e9e145c0a58155163e07ac2df941514f21d0486f414b8c5e19dc37d91b71e9e052c3fa86591f12054c05f80bd02ba453c05683c5099d0576774809114420f142e2869d078d054e9be922b1dd209547b1414ba9a648f42148f8721ba18545ca413ba24608b4012808701f2145ca6580370df618bc8db81230632286c52281bb05c21f0441f813b0cee4abc523413ba24600dc012808701f2145ca6586fb0c5e46dc09181bb268a4e6a091c5170ce619e49c68f7b08023fec0918a3b140205dc52341238a2e04b42b994dd1dd1048604386e70b72516207cc0371d1102869f88cf8810f046c01bc025006e15644db8025006e171c2af80871f922a92043c0250a2e00dc2b18f7b0cee157c04388a504762a8a043c0a1010e448c11680250a2e532c08a80370ac63dec33b80d90cf2157c18c90ed150a4c4401880e7172203e427084e70a322a6c09194d3247a515207ccaa1058e188408a812101f218e2091cf39029e3932090c2c70c42138493d895d0f760774507918b04820aa207cc3ab26cd039e87680250a2e08ea050c025006e157c28b9123112208ec5214087804a00dc2af8517224604b45538891047500de0128517224623bc01b8673010e171c33c94cb268a3dec92280b3014204b452383e70e72098c52140a19ca217bc7be840d0c923dda043c0370ce623bc01291230142) (ReplayFast.packedGroup 6 0x15442c1817700fe020c0a981b527ce05fc40c87c527da061c0ddc18328b9061e43b85a110e905fe0048551251216342c186e704124bf44a9895b10fe24bc350938482ef25143c087bf0eea05dc28086cd02a60b6a0bbd2fd119105564d2872d133502160bb817f030e05540dd8e190306021404081c70b3a4a2c4b580090afe25420e3c0090dce0204042807f104a209c414881f0ffe1e143ea9375123a071c4c881e103c6077c2bf887d122252dc49684b708d5078e04284e70b9a094449388dd0b4223da0f0c009010a162c2c288f9127e16840f141c783c219dc0e341e384a223820e3c0091222071c2bf944283c30024373808500fe101c0e381df0afe21f4a5b892d096e11a41d786731291077e49f924510fd071e00480850a2e09442c781c7248a21d20e3c5a1248a21da0ddc0090aa24a220aac0090aa21b9c03f88cd02a605544a9857f0b0a250448b8183036a23ec2d088e703760c9c49890bf110106ee042807f03c505560a988cd02aa06d447d4155919a054c0dd89410b42239c0aa8881030649120ddd2fd2706206447d87c50b424fb4473417f82ee25f44b681bb12ae139c04080850b462e4441487d5123a05fc15441bb801215440dd417f930200242a885a111d605fc4ab81bb8afe4a2467c417f801215440408ff482ef05dc0dd85a100121544373808100fe054c0e38183240e4e142dd81df03c216140f681b902fe1e043df87750a0a140436682db117e0eb446041ed810a01fc43c887b03c712dc3fe41e183c2221c43f93af10e90786040807f037205fc3c08775255a232419388e483bf020403f8b9111d6442c44141c799f2060c57441bb926a0dec49a86e703064e145c8808100fe24743e98783030a1cb444341b5a52e24720c3c72f134905de4d2872f12f9059e3968c6e817713bc27584ed01760454019416589d630d4947811518f5057e010871128221b0c986415382a6113450f415d8b062e420a9c3230652008459e872d02cd04ee2c68b90825335341018bfe823346bc13b40bb80621a7c31980ba81eb022c04940e78d3e07ec0e780bb8486024a052c03318f647b204dcedd0715009e0138116810f48dc6aa404585b2262a003c045000e0b4434f9245022d011634f805300a2012c5338045243a1714ad0848b089e3b52022c00700a21a7c370804b010e09dc022857f22560bd417982f10eb653048608257095a430c3484045800e014c028869f0dc24d44025808704ee011400e801709d2026c2be95650d2202941fa867c814b1c342a58443026a445204dc021000e0b3402980510dc2045404390ff14ce011400e809b0176430405240bb89aa1a7c37586910e42143c4678ae6814b0084a61956307ca0bd400840938d264bd434b40878d3e2ba2003c0930e1a24a404386250d3e13a4375800704ea227c5338c8e81270e4c49486250125026e64b8b591846327c89389da8127450433e40879252189431991410d3e1c340998113004e024c10280870e1a0ee2049c6eb0a1e5162043c31716760a42039ca151649009e099870d004e01cc21194ba80e710d4013c4f5005e0064013807328ee536457586eb0b8a293417d40738dd20064099870d1e524e54917406d8f7a0b644c3403780aa011c2214025a3320e2a009c3b724a900360e491f28013009428b80130012003433b8b230ce601b401b912302364d142298073031e4f3c0259207005a4ad49d3903080e701cc1168009001a19cc2298677004a145c0098b23268a01b426a83d50e0600dc89186e7052e05743318ae728b62bb4049811d0a5a006c13782b7042501ce004800d0ce6114c33b9345004a145c89194cb00da004c26a83d5164600dc21280872b3e3b245e88bc6801b00343d9800d00e6003400493450136535433c89a68137448c05f82190026009428b93bf018200dc006800902764d145308c892006046ca6a840502de089c07381e90cf214ea006c009002601b401b8025045a0c64891809b0cf22e4405d8cf925fa203c3e3800d1792029464d400d8a2e400c1eb800c817700940098009172202848918025006e01b40098009013619e426a8517164602ec5e593c5181102ee0368009004a448c39c82ed17ca2f6c0b2841c813705dc012803701ea046404d822d004a004c0049123063200dc03680bb01ea046439c81288233448c1168319004a00dc036801300124fec05d40f5a24608b418c8025006e01b40098009084e02ee5c88cf909c602ec6a28cc903d2195a05dc6fd01362fec97e82c7025a080c6ae409b91da4442004c15f02a64a7c07a9123045a009428b94cb002601b401b80090cee13549a28b910a2e10cc33b8fb303d202ec576815d15cd00260048153022a43b455f815f26ce03d489180250a2e171ca658013006e2a14aaf81db013604647d9415f82a603d41a241538012054c324924482a7448c0a9815f0cee2a120afd12302a601b48d093a682a720dc07a80092246009428b85c72996004c01b86e7248a19247d9945902330bfc4fb855f010d03d607a80090c96491207ac0090b8e1b9ca2c81f68013002411686e70e2a03d4322945b237103d64258008801b19cc2009588801304640068013006e009428b9123299618bc37d8177030e453c03987b3008a4d1405f80c101ea002433b86790426101438f827702a6057c0738fad0a36)) (q (ReplayFast.packedGroup 6 0xae415b93010dce0bb406890d71aa90bb606382b9056e4c04373833b1ade0e146d3923525e5082637486e703ee082411e8aae84131ba410440c78dce31ca015c71d0dd21bac38d80f705d6031c01584d885d71b4c368911510910ba6373843685bb35bc0a08da685af070c110924124990b46373898b03d202ca0f3c3450d36541c37481e707a6141c526429985da0a64ac842c38e2e0c7214ccc7716a60024176872d0d2a160c2c49443053216846128b5b2706321a14ccc7716a600242c194430b120bb43968298813f4c9404f4299990e505c5e7425581ba09541594291857a4012143c2d32a61060678581812a563c4a0bec17d13ca18a44f442799f8e399a119c1531c5e08ca0f3c3c303cd09d639581a4847f09b411f426f94d61ec2008c011025e0ba211fce9d02be21743de8021047e02ac0ee82e0847f08fc33a8e9d0e1e09bc13a89890ac2079413e8af484eb3a7411f826f04ea09e43998a8b03ca2c2413ec5c105cd09e63878275047e411a13ace9d0042218a137ce9d004209a60af8f3b10b908fe74e8623047e00840af885d0f7a07748c3826883075504a43865082bf1cdc3878d550e660084137818304ea0dd439980210e563a7413e871102be4cf42f18d07065a02ac2bd9275283a46e20c1c0210e561ccc13a837504da1c3c13c8e9d04fa1c440af933d0bc6341c1969567015653f455e818302a909f6399870f0ae215e46838c772ace487427f42798e561ccc13c85510ae23b946838a67004e48da13cc0210e561ccc3888e9d267a341c2bd8a67246e3b9401342758e6600843878e9d04de001c817857124b909be3778d2b0e21057e0f5815e84db1c3c11842698e66512203fc07f06c1099e03f8e4284cb01fc91c426380fe3c32130c07f0c9d095e03f873e84a701fc3b6425180fe1d8a121c07f22e9082e03f820a848312c4aa8423b983e0aa211cc36d06a22bcc1588a18846305d4639422d94ce009a0c3c499030d089e766821484370ecc0f481530609052e4bd814a841b3c4463a4209864a178a102c89d0cfd015e0f2805683ff1cbc0da41f98e5a06d20f9c717002107b6004939083c71c5c76841e18ade4b620efc5890011075e38b800883ab44ac2bf8009066d04ee09d800883774fc45fa40a197c2028466f41b5a3ca350c0d68009257506b65c681b517f247946a181ad193216142c593f31a2106d65c691e51a8606b464c8021281e318400485a10e6a161461c8cf1270634420d6c1ad23ca350a0d6c1b50ce64aec69c8d41153e06b40048b8d02a607a49a081bb19e106d6263869b080e4aec00487172b2a4aec0048717153e101c0a98b8d00de34f46a081d70b4230e4164830f163a07540ef81e11d5e0f9c688931b0369078631283df26c60fdc96741df819a0f7c30941d5971a075c33d81d50189075e69e8a9f0bf22fe20e3c3011d5106ee2c481b58e7234d20d6c5510af2158c6a18d11009e4aea0c3c187093a12448554187a152124c8574185a57e1bac7bc41819e165514129900482d34f4408d40d586ce05a40eb819129724b541a9403f8b864cec01f8c4713160604852924501aa03440b4803c81ab00fc623933b1316060446b8d3f286a15ec69481530aa2358c0c2838701ee03520c2c35706c630341638fc50f96445a06ac03f188e4cec4c58181286a49148528387070a42b426484a1093e045428883a904c2494a01fc03f0302262a01fc03f286a15ec19f80d51ac650d499d85c3099a164c4c58153030a06440ad81870f9a0d7c606418588fa49120c0cd05286a15440c28385063206046238187231649c460687bb1a7e45240d691831ac506066828185030234a4a1a8551036a34fc88c87750376209460691c1112e056c88241bb870a0c6497c41b582e206b20c2c1811a524cec983803f188e0d9c1b28ca512ee336417693b710321f140c28363036900fe4c58357030234a40c38c0d02a600fa0d6c16f0b864f420c0d4350aa2170c0c08d0502a6262c0d683570376311c93887cd223634fa0ddd435131606ec60681811a0a054c2a887a925f234fa0ddc1ad1316061c1b18c46835b060468294350aa206b462387a91a7e446440c87c502ea262c0a981b5a61230320d6c38513160cec0c3d4350aa24cec2e182c9133a00840c381810b02341417692711a7e51942f692a7093e056c3e68357070e0a8c76e8ab7165e01bc18541878042462c3e188170f7645240c381ad214a4cec2e1899d06ae0dac1b49189242232940ad82370322558408980f1118506b637585c3067e45a406ad33b070e03dc85286eb24a6256415b80d511a9061e69492fd1a09061619483a48307170c0c881ad02f105fe19d831c82ef037c0a2814f1ca9055608d822f0df64bfc02889630dd618bc19d8a4d0d05040e23f92eb020622ea03fc07f0e561ccc4d0409f848a027c01140f982361bac917408583ca02ca03fc08500fe24344d040858e6201fc484807f1219020e2c3931081031c1c3d5407f810a05540dd808502aa05dc04180090b1a160c2a8807f01f2060c0c2407f810201fc439817f1161060e3738183280e020403f928904124a944404185810201fc43d892f02ff204c0c24177810a05540048589010201fc462887d02a605da041c0090b12020403f8083118a054c0dd887d02ef06d447c85a122162382041c8d30012) (ReplayFast.packedGroup 6 0x1d5492a81a71b1a00346e5402b802e003c99880130ca61afc0598153045602bc0158dba815f0934373833b05ee0bf4057802b1b2102be14086e9015e36f4702800d0256361a057c6bf0502123c13388310d6901fe00b93310dce388c707828100fe054c6ff833b05ee0bf470481a31b35023e00b871b00aa09dc1388475011e371470e80391de6069a047c08f1b96387c01c81a723ae470a047c29700420a0435f80b30456370c6dd88530c060bf46de81a31b21004e329800f002e1c6c6fa8d6d0cde19a40728df11bf21044009808f1b0602d41388297004237ac30182fd1bda364c14681a300fe214c0578dee816b005c00786531ada19bc6f886691bf237d40478d83002636e43da86e90da61b9c38d8c73047a0c8422c81a51bd6117c05a8def08ea1a4205ac05901ca005c37391fd0fd6202419d811105ee0bf43578ded1b26068c121408f802e37d40098db90dd21b9c38d808f04ee025a009c0170dd21b9c02a9501001a07dc6f780351b06093400940af88ea37ca02ac0552a01003ea81843b2a06031c37486e7001e371c21481330cf9003e007950302d2031c0cc80af086201040718407026a1d2c3f3915901f6101c00b81311be237346f7838f044202d2098c407045653e40c28dd1071e3cb41f687fb07d6375428b8ddb093602340988ddc81c7031ca818169001e066405784310082038c0e8915f029e054c6d34135802e053c6d281a71b41038e20380e30e9605242038135034f08aca5440e3853a10c420387e701f6038c6f08de307da1fec1c78f2d0a2e379c1f58de50366126c0468977048237a207dc4071b8236fc1c78f2d07da1fec1f58dc30a2e372424d808d0262372a071c7e700b2101c00b81c501c637c46f7838f07da095c28b851f01f6364c183953281c7101c373822b01c609ec12780710ea61ee4159837d18e5066632982e8801f1b9c374800f0ca619f2007d503085235d42188d73018e35a46bd80171ada05a437486d30da21b9c0078d6b13260a840cc821d07e1066620383ed1e5a1fec5c78d771afa134c0d9911c801f540c0638d6902d2005c37486e70e36003c26681531ade180c17b8271067213fc11e400f82d21b9c374867d2a06031c6b48d7b0daa003c64091ea830b005c6f894f91ba5052600b8db90dce54ec0a98db7029236ec19d82fd1b2105a600b86e7070e31ca09ac017029e3692099c4070ca6005c6bd8df71c2e10c401c822b01c63844038838f0e961f9c8ac83eb093638943348dd9016b070c05a40af8dd21b9c2148684808302bc6b980411ad104c638e82a103664dac12040e1802e1ba438d81c905fa0a5c9c981f6818f1ba43758452802f005ca8140af807600e46df409784ea08f2015c0512a01003e37486e70dd6003c2a98b8f03d2338c69040178e3a1bac098828f0262031c00b80af01c235a46d080970055038609880af01c21b9c00b833d067604cc72e86e703d25522099c1530dd21b9c3758d2119fa2e6c9c181751881038600b80c70dce02bc19e81530dd2116407086e70dd61544964859481c309d494d8db11af603840a08d9c815f054c00b80ae818f1c743758b0728fd02be06380ae82631bac08d40e18e3a1bac084927c818f1c7437582dd035204040b440af9dce0b7204bcda10dce0cec38e86eb05da06a4098816880573b9c176401782a60ba432985170dd21b9c375820905c606640df81330056005c05785370a6a1a1420384350876031c0708097243600e46e98dd11bae253c66693cf1b01031e02c8da31b5a36a46d98daf1b560a240d3849901ca0fb43f78252812f02bc374820903321b4401586e705d206fc29b8685087610d42038535002e016409986530a2e1b5404b95151ffe061204bcdb71b9237046de8dbf1b8a1264144809707d902be00b80c704120664368802b037e04d417182e90ca6145c37486d30dce1b541308fe10ed21a142038295056e02bc0a78da0815f02bc0a78da2815f070c110921b015e03848b88dac856f36c46ec8e0b1b8e038414482d6852b1ba4a8a8edd03ed098617486e90dce4ed200bc1bf05d21c7437386eb04c2005c1fa85412a3a185c3628d7a802f098410481990da206fc09a82e90dd21b4c37386d5217a3f8414a87690d0a0adc07990d9002e54ba15bc1990da60ba485e8295041206fc09981350dd62d2457b82eb088509860cc802b037e0ba432985170dd21b9c29b85350a4e35f46b58d671aea35c424c805d05121a14203843b07de35e404bc7ef04c100ae0df80c7070200ac8ee8d6e8057031c1c0802b1b4e053c700402b818e08241b481bf026a06641748535012e00aca924097818e0e040df85351c0614dc6fe8da701c20664000820905c60ba4329871b080e10d421d921b1bf637fc6dd86051592025c6c241bf8332082406382e90da21b5c189838127bd0666063837d05d2194c28b86d50cd219bc15b8cb70a4e397c16e838105e206646d68db51b1e36a414681a32a06101c21a843b1b5636bc072807e83331b9c37580e1028236646cf8d970236126c146819902f6090c12887eb0f0e0fbc0df840723e90bc617486d5196e149c32986e90dce35946b38d7f1aea35c40cb828d0d0a101c21a843b1ae635e4074807e85db1ba4375814108a6364216ec2dd1b290ade1048307233e031a104c2090e3a1bac0919503018e)))) (q (q (q (ReplayFast.packedGroup 6 0x38425b84d5007618d41d780e2807702d4050829900760eb40728013001215440548a27018e2832054c0b501420a6401d83ad01c2004c00485510a0a20543f983e8807703940098009002e15fc05080a905322f845b68b0319de0b1c01d8a8281cb004c00480170afe02d405080a9053203941d68be116da33ac35186731506052c1618cec81cb03840098009002e15fc05a845f015203941e88673042e053400980a9001219cc0738bf717160b0c69d40e78e720382072c0b508be028404184d50532038425b80130012005c2bf855101c70f54a2940e18106004c00480170afe02d42a880a101520a645fa8b9127a633e200bc083172202a40508083016a0a640ff8bf5002e34bc1538a9a802f020c0548bf5058e005c05080130012163c2e382991a660b9c58c803b1535020e0508013002e054c2e180a90012160ca658589023e0a640418be11506038466f4083800a0284009801702a600242c180b50aa20a641d680e30a0a031c40c8777289a02a40508299141a020cac240e38142004c00b81530b8602a400485832996162408f82991672289c5bd80e180de04b438b8e46818f02a4050829903c22e141638a40816b004c0048551015203842c180c717a62d7c65c82c702a604b44808771016a055a070c0e3018f004c47780168153005c009940d018e168419a902701520382071ccc50e72330a054c89d071605e44cf80a881c307fc9eb40c7818e194c050867e818f005c00988ef002650340fc80c70b42028401082991a6e2e2c61b80b3198a07a48d240c7802619cc69d40b5814256b414c40a981de02a2057c401012a0e8a050c1b500265034004858d0e5e4f52047c5750531020e56e812d161901fe00294b680e3045404140639ffe039a02cc4b9053100ae1d88298802f06d4015801680ab16fc1169386805700ac009c0132835010600290b88057046c020802b072610cc39a8299066a008402a817d13d627b44d684bd00de424462c8eb680ab00ac2d087350532015402093d70e7230dc5a780b280ab29a4020ca51001100ae0fc802a807701bc187402b8056004c69f402b801215440158299007616242c1804116722db45bd92fd025a054c40c8a270eee5612020c1f9001200ec2c18d0f008207e49f88bf68083002401d858900560a642a88be102a604b49f687c300aa2a0a01dc02b053200242a8803b0afe01040318b9117ea33e49f682c702a61f043e192d9108a205c1d885011a5e1b246998a9b0ce6016469840638e5e010202cc6a925a101060d680088077010401d81b480ab1d24ac2404180560a645bd8be91a16278c9f681b902a61f0c3a48159152100ee397802b053200242a88b9117ea054c9f6812d0f861d242908156805700242c5858d0b0a04ec05081b500561cbc685402b8e5e06ea00bc72d0e62317a009c72b03690016002871d0dd6048a007c415053100363108fb6800b003400780170dd21b9c1748653002600ac0028d6d1bbe3734998828322b21d2c44d80170dd21bac92680711b7200d44d3811c800b004c00b86e90e3600140fb93930036269c092402b801a031c01540138026072c02892668027005c0028db9001a37340e18d6d0072003c9988df50dce00ac1d282e90ca61ba437586850026101c126924d243607bc3a5874d0fce45643c78207124a53ec39982c70cce2a346f8894f23fa20f438084e3072e18e2002c6e7001a00ac1d282e90ca6003c00b86e90e36001401d8d791ad61afca7c8d7f0f361a1400986670fde101c13b8d751e5a47f4a91403b85d21b9c006802b074a0014329800f002e1ba438d93310076375c35f8ddd0d0a004c333840704ee374c926874b0fce470c8fe8dd508ea374201dc2e90dce003401583a5000a00e432994f922b21d2c020953a800b194c006800f1ad236dc6e280050d7e37043338dca805700ac01d8d69044a36da01dc22b00c500ae00b8d6d1b7208846e6401385d2194c37486e70d0a101c009800d002e0e940158db90e6608f2015c6530d7e00ac6b48db71b9600143338dc080571ba437380968027003400780171af2375c6fa8dc5266208948a594f8801b1ba4373867d0026003c37486e70cde00340fb802b1af235a43348d7f0d7e262c0598a1503ca2c92015c66f00820034009800f007600aa020c6e90dce226a01dc66905321b9c3748c7306fa07dc32984350076010435f8dcb1c4a08ac01c823d00aa386c2ab894e80ab1bac5048a2280831b4437386d50166054c1158dbb1b8e01042a582fd0675010637386eb160100ee7118e151b8a0a041158039034e1d2c3a987e70f723cb412a8e1d08ea362a015c6e70dd219bc00681f70026194c00786690d0a00ac203807f1c2900ae02086530dd21b9c34284070056386c7098dcb23fa475c0d3402b8d7e02cc1158dc11b7e47f43f687eb1062202435b872f23a5003612680130ca6003c00b86e90dce1c6c36a800d1af219a43428d7f0d7e054c6b7802b00aa10d46b482711af60b4414b8d5b05fa47ac695402b9af21afc1408d7501d635cc8fe87ed0f7220c415a87310d6d0036009800f0dd21b9c02c802b1c2a19a43428e1b080e1afc0598153045637f46e08055001a46a40708e0d1b12381c6cc84670346098a015c669049a004c329800f0dd21b9c3428407011e01fc0158e13007647f43f487ef0eb2) (ReplayFast.packedGroup 6 0x94a0dac5d5071505ce3518c33004503ee72e835f0e5a0b2c899954903424bb498740bb8176025c07d40bba37a56f204bc0bb012e47040b888f08177025c478828d02e20c3c0c8409782ea0a340da80e50d3605ec114833b03ee025c05683131dfd02ae18d81b9015602ec4c582ad02e50c6e17087c30626485218ad02f0f86205c88c4313a26602440c6431185d6090c282430f8b860cec183430b83ca5522184c1cd1cfd0c1e1c580e501de12d2182d0910b363e7a14dc28f048d05de398800a81bf05dc06f8f8902823b7a041c2b701060a6c15d8247005a5382180c40709810bfe20384be8533102414c42fb881e0a6217cc40d05310bde208829885eb104c14c42f1882e0a62176c41905310bae2b7829885d312f414c42dd88160a6216bc41b05310b462b18298859f0f9c14c42c58b3244ba009c5b100250b0e2d98012857716d400942b788aa004a15ac45b00250ace2f0801282e305c400942a789ee004a14bc4f900250a562de8012851f16e4009428d8b6e004a0a3c4f10025017e0a3805e80cf054c033402780a6009a144c15306290a0e0ef93ca8503054c7af427b82a651c213ac153057505ae90f816a8337066c7b7427182a626e211ac153046907fe1ce81fe80df02fc03740b7873202da027c517009d00f638f803c84df0ca47db419b853a066a136c1532b6909ae0a9933884d30d7451f42678e62275a131cfcf0e2e3f92130c73d0015095e098926e82df12dc14c410d85aa454a064c16f021a032410d8d08802300443eb403f802200fa0d0c01103410636008818c84a700445b4424f8022507a11fc01111450846008899c83b3004469441c180222f720dcc01116cd06c60088cd882ff00444f04179802227e20b7c011157505a60088b2e82bf004459941438022354208fc0111ac504360088cdc8207004460840f58022311a064c011174d031e0088c0c8177004456740ab802228c2054c0111a5902860b78012813f13ac0094093859a04aa031c5c103690046399801100c6469a008c0c7002101b614b82171ede1212008ce9d2906028487f81dd0022046c13480a8802301b4a838e9d01261a7c00894830e1e1ec40a1809f0e661cac8178c4913f606e40ec801281431ec4036827d01273a7408d809303ee02ec87f40938e6600444a6837503ca024c08680a1015602a411787b08157520c0af885d0f7a461ca2440a18022255408640938e6e00440ba8c8b129a1ccc387872b181e05fc6b0406f81a6040a022c04516560ac4578404585560ab4637401d85562f0a008c0630bc618aca83869b019208fca4e826f015600440bc816903e2024ca4691ab01ea09b400e4011819208fc167826f015618ac34d95070cea1ec405081f5000e32141fc82c50dc6077414c815f10c21e7c42e87bd293a2534a41870f05ce01142bc806f0022038c17a860d0381028614c948314ce028207ac62b0d76084485e40c9a90619d414c80a9014102ee073943c80db178c031c06300420c92031c0c9049e095c03186df09da13ac03690ff0d3e1bec049808b00a2258a036c25700c6093c06484eb09da1b7c34f80f50175018e192824f21fe01b40af885d1076094c12b824f019218d438781dd0c820eac1d78299109623f4a8a80070b8e0454937833d00c651140e4811f036230bc186406d849e095c22c825302be217441d81dd0c820eac1d7829911fa18ec365806c84af0c9467a815f10ba20ec12782531c9e077487f4255837e3552129ccdb049f032402087b08497339400940b5816a004a064c0c906e9091e2d7801281930c94010815f10ba032474e41659236004a00ec01b003a092c049411f859a059408981150e1a304a01dc2e3175230a2017c00905321c7c0ef930700760e141c59181023e00bc1498ca484870eb414c42418b1a002211ec26b01c908b62aa8298844b1604772421d8b0a0022104d353231d081e2e080e483ff142ca3b41f38cc619b409541cd80de0a62017c02f26762942017c583039a101cab58859004200bc90981f2839b160c2c48407039a07e68019212839b1c5c7b9419f839a2ddc0cf41eb83d60b820f7c643025507865738443053104ce099936483a34bfc0028ca51d85071634d92448017316c3968c5c800b0014005419b800a066a0e1c00526f5070600283ca837f0014a2641bb800a55ea0dcc005280d06d60029168835b0014a3441a9800a309a0d3c00521a1068e00294ea833f0014a784199800a4b8a0c2c0052a2505f60028fca82f300145314169800a4d1a0acc00528b5055e002944a829b0014195412f800a04ba0a5c005121d05260029128826b00149ac4133800a4732098c00521c904ae00286e481cf039c2c5800902563b2c647412b81ce162c7a285c5243a4c6421941258012323a091c00528b1044619083328207091c0cf40fb86763db2075c1f706363eca073d2271aa90396002872081c7001438692210dc90046002954103ba0a6475a82350b2e19343418011025e199c75986bf1d7102a6054943d0f6200142df92dc81c3070434140c78e1e0d0a05ac005270902a6a1e80ab29061c3c054847b1dc61544378871110ba1ef439587331cba4c2460740a9a9060a64050c70f191a1bd2041c5bb002500ee00281032895005e51b8cd2802750340a98083016a117c00980090aa2028414c80170afe)) (q (ReplayFast.packedGroup 6 0x5340388684804b00446aa86c72266010403f802503190106012818d00c605d4010808b09ce3974185954911e2094c17091e30f82175c3cf8041023d018e04880631aa901060f2801101ce0ab40204091804a06e40bf81b1038255241898af8804b117c012809100223554003828306760e141c592452302472c929924b267502461148e5d08be02a4aa488f10122117c0f2808701561f040ad87ad04b2096c11b82a306a606d41aa40a99cba0c2c12988f102c202aa012c025237a0dac1c34025802235542df800704fa161c34280a90022355400385bf04fa161c05c91cb009e1c2c31180250ed102e60088d552396013c38585bf0c321a1425084a50c46009433840a98022001c6aa85bf08be09f42c380a902ea492c30c84d901e21a1405c9275058a06440aa40b98022079c02740a98022001c054931d249502a60088d55000e16fc13e858719221862045c011000e02a2042ceb521020be4844405782d206c40488178809f015c0274067813e0a6a02bc0110cfa192c070404f80222a5c33e4041839a08d201fc0110d8e3552009c1e50fb2015a008c11b0026355439685c301ca1a6c03180c90021008ea48827c8027022c0118a6b0046262c2e08c73205e0044009803f01ea069c0b481111602025c18a81ea807f07644c581a12705004e008898b18e640bc03380f5002600fc08882b324a2324c0154013931640bc2e0806701ea0b2433e8011009e092c15980410056004c12785512a51013e0bc902f00ce03d44c584e502c2013c088811f0e4a1f32027c179131606848f14023828631cc6aa902f0362262c02780230d46068416584e50cea090c05c914701ea08c4063404f9316050c6aa902f036205a404286cb0452490c16d81d90f86013c3c1881701ea0c440d7816a810b05a44c58085131631cc0af82c9058e03d40ba80c682bf06c4817815f048605a44c581431aaa047c16f87bb0f861e0c0ca81d9009e05ac07a81af91a22a04478419589c61be43a1416b8b020acca1a811a82bf262c6398d55023e40bc0af82df032a1f0c0ec8817291e0acc01f811a82bf1b341638503018e20640108772828706c4008902f2a92086c4c54013828e004c12392630a8d02e61219250813719dc00481df0e2e026c3cb85c512463a4c1c5409b8136002438b8f170a1e557a04dc6770286002438b8153000e02e405e80c10a1e144402a87a321c60ff42ef8031070a026c1838191256e56ca02ac10300a9050e00487172b29045e17a8fe2820b3c9c73882fb1cd9040e0818ead05ee41ea081c29905e23aba070d2471aa9024e122834f05aa527c46384ab06a61a7c0b594f321860adc139406f901a0bfa033c04f04aa001c08d404f80de31cc003804f205e355404b84e50462031c72e8063031a0b1c81781a10166451c03383ab002225541a2404f84623974396815f02a61cb408188f126121f043d68d5500c6063402b865e804f41c417c9072800f009c02780070d0902369b28514811706bc0a1404f800e071401384e9009e299c08b810501c1001e013804f2ace19f42be80072ad9021e0a982e0809f3554013c1d5000f001c2bf804f004e48dc6474027804e19343e74007810e009c386800709d21f3c09881f4810f299c6aa4055a0fe3acc17c9086804f009c02a85bf0afe013c6474055aab2009e043857f009e015401389050e622632013c087004e01542bf804f18c5009e0439387004e044c029888f010e15fc9c3931b00a613a4386808a80ab021c9c38055004d022e09580e30732321202ac055010e15fc38684e90c3e024c9c3912b047e038c045808d17621a6202ac055010e15fc02782251da508fe0898053000e459c43883bb14dd08960439387044a0eac1374225a70e0eac2bf804f000e008405989392035015604393870afe1c3498d80550aee0e7a02ac08700fe0152043c087022608c438680071aaa48dc2bd92c7071a507415991e7058a0642043c027010d07c616482d91db21f040ad81610f5a027c14782590576024415b81b0835f1cbc08f41a9813e0534385862b0d364d440d482b519e501be0d7869b00dd06be0ab8d5481ab023415d406f9aaa09540ab869d00de31cc0ba833b1dca0e2c1c282251e2e15ec079913b07aa08fc295406f98e6055c34e81af0b8603540ba867d04fa18ac03786dd05a64e9c0f8933b0ed2492a0f8c5c304aa18448c883492ac20a9a037c25502ae1a740ba85c30cfa18ac0d780d503e201bc14b933b249e56f214bd24b22de12c48e588030d3109f613e861683e3170c072825503e20a5c153c5c303224a7499d42978b8655820f8c3550d160a1c7fe81af04aa3c542e181912ac24cd48cd80c124963fac299812a835f170c0b880b5035e3ff41aa81f10d1a0aec14b93d0835f05c414385c3035e1b8c16a82bb011a5584019427d9712492a117d5752a2107c608a85c702e206bc1438ce0835f0a9c15a82ba814b0c1484640a1852a05c40b980a10026023436f83a70d4602940f881ae82e705c414a82c2804719f435182cb00461a0c13e81bf045e05cc1a28613077a55d2117c6830cfa06fc117811a85970a34072425d88ce49548ce885080471a0c265867d0d46189412e8023132a186a12ec4a91831008e33e86a30c4a511c060827d037e008c72e8153046e077412e82e10f760e1c8a483572422) (ReplayFast.packedGroup 6 0x27c04641018012059a068c00904cd02d6059872d01e9029645d8afb00221c4c321815880df054c7e8811f02a602d4759814f273a423c001810100aa216429b90e302123b9c05280d102ca01ba08fc0110012054c05a8eb31fa2053c9ce908f0b1616140808ca7257e4f3c08d8ee720ea405478d817b236a416c1158bc0816b054c7e8876f211e05147b4810128fa001ca6a406b8022002408f867f000e01ac2c485bf066e02d436d90eb0081047e0048c8f001200443818337016903ee06880c101a6128c07d41118022154438b82631e4e0be47e64013800e563400940c98012004433c8b45079a001205bc00902a608e4148406b80d602c6147812280d70024008809f051e001c07a80c70b1201ac9548fc9084202dc1d5800d02222d2c05882ad166100360088589013e4aa41d580f502a62b4406486770cf22cb40068b28819300240088007162e0a3c04f802501ea054c16881cd1d6a3b445a282cf01922cb47438673034904460088589075603d4155809b01630044004800701ea054c49c81e505c21f043cf823504f60734100867903ee348c15e80b1001207dc0d28239057a403207ac009174503be67c802b19f22e4417592d881af0b5c75740af80ae001c057408f85a2023c68d40c78012323a062c00902ed02d646c80108137002475340658cee0042030c00918ad00be0f4802b23f5002600880090e2e00ba02ec815107e031a027d28d261101360a9802b090100be01781308087404c80882f91cfd00e616482c7176900be1c5807f0072013c026804309aa013c1c5807f009a010c0a9802e8087026c2f9402f871601fc0278039219a00bc05980d51d663f440a08f690022026c004858f13b2010a017c38b009e00e4866802f039a3aca017c011071601fc027804d007243340ee82a3005e026c004858f28fe276414a81cd00aa0a2429891bf047619ac0b692be809f004401c807f00121f94008804f037e00e404d80090b1e0e2c0a9806100fe13541c2829302f60df402a85310a6e400c0978f532a6e017405980d502490176000805d09aa01942b28cc1039a0a2c73382652b49018601c9594809f0e141c58293226200e404d807f009e0f541c592532396054c02a806100df400c1fe40618022026c1ea815300aa00bc00485830a62047c4a581cd0276018458f404f802201fc01c80090fca0044339807f071600e492991cb0136054c80183ff00a9010e29b805480730044027804321da19dc10e824100fe0e141c5829306ae05ec017809b06fa46f40a991cb057e4b7ca9780d701de064414a9003025e329c1ca9575236e51d40ce866b014a0004729805f0922088401c92810e961d443bc83c90f160de471d8f3302c63e3a027c043009e0c1c0c8404f802208741208295090e00240a9843b086a10ac126838502f6329c0c78523002208741208487001210d4220867901360df40888e530a5618140748e3b092233e486d878d076601ba021c18b0022557c0088385009e0d2c0b8867700fe0e2c14980b50e3e010a05acbd70c62472c11740438022026c03f8043070a0e2c1498677009e0d2c12089a3043a05c4243810903ee017c07a8e52809f00441c2838b0526087408481ab0cee4614142804f057e0044383869f018a02d40be82c4809f00441c2838b0526054c0049185088210ec2158677043a042414286790e0e0b8c0d5815b04820d5c01780d705724efc5dd819f03ee1a642d6819b00021f341548e5300be33040308187034a013c14582210ba61aa4105413b87aa404473f81cd1295047e0fb90111f9a41fc92490828223110421d8124805f004409d809b023600440a9811f013600242c7802f037e4d14088838b24a64cec0a187e500a9050e04d81f8805f004408f809b001204c40a1858f0e2e00440178fe6828704ec00841318136046a097c09b27b104960088f030e2e4e7208fc01102ba0022088c1d70021032693a81311f31026e00880090b16032404d850d0a7a0392064c0110012032429387170715032600880090e2e162c0a9800701360324317840100aa0044004809b0b16077c33f958b09a903ee88e806681eb06942e789f681c301fc26a40c9802200242c581df0136032410284d481930044004858b268a054c38b809b0192001c02a84030716472cab7867e819300442e380c9240d0356174805914ed0326008809b0012162c29e40c794ba2c8205dc4af0d7902e69918010815b19cc00840ab8e5a17745e140a9978a0ac460740978a3e199200ec2ad0039024604880971d7a0bb484d409785ba0be47604091a1323aec17a909681172d04097408982a63aac807822b20a5020e75082ed20a901c60088009036e148a031c0112552049202bc5bf024a0042027c0b303d230fa01fc0110b7e162401f92a9013e42ec020403f8b7e0b9c01f94e30009010630e94e504f900fe00885bf0b121b6ca7190c4804b022406a4011802231ca009d0e300cd00460088d550b7e009400980e50d3e025a009c04f0c56004c01f8011004a027c03180210e1604ac0b48211131603d402080b30352020c056817903ca07dc02b80ab03e23bfc1a085d51e01018e009803f0022001c08f81d901ea03ec06340139cba013c315803f0022009404f8041010608a4899954911e2004c0c64041809e00fc0088025013e35549838a810176))) (q (q (ReplayFast.packedGroup 6 0xda004c001005200240d48f65294641cc04b907680d706a4a3e4063818e00dc21f8063229e473c30e4063808e018c86c400983be0874101800880c700dc21c81550db6018c023810f134e10fc217824d035202f406080ed027e2b84a3f861d0bee01c201bc1db006e055433f86d90d46060a01bc1db035201240378647006e19fc29e864303ce076c024806f0352191c01b80c70cfe4cbc84e864d0a7a09da024c1a901ad00e60ed820501f900de08f8084805300dc0148065036a03d410289bf000203fc0164037835206d401b8029018e08140aa818d137e08840e0840301962e8403586aa806f00a401b803900de08c41128206807306a40ed8029036a003c17d80d701e601f403b959d20f500de0d4808e8053076c014403185f60b7417a806f20aa01d47504029805200b60a0873b1ac100a6016810f01ea06d40188001040600a40348048805300dc016810f016e03d40da80310002080c01480cf017e087c06681dd0542031c0da8205037e2cfc603809300724ca201bc02d021e03d40da8031000200a4069842f0852087c111806f1ffe10140d5813b0c1209e2016c0310052034c05f81b501ea19fc01b81d5043e0474326806f023e00b426e403180520a740698205010606d4829905d042e074c01892e703520d3c2029485292e07d2041c029040a085c14f9445046d00a60f680f5036a0004101802900d200dc0878049840a303c59f8c0704ea051201bc0f5036a0004101803704d606a41028bf301520b3c1169057015e012201bc0f5040619fc0da90d323d2193403780c1177604f432c81a9036a03d420182050152415a014c0f5043e088c01481b5138a02ec03780f7006e043c0fd80b70396073c34f8bd6805303d4111821f036a000410180db019a06947508029021e10a42118fff00de415424980b9016e093404140b98172101209dcd530e7604ea041c4ad094e417c82c85fd1d2e09742cd8f13020e3e72014c0290106128490041a581ea081405440cd8002036c066865926f102de0fb81a5016d07b61028218830f332c53b82b1030d035606a84d500dd076e0c6815483b3088c4bd826c83ab088c8f4826a8377085c10c8031285106c6396814082ff172c2eb828d0c2d05de1679088827b4254007908482570b340bf40d7827a04ac04a80d7211104f609e800f05ae3ab209ed08105e23ad2095c2fb05ee3ad208fc11f1d5e0bb483d411f85ba0bd4756411d801e0b5c17d8ead24023aba01dc16f007500b60d48b42805301bc16b8ea0803b4c5c06080bd006200b400d812b07fe00749ec800700ae00a434d869d050e02341ec94f3008203840f04029803a092400d8029005a223c0958176820b0c640828253027a071a07bc2d705f63aba00ec01b005a047400d8031005200746428191025602f4016800700ae03dc77381b904fa0c5c04f811e81ef03dc095867f0d424e340e5801b005200b48588177817e2f5a09ec2f9047903de00d8031005200746428191018204ac1ff802d09aa07848d090b1037500760d880c7017a0074003813d04a90076060803102560ffc0ed80bd017e05dc060803102560ffc07b84d104564ecc048821d03aa076401d8243020a0aac00e82ad041900ee01d81ed17bd076e76193b303c106c633f812b84b206c4107801b006200a464280bd005a04ac09c93de825706c4107812b01e203dc05681b903b647540fb412b8362006c0188029190a02b4016862d031a030412c83fd03c207fc0954259803600b4003811c84ab05840a8425385ba0bb475241059d46418c17a90648023041416b82f7002106c60c681b083e70bcc0f941179ce2045c7f4414d8e620532127c64d04ad092e350867e81ff080c07f8144815701bc0ad90248013002405540a9801202a200ec0090039022e004808a848f0024130401184c60042082c105002108260048208808b0024022403b801200ea00bc009002d06f600481bc8483002445341c7838e00420f1c1e3002102060408010841b0024106423f801227f211ec445002108ee0048544847300245144237801208e2118c009069908be004942a84570f44008422980120cc2113c9d5002108960048b40844300245bc421d801228da10dc00923690846172801084170024a374205a71e0042100c009182d07e6004835883eb00245d641f180122ee20f6c009175107ae00489d083cf00249c041df80121eda0ecc00915a5075e00489d683ab00245d541c5801226aa0e0c009299d007e004801e83730024a3641b7801250e20dac009065d06c60f68010835f4d2400841aba63600420d4d2e9002106862c68010833f1614008419d8b0600420cdc71500210656389801083231c1c008418f8e0a00420c6c7030021062e0048c648017002400541878012314a0bfc00906ed05f6004837282f70024635417980120b020bbc00906e105d60048b4682d700245a54169801231ba0b3c009177d05960048bc282c7002415e416180120cda0afc00914b505760048a5e82b71c5c00841558e3200420a6c009140905260048bbc828b00245e24143801231b20a0c00918e104ee0048c6882631624008412f80123072092c18f0479048e3988d60823f0524113410f8cf20042086c5c30c3204260048373182e50e42e181b308a2042408682d3021e4f42084c00906e6305c628408d80ae) (ReplayFast.packedGroup 6 0x7a42b68acd0056005c82a4019801206840008021268a39fa007c001042206ac00481a10042058c1149345014a400c750905505e20be4037920b20ad000e000819100f601e405f80bd0036006410a813928f204ac18640018002002400e8027033e14dc0a980030012009c0a9801d005200042978537033e06740c7800726de029c26a820b026e04d456289a7001e087c02181c5030a06f2014c027000200240cf819d00524dbc09b810b0c4a06b2014c0010012009c29b819f003a054c001c00300a9009ea658000803b00041138008801f04440044001804e019400786b9004e4d14056802f001e00a411c8027003a002401b816300022bec459400182c609340378009039a391c73387e500b6065c07480551d5a19bc33380011982124c14582510eae49540928e30806f00bc037800f00522e4411c801d007200dc0e68e471d42061c02c8bff1a8e04b41638d17000e03ba01cc23903ee27dc18440378d4a028c98a88b31a3204644d39000805f003c0148027003a002426a820b087a1724056802f0d4a028ca718eda805f07dc4fb805e80531cf401e8009005e0184003825f0016054c014812d039a4fa2014c009003a097c013818d001e02cc06a82e9015a01bc21e850904ae0614014402f804e019481184fd004e00242a88037016602b4017817a806f009c00e800f00120ba4037843d09aa02b40c281210053075c02f4027801e002401b8039033e097c01380290076002c030910d007b1ce40b2403b801e00dc01c873d0053002412f8153033e2e4467c8049008a011c3328beb0052346a013c00f001200e412f8153033e00dc00e803b172233e401e8049008a009c332802917d5009e5c88cf9009201142e58153001215442eb804f054a4e0c0f281e905522b7c0508026809f4fc45c840499722054c005818b02be05249c1809d00da0aa201ec009033e0124005815f007a0522024c00904be33e45c88153033e011468d80478012097c5c88cf9033e154415281e9021e009a022ca4327e22a4a01dc00f001200e40cf803b0d72002401c825f033e154439e800b00c205ac01e810f25fa01740b3403d82a605ac1638701025a24043e482ef0406050201dc5d1048d00a6101835d0052000201cc037001e01140a984d500de00e40008f6f137e53244bd806d007a02cc044803b03f1011603f801c807b01bc17481f920f100e601c803d01aa0ba42ae8cc8807b02cc66a820317b500e60b78059025202ca01bc76f0011007608d8045003a002408d8153001e097c0038037017e030410c84030a22011c02a81110416071410f80510c8a065407c4037803a003c08d800902a6097c003862f0a2200e420080550222082c26e84a5006e071200ec0090236054c007825f000e00f405680450c5e144442580470a56088410f81c5022200747334047808a00240a9825f000e18bc288884b07fa0154088820b043e0712022c00904be4d1201ec0090236097c5d2800f023600e6004815304be001c37d8511042602fc06985df09ba0152014cf6f137e25ec044402797f6013c689401da4160bc4037400f801204c4007811a802f00240d08afa801f00240d09345002e003c00e8157001e00240a98131035606843088225007200a40138201036e3e149ec91b70f12087a013c0271d5500e6801920a805306ac00481a1022207347238eb71d423abc1bf852500150076037800902a604c40d581a12006005c081840107fa063433780d3018205e4330821f02b24afa00bc00903420292007c00f003a01ba007c00f001203d40a981ab0c22334c729801700521c9c0ab85d719821a1c0b9401d801e00240a981a1003a087475582f1014a41c200ec00f01ea00240a981310356068400f93d920063b1400c8053009600740818401095a12bc06c80ad12964142014c2690015003e00481310356003c086401d801204c40d581a120062d241fe8102801f05f40ab81b70402002409881ab021203d40a981a101163e14729803d02da05c40c49277257e175c0c08a0a801300e4004801d021e07dc007843f0852081401481db035202cc018815303b201ac10f9013290a147c140403198fe01ca00ec01d018d00a60048162803b003c00e860f1f9208140d494df02a10076004816303b600740188029059e00ce0228a1302ba0abc059403182a600c482e4029805206a4062401d8012003c0b1815303b606a4323801d047e415a00ec153001e076c0d48647211605fc014400f83b6054c004803300c601bc014804926aa00740b1800f1e3a0532007c06f00c600cc02380b300b200240b18049018e4d540d482fb001e01c404a90571d8608ea038c0b30012058c445823b20a9011e03780630092002400e807101a200a2019c0c700de018c0a98009009201d400ed1e9092e44d493a8047003a00ca03ac0630012058c0a98205035201d482e826b047e01140dd817680eb01bc031815303520bec007807520f64ae430d407580c601bc0a99487009101c60d4901705f6003c80994312021018e004802902c6081408781f702a602d401c8063142a4014022873102ca12540ba406b801207dc0b181a9060608fc80240638e6205ea01cc72d0051002610281530352532c0048150806f0334120400983b600e4031821b04420704079822f131e01ac01b8009069e1b740aa4037885e)) (q (ReplayFast.packedGroup 5 0x7fc4b180030002024401a804b26de5394400827f007e117c11f8229046e3ecc06f82d1142a2edc77d86ad10bd007600f800c8027001c00b80570036003405f80bd0182185c925809f255200740e880f1248a05c497540118022045a007c00f03e2050a006c0c700320644006825f00ae039c0328007003a2e2430b922d0b4e1b7c371809f0842492c01180cf062e27149738698801b001c00b8057001a004c24389af0081004e00b8057002500562778057000e121c251924b0366311402080c3024e0efc10781c908ad004e30b80c6801b00640148c590322001c147809f01f6005c0178515297a093c0098015004a0aec08380b101ca4e640d1847909b241f401881b903323ecc2f28a6d14060d6c0064031851e027c00b8515003206441278007297a00c47d94025851e027c00b8a170a2a00940c8839b08e232140f7808c8063027c14780170a2a02c49cc81d6805f0a3c04f80170a2a019c1cd939901ca11cc04640158946513c26b80148053031c00ec5bf02621872005c00b00761aa4398816480171aa4005801d0052194c35380b302c619fca5686130d3618940c192e707be073417582d1005e0184003823e805f4ddc745402980161aa400e80290166043c01881f702c6008473e914f229a20dc2178efd2016401c2f890088053002c35480b3021e00c40fb8163003a053c7d28021806208a495788430f8a021c5668174803b002c00b86b10d52008408780b302c607dc018900d045200a4818801d1f6500a6059801700d2453c8a68837085e3c14055901d204203742338659060209c4a9388068043005c35486530d4e02cc33f81cd295a184c34d862503064b9c1ef8e950cb200a2005c6a90d4e00f40058731025d002e35480b300160734087809b03e207a4021400b81361a9c01e86a901661a7c00b86f70ca61cc4097804503ba07a40bd810f0c2618940c1834507be0eac023800b000e00bc0308021028d011e16782d11da10116353803d025e02cc34f80170ca61f4411987bb0caa1964a5084e1008605ec08786130c4a060c1ef802f1da20b440054043a50a1f4201ed27f19d21a7c122820880770b8c00c4001820a0002008c153002100e60f98000806f0324000402f81c60002015c153038d00a60f18000804f0204000402182a6494200ec2fd0001006e0cd800080330584000401782b60002007c73119a1000e000815b03c1000606380010422000c0df811a80134cbc08d4003816a00040638211035600240d0802102c6005c00780ad000602949ec90030b3e46dc2008651043e0154350907d0429005e0b18001042200240d080210c6a07dc0e6801903ae) (q (ReplayFast.packedGroup 4 0x3a000c001000a002406340058002001c05a801102c608dc0058b291616043c17593450009002e008800f0136001c05a823703ca002c3e080868017043c0e6879f0469001e05a80130006002c000801702c6043c329801503ba0bac0e6800d000e3b7c81893d9276100560008017021e194c17581cd001a001c74393d924ea125c0fe401383e2004604d80b52222026c34080b4801b00340e0951d1dbd003683789f10055001e11b934500ca00cc08780b50e5a0082002c1cd0055000e03080018002005c02b80030aee031a001c00100ca005c02b800d000e145404f8019004e008c06340018006000400980c68007001c00c800d059a006c0e18028800300649a2801700ae00049228113022a0014001851501c2027c00a8616800b00740068019059a006c28586490296092c0994001800e4d1400b80570002108477390f100a64dbc001400180324d1400b800d0002007c002800300220eac2858037172207140f581af0c3e09ba002c001003e1bec00e801700ae001428589630096135434e8488800b006c00b80570a2a00140d3801700ae006428a800d035e190c9a280ea803f001c00c801700ae187430b827d0132027c01282ba80034d1472f80070df600740068019059a006c00b80cf03260dbc18b821523b202b401c81791096) (ReplayFast.packedGroup 1 0x18065000200140808731000b000401640038002000c0568005024605a2002c003015a000439d81b08007003c05a8003009a026a000c0010022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29279 : (runProg 6 (evenMask 217) (s29279,get4 s29279 0) p29279).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h12 h64 h74 h76 h80 h84 h90 h94 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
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
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29279 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3677,Z7508,(R u1 Z3 1)⟩,⟨Z917,(R Z5058 u84 84),Z917,Z917⟩,⟨Z1815,Z5492,Z1815,Z1815⟩,⟨Z2461,Z6554,Z2461,Z2461⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4091,Z7744,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5148 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1971,Z5665,Z1971,Z1971⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6798,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4422,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1377,Z5268,Z1377,Z1377⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),(R Z5780 u120 120),(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,⟨(R u57 Z3034 57),Z6950,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),(R Z4671 u127 127),(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨Z1637,(R Z5385 u90 90),Z1637,Z1637⟩,⟨Z2273,Z6050,Z2273,Z2273⟩,⟨Z3454,Z7279,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3722,Z7548,(R u65 Z25 65)⟩,⟨Z973,(R (R Z5077 u84 84) u90 90),Z973,Z973⟩,⟨Z1846,(R Z5529 u120 120),Z1846,Z1846⟩,⟨(R u57 Z2509 57),Z6674,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z290,(R Z4167 u84 84),Z7800,Z290⟩,⟨(R u71 Z1175 71),(R Z5172 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2010 71),(R Z5692 u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z2815 126),Z6829,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R (R u74 Z492 74) u76 76) u90 90),Z4494,(R (R (R u74 Z492 74) u76 76) u90 90),(R (R (R u74 Z492 74) u76 76) u90 90)⟩,⟨Z1398,(R Z5295 u120 120),Z1398,Z1398⟩,⟨Z2200,Z5805,Z2200,Z2200⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7018,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4727 u120 120) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),(R (R Z5411 u90 90) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6294 u80 80),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3517,Z7359,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3782,Z7596,(R u1 Z45 1)⟩,⟨Z1054,(R Z5094 u84 84),Z1054,Z1054⟩,⟨(R u116 Z1864 116),Z5575,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6751,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4271 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5195 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2053,(R Z5724 u127 127),Z2053,Z2053⟩,⟨(R (R Z2901 u52 52) u54 54),Z6852,(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩⟩,⟨⟨(R u12 Z551 12),Z4559,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1461,(R (R Z5337 u90 90) u120 120),Z1461,Z1461⟩,⟨Z2233,(R (R Z5836 u120 120) u127 127),Z2233,Z2233⟩,⟨Z3318,(R Z7201 u80 80),Z3318,Z3318⟩⟩,⟨⟨Z811,(R Z4940 u90 90),Z811,Z811⟩,⟨Z1744,Z5438,Z1744,Z1744⟩,⟨(R u126 Z2388 126),Z6374,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3568,(R Z7420 u80 80),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3862,Z7696,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1106,(R (R Z5124 u84 84) u120 120),Z1106,Z1106⟩,⟨Z1925,(R Z5631 u127 127),Z1925,Z1925⟩,⟨(R u116 Z2642 116),(R Z6779 u80 80),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 Z339 7),Z4331,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1314 u10 10) u30 30) u58 58),Z5216,(R (R (R Z1314 u10 10) u30 30) u58 58),(R (R (R Z1314 u10 10) u30 30) u58 58)⟩,⟨Z2083,Z5754,Z2083,Z2083⟩,⟨(R u121 Z2962 121),Z6903,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z609,(R Z4609 u120 120),Z609,Z609⟩,⟨Z1579,(R Z5367 u90 90),Z1579,Z1579⟩,⟨Z2250,(R (R Z5867 u120 120) u127 127),Z2250,Z2250⟩,⟨Z3380,Z7241,Z3380,Z3380⟩⟩,⟨⟨Z871,Z5010,Z871,Z871⟩,⟨Z1765,Z5465,Z1765,Z1765⟩,⟨Z2428,Z6462,Z2428,Z2428⟩,⟨Z3633,(R Z7465 u80 80),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3691,Z7515,(R u1 Z11 1)⟩,⟨Z941,(R Z5063 u84 84),Z941,Z941⟩,⟨Z1819,(R Z5500 u120 120),Z1819,Z1819⟩,⟨Z2472,Z6582,Z2472,Z2472⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4123 u84 84),Z7750,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5152 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1975,Z5672,Z1975,Z1975⟩,⟨(R u117 Z2749 117),Z6803,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4459 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1385,(R Z5274 u120 120),Z1385,Z1385⟩,⟨(R u74 Z2166 74),(R Z5788 u127 127),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u121 Z3058 121),Z6967,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u74 Z683 74),Z4687,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5390 u90 90),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2280,Z6074,Z2280,Z2280⟩,⟨Z3470,Z7289,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3741,Z7561,(R u65 Z29 65)⟩,⟨Z981,(R (R Z5081 u84 84) u90 90),Z981,Z981⟩,⟨(R u116 Z1850 116),(R Z5541 u127 127),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u121 Z2542 121),(R Z6716 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z296,(R (R Z4180 u84 84) u120 120),Z7824,Z296⟩,⟨Z1191,(R (R Z5177 u84 84) u127 127),Z1191,Z1191⟩,⟨(R u71 Z2018 71),(R Z5699 u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2830,Z6835,Z2830,Z2830⟩⟩,⟨⟨(R u12 Z499 12),Z4507,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u12 Z1408 12),(R Z5302 u127 127),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2212,(R Z5814 u120 120),Z2212,Z2212⟩,⟨(R Z3237 u61 61),Z7175,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4905 u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1706,Z5420,Z1706,Z1706⟩,⟨Z2334,(R Z6314 u80 80),Z2334,Z2334⟩,⟨Z3527,(R Z7402 u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3789,Z7614,(R u65 Z65 65)⟩,⟨(R u117 Z1067 117),(R (R Z5099 u84 84) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1894 u53 53),(R (R Z5585 u120 120) u127 127),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u116 Z2598 116),Z6755,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4279 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1242 57),(R Z5201 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2058,Z5733,Z2058,Z2058⟩,⟨(R u57 Z2945 57),Z6859,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u12 Z555 12),Z4567,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1485,(R Z5350 u90 90),Z1485,Z1485⟩,⟨Z2238,Z5841,Z2238,Z2238⟩,⟨Z3337,Z7205,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z840 65),Z4953,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1752,Z5447,Z1752,Z1752⟩,⟨(R u126 Z2394 126),Z6390,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3574,(R Z7440 u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z141,Z3875,Z7717,Z141⟩,⟨Z1115,(R Z5128 u84 84),Z1115,Z1115⟩,⟨(R Z1946 u46 46),(R Z5637 u127 127),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u116 Z2646 116),(R Z6784 u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z343 7),Z4342,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1361,Z5229,Z1361,Z1361⟩,⟨(R u121 Z2112 121),(R Z5760 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6913,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z628,(R Z4618 u127 127),Z628,Z628⟩,⟨Z1584,(R (R Z5372 u90 90) u127 127),Z1584,Z1584⟩,⟨Z2254,Z5974,Z2254,Z2254⟩,⟨Z3386,Z7252,Z3386,Z3386⟩⟩,⟨⟨Z879,(R Z5028 u127 127),Z879,Z879⟩,⟨Z1787,Z5473,Z1787,Z1787⟩,⟨Z2434,Z6490,Z2434,Z2434⟩,⟨Z3644,(R Z7479 u80 80),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3708,Z7523,(R u1 Z17 1)⟩,⟨Z961,(R Z5067 u84 84),Z961,Z961⟩,⟨Z1825,(R Z5508 u127 127),Z1825,Z1825⟩,⟨Z2485,Z6614,Z2485,Z2485⟩⟩,⟨⟨Z267,(R Z4132 u84 84),Z7760,Z267⟩,⟨(R u71 Z1161 71),(R Z5157 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1986 7),(R Z5679 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6811,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u65 Z431 65),Z4475,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1390,Z5279,Z1390,Z1390⟩,⟨(R u74 Z2177 74),(R Z5795 u127 127),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R (R Z3095 u52 52) u58 58),Z6979,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4699 u120 120),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u1 Z1666 1),(R (R Z5400 u90 90) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2291 u76 76),Z6178,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3495,Z7308,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3756,Z7584,(R u65 Z33 65)⟩,⟨(R Z992 u52 52),(R (R Z5086 u84 84) u90 90),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R u116 Z1856 116),Z5551,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6721,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 Z310 7),Z4219,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1200,(R (R Z5182 u84 84) u127 127),Z1200,Z1200⟩,⟨(R u71 Z2023 71),(R Z5707 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2842,Z6842,Z2842,Z2842⟩⟩,⟨⟨Z531,Z4523,Z531,Z531⟩,⟨(R u12 Z1413 12),(R (R Z5311 u120 120) u127 127),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2220,Z5818,Z2220,Z2220⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z7189 u80 80),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4915 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1726,Z5426,Z1726,Z1726⟩,⟨(R Z2344 u125 125),(R Z6334 u80 80),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3534,(R Z7406 u80 80),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3830,Z7639,(R u74 (R u65 Z69 65) 74)⟩,⟨Z1079,(R (R Z5114 u84 84) u127 127),Z1079,Z1079⟩,⟨Z1902,(R Z5597 u127 127),Z1902,Z1902⟩,⟨Z2611,Z6760,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z331 71),(R Z4294 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1277 121),(R (R Z5207 u90 90) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2071,Z5741,Z2071,Z2071⟩,⟨(R u121 Z2949 121),Z6865,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u12 Z565 12),(R Z4587 u127 127),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5356 u90 90),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2242,(R Z5850 u120 120),Z2242,Z2242⟩,⟨Z3355,Z7212,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z849 65),Z4985,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1757,Z5454,Z1757,Z1757⟩,⟨Z2407,Z6418,Z2407,Z2407⟩,⟨Z3593,(R Z7448 u80 80),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z164,Z3955,Z7733,Z164⟩,⟨(R Z1124 u94 94),(R (R Z5137 u84 84) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1951,(R Z5646 u127 127),Z1951,Z1951⟩,⟨Z2665,(R Z6788 u80 80),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z364 71),(R Z4358 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1368,Z5242,Z1368,Z1368⟩,⟨(R u121 Z2121 121),(R Z5767 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3020 57),(R Z6933 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z635,Z4650,Z635,Z635⟩,⟨Z1600,(R Z5376 u90 90),Z1600,Z1600⟩,⟨(R u12 Z2258 12),Z5994,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3433,Z7261,Z3433,Z3433⟩⟩,⟨⟨Z897,Z5036,Z897,Z897⟩,⟨Z1791,(R Z5478 u120 120),Z1791,Z1791⟩,⟨Z2449,Z6506,Z2449,Z2449⟩,⟨Z3653,Z7491,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3715,Z7528,(R u65 Z21 65)⟩,⟨(R Z968 u84 84),(R (R Z5072 u84 84) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1833,Z5514,Z1833,Z1833⟩,⟨(R (R Z2504 u80 80) u128 128),Z6642,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩⟩,⟨⟨Z271,(R Z4150 u84 84),Z7772,Z271⟩,⟨(R u71 Z1169 71),(R (R Z5164 u84 84) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1995 7),(R Z5686 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6817,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z4485,(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1394,Z5285,Z1394,Z1394⟩,⟨Z2191,Z5800,Z2191,Z2191⟩,⟨(R Z3120 u128 128),Z6995,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4722 u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1689 65),(R (R Z5405 u90 90) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2295,Z6206,Z2295,Z2295⟩,⟨Z3505,Z7328,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3775,Z7591,(R u1 Z38 1)⟩,⟨Z1044,(R Z5090 u84 84),Z1044,Z1044⟩,⟨(R u116 Z1860 116),(R Z5565 u127 127),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6727,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4251 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1222,(R (R (R Z5191 u84 84) u120 120) u127 127),Z1222,Z1222⟩,⟨Z2042,Z5717,Z2042,Z2042⟩,⟨(R u117 Z2863 117),Z6847,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R Z541 u76 76),Z4546,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5319 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2225,(R Z5827 u127 127),Z2225,Z2225⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7195 u80 80),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u12 Z771 12),(R Z4921 u90 90),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1736,Z5433,Z1736,Z1736⟩,⟨(R u126 Z2380 126),Z6358,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3550,(R Z7413 u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3854,Z7691,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5119 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u117 Z1911 117),(R Z5616 u127 127),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2632,Z6765,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4311 u90 90) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5212,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2079 u120 120),(R Z5750 u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2955 121),Z6875,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 (R Z572 u10 10) 12),Z4598,(R u12 (R Z572 u10 10) 12),(R u12 (R Z572 u10 10) 12)⟩,⟨Z1554,(R Z5361 u90 90),Z1554,Z1554⟩,⟨(R u12 Z2246 12),(R Z5856 u127 127),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3373,Z7223,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z856 65),(R Z4999 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1761,Z5459,Z1761,Z1761⟩,⟨Z2418,Z6434,Z2418,Z2418⟩,⟨Z3610,(R Z7457 u80 80),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4075,Z7740,(R (R Z191 u76 76) u84 84)⟩,⟨Z1129,(R Z5142 u84 84),Z1129,Z1129⟩,⟨Z1962,(R Z5660 u120 120),Z1962,Z1962⟩,⟨(R u116 Z2706 116),Z6793,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R Z386 u80 80),Z4383,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1373,(R Z5255 u120 120),Z1373,Z1373⟩,⟨(R u121 Z2128 121),(R Z5773 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3030 57),(R Z6941 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z651,(R Z4663 u120 120),Z651,Z651⟩,⟨(R Z1604 u127 127),(R (R Z5381 u90 90) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u12 Z2262 12),Z6010,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3441,Z7269,Z3441,Z3441⟩⟩,⟨⟨(R Z913 u84 84),(R Z5054 u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1805,(R Z5487 u127 127),Z1805,Z1805⟩,⟨(R Z2453 u127 127),Z6530,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3665,Z7497,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3679,Z7509,(R u1 Z5 1)⟩,⟨Z926,(R Z5059 u84 84),Z926,Z926⟩,⟨Z1816,(R Z5493 u127 127),Z1816,Z1816⟩,⟨(R u64 Z2462 64),Z6558,(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4095,Z7745,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5149 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1972,(R Z5669 u120 120),Z1972,Z1972⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u120 120),Z6799,(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4425,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1378,Z5269,Z1378,Z1378⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),(R Z5782 u127 127),(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,⟨(R u121 Z3046 121),Z6951,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4674,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5387 u90 90) u120 120),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2274,Z6058,Z2274,Z2274⟩,⟨Z3456,Z7283,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3733,Z7556,(R u65 Z26 65)⟩,⟨Z975,(R (R Z5078 u84 84) u90 90),Z975,Z975⟩,⟨(R u116 Z1847 116),Z5530,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2535 121),Z6686,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z293,(R Z4170 u84 84),Z7808,Z293⟩,⟨Z1182,(R Z5173 u84 84),Z1182,Z1182⟩,⟨(R u71 Z2012 71),(R Z5695 u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z2816 126),Z6831,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z493,(R Z4502 u120 120),Z493,Z493⟩,⟨(R u12 Z1402 12),(R Z5297 u127 127),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2204,(R Z5806 u127 127),Z2204,Z2204⟩,⟨(R u64 Z3220 64),Z7023,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4730 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),(R (R Z5415 u90 90) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6298 u80 80),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3519,(R Z7398 u80 80),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3783,Z7605,(R u65 Z62 65)⟩,⟨(R u117 Z1056 117),(R Z5095 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1866,(R Z5576 u127 127),Z1866,Z1866⟩,⟨(R u116 Z2589 116),Z6752,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4274 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5196 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2054,Z5725,Z2054,Z2054⟩,⟨(R u57 Z2939 57),Z6856,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u12 Z552 12),Z4562,(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5345 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2234,(R Z5837 u127 127),Z2234,Z2234⟩,⟨Z3319,Z7202,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z814 1),(R Z4941 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1746,(R Z5440 u120 120),Z1746,Z1746⟩,⟨(R u126 Z2390 126),Z6378,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3569,(R Z7422 u80 80),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3864,Z7705,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,(R Z5125 u84 84),Z1108,Z1108⟩,⟨Z1928,Z5632,Z1928,Z1928⟩,⟨(R u116 Z2643 116),(R Z6780 u80 80),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4334,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1341,(R Z5219 u120 120),Z1341,Z1341⟩,⟨(R u57 Z2086 57),Z5755,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2963 121),Z6904,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z620,(R Z4610 u120 120),Z620,Z620⟩,⟨Z1580,(R Z5368 u90 90),Z1580,Z1580⟩,⟨(R u12 Z2251 12),(R (R Z5872 u120 120) u127 127),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3382,Z7244,Z3382,Z3382⟩⟩,⟨⟨Z873,Z5021,Z873,Z873⟩,⟨Z1770,Z5468,Z1770,Z1770⟩,⟨Z2429,Z6466,Z2429,Z2429⟩,⟨Z3635,(R Z7469 u80 80),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3692,Z7517,(R u1 Z14 1)⟩,⟨Z942,(R Z5064 u84 84),Z942,Z942⟩,⟨Z1820,(R Z5502 u127 127),Z1820,Z1820⟩,⟨(R Z2476 u46 46),Z6586,(R Z2476 u46 46),(R Z2476 u46 46)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4126 u84 84) u90 90),Z7751,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5154 u84 84) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1976,Z5673,Z1976,Z1976⟩,⟨(R u117 Z2752 117),Z6807,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4466 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1386,(R Z5276 u127 127),Z1386,Z1386⟩,⟨(R u74 Z2171 74),Z5789,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u121 Z3059 121),Z6972,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u74 Z685 74),(R Z4691 u127 127),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R Z5394 u90 90) u120 120),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2282,Z6082,Z2282,Z2282⟩,⟨Z3472,(R Z7293 u80 80),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3750,Z7568,(R u65 Z30 65)⟩,⟨Z982,(R (R Z5082 u84 84) u90 90),Z982,Z982⟩,⟨(R u116 Z1852 116),Z5546,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6717,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z297,(R Z4182 u84 84),Z7826,Z297⟩,⟨Z1193,(R Z5178 u84 84),Z1193,Z1193⟩,⟨(R u71 Z2019 71),(R Z5701 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2832,Z6839,Z2832,Z2832⟩⟩,⟨⟨(R u12 Z500 12),(R Z4510 u127 127),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1409,(R Z5304 u120 120),Z1409,Z1409⟩,⟨Z2215,(R (R Z5815 u120 120) u127 127),Z2215,Z2215⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7178,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4908 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1712,Z5421,Z1712,Z1712⟩,⟨Z2336,(R Z6318 u80 80),Z2336,Z2336⟩,⟨Z3530,(R Z7403 u80 80),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3823,Z7623,(R u74 (R u65 Z66 65) 74)⟩,⟨Z1070,(R (R Z5101 u84 84) u127 127),Z1070,Z1070⟩,⟨(R Z1897 u53 53),(R Z5586 u127 127),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u116 Z2599 116),Z6756,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4280 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1248 57),(R Z5202 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2061,(R Z5735 u120 120),Z2061,Z2061⟩,⟨(R u57 Z2946 57),Z6860,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z556 12),Z4570,(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1487,(R (R Z5351 u90 90) u127 127),Z1487,Z1487⟩,⟨Z2239,(R Z5842 u127 127),Z2239,Z2239⟩,⟨Z3351,Z7207,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z843 65),Z4955,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1754,Z5449,Z1754,Z1754⟩,⟨Z2401,Z6398,Z2401,Z2401⟩,⟨Z3578,(R Z7444 u80 80),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3880,Z7723,(R u12 Z158 12)⟩,⟨Z1118,(R Z5129 u84 84),Z1118,Z1118⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5640 u120 120),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u116 Z2647 116),(R Z6785 u80 80),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z344 7),Z4343,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1363,(R Z5234 u127 127),Z1363,Z1363⟩,⟨(R u121 Z2115 121),Z5762,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6920,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z629,(R Z4619 u127 127),Z629,Z629⟩,⟨Z1585,(R Z5373 u90 90),Z1585,Z1585⟩,⟨(R u12 Z2255 12),Z5978,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3388,Z7253,Z3388,Z3388⟩⟩,⟨⟨Z882,Z5029,Z882,Z882⟩,⟨Z1788,Z5474,Z1788,Z1788⟩,⟨Z2438,Z6494,Z2438,Z2438⟩,⟨Z3645,(R Z7483 u80 80),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3710,Z7524,(R u1 Z18 1)⟩,⟨(R Z964 u84 84),(R Z5068 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1827,Z5510,Z1827,Z1827⟩,⟨Z2491,Z6626,Z2491,Z2491⟩⟩,⟨⟨Z268,(R Z4138 u84 84),Z7763,Z268⟩,⟨(R u71 Z1163 71),(R Z5158 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1987 7),Z5680,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6813,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u74 Z473 74),Z4477,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1391,Z5280,Z1391,Z1391⟩,⟨(R u74 Z2180 74),Z5796,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u116 Z3105 116),Z6982,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z705,Z4702,Z705,Z705⟩,⟨(R u1 Z1672 1),(R Z5401 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2292 u76 76),Z6190,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3498,Z7314,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3757,Z7588,(R u65 Z34 65)⟩,⟨(R Z994 u52 52),(R (R (R Z5087 u84 84) u90 90) u127 127),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z1857,(R Z5556 u120 120),Z1857,Z1857⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6723,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4227,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1203,(R (R Z5184 u84 84) u120 120),Z1203,Z1203⟩,⟨Z2030,(R Z5714 u120 120),Z2030,Z2030⟩,⟨Z2843,Z6843,Z2843,Z2843⟩⟩,⟨⟨Z535,Z4530,Z535,Z535⟩,⟨(R u12 Z1414 12),(R Z5312 u127 127),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2221,(R Z5820 u120 120),Z2221,Z2221⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7192 u80 80),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4916 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1729,(R Z5428 u120 120),Z1729,Z1729⟩,⟨(R Z2345 u125 125),(R Z6338 u80 80),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3545,(R Z7407 u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3833,Z7688,(R u74 (R u65 Z70 65) 74)⟩,⟨Z1082,(R Z5116 u84 84),Z1082,Z1082⟩,⟨(R u117 Z1903 117),Z5601,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2613,Z6761,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4303 u90 90) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1279 121),Z5208,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2074,(R Z5742 u127 127),Z2074,Z2074⟩,⟨(R u121 Z2951 121),Z6866,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u12 Z566 12),Z4591,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5357 u90 90),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2243,(R (R Z5851 u120 120) u127 127),Z2243,Z2243⟩,⟨Z3357,Z7215,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z851 65),Z4986,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1758,Z5456,Z1758,Z1758⟩,⟨Z2411,Z6422,Z2411,Z2411⟩,⟨Z3595,(R Z7449 u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4055,Z7734,(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1126 u94 94),(R Z5138 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1956,(R Z5650 u120 120),Z1956,Z1956⟩,⟨(R u116 Z2694 116),(R Z6789 u80 80),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z366 71),Z4362,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1369,(R Z5246 u127 127),Z1369,Z1369⟩,⟨(R u121 Z2123 121),Z5768,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3021 57),(R Z6936 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z646,Z4651,Z646,Z646⟩,⟨(R Z1601 u127 127),(R Z5377 u90 90),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2259,Z5998,Z2259,Z2259⟩,⟨Z3434,Z7265,Z3434,Z3434⟩⟩,⟨⟨Z909,Z5037,Z909,Z909⟩,⟨Z1796,(R Z5480 u127 127),Z1796,Z1796⟩,⟨(R Z2450 u127 127),Z6510,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3656,Z7493,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,Z7533,(R u65 Z22 65)⟩,⟨Z969,(R (R Z5073 u84 84) u90 90),Z969,Z969⟩,⟨Z1836,Z5516,Z1836,Z1836⟩,⟨(R (R Z2505 u80 80) u128 128),Z6650,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩⟩,⟨⟨Z287,(R Z4154 u84 84),Z7778,Z287⟩,⟨(R u71 Z1171 71),(R Z5165 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1996 7),Z5688,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6818,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R (R (R u74 Z489 74) u76 76) u90 90),Z4486,(R (R (R u74 Z489 74) u76 76) u90 90),(R (R (R u74 Z489 74) u76 76) u90 90)⟩,⟨Z1395,(R Z5289 u120 120),Z1395,Z1395⟩,⟨Z2194,(R Z5801 u127 127),Z2194,Z2194⟩,⟨(R u126 Z3204 126),Z6996,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4723 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1692 65),(R Z5406 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2310,Z6214,Z2310,Z2310⟩,⟨Z3506,Z7337,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3776,Z7592,(R u1 Z39 1)⟩,⟨(R Z1046 u53 53),(R Z5091 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u116 Z1861 116),(R Z5569 u120 120),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6748,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4254 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1229 u84 84),(R (R Z5192 u84 84) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2044,Z5718,Z2044,Z2044⟩,⟨(R u117 Z2864 117),Z6848,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4550 u127 127),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5321 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2226,(R Z5829 u120 120),Z2226,Z2226⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z7197 u80 80),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u12 Z776 12),Z4925,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1740,Z5434,Z1740,Z1740⟩,⟨(R u126 Z2382 126),Z6362,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3563,(R Z7415 u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3858,Z7692,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5120 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u117 Z1914 117),(R Z5622 u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2635 u52 52),Z6769,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z336 7),Z4322,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1311 u10 10) u30 30) u58 58),Z5213,(R (R (R Z1311 u10 10) u30 30) u58 58),(R (R (R Z1311 u10 10) u30 30) u58 58)⟩,⟨(R Z2080 u120 120),(R (R Z5751 u120 120) u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2956 121),Z6877,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z599,Z4599,Z599,Z599⟩,⟨Z1557,(R (R Z5362 u90 90) u127 127),Z1557,Z1557⟩,⟨Z2247,(R Z5860 u120 120),Z2247,Z2247⟩,⟨Z3375,Z7227,Z3375,Z3375⟩⟩,⟨⟨Z859,Z5000,Z859,Z859⟩,⟨Z1762,(R Z5461 u120 120),Z1762,Z1762⟩,⟨Z2423,Z6438,Z2423,Z2423⟩,⟨Z3613,(R Z7461 u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4079,Z7741,(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1132 7),(R Z5143 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1963,Z5661,Z1963,Z1963⟩,⟨(R (R u116 Z2713 116) u120 120),Z6794,(R (R u116 Z2713 116) u120 120),(R (R u116 Z2713 116) u120 120)⟩⟩,⟨⟨Z387,Z4391,Z387,Z387⟩,⟨Z1374,(R Z5257 u127 127),Z1374,Z1374⟩,⟨Z2131,(R Z5776 u120 120),Z2131,Z2131⟩,⟨(R u57 Z3031 57),(R Z6942 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z652,Z4666,Z652,Z652⟩,⟨(R Z1605 u127 127),(R Z5382 u90 90),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2269,Z6014,Z2269,Z2269⟩,⟨Z3443,Z7273,Z3443,Z3443⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5055 u120 120) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1808,Z5488,Z1808,Z1808⟩,⟨Z2454,Z6538,Z2454,Z2454⟩,⟨Z3670,Z7498,Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,Z7512,(R u1 Z6 1)⟩,⟨Z938,(R Z5060 u84 84),Z938,Z938⟩,⟨Z1817,(R Z5496 u120 120),Z1817,Z1817⟩,⟨Z2463,Z6570,Z2463,Z2463⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4111 u120 120),Z7747,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5150 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1973,Z5670,Z1973,Z1973⟩,⟨(R (R u116 (R Z2718 u84 84) 116) u120 120),Z6801,(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R u116 (R Z2718 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4448,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1379,Z5270,Z1379,Z1379⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),(R Z5786 u120 120),(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,⟨(R u121 Z3047 121),Z6955,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R Z4682 u120 120),(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5388 u90 90),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2276,Z6062,Z2276,Z2276⟩,⟨Z3458,Z7284,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3737,Z7557,(R u65 Z27 65)⟩,⟨Z976,(R (R Z5079 u84 84) u90 90),Z976,Z976⟩,⟨Z1848,(R Z5531 u127 127),Z1848,Z1848⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6698,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z294,(R Z4172 u84 84),Z7812,Z294⟩,⟨Z1184,(R (R Z5175 u84 84) u120 120),Z1184,Z1184⟩,⟨(R u71 Z2013 71),Z5696,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z2818 126),Z6832,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4503 u120 120),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u12 Z1404 12),(R Z5300 u120 120),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2207,(R Z5808 u120 120),Z2207,Z2207⟩,⟨(R u64 Z3221 64),Z7026,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4731 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),(R (R (R Z5416 u90 90) u120 120) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2325,(R Z6306 u80 80),Z2325,Z2325⟩,⟨Z3522,(R Z7400 u80 80),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3784,Z7608,(R u74 (R u65 Z63 65) 74)⟩,⟨(R u117 Z1058 117),(R Z5096 u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1871,(R Z5580 u127 127),Z1871,Z1871⟩,⟨(R u116 Z2590 116),Z6753,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4275 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1235,(R Z5198 u90 90),Z1235,Z1235⟩,⟨Z2055,(R Z5729 u120 120),Z2055,Z2055⟩,⟨(R u57 Z2940 57),Z6857,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u12 Z553 12),Z4563,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5346 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2236,Z5838,Z2236,Z2236⟩,⟨Z3326,Z7203,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z817 1),(R Z4946 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1749,(R Z5442 u127 127),Z1749,Z1749⟩,⟨(R u126 Z2391 126),Z6382,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3570,(R Z7426 u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3866,Z7708,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1112,(R (R Z5126 u84 84) u127 127),Z1112,Z1112⟩,⟨Z1931,Z5633,Z1931,Z1931⟩,⟨(R u116 Z2644 116),(R Z6782 u80 80),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 Z341 7),Z4335,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1355,(R Z5221 u127 127),Z1355,Z1355⟩,⟨(R u57 Z2089 57),(R Z5758 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6905,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z621,(R Z4611 u120 120),Z621,Z621⟩,⟨Z1581,(R (R Z5370 u90 90) u120 120),Z1581,Z1581⟩,⟨(R u12 Z2252 12),Z5962,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3384,Z7248,Z3384,Z3384⟩⟩,⟨⟨Z875,Z5022,Z875,Z875⟩,⟨Z1771,(R Z5470 u120 120),Z1771,Z1771⟩,⟨Z2431,Z6470,Z2431,Z2431⟩,⟨Z3641,(R Z7470 u80 80),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3696,Z7518,(R u1 Z15 1)⟩,⟨Z954,(R Z5065 u84 84),Z954,Z954⟩,⟨Z1822,(R Z5506 u120 120),Z1822,Z1822⟩,⟨Z2481,Z6602,Z2481,Z2481⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4127 u84 84) u90 90),Z7754,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5155 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1981 7),(R Z5677 u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u117 Z2755 117),Z6808,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4467 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1388,Z5277,Z1388,Z1388⟩,⟨Z2173,Z5790,Z2173,Z2173⟩,⟨(R u121 Z3060 121),Z6976,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z687,(R Z4692 u127 127),Z687,Z687⟩,⟨Z1659,(R (R Z5396 u90 90) u127 127),Z1659,Z1659⟩,⟨Z2285,Z6098,Z2285,Z2285⟩,⟨Z3475,(R Z7294 u80 80),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3753,Z7578,(R u65 Z31 65)⟩,⟨Z984,(R (R Z5083 u84 84) u90 90),Z984,Z984⟩,⟨Z1853,(R Z5548 u120 120),Z1853,Z1853⟩,⟨(R u121 Z2547 121),Z6719,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z298,Z4211,Z7827,Z298⟩,⟨Z1195,(R (R Z5180 u84 84) u120 120),Z1195,Z1195⟩,⟨(R u71 Z2021 71),(R Z5705 u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2833,Z6840,Z2833,Z2833⟩⟩,⟨⟨(R u12 Z503 12),Z4515,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u12 Z1410 12),(R Z5306 u127 127),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2216,(R Z5816 u127 127),Z2216,Z2216⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7184,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4913 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1723,Z5422,Z1723,Z1723⟩,⟨Z2339,(R Z6322 u80 80),Z2339,Z2339⟩,⟨Z3531,(R Z7404 u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3824,Z7627,(R u65 Z67 65)⟩,⟨Z1076,(R Z5102 u84 84),Z1076,Z1076⟩,⟨Z1899,Z5587,Z1899,Z1899⟩,⟨(R u116 Z2602 116),Z6757,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4283 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1274 121),(R (R Z5205 u90 90) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2067,(R Z5737 u127 127),Z2067,Z2067⟩,⟨(R u57 Z2947 57),Z6862,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 Z563 12),(R Z4579 u120 120),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1490,(R Z5352 u90 90),Z1490,Z1490⟩,⟨Z2240,(R Z5844 u120 120),Z2240,Z2240⟩,⟨Z3352,Z7208,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z845 65),Z4957,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1755,(R Z5451 u120 120),Z1755,Z1755⟩,⟨Z2402,Z6406,Z2402,Z2402⟩,⟨Z3589,(R Z7445 u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3881,Z7727,(R u12 Z159 12)⟩,⟨Z1121,(R Z5132 u84 84),Z1121,Z1121⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5642 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u116 Z2648 116),(R Z6786 u80 80),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u71 Z361 71),Z4346,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1364,Z5238,Z1364,Z1364⟩,⟨(R u121 Z2117 121),Z5763,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3018,Z6926,Z3018,Z3018⟩⟩,⟨⟨Z631,Z4623,Z631,Z631⟩,⟨Z1590,(R Z5374 u90 90),Z1590,Z1590⟩,⟨Z2256,Z5986,Z2256,Z2256⟩,⟨Z3390,Z7254,Z3390,Z3390⟩⟩,⟨⟨Z885,(R Z5033 u120 120),Z885,Z885⟩,⟨Z1789,Z5475,Z1789,Z1789⟩,⟨Z2440,Z6498,Z2440,Z2440⟩,⟨Z3649,(R Z7485 u80 80),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3712,Z7526,(R u65 Z19 65)⟩,⟨(R Z966 u84 84),(R (R Z5070 u84 84) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1829,Z5511,Z1829,Z1829⟩,⟨(R Z2501 u128 128),Z6634,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨Z269,(R Z4142 u84 84),Z7765,Z269⟩,⟨(R u71 Z1165 71),(R (R Z5162 u84 84) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1990 7),(R Z5684 u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6814,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u74 Z484 74),Z4478,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1392,(R Z5282 u120 120),Z1392,Z1392⟩,⟨Z2183,Z5797,Z2183,Z2183⟩,⟨(R u116 Z3106 116),Z6988,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4706 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1674 1),(R (R Z5402 u90 90) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2293 u76 76),Z6194,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3500,Z7316,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z35,Z3760,Z7589,Z35⟩,⟨(R Z996 u52 52),(R Z5088 u84 84),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨(R u116 Z1858 116),(R Z5558 u127 127),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2560,Z6725,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z316 7),(R Z4243 u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1206,(R (R Z5186 u84 84) u127 127),Z1206,Z1206⟩,⟨Z2038,Z5715,Z2038,Z2038⟩,⟨(R Z2848 u53 53),Z6844,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z538,Z4531,Z538,Z538⟩,⟨Z1427,(R Z5315 u90 90),Z1427,Z1427⟩,⟨Z2222,(R Z5822 u127 127),Z2222,Z2222⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7193 u80 80),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u12 Z759 12),(R (R Z4918 u84 84) u120 120),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1734,(R Z5430 u127 127),Z1734,Z1734⟩,⟨(R Z2346 u125 125),(R Z6346 u80 80),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3546,(R Z7408 u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3835,Z7689,(R u65 Z71 65)⟩,⟨Z1088,(R Z5117 u84 84),Z1088,Z1088⟩,⟨(R u117 Z1905 117),(R Z5607 u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2626,Z6763,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z333 71),(R Z4306 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1280 121),Z5209,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2077 u120 120),(R Z5744 u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2952 121),Z6869,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u12 (R Z569 u10 10) 12),Z4594,(R u12 (R Z569 u10 10) 12),(R u12 (R Z569 u10 10) 12)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5358 u90 90),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2244,(R Z5852 u127 127),Z2244,Z2244⟩,⟨Z3359,Z7216,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z853 65),(R Z4988 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1759,Z5457,Z1759,Z1759⟩,⟨Z2412,Z6426,Z2412,Z2412⟩,⟨Z3596,(R Z7450 u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4063,Z7736,(R Z189 u76 76)⟩,⟨(R Z1127 u94 94),(R Z5140 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1957,(R (R Z5651 u120 120) u127 127),Z1957,Z1957⟩,⟨(R u116 Z2695 116),(R Z6790 u80 80),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4366 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1370,Z5248,Z1370,Z1370⟩,⟨(R u121 Z2125 121),(R Z5771 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3022 57),(R Z6938 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z647,Z4654,Z647,Z647⟩,⟨(R Z1602 u127 127),(R (R Z5379 u90 90) u120 120),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u12 Z2260 12),Z6002,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3437,Z7267,Z3437,Z3437⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5039 u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1799,Z5481,Z1799,Z1799⟩,⟨(R Z2451 u127 127),Z6514,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3661,Z7494,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,Z7542,(R u65 Z23 65)⟩,⟨Z971,(R (R Z5075 u84 84) u90 90),Z971,Z971⟩,⟨(R Z1839 u52 52),(R Z5518 u120 120),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R Z2506 u80 80) u128 128),Z6654,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩⟩,⟨⟨Z288,(R Z4162 u84 84),Z7798,Z288⟩,⟨(R u71 Z1172 71),(R (R Z5169 u84 84) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1997 7),(R Z5690 u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6824,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R (R (R u74 Z490 74) u76 76) u90 90),Z4487,(R (R (R u74 Z490 74) u76 76) u90 90),(R (R (R u74 Z490 74) u76 76) u90 90)⟩,⟨Z1396,(R Z5291 u127 127),Z1396,Z1396⟩,⟨Z2196,Z5802,Z2196,Z2196⟩,⟨(R u126 Z3205 126),Z6997,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4724 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),(R (R Z5407 u90 90) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6218,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3509,Z7343,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3778,Z7593,(R u1 Z41 1)⟩,⟨(R Z1048 u53 53),(R Z5092 u84 84),(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨Z1862,(R Z5571 u127 127),Z1862,Z1862⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6749 u80 80),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4262 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5193 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2047,Z5720,Z2047,Z2047⟩,⟨(R (R Z2876 u120 120) u127 127),Z6849,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R Z544 u76 76),Z4554,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5324 u90 90) u120 120),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2228,(R Z5831 u127 127),Z2228,Z2228⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z7198 u80 80),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u12 Z777 12),Z4928,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1741,Z5436,Z1741,Z1741⟩,⟨(R u126 Z2384 126),Z6366,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3564,(R Z7417 u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3859,Z7693,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,(R Z5121 u84 84),Z1103,Z1103⟩,⟨Z1919,(R Z5624 u127 127),Z1919,Z1919⟩,⟨(R Z2637 u52 52),Z6774,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z337 7),Z4323,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1312 u10 10) u58 58),Z5214,(R (R Z1312 u10 10) u58 58),(R (R Z1312 u10 10) u58 58)⟩,⟨(R Z2081 u120 120),(R Z5752 u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2957 121),Z6878,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z603,Z4602,Z603,Z603⟩,⟨Z1560,(R Z5363 u90 90),Z1560,Z1560⟩,⟨Z2248,(R (R Z5861 u120 120) u127 127),Z2248,Z2248⟩,⟨Z3376,Z7234,Z3376,Z3376⟩⟩,⟨⟨Z864,Z5006,Z864,Z864⟩,⟨Z1763,Z5462,Z1763,Z1763⟩,⟨Z2425,Z6446,Z2425,Z2425⟩,⟨Z3620,(R Z7463 u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4083,Z7742,(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1135 7),(R (R Z5145 u84 84) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1966,(R Z5662 u127 127),Z1966,Z1966⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),Z6795,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4411 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1375,Z5259,Z1375,Z1375⟩,⟨Z2136,Z5777,Z2136,Z2136⟩,⟨(R u57 Z3032 57),Z6948,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z654,Z4667,Z654,Z654⟩,⟨Z1606,(R Z5383 u90 90),Z1606,Z1606⟩,⟨Z2270,Z6018,Z2270,Z2270⟩,⟨Z3446,Z7274,Z3446,Z3446⟩⟩,⟨⟨(R Z915 u90 90),(R Z5056 u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1813,Z5489,Z1813,Z1813⟩,⟨Z2459,Z6542,Z2459,Z2459⟩,⟨Z3674,Z7502,Z3674,Z3674⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3690,Z7514,(R u1 Z7 1)⟩,⟨Z940,(R Z5062 u84 84),Z940,Z940⟩,⟨Z1818,(R Z5498 u127 127),Z1818,Z1818⟩,⟨(R u64 Z2471 64),Z6574,(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4119 u127 127),Z7749,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5151 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1974,(R Z5671 u127 127),Z1974,Z1974⟩,⟨(R u117 Z2748 117),Z6802,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4458 u120 120),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1384,Z5271,Z1384,Z1384⟩,⟨Z2164,(R (R Z5787 u120 120) u127 127),Z2164,Z2164⟩,⟨(R u121 Z3048 121),Z6961,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),(R Z4683 u120 120),(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z5389 u90 90) u127 127),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2279,Z6066,Z2279,Z2279⟩,⟨Z3469,Z7287,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3738,Z7558,(R u65 Z28 65)⟩,⟨Z978,(R (R Z5080 u84 84) u90 90),Z978,Z978⟩,⟨Z1849,(R Z5539 u120 120),Z1849,Z1849⟩,⟨(R u121 Z2541 121),Z6714,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z295,(R (R Z4178 u84 84) u120 120),Z7823,Z295⟩,⟨Z1189,(R Z5176 u84 84),Z1189,Z1189⟩,⟨(R u71 Z2016 71),(R Z5697 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2825,Z6834,Z2825,Z2825⟩⟩,⟨⟨(R u12 Z497 12),(R Z4504 u120 120),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u12 Z1406 12),Z5301,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2210,(R Z5810 u127 127),Z2210,Z2210⟩,⟨Z3231,Z7027,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z725 7),(R Z4904 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),(R (R Z5417 u90 90) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2332,(R Z6310 u80 80),Z2332,Z2332⟩,⟨Z3524,(R Z7401 u80 80),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3786,Z7613,(R u65 Z64 65)⟩,⟨(R u117 Z1064 117),(R Z5097 u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1893,(R Z5584 u120 120),Z1893,Z1893⟩,⟨Z2596,Z6754,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z326 71),(R Z4278 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1239 57),(R Z5199 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2057,Z5732,Z2057,Z2057⟩,⟨(R u57 Z2941 57),Z6858,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u12 Z554 12),Z4566,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5349 u90 90) u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2237,(R Z5840 u120 120),Z2237,Z2237⟩,⟨Z3328,Z7204,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4949 u90 90) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1750,Z5443,Z1750,Z1750⟩,⟨(R u126 Z2393 126),Z6386,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3572,(R Z7434 u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3868,Z7714,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1114,(R Z5127 u84 84),Z1114,Z1114⟩,⟨Z1937,(R Z5635 u120 120),Z1937,Z1937⟩,⟨(R u116 Z2645 116),(R Z6783 u80 80),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z342 7),Z4339,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1358,Z5222,Z1358,Z1358⟩,⟨(R u57 Z2095 57),Z5759,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6906,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z623,Z4614,Z623,Z623⟩,⟨Z1582,(R Z5371 u90 90),Z1582,Z1582⟩,⟨Z2253,(R Z5970 u80 80),Z2253,Z2253⟩,⟨Z3385,Z7249,Z3385,Z3385⟩⟩,⟨⟨Z877,Z5024,Z877,Z877⟩,⟨Z1773,(R Z5472 u127 127),Z1773,Z1773⟩,⟨Z2432,Z6482,Z2432,Z2432⟩,⟨Z3642,(R Z7471 u80 80),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3707,Z7522,(R u1 Z16 1)⟩,⟨Z958,(R Z5066 u84 84),Z958,Z958⟩,⟨Z1823,(R (R Z5507 u120 120) u127 127),Z1823,Z1823⟩,⟨Z2482,Z6610,Z2482,Z2482⟩⟩,⟨⟨Z247,(R Z4130 u84 84),Z7759,Z247⟩,⟨(R u71 Z1158 71),(R (R Z5156 u84 84) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1984 7),Z5678,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u117 Z2761 117),Z6810,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4474,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1389,Z5278,Z1389,Z1389⟩,⟨(R u74 Z2175 74),(R Z5793 u120 120),(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨Z3071,Z6978,Z3071,Z3071⟩⟩,⟨⟨(R u74 Z696 74),(R Z4698 u120 120),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨(R u1 Z1663 1),(R Z5397 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2290 u76 76),(R Z6174 u80 80),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3489,(R Z7297 u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3754,Z7581,(R u65 Z32 65)⟩,⟨Z987,(R (R (R Z5085 u84 84) u90 90) u120 120),Z987,Z987⟩,⟨(R u116 Z1854 116),(R Z5550 u127 127),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u121 Z2548 121),Z6720,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4218,Z7831,(R u7 Z306 7)⟩,⟨Z1197,(R Z5181 u84 84),Z1197,Z1197⟩,⟨(R u71 Z2022 71),(R (R Z5706 u120 120) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2834,Z6841,Z2834,Z2834⟩⟩,⟨⟨Z519,Z4519,Z519,Z519⟩,⟨(R u12 Z1411 12),(R Z5310 u120 120),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2219,Z5817,Z2219,Z2219⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z7188 u80 80),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4914 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1724,Z5424,Z1724,Z1724⟩,⟨(R Z2342 u125 125),(R Z6330 u80 80),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3533,(R Z7405 u80 80),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3827,Z7633,(R u65 Z68 65)⟩,⟨Z1077,(R (R Z5112 u84 84) u120 120),Z1077,Z1077⟩,⟨(R u117 Z1900 117),(R Z5595 u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2605,Z6759,Z2605,Z2605⟩⟩,⟨⟨(R u71 Z330 71),(R Z4286 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1276 121),(R Z5206 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2069,(R Z5740 u120 120),Z2069,Z2069⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6864,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u12 Z564 12),Z4583,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5353 u90 90),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2241,(R Z5846 u127 127),Z2241,Z2241⟩,⟨Z3353,Z7211,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z847 65),Z4982,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1756,(R Z5453 u127 127),Z1756,Z1756⟩,⟨Z2404,Z6410,Z2404,Z2404⟩,⟨Z3591,(R Z7446 u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3899,Z7729,(R u12 Z161 12)⟩,⟨(R Z1123 u94 94),(R (R Z5135 u84 84) u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5644 u120 120),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u116 Z2649 116),(R Z6787 u80 80),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4350,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1365,Z5241,Z1365,Z1365⟩,⟨(R u121 Z2119 121),(R Z5765 u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3019 57),(R Z6932 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z632,(R Z4639 u120 120),Z632,Z632⟩,⟨Z1591,(R Z5375 u90 90),Z1591,Z1591⟩,⟨(R u12 Z2257 12),Z5990,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3425,Z7256,Z3425,Z3425⟩⟩,⟨⟨Z887,(R Z5035 u127 127),Z887,Z887⟩,⟨Z1790,Z5476,Z1790,Z1790⟩,⟨(R Z2448 u127 127),Z6502,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3651,Z7490,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3713,Z7527,(R u65 Z20 65)⟩,⟨(R Z967 u84 84),(R Z5071 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1831,Z5512,Z1831,Z1831⟩,⟨(R (R Z2503 u80 80) u128 128),Z6638,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩⟩,⟨⟨Z270,(R Z4146 u84 84),Z7769,Z270⟩,⟨(R u71 Z1167 71),(R Z5163 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1992 7),Z5685,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6815,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R (R (R u74 Z487 74) u76 76) u90 90),Z4483,(R (R (R u74 Z487 74) u76 76) u90 90),(R (R (R u74 Z487 74) u76 76) u90 90)⟩,⟨Z1393,(R Z5284 u127 127),Z1393,Z1393⟩,⟨Z2189,(R Z5799 u120 120),Z2189,Z2189⟩,⟨(R u116 Z3117 116),Z6993,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4707 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1675 1),(R Z5403 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2294 u76 76),Z6198,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3501,Z7322,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,Z7590,(R u1 Z36 1)⟩,⟨Z1023,(R Z5089 u84 84),Z1023,Z1023⟩,⟨Z1859,(R Z5563 u120 120),Z1859,Z1859⟩,⟨Z2570,Z6726,Z2570,Z2570⟩⟩,⟨⟨(R u7 Z317 7),Z4247,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1210,(R (R Z5190 u84 84) u120 120),Z1210,Z1210⟩,⟨Z2041,(R Z5716 u127 127),Z2041,Z2041⟩,⟨Z2850,Z6845,Z2850,Z2850⟩⟩,⟨⟨(R Z540 u76 76),(R Z4543 u120 120),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5318 u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2224,(R Z5825 u120 120),Z2224,Z2224⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7194 u80 80),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z4920 u84 84) u127 127),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1735,Z5432,Z1735,Z1735⟩,⟨(R u126 Z2377 126),Z6350,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3548,(R Z7412 u80 80),Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z88,Z3840,Z7690,Z88⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5118 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1908,(R Z5614 u120 120),Z1908,Z1908⟩,⟨Z2629,(R Z6764 u80 80),Z2629,Z2629⟩⟩,⟨⟨Z334,(R (R Z4310 u90 90) u127 127),Z334,Z334⟩,⟨(R Z1282 u90 90),Z5211,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2078,(R Z5746 u127 127),Z2078,Z2078⟩,⟨(R u121 Z2953 121),Z6874,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u12 (R Z570 u10 10) 12),Z4595,(R u12 (R Z570 u10 10) 12),(R u12 (R Z570 u10 10) 12)⟩,⟨Z1553,(R (R Z5360 u90 90) u120 120),Z1553,Z1553⟩,⟨Z2245,(R Z5854 u120 120),Z2245,Z2245⟩,⟨Z3372,Z7217,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z854 65),(R Z4990 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1760,Z5458,Z1760,Z1760⟩,⟨Z2413,Z6430,Z2413,Z2413⟩,⟨Z3608,(R Z7452 u80 80),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4067,Z7737,(R Z190 u84 84)⟩,⟨(R Z1128 u94 94),(R Z5141 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1961,(R Z5652 u127 127),Z1961,Z1961⟩,⟨(R u116 Z2700 116),(R Z6792 u80 80),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u71 Z370 71),Z4375,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1372,Z5249,Z1372,Z1372⟩,⟨(R u121 Z2126 121),Z5772,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3029 57),(R Z6940 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z649,(R Z4662 u120 120),Z649,Z649⟩,⟨(R Z1603 u127 127),(R Z5380 u90 90),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u12 Z2261 12),Z6006,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3439,Z7268,Z3439,Z3439⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5041 u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1802,(R Z5485 u120 120),Z1802,Z1802⟩,⟨(R Z2452 u127 127),Z6518,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3663,Z7496,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3719,Z7547,(R u65 Z24 65)⟩,⟨Z972,(R (R Z5076 u84 84) u90 90),Z972,Z972⟩,⟨(R Z1844 u52 52),Z5521,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2507,Z6670,Z2507,Z2507⟩⟩,⟨⟨Z289,(R Z4166 u84 84),Z7799,Z289⟩,⟨(R u71 Z1174 71),(R (R Z5171 u84 84) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2007 71),Z5691,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6825,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R (R u74 Z491 74) u90 90),Z4491,(R (R u74 Z491 74) u90 90),(R (R u74 Z491 74) u90 90)⟩,⟨(R u12 Z1397 12),Z5292,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2198,(R Z5804 u120 120),Z2198,Z2198⟩,⟨(R u126 Z3207 126),Z7003,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4726 u120 120) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),(R (R Z5409 u90 90) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6230,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3512,Z7357,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3780,Z7594,(R u1 Z42 1)⟩,⟨(R Z1049 u53 53),(R Z5093 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u116 Z1863 116),(R Z5574 u120 120),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6750,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4267 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5194 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2052,(R Z5722 u120 120),Z2052,Z2052⟩,⟨Z2888,Z6851,Z2888,Z2888⟩⟩,⟨⟨Z545,Z4555,Z545,Z545⟩,⟨Z1447,(R (R Z5326 u90 90) u127 127),Z1447,Z1447⟩,⟨Z2230,(R Z5835 u120 120),Z2230,Z2230⟩,⟨Z3317,(R Z7199 u80 80),Z3317,Z3317⟩⟩,⟨⟨Z782,Z4931,Z782,Z782⟩,⟨Z1743,Z5437,Z1743,Z1743⟩,⟨(R u126 Z2386 126),Z6370,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3566,(R Z7419 u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3861,Z7694,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,(R Z5122 u84 84),Z1105,Z1105⟩,⟨Z1924,(R Z5629 u120 120),Z1924,Z1924⟩,⟨(R u116 Z2640 116),Z6775,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 Z338 7),Z4330,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1313 u10 10) u30 30) u58 58),Z5215,(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R (R Z1313 u10 10) u30 30) u58 58)⟩,⟨(R Z2082 u120 120),Z5753,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2961 121),Z6880,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z606,Z4604,Z606,Z606⟩,⟨Z1566,(R Z5365 u90 90),Z1566,Z1566⟩,⟨(R u12 Z2249 12),(R Z5862 u127 127),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3378,Z7238,Z3378,Z3378⟩⟩,⟨⟨Z869,Z5007,Z869,Z869⟩,⟨Z1764,(R Z5463 u127 127),Z1764,Z1764⟩,⟨Z2426,Z6450,Z2426,Z2426⟩,⟨Z3632,(R Z7464 u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4087,Z7743,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5147 u84 84) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1969,Z5663,Z1969,Z1969⟩,⟨(R (R u116 (R Z2715 u84 84) 116) u120 120),Z6796,(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R u116 (R Z2715 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u1 Z404 1),Z4414,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1376,(R Z5265 u120 120),Z1376,Z1376⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5778 u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3033 57),Z6949,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z674 u10 10) u46 46),(R Z4670 u127 127),(R (R Z674 u10 10) u46 46),(R (R Z674 u10 10) u46 46)⟩,⟨Z1614,(R Z5384 u90 90),Z1614,Z1614⟩,⟨Z2271,Z6026,Z2271,Z2271⟩,⟨Z3449,Z7275,Z3449,Z3449⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5057 u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1814,(R Z5491 u120 120),Z1814,Z1814⟩,⟨(R u64 Z2460 64),Z6550,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3675,Z7506,Z3675,Z3675⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29279 ok29279)
