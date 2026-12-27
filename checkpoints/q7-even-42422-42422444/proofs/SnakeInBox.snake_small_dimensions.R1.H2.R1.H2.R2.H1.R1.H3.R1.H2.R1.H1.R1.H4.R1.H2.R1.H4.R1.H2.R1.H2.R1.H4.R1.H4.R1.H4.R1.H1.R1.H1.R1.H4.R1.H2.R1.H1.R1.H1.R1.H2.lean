import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s24487 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125355869110316) (lf 155653) (lf 155653)) (node (lf 26941055082509) (lf 8412724221582542372950) (lf 26941055082509) (lf 26941055082509)) (lf 9076798002144061472918) (lf 140204310257855)) (node (node (lf 14027071633) (lf 9371927873127721943092) (lf 14027071633) (lf 14027071633)) (node (lf 7010591510958326464662) (lf 101164465160204) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 9371950412022486253726) (lf 3342673)) (node (node (lf 102815008792731) (lf 131953878499386) (lf 102815008792731) (lf 102815008792731)) (node (lf 11953940561512599404548) (lf 828759099197227040) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 9076870068535266394310) (lf 8633778871607937433624)) (node (node (lf 12148056227) (lf 139653278580836) (lf 12148056227) (lf 12148056227)) (lf 16040714439) (lf 16175194289) (lf 7896017197248293535772))) (node (node (node (lf 2483101701) (lf 8633895980591412068404) (lf 2483101701) (lf 2483101701)) (node (lf 516135) (lf 9371999951612480929882) (lf 516135) (lf 516135)) (lf 123709622509721) (lf 3178761)) (node (node (lf 46732801187861) (lf 9372026952319524274228) (lf 46732801187861) (lf 46732801187861)) (node (lf 1116994424628740248) (lf 1044936278015803404) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 15101206689) (lf 3342687)) (node (node (lf 15944730714125) (lf 1835104) (lf 15944730714125) (lf 15944730714125)) (node (lf 179227241136199) (lf 972878685588357156) (lf 179227241136199) (lf 179227241136199)) (lf 16175145189) (lf 9150404799263056248856)) (node (node (lf 1368103) (lf 126458065109076) (lf 1368103) (lf 1368103)) (lf 5839167571) (lf 1859763) (lf 116558702215196))) (node (node (node (lf 17716936713) (lf 131953475846196) (lf 17716936713) (lf 17716936713)) (node (lf 12550856883) (lf 9372063010803357253738) (lf 12550856883) (lf 12550856883)) (lf 122610245066955) (lf 3326235)) (node (node (lf 118209782210711) (lf 112162400469046) (lf 118209782210711) (lf 118209782210711)) (node (lf 483357) (lf 972868784883023892) (lf 483357) (lf 483357)) (lf 1876069) (lf 3285391)) (node (node (lf 12819095703) (lf 123159530176596) (lf 12819095703) (lf 12819095703)) (node (lf 129207314784459) (lf 8781505959779352690736) (lf 129207314784459) (lf 129207314784459)) (lf 129207784521898) (lf 123155503644696)) (node (node (lf 15637880999) (lf 139652607492186) (lf 15637880999) (lf 15637880999)) (lf 48933972254741) (lf 16712130743) (lf 8634031075386093895708))) (node (node (node (lf 112711552966797) (lf 8486457135990288580660) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638307581975) (lf 828753600028393480) (lf 34638307581975) (lf 34638307581975)) (lf 123710025195735) (lf 3227973)) (node (node (lf 88520954929289) (lf 117660227125306) (lf 88520954929289) (lf 88520954929289)) (node (lf 1144019321196298398) (lf 8560081966206000955414) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 61029942616103) (lf 3539321)) (node (node (lf 1008894837821472912) (lf 125358956118106) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 114912724082885) (lf 1044957171689521246) (lf 114912724082885) (lf 114912724082885)) (lf 140203773452495) (lf 8265123213309972791320)) (node (node (lf 1044936280432214152) (lf 139653681234026) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 103367511432038939215151126) (lf 16711884985) (lf 102266124582956)))) (node (node (node (node (lf 548899) (lf 139649520484396) (lf 548899) (lf 548899)) (node (lf 792728653582860428) (lf 9371972927815693402198) (lf 792728653582860428) (lf 792728653582860428)) (lf 66526426882133) (lf 2089201)) (node (node (lf 1543675923) (lf 8855446060660679245876) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 909804095509004300) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 53332689952801) (lf 3473749)) (node (node (lf 120409073885339) (lf 8043699252721969889338) (lf 120409073885339) (lf 120409073885339)) (node (lf 125908377247941) (lf 972878685319921696) (lf 125908377247941) (lf 125908377247941)) (lf 9076870068535266164902) (lf 6641602569237720039448)) (node (node (lf 125906229436579) (lf 131957099724906) (lf 125906229436579) (lf 125906229436579)) (lf 62128917192781) (lf 16174948529) (lf 8633886960198017777692))) (node (node (node (lf 4630683653) (lf 8264979113515059462196) (lf 4630683653) (lf 4630683653)) (node (lf 11879686289) (lf 9150612004428334268512) (lf 11879686289) (lf 11879686289)) (lf 1117015867454570708) (lf 3293449)) (node (node (lf 47832447000599) (lf 1490998) (lf 47832447000599) (lf 47832447000599)) (node (lf 11584834533905444192282) (lf 101165136265236) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 7181475939) (lf 3514795)) (node (node (lf 88521223397517) (lf 1966192) (lf 88521223397517) (lf 88521223397517)) (node (lf 117661570228418) (lf 972878685722574886) (lf 117661570228418) (lf 117661570228418)) (lf 61030076801099) (lf 112160387203096)) (node (node (lf 15503515811) (lf 139652204838996) (lf 15503515811) (lf 15503515811)) (lf 14430150867) (lf 8523817079) (lf 125354795368476))) (node (node (node (lf 1155085) (lf 117659824472116) (lf 1155085) (lf 1155085)) (node (lf 12550824083) (lf 101164196724744) (lf 12550824083) (lf 12550824083)) (lf 122060489244874) (lf 3309861)) (node (node (lf 963870386419859607) (lf 126456051843126) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1423169371576303644) (lf 122058139484180) (lf 1423169371576303644) (lf 1423169371576303644)) (lf 1603338648727339044) (lf 3482023)) (node (node (lf 53328528777241) (lf 131955623329876) (lf 53328528777241) (lf 53328528777241)) (node (lf 981897982156300482) (lf 1044939579503476798) (lf 981897982156300482) (lf 981897982156300482)) (lf 7584211051) (lf 136349643374616)) (node (node (lf 12416491657) (lf 136354475212896) (lf 12416491657) (lf 12416491657)) (lf 1531272257522401300) (lf 16577781975) (lf 6715425585324827770924))) (node (node (node (lf 1302673) (lf 9371900851529957670964) (lf 1302673) (lf 1302673)) (node (lf 101717107957927) (lf 999900281473581064) (lf 101717107957927) (lf 101717107957927)) (lf 123710025162911) (lf 3260743)) (node (node (lf 119307817394313) (lf 128655343566906) (lf 119307817394313) (lf 119307817394313)) (node (lf 13356277955) (lf 1044936278686892054) (lf 13356277955) (lf 13356277955)) (lf 108203214782563847118798918) (lf 3359103)) (node (node (lf 11476967587) (lf 136354072559706) (lf 11476967587) (lf 11476967587)) (node (lf 114362968260804) (lf 8560262132181328658494) (lf 114362968260804) (lf 114362968260804)) (lf 1144046262788341966) (lf 8855464059666025971736)) (node (node (lf 102815948431523) (lf 8043744303011894837332) (lf 102815948431523) (lf 102815948431523)) (lf 122610110881991) (lf 1720444884563640414) (lf 117659287601196)))) (node (node (node (node (lf 1597573) (lf 8412697176895033917484) (lf 1597573) (lf 1597573)) (node (lf 96768634421388) (lf 8412724223781565628506) (lf 96768634421388) (lf 96768634421388)) (lf 66526426882073) (lf 1974497)) (node (node (lf 12013723795) (lf 8855464075059188760628) (lf 12013723795) (lf 12013723795)) (node (lf 136901614297269) (lf 1044912086343385100) (lf 136901614297269) (lf 136901614297269)) (lf 1585320401054597152) (lf 3490135)) (node (node (lf 981871590655615122) (lf 8855419042361449857082) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1026937276964839618) (lf 7674728328156437577760) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 66527500755045) (lf 98966247473176)) (node (node (lf 12148056197) (lf 139654083887216) (lf 12148056197) (lf 12148056197)) (lf 123709085556881) (lf 811091) (lf 100066027552796))) (node (node (node (lf 13221568645) (lf 112162266251316) (lf 13221568645) (lf 13221568645)) (node (lf 131953275011216) (lf 9372026976508780085344) (lf 131953275011216) (lf 131953275011216)) (lf 1117015867454570648) (lf 3227925)) (node (node (lf 1252047979033059346) (lf 119858981978166) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 102816351084699) (lf 101165404733460) (lf 102816351084699) (lf 102816351084699)) (lf 15369789635) (lf 3457381)) (node (node (lf 10738704524) (lf 119860458373196) (lf 10738704524) (lf 10738704524)) (node (lf 1663051) (lf 8781505954281794551846) (lf 1663051) (lf 1663051)) (lf 1630361895557480490) (lf 126454038577176)) (node (node (lf 11879637157) (lf 131955757547606) (lf 11879637157) (lf 11879637157)) (lf 14698602707) (lf 8523800679) (lf 136349911810076))) (node (node (node (lf 95117487743109) (lf 131953475846196) (lf 95117487743109) (lf 95117487743109)) (node (lf 1387137825643986964) (lf 828744803935240200) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1826911) (lf 3424565)) (node (node (lf 13745439023113) (lf 8486466144289054965814) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911309471) (lf 999913472794427412) (lf 105015911309471) (lf 105015911309471)) (lf 125909316706469) (lf 3506547)) (node (node (lf 88521357631641) (lf 123159664394326) (lf 88521357631641) (lf 88521357631641)) (node (lf 1053962173398212802) (lf 1044943977549987910) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 7449960551) (lf 8486457120597125791768)) (node (node (lf 15637881009) (lf 131956697071716) (lf 15637881009) (lf 15637881009)) (lf 14295908548) (lf 2039929) (lf 8043591158634331406380))) (node (node (node (lf 9731940489) (lf 9150548929844295155764) (lf 9731940489) (lf 9731940489)) (node (lf 135802505339063) (lf 8560262102494514708488) (lf 135802505339063) (lf 135802505339063)) (lf 140202699612367) (lf 3342667)) (node (node (lf 972865490711134344) (lf 112162668904506) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 13624729795) (lf 7969930271034297679894) (lf 13624729795) (lf 13624729795)) (lf 131407277777063) (lf 3473791)) (node (node (lf 12013854883) (lf 128657893703776) (lf 12013854883) (lf 12013854883)) (node (lf 14027448523) (lf 8560226106682844512324) (lf 14027448523) (lf 14027448523)) (lf 62129856913457) (lf 94568469331996)) (node (node (lf 102266125508770) (lf 8265123246295321624660) (lf 102266125508770) (lf 102266125508770)) (lf 118211661586583) (lf 17114783983) (lf 126455380754476)))) (node (node (node (node (lf 106663500726404) (lf 7896026217641687826484) (lf 106663500726404) (lf 106663500726404)) (node (lf 909361) (lf 8855464095949909688410) (lf 909361) (lf 909361)) (lf 66526963769369) (lf 3482023)) (node (node (lf 945853788618670227) (lf 9150620987438333214772) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12416622745) (lf 828753600296828940) (lf 12416622745) (lf 12416622745)) (lf 15101321377) (lf 3473755)) (node (node (lf 1286173) (lf 1671244) (lf 1286173) (lf 1286173)) (node (lf 1026937276964839556) (lf 7674755349754201849888) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 136904835916005) (lf 8855247886883911794712)) (node (node (lf 125906229502117) (lf 136353133035596) (lf 125906229502117) (lf 125906229502117)) (lf 1080978823360118928) (lf 2023651) (lf 8412553052910864777244))) (node (node (node (lf 882795696314450053) (lf 123157382692916) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 12282405043) (lf 9371999958209550696550) (lf 12282405043) (lf 12282405043)) (lf 1558297154224275530) (lf 3326231)) (node (node (lf 118209782161559) (lf 128655075131446) (lf 118209782161559) (lf 118209782161559)) (node (lf 102816283967642) (lf 936836688792256532) (lf 102816283967642) (lf 102816283967642)) (lf 15504007331) (lf 3391851)) (node (node (lf 14966595743) (lf 136353133035596) (lf 14966595743) (lf 14966595743)) (node (lf 120410416455883) (lf 1044936280029069354) (lf 120410416455883) (lf 120410416455883)) (lf 129207851638955) (lf 139648178307096)) (node (node (lf 12416589991) (lf 125358956118106) (lf 12416589991) (lf 12416589991)) (lf 14698569875) (lf 7986798647) (lf 131951865233436))) (node (node (node (lf 112711552868493) (lf 8043699249423435006004) (lf 112711552868493) (lf 112711552868493)) (node (lf 101167217918116) (lf 828750301493461000) (lf 101167217918116) (lf 101167217918116)) (lf 69825364451415) (lf 3391803)) (node (node (lf 48929945346057) (lf 9371999931821271629878) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015844192414) (lf 7674566193072293806102) (lf 105015844192414) (lf 105015844192414)) (lf 1044961022799544484) (lf 3424633)) (node (node (lf 123705863938193) (lf 131955757547606) (lf 123705863938193) (lf 123705863938193)) (node (lf 42336231399437) (lf 1071971072872398928) (lf 42336231399437) (lf 42336231399437)) (lf 132507192058063) (lf 9371900836136794882072)) (node (node (lf 1044936280432230564) (lf 131956831289446) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 52232775720983) (lf 206716307046488) (lf 9150395803058917769260))) (node (node (node (lf 10805715081) (lf 8486484157588052852788) (lf 10805715081) (lf 10805715081)) (node (lf 100617327796375) (lf 738667307118788620) (lf 100617327796375) (lf 100617327796375)) (lf 9371954918371161194702) (lf 3457357)) (node (node (lf 1269787) (lf 123157785346106) (lf 1269787) (lf 1269787)) (node (lf 15235375299) (lf 999900282681540634) (lf 15235375299) (lf 15235375299)) (lf 135805726941383) (lf 85772107743256)) (node (node (lf 8338730055520019054755) (lf 126459138850916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13893198023) (lf 8560262142076933308496) (lf 13893198023) (lf 13893198023)) (lf 1657386792259289136) (lf 98966515908636)) (node (node (lf 1417261) (lf 8412697199984778100822) (lf 1417261) (lf 1417261)) (lf 9076798002144061571270) (lf 17114718399) (lf 139649520484396))))) (node (node (node (node (node (lf 286725) (lf 126455380754476) (lf 286725) (lf 286725)) (node (lf 97318390292645) (lf 8486511197877514797142) (lf 97318390292645) (lf 97318390292645)) (lf 9076798001593970114710) (lf 140203773386943)) (node (node (lf 14027202705) (lf 8412724202890844700724) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651925158) (lf 855760899175251980) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1843297) (lf 3375445)) (node (node (lf 120407194837147) (lf 136351925076026) (lf 120407194837147) (lf 120407194837147)) (node (lf 117111747289283) (lf 7674638256163890004000) (lf 117111747289283) (lf 117111747289283)) (lf 9076870068535266394278) (lf 8855139800492854706200)) (node (node (lf 15369281699) (lf 131956831289446) (lf 15369281699) (lf 15369281699)) (lf 16040845519) (lf 132507191877809) (lf 8264952078723155656732))) (node (node (node (lf 4630585349) (lf 102266661453876) (lf 4630585349) (lf 4630585349)) (node (lf 909351) (lf 9372026973210245202010) (lf 909351) (lf 909351)) (lf 136903762043033) (lf 3211529)) (node (node (lf 83417800140907063963435012) (lf 9372062981116543303732) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1531963) (lf 1071957875780075532) (lf 1531963) (lf 1531963)) (lf 1013431976446263456) (lf 3408225)) (node (node (lf 18143888187405) (lf 1867876) (lf 18143888187405) (lf 18143888187405)) (node (lf 1468229559387742274) (lf 999900283352629284) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 16712016101) (lf 102264782405656)) (node (node (lf 6912663591) (lf 128657088397396) (lf 6912663591) (lf 6912663591)) (lf 6107603027) (lf 1728691) (lf 117658213859356))) (node (node (node (lf 9731907717) (lf 136351522422836) (lf 9731907717) (lf 9731907717)) (node (lf 12282388643) (lf 9372063014101892137072) (lf 12282388643) (lf 12282388643)) (lf 122610245066907) (lf 3244321)) (node (node (lf 819742003801809042) (lf 116560447045686) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 434221) (lf 972874282441244692) (lf 434221) (lf 434221)) (lf 55531981545509) (lf 3375473)) (node (node (lf 14966579351) (lf 125358553464916) (lf 14966579351) (lf 14966579351)) (node (lf 129206509461699) (lf 8560172052492199690288) (lf 129206509461699) (lf 129206509461699)) (lf 1957999) (lf 125354526933016)) (node (node (lf 15637733513) (lf 125359358771296) (lf 15637733513) (lf 15637733513)) (lf 1531272257522516036) (lf 17114783975) (lf 8855392004271011168284))) (node (node (node (lf 774704907479523460) (lf 8634031088580233429044) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11437512784544503578662) (lf 891813890416492552) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 123710025195679) (lf 3162439)) (node (node (lf 101715631349911) (lf 123157785346106) (lf 101715631349911) (lf 101715631349911)) (node (lf 4765294659) (lf 936849887629803542) (lf 4765294659) (lf 4765294659)) (lf 65427989127207) (lf 3187075)) (node (node (lf 1008894837687255184) (lf 126458467762266) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 114912724082829) (lf 1071978769453793374) (lf 114912724082829) (lf 114912724082829)) (lf 1144046262788374758) (lf 9150566928849641881624)) (node (node (lf 1400875) (lf 136355548954736) (lf 1400875) (lf 1400875)) (lf 103367511432038939215052822) (lf 1121531562716496056) (lf 1409068)))) (node (node (node (node (lf 1161964990027153412) (lf 8043744281021662281772) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 96768634470564) (lf 9371981935014948159574) (lf 96768634470564) (lf 96768634470564)) (lf 48934106603545) (lf 2089185)) (node (node (lf 1812111379) (lf 9150593965840568942644) (lf 1812111379) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 936825693675880460) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 53332287299617) (lf 3490133)) (node (node (lf 120409073901723) (lf 8265096210403906191418) (lf 120409073901723) (lf 120409073901723)) (node (lf 117111747289221) (lf 999900283084193824) (lf 117111747289221) (lf 117111747289221)) (lf 9076870067985174806694) (lf 94568200896536)) (node (node (lf 12148121765) (lf 136355146301546) (lf 12148121765) (lf 12148121765)) (lf 184724396580940) (lf 1085498367650955440) (lf 8855247889082935050268))) (node (node (node (lf 4630814725) (lf 8412553066105004310580) (lf 4630814725) (lf 4630814725)) (node (lf 16174686381) (lf 9371972933313251541088) (lf 16174686381) (lf 16174686381)) (lf 1008925627905638552) (lf 3326217)) (node (node (lf 1252030384833749010) (lf 112162400469046) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 105015911276715) (lf 936831191234035732) (lf 105015911276715) (lf 105015911276715)) (lf 7181492323) (lf 3375461)) (node (node (lf 10738704538) (lf 2031736) (lf 10738704538) (lf 10738704538)) (node (lf 126457663250626) (lf 999900283486847014) (lf 126457663250626) (lf 126457663250626)) (lf 1630363545429098570) (lf 116558433779736)) (node (node (lf 15503646887) (lf 119861129461846) (lf 15503646887) (lf 15503646887)) (lf 14698586323) (lf 8121147495) (lf 126454307012636))) (node (node (node (lf 1206988891270258692) (lf 123157382692916) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 6863008549520194945170) (lf 936823494652624904) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 122060489244826) (lf 3162407)) (node (node (lf 963870386419851410) (lf 131953610063926) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564735) (lf 130854232637460) (lf 1564735) (lf 1564735)) (lf 1603336999258325028) (lf 3359091)) (node (node (lf 158331889221656) (lf 136353669906516) (lf 158331889221656) (lf 158331889221656)) (node (lf 1053955576194228418) (lf 972885284000301124) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 69826572574823) (lf 139648178307096)) (node (node (lf 15637880997) (lf 139653010145376) (lf 15637880997) (lf 15637880997)) (lf 119311307530437) (lf 16577781943) (lf 98967589650476))) (node (node (node (lf 1695889) (lf 8043744285419708792884) (lf 1695889) (lf 1695889)) (node (lf 101717107957911) (lf 1071957875511640072) (lf 101717107957911) (lf 101717107957911)) (lf 122610245099727) (lf 3293511)) (node (node (lf 119309428072601) (lf 131953878499386) (lf 119309428072601) (lf 119309428072601)) (node (lf 13624713411) (lf 7969849206241004863510) (lf 13624713411) (lf 13624713411)) (lf 108203214782563847118798886) (lf 3383707)) (node (node (lf 12013838499) (lf 139652607492186) (lf 12013838499) (lf 12013838499)) (node (lf 114362968260748) (lf 8560199085085080240196) (lf 114362968260748) (lf 114362968260748)) (lf 1144045712696983758) (lf 9150638986443679940632)) (node (node (lf 129204227498147) (lf 8265105231896812109908) (lf 129204227498147) (lf 129204227498147)) (lf 122610110881943) (lf 1720444884563640382) (lf 119858310889516)))) (node (node (node (node (lf 1335443) (lf 9150638997438796218412) (lf 1335443) (lf 1335443)) (node (lf 401451) (lf 8486511200076538052698) (lf 401451) (lf 401451)) (lf 66526963769429) (lf 139654621692128)) (node (node (lf 14161207443) (lf 9150611980239078457396) (lf 14161207443) (lf 14161207443)) (node (lf 12416639129) (lf 1071933684510261260) (lf 12416639129) (lf 12416639129)) (lf 123710025179345) (lf 3359067)) (node (node (lf 981886983952629915) (lf 8855473085556978401338) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 954875284410613892) (lf 7969876233336327274528) (lf 954875284410613892) (lf 954875284410613892)) (lf 66528037642343) (lf 8412526029114077249560)) (node (node (lf 15369412773) (lf 139654620758136) (lf 15369412773) (lf 15369412773)) (lf 132505178579089) (lf 811059) (lf 102265050841116))) (node (node (node (lf 11074117765) (lf 116560312827956) (lf 11074117765) (lf 11074117765)) (node (lf 1466419) (lf 9372063005305799114848) (lf 1466419) (lf 1466419)) (lf 1117015867454554264) (lf 3162391)) (node (node (lf 100615582834835) (lf 123157516910646) (lf 100615582834835) (lf 100615582834835)) (node (lf 104466155454634) (lf 738678302235164692) (lf 104466155454634) (lf 104466155454634)) (lf 15369789603) (lf 3506533)) (node (node (lf 10805829787) (lf 123158993305676) (lf 10805829787) (lf 10805829787)) (node (lf 58829979623499) (lf 7969876236634862157862) (lf 58829979623499) (lf 58829979623499)) (lf 131407411962059) (lf 128653061865496)) (node (node (lf 12416508069) (lf 136353804124246) (lf 12416508069) (lf 12416508069)) (lf 14430134467) (lf 8523800663) (lf 139648446742556))) (node (node (node (lf 112709673787525) (lf 136351522422836) (lf 112709673787525) (lf 112709673787525)) (node (lf 101716973740197) (lf 7674521149379438624776) (lf 101716973740197) (lf 101716973740197)) (lf 53332690034775) (lf 3359031)) (node (node (lf 48929945346069) (lf 9371909859828724056118) (lf 48929945346069) (lf 48929945346069)) (node (lf 140200551866551) (lf 999917870841004052) (lf 140200551866551) (lf 140200551866551)) (lf 128108474179749) (lf 3252619)) (node (node (lf 123705863954589) (lf 125358687682646) (lf 123705863954589) (lf 123705863954589)) (node (lf 1679437) (lf 972888582535184458) (lf 1679437) (lf 1679437)) (lf 132507192090855) (lf 8634031073187070640152)) (node (node (lf 15637815433) (lf 136354743648356) (lf 15637815433) (lf 15637815433)) (lf 14497259716) (lf 1693419988264484952) (lf 8412526040109193527340))) (node (node (node (lf 10805715085) (lf 9371909858729212428340) (lf 10805715085) (lf 10805715085)) (node (lf 101717107859607) (lf 675616911396077580) (lf 101717107859607) (lf 101717107859607)) (lf 140202699612319) (lf 3375437)) (node (node (lf 972878685320454294) (lf 116560715481146) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 14161600707) (lf 8560262110191096102934) (lf 14161600707) (lf 14161600707)) (lf 131407143526599) (lf 3506559)) (node (node (lf 15235080355) (lf 131956428636256) (lf 15235080355) (lf 15235080355)) (node (lf 14027448519) (lf 8191327254005001420868) (lf 14027448519) (lf 14027448519)) (lf 62129454063665) (lf 7822194192156302082076)) (node (node (lf 128654404575394) (lf 9371927890719907987540) (lf 128654404575394) (lf 128654404575394)) (lf 122609976533143) (lf 17114783967) (lf 128654404042796)))) (node (node (node (node (lf 1089541) (lf 8043600170231632674868) (lf 1089541) (lf 1089541)) (node (lf 352295) (lf 9371972930014716657754) (lf 352295) (lf 352295)) (lf 123709622509781) (lf 3514795)) (node (node (lf 29139004497941) (lf 8855491096656953032756) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622837) (lf 891813890684928012) (lf 16711622837) (lf 16711622837)) (lf 15101272273) (lf 3490139)) (node (node (lf 18143888236565) (lf 1736788) (lf 18143888236565) (lf 18143888236565)) (node (lf 1630279) (lf 8560226086891635212320) (lf 1630279) (lf 1630279)) (lf 15638257893) (lf 9150395792063801491480)) (node (node (lf 125905692565637) (lf 117661971955796) (lf 125905692565637) (lf 125905692565637)) (lf 1080987069898670224) (lf 2023635) (lf 8633913981795782049820))) (node (node (node (lf 145137145552900) (lf 125356405981236) (lf 145137145552900) (lf 145137145552900)) (node (lf 12550840499) (lf 9150666050922397696102) (lf 12550840499) (lf 12550840499)) (lf 1558297154224275482) (lf 3195163)) (node (node (lf 100615985488019) (lf 131953610063926) (lf 100615985488019) (lf 100615985488019)) (node (lf 855786745484361882) (lf 972865486348091412) (lf 855786745484361882) (lf 855786745484361882)) (lf 15772442819) (lf 3441003)) (node (node (lf 10671579287) (lf 139651667968076) (lf 10671579287) (lf 10671579287)) (node (lf 129206509478091) (lf 8560172049193664806954) (lf 129206509478091) (lf 129206509478091)) (lf 130857656139978) (lf 112160387203096)) (node (node (lf 11879637129) (lf 126458467762266) (lf 11879637129) (lf 11879637129)) (lf 8043744303020015894674) (lf 7986667575) (lf 136349911810076))) (node (node (node (lf 95118293049477) (lf 8043735278220454035508) (lf 95118293049477) (lf 95118293049477)) (node (lf 12148162724) (lf 7674566185375712411656) (lf 12148162724) (lf 12148162724)) (lf 1576312652513886294) (lf 3277117)) (node (node (lf 18143619751945) (lf 1523770) (lf 18143619751945) (lf 18143619751945)) (node (lf 139650796044470) (lf 7969714098252183502870) (lf 139650796044470) (lf 139650796044470)) (lf 125909249589412) (lf 3449251)) (node (node (lf 725166411895472272) (lf 136353804124246) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 44535388872717) (lf 999917876880851032) (lf 44535388872717) (lf 44535388872717)) (lf 140203773485287) (lf 8043744270026546003992)) (node (node (lf 1044931881714614408) (lf 136354877866086) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 48934106488855) (lf 16712130793) (lf 100067101294636))) (node (node (node (lf 11879456905) (lf 8634058110177997701172) (lf 11879456905) (lf 11879456905)) (node (lf 105015642742935) (lf 747674506507747340) (lf 105015642742935) (lf 105015642742935)) (lf 9371954918371161194654) (lf 3490125)) (node (node (lf 1270064574820999186) (lf 125356808634426) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 8338874188302428700867) (lf 8560172040397571784730) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 135805726941351) (lf 85772107743256)) (node (node (lf 1351717) (lf 128658162139236) (lf 1351717) (lf 1351717)) (node (lf 14966972619) (lf 8781695128555888640080) (lf 14966972619) (lf 14966972619)) (lf 16175194345) (lf 98966515908636)) (node (node (lf 3288703019) (lf 8486484176279750525014) (lf 3288703019) (lf 3288703019)) (lf 8191327264458147414166) (lf 17114587327) (lf 112161729380396))))) (node (node (node (node (node (lf 548869) (lf 128654404042796) (lf 548869) (lf 548869)) (node (lf 97318390292621) (lf 8855446079352376918102) (lf 97318390292621) (lf 97318390292621)) (lf 1777753) (lf 1148553160883421374)) (node (node (lf 7674638256168252833928) (lf 8486511179185817124916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 9076653869361651925142) (lf 882782497342128140) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 53332690018385) (lf 3391829)) (node (node (lf 102814874558611) (lf 139650460008506) (lf 102814874558611) (lf 102814874558611)) (node (lf 125907840311491) (lf 7969786161343779700768) (lf 125907840311491) (lf 125907840311491)) (lf 8781695141208057757862) (lf 9150287705672744402968)) (node (node (lf 99517413499043) (lf 136354877866086) (lf 99517413499043) (lf 99517413499043)) (lf 8781650092566125297862) (lf 16175145169) (lf 8412526031313100505116))) (node (node (node (lf 1409392645) (lf 102266661453876) (lf 1409392645) (lf 1409392645)) (node (lf 909375) (lf 9372063002007264231514) (lf 909375) (lf 909375)) (lf 123709622493337) (lf 3227913)) (node (node (lf 83418980732527781374738436) (lf 102266795671606) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3959775259) (lf 8560172032700990390284) (lf 3959775259) (lf 3959775259)) (lf 1859683) (lf 3440993)) (node (node (lf 2214830101) (lf 1884262) (lf 2214830101) (lf 2214830101)) (node (lf 127008023044291) (lf 8560145024297365651492) (lf 127008023044291) (lf 127008023044291)) (lf 1117024664621465828) (lf 102264782405656)) (node (node (lf 1324114369164140578) (lf 131955623329876) (lf 1324114369164140578) (lf 1324114369164140578)) (lf 6107619411) (lf 135255098540210) (lf 119857237147676))) (node (node (node (lf 10268778629) (lf 139650057355316) (lf 10268778629) (lf 10268778629)) (node (lf 12282388627) (lf 630578715964833800) (lf 12282388627) (lf 12282388627)) (lf 122610245001371) (lf 3277089)) (node (node (lf 963857191877664914) (lf 119858981978166) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 434205) (lf 114361557975060) (lf 434205) (lf 434205)) (lf 57731139018789) (lf 3408241)) (node (node (lf 14966841503) (lf 126458065109076) (lf 14966841503) (lf 14966841503)) (node (lf 129207314800843) (lf 8781623053369664536624) (lf 129207314800843) (lf 129207314800843)) (lf 62129856929895) (lf 128653061865496)) (node (node (lf 12416589989) (lf 128657893703776) (lf 12416589989) (lf 12416589989)) (lf 1531272257522515988) (lf 17114783959) (lf 9150539909450900865052))) (node (node (node (lf 918820095555379332) (lf 8855392017465150701620) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11437512784544503578646) (lf 936849886690279432) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 123710025162959) (lf 3211591)) (node (node (lf 119307817394327) (lf 125356808634426) (lf 119307817394327) (lf 119307817394327)) (node (lf 5033730115) (lf 972878684648833046) (lf 5033730115) (lf 5033730115)) (lf 57731273252903) (lf 3219847)) (node (node (lf 2617548835) (lf 128657491050586) (lf 2617548835) (lf 2617548835)) (node (lf 112713566560397) (lf 1071984267011932264) (lf 112713566560397) (lf 112713566560397)) (lf 1080995317913796814) (lf 9371927857734559154200)) (node (node (lf 7181017131) (lf 139654083887216) (lf 7181017131) (lf 7181017131)) (lf 119311441748167) (lf 2089087) (lf 112161729380396)))) (node (node (node (node (lf 1204357) (lf 8412679162496524402732) (lf 1204357) (lf 1204357)) (node (lf 96768634470540) (lf 9372026971011221946454) (lf 96768634470540) (lf 96768634470540)) (lf 66526963769431) (lf 2040049)) (node (node (lf 1812127763) (lf 9371954894725486215220) (lf 1812127763) (lf 1812127763)) (node (lf 12416639157) (lf 972854491231715340) (lf 12416639157) (lf 12416639157)) (lf 1585320401457315920) (lf 3359063)) (node (node (lf 120409073868947) (lf 8855392020763685584954) (lf 120409073868947) (lf 120409073868947)) (node (lf 125907840311429) (lf 1044936279357980704) (lf 125907840311429) (lf 125907840311429)) (lf 1908841) (lf 7822194189957278826520)) (node (node (lf 11611185285) (lf 139653681234026) (lf 11611185285) (lf 11611185285)) (lf 184725470445649) (lf 974947) (lf 9150395794262824747036))) (node (node (node (lf 9463472261) (lf 8633913994989921583156) (lf 9463472261) (lf 9463472261)) (node (lf 132503030833297) (lf 9371981940512506298464) (lf 132503030833297) (lf 132503030833297)) (lf 9150593986187843240088) (lf 3195149)) (node (node (lf 1252047977019793426) (lf 116560447045686) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 105015911276699) (lf 972859988789870612) (lf 105015911276699) (lf 105015911276699)) (lf 15504023779) (lf 3391845)) (node (node (lf 87971467575436) (lf 2080894) (lf 87971467575436) (lf 87971467575436)) (node (lf 126458200121538) (lf 1044936279760633894) (lf 126458200121538) (lf 126458200121538)) (lf 1630363545429098538) (lf 117657945423896)) (node (node (lf 127005875298467) (lf 123159664394326) (lf 127005875298467) (lf 127005875298467)) (lf 14295916739) (lf 8121147479) (lf 128653330300956))) (node (node (node (lf 1207006483456303108) (lf 126455917625396) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 1482805) (lf 972852292208459784) (lf 1482805) (lf 1482805)) (lf 122060489179290) (lf 3309863)) (node (node (lf 1253401) (lf 136351656640566) (lf 1253401) (lf 1253401)) (node (lf 69823216705591) (lf 936859778536783892) (lf 69823216705591) (lf 69823216705591)) (lf 1603338648727093284) (lf 3391859)) (node (node (lf 1297089471455658008) (lf 139652204838996) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 1053962173398221003) (lf 999906881764573252) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 8523751535) (lf 9150503878454858579992)) (node (node (lf 15637717129) (lf 126459138850916) (lf 15637717129) (lf 15637717129)) (lf 118761551708356) (lf 16577650871) (lf 98967589650476))) (node (node (node (lf 1695903) (lf 8486466143189543338036) (lf 1695903) (lf 1695903)) (node (lf 105015777091751) (lf 7969849198544423469064) (lf 105015777091751) (lf 105015777091751)) (lf 140202699612375) (lf 3342663)) (node (node (lf 119309428007049) (lf 136351925076026) (lf 119309428007049) (lf 119309428007049)) (node (lf 14161584323) (lf 7969876227838769135638) (lf 14161584323) (lf 14161584323)) (lf 128108608643239) (lf 3408255)) (node (node (lf 15235063971) (lf 125359358771296) (lf 15235063971) (lf 15235063971)) (node (lf 112713499443340) (lf 7969930296323065118788) (lf 112713499443340) (lf 112713499443340)) (lf 1974385) (lf 9150666008041444212760)) (node (node (lf 129205167038635) (lf 9150548947436481200212) (lf 129205167038635) (lf 129205167038635)) (lf 119311441649815) (lf 1720444884563509310) (lf 123156845821996)))) (node (node (node (node (lf 1597587) (lf 100067638165556) (lf 1597587) (lf 1597587)) (node (lf 401447) (lf 8855446081551400173658) (lf 401447) (lf 401447)) (lf 53332287332377) (lf 3227907)) (node (node (lf 12013756563) (lf 9371972909123995729972) (lf 12013756563) (lf 12013756563)) (node (lf 16711622839) (lf 828747003226963980) (lf 16711622839) (lf 16711622839)) (lf 15101321433) (lf 3391835)) (node (node (lf 981886983818403986) (lf 9371981919621785370682) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1026932878448541828) (lf 8191237162221244547104) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 66528037642341) (lf 8486313005409049673752)) (node (node (lf 15369281669) (lf 125358016593996) (lf 15369281669) (lf 15369281669)) (lf 1080987069898670284) (lf 679987) (lf 7822257242551085383708))) (node (node (node (lf 13221601413) (lf 117659824472116) (lf 13221601413) (lf 13221601413)) (node (lf 3691421747) (lf 9372026978707803340900) (lf 3691421747) (lf 3691421747)) (lf 1794139) (lf 3227927)) (node (node (lf 118207768879251) (lf 125356540198966) (lf 118207768879251) (lf 118207768879251)) (node (lf 104466155454618) (lf 747685501624123412) (lf 104466155454618) (lf 104466155454618)) (lf 15772475619) (lf 3457383)) (node (node (lf 10805829783) (lf 125358016593996) (lf 10805829783) (lf 10805829783)) (node (lf 1486246156249423938) (lf 8781623047872106397734) (lf 1486246156249423938) (lf 1486246156249423938)) (lf 131407411962027) (lf 131951596797976)) (node (node (lf 11208532105) (lf 139652339056726) (lf 11208532105) (lf 11208532105)) (lf 14430134419) (lf 8523800631) (lf 116558702215196))) (node (node (node (lf 95118293082253) (lf 139650057355316) (lf 95118293082253) (lf 95118293082253)) (node (lf 101167217918116) (lf 7969669054559328321544) (lf 101167217918116) (lf 101167217918116)) (lf 69825498701915) (lf 3424567)) (node (node (lf 18143619768329) (lf 9371927874227233570870) (lf 18143619768329) (lf 18143619768329)) (node (lf 140200551866527) (lf 1044953867785797652) (lf 140200551866527) (lf 140200551866527)) (lf 127558718603460) (lf 3375481)) (node (node (lf 88521223381137) (lf 126458199326806) (lf 88521223381137) (lf 88521223381137)) (node (lf 44535388921925) (lf 999913478834339920) (lf 44535388921925) (lf 44535388921925)) (lf 132507192090831) (lf 8855392002071987912728)) (node (node (lf 15637880969) (lf 139653278580836) (lf 15637880969) (lf 15637880969)) (lf 1761367) (lf 206716307161192) (lf 8633886968994110799916))) (node (node (node (lf 11879456909) (lf 8265123228703135580212) (lf 11879456909) (lf 11879456909)) (node (lf 135802102669479) (lf 693631310173995020) (lf 135802102669479) (lf 135802102669479)) (lf 140202699579599) (lf 3391821)) (node (node (lf 972878684850667656) (lf 117660227125306) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 15235342531) (lf 828750302701420570) (lf 15235342531) (lf 15235342531)) (lf 131407143526567) (lf 6346382606463792283672)) (node (node (lf 12013887651) (lf 136354475212896) (lf 12013887651) (lf 12013887651)) (node (lf 14966989007) (lf 8560289157077627813956) (lf 14966989007) (lf 14966989007)) (lf 1657386792662138960) (lf 9150359765465805717532)) (node (node (lf 128655344107691) (lf 9150593983432754987092) (lf 128655344107691) (lf 128655344107691)) (lf 135804653068439) (lf 17114783935) (lf 131952938975276)))) (node (node (node (node (lf 872488965) (lf 8264961099116549947444) (lf 872488965) (lf 872488965)) (node (lf 516139) (lf 8634112174264247173210) (lf 516139) (lf 516139)) (lf 136903762043093) (lf 3547567)) (node (node (lf 46731190542357) (lf 9150639001836842729524) (lf 46731190542357) (lf 46731190542357)) (node (lf 136901614280857) (lf 972878683977744396) (lf 136901614280857) (lf 136901614280857)) (lf 123709622460577) (lf 3277151)) (node (node (lf 18143888236557) (lf 1753174) (lf 18143888236557) (lf 18143888236557)) (node (lf 179226167271490) (lf 8781587015776552484896) (lf 179226167271490) (lf 179226167271490)) (lf 16175145191) (lf 9371756720948718764056)) (node (node (lf 125906229436549) (lf 119860995244116) (lf 125906229436549) (lf 125906229436549)) (lf 1080987069898653840) (lf 2023603) (lf 1277980))) (node (node (node (lf 145137145552900) (lf 126455917625396) (lf 145137145552900) (lf 145137145552900)) (node (lf 12148170915) (lf 9372063008604333998182) (lf 12148170915) (lf 12148170915)) (lf 1558297154224209946) (lf 3244315)) (node (node (lf 118208171532435) (lf 136351656640566) (lf 118208171532435) (lf 118208171532435)) (node (lf 483381) (lf 999887084514967572) (lf 483381) (lf 483381)) (lf 15772442787) (lf 3457387)) (node (node (lf 12819095707) (lf 117661971955796) (lf 12819095707) (lf 12819095707)) (node (lf 120410282221763) (lf 972878686393663536) (lf 120410282221763) (lf 120410282221763)) (lf 130857656139946) (lf 116558433779736)) (node (node (lf 15637815463) (lf 131956025983066) (lf 15637815463) (lf 15637815463)) (lf 1744981) (lf 16712130791) (lf 8412670146501176623132))) (node (node (node (lf 112710479093893) (lf 8265096207105371308084) (lf 112710479093893) (lf 112710479093893)) (node (lf 12349513892) (lf 7969714090555602108424) (lf 12349513892) (lf 12349513892)) (lf 1576329145255452758) (lf 3350935)) (node (node (lf 48929945329673) (lf 112162668904506) (lf 48929945329673) (lf 48929945329673)) (node (lf 139650796044446) (lf 8560009908611962896406) (lf 139650796044446) (lf 139650796044446)) (lf 127558718357668) (lf 3473785)) (node (node (lf 1008894837821505688) (lf 139652339056726) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1495239061920104516) (lf 1044953873154637912) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 131407411994831) (lf 8265105198911463276568)) (node (node (lf 1044936279761125512) (lf 139653412798566) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 52232641372183) (lf 16712016089) (lf 8412535047308448284716))) (node (node (node (lf 14026940553) (lf 8855419039062914973748) (lf 14026940553) (lf 14026940553)) (node (lf 135802505322663) (lf 765688905285664780) (lf 135802505322663) (lf 135802505322663)) (lf 9371954918371161129118) (lf 3211601)) (node (node (lf 1270064576834265106) (lf 126456320278586) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1613893) (lf 7969741125347505913888) (lf 1613893) (lf 1613893)) (lf 131407143297191) (lf 8412417942723020161048)) (node (node (lf 10773348923200854310916) (lf 131956697071716) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16040714443) (lf 8560289168072744091736) (lf 16040714443) (lf 16040714443)) (lf 132507192074417) (lf 7527082315773431414812)) (node (node (lf 3020251173) (lf 8855419057754612645974) (lf 3020251173) (lf 3020251173)) (lf 9076798002144061571222) (lf 140204310388959) (lf 116559775957036))))) (node (node (node (node (node (lf 548883) (lf 131952938975276) (lf 548883) (lf 548883)) (node (lf 95119232770189) (lf 9150593984532266614870) (lf 95119232770189) (lf 95119232770189)) (lf 53332287348821) (lf 2089209)) (node (node (lf 1204243) (lf 8634085131775761973300) (lf 1204243) (lf 1204243)) (node (lf 9076626847213796245654) (lf 891789696731086860) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 53332690018337) (lf 3424597)) (node (node (lf 120407060603027) (lf 7822338323837052616762) (lf 120407060603027) (lf 120407060603027)) (node (lf 125908377182403) (lf 8781442900588476366880) (lf 125908377182403) (lf 125908377182403)) (lf 9076843046387410583718) (lf 9371648634557661675544)) (node (node (lf 125905692565667) (lf 139653412798566) (lf 125905692565667) (lf 125905692565667)) (lf 1712209) (lf 16175145137) (lf 8486313007608072929308))) (node (node (node (lf 4630618117) (lf 7822257255745224917044) (lf 4630618117) (lf 4630618117)) (node (lf 1450033) (lf 8855464099248444571744) (lf 1450033) (lf 1450033)) (lf 136903762026649) (lf 3260681)) (node (node (lf 1237015) (lf 102266795671606) (lf 1237015) (lf 1237015)) (node (lf 32439015923739) (lf 8560262104693537964044) (lf 32439015923739) (lf 32439015923739)) (lf 6913040483) (lf 3490145)) (node (node (lf 1946329101) (lf 1917034) (lf 1946329101) (lf 1946329101)) (node (lf 127008023109831) (lf 7969759143044550311974) (lf 127008023109831) (lf 127008023109831)) (lf 1925227) (lf 1245208)) (node (node (lf 12282290339) (lf 136353669906516) (lf 12282290339) (lf 12282290339)) (lf 5839151123) (lf 2023543) (lf 123155772080156))) (node (node (node (lf 83572548509828) (lf 116560312827956) (lf 83572548509828) (lf 83572548509828)) (node (lf 12550824099) (lf 720650709317615624) (lf 12550824099) (lf 12550824099)) (lf 120410684874907) (lf 3260709)) (node (node (lf 963870386017198226) (lf 125356540198966) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 368669) (lf 118759604551700) (lf 368669) (lf 368669)) (lf 1603338648727339076) (lf 3457393)) (node (node (lf 1318945) (lf 128657088397396) (lf 1318945) (lf 1318945)) (node (lf 129207314768067) (lf 972881985465417790) (lf 129207314768067) (lf 129207314768067)) (lf 69826572574827) (lf 131951596797976)) (node (node (lf 11879620745) (lf 131956428636256) (lf 11879620745) (lf 11879620745)) (lf 1531270608053633044) (lf 17114783927) (lf 9371900838335818137628))) (node (node (node (lf 918828891648401540) (lf 9150539922645040398388) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105015777091763) (lf 972878683709308936) (lf 105015777091763) (lf 105015777091763)) (lf 140202833862871) (lf 3227975)) (node (node (lf 119309428007063) (lf 126456320278586) (lf 119309428007063) (lf 119309428007063)) (node (lf 5033746499) (lf 999900282413105174) (lf 5033746499) (lf 5033746499)) (lf 61029808136231) (lf 3416479)) (node (node (lf 11208532131) (lf 131956025983066) (lf 11208532131) (lf 11208532131)) (node (lf 114912724033677) (lf 8560172060188781084734) (lf 114912724033677) (lf 114912724033677)) (lf 1144046262788374734) (lf 9371954879332323426328)) (node (node (lf 58827831877675) (lf 139654620758136) (lf 58827831877675) (lf 58827831877675)) (lf 119311441748119) (lf 69826438225983) (lf 116559775957036)))) (node (node (node (node (lf 1335429) (lf 9371909854331165917228) (lf 1335429) (lf 1335429)) (node (lf 95119165653132) (lf 9372062999808240975958) (lf 95119165653132) (lf 95119165653132)) (lf 53332287348761) (lf 2040033)) (node (node (lf 10403111059) (lf 8634103146174271488052) (lf 10403111059) (lf 10403111059)) (node (lf 101717107974297) (lf 999876089398591500) (lf 101717107974297) (lf 101717107974297)) (lf 1585320401457315872) (lf 3424599)) (node (node (lf 837756402579759250) (lf 8265123232001670463546) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 125908377182341) (lf 7969849211738563002400) (lf 125908377182341) (lf 125908377182341)) (lf 62129454243941) (lf 98966247473176)) (node (node (lf 15369347237) (lf 136355548954736) (lf 15369347237) (lf 15369347237)) (lf 132505178595533) (lf 974931) (lf 9371756723147742019612))) (node (node (node (lf 11074084997) (lf 1474612) (lf 11074084997) (lf 11074084997)) (node (lf 16174686353) (lf 9371999954911015813216) (lf 16174686353) (lf 16174686353)) (lf 1117012018962530456) (lf 3244301)) (node (node (lf 1252047979033067543) (lf 117659958689846) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 105015911211163) (lf 1044917583901540372) (lf 105015911211163) (lf 105015911211163)) (lf 15772459235) (lf 3424613)) (node (node (lf 10537353356) (lf 116561923440716) (lf 10537353356) (lf 10537353356)) (node (lf 1035945575865442498) (lf 7969849215037097885734) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 1630363545428901930) (lf 125354526933016)) (node (node (lf 126456052375714) (lf 126458199326806) (lf 126456052375714) (lf 126456052375714)) (lf 14295916691) (lf 8121147447) (lf 131951865233436))) (node (node (node (lf 1207006484530044932) (lf 128654940913716) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 3557072917) (lf 1044909887320129544) (lf 3557072917) (lf 3557072917)) (lf 120410617757850) (lf 3391797)) (node (node (lf 18143619768341) (lf 139650191573046) (lf 18143619768341) (lf 18143619768341)) (node (lf 8523341879) (lf 972891874627551252) (lf 8523341879) (lf 8523341879)) (lf 128108474425541) (lf 3424627)) (node (node (lf 158336117121048) (lf 119861129461846) (lf 158336117121048) (lf 158336117121048)) (node (lf 1053962173263995074) (lf 1044942878038360132) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 69826438324327) (lf 8412670144302153367576)) (node (node (lf 12416589961) (lf 128658162139236) (lf 12416589961) (lf 12416589961)) (lf 14497259730) (lf 9372063017957162926262) (lf 7822230229749414133804))) (node (node (node (lf 13825720464) (lf 8855401024664405458996) (lf 13825720464) (lf 13825720464)) (node (lf 105015777091735) (lf 7969876220142187741192) (lf 105015777091735) (lf 105015777091735)) (lf 122610245099679) (lf 3195211)) (node (node (lf 828750302635278472) (lf 139650460008506) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 15235326147) (lf 8560172038198548529174) (lf 15235326147) (lf 15235326147)) (lf 131407277777095) (lf 3441023)) (node (node (lf 11476983971) (lf 126458870415456) (lf 11476983971) (lf 11476983971)) (node (lf 114362968211596) (lf 8191291225207982391364) (lf 114362968211596) (lf 114362968211596)) (lf 62129856913489) (lf 6641602571436743295004)) (node (node (lf 129205167022243) (lf 9371909876321398472788) (lf 129205167022243) (lf 129205167022243)) (lf 135804250415255) (lf 1720444884026638398) (lf 125355869110316)))) (node (node (node (node (lf 1597603) (lf 7822239241346715402292) (lf 1597603) (lf 1597603)) (node (lf 516145) (lf 9150593986731289870426) (lf 516145) (lf 516145)) (lf 66526426865689) (lf 3318163)) (node (node (lf 14161240211) (lf 8855473082258443518004) (lf 14161240211) (lf 14161240211)) (node (lf 136901614297241) (lf 828750301761896460) (lf 136901614297241) (lf 136901614297241)) (lf 123710025179297) (lf 3440987)) (node (node (lf 981886983952621714) (lf 9372026955618059157562) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1026937276495052932) (lf 8560172043696106668064) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 132506789404901) (lf 8633886957998994522136)) (node (node (lf 99517413499013) (lf 131955086458956) (lf 99517413499013) (lf 99517413499013)) (lf 1008921229322190992) (lf 1666396739890462770) (lf 8264979100320919928860))) (node (node (node (lf 13221798021) (lf 119858847760436) (lf 13221798021) (lf 13221798021)) (node (lf 3959873587) (lf 9150639029324633423974) (lf 3959873587) (lf 3959873587)) (lf 52232909840411) (lf 3277079)) (node (node (lf 100615985504407) (lf 126456051843126) (lf 100615985504407) (lf 100615985504407)) (node (lf 104466155389082) (lf 101165807435796) (lf 104466155389082) (lf 104466155389082)) (lf 15504007363) (lf 3359083)) (node (node (lf 12819112095) (lf 126457528238156) (lf 12819112095) (lf 12819112095)) (node (lf 1486246157188948034) (lf 7969786166841337839658) (lf 1486246157188948034) (lf 1486246157188948034)) (lf 131407411765419) (lf 136349643374616)) (node (node (lf 15637733541) (lf 123159932829786) (lf 15637733541) (lf 15637733541)) (lf 14698569923) (lf 7986798679) (lf 126454307012636))) (node (node (node (lf 112710479126669) (lf 7822338320538517733428) (lf 112710479126669) (lf 112710479126669)) (node (lf 12349513906) (lf 8559964864919107715080) (lf 12349513906) (lf 12349513906)) (lf 69825498701911) (lf 3522871)) (node (node (lf 48930482233367) (lf 9371981917422762115126) (lf 48930482233367) (lf 48930482233367)) (node (lf 140200551833759) (lf 828750302432985110) (lf 140200551833759) (lf 140200551833759)) (lf 127558718603428) (lf 3408249)) (node (node (lf 123705863938201) (lf 128657222615126) (lf 123705863938201) (lf 123705863938201)) (node (lf 44535388921869) (lf 1044949475108126800) (lf 44535388921869) (lf 44535388921869)) (lf 140203907735783) (lf 9150539907251877609496)) (node (node (lf 828759099600830600) (lf 128658296356966) (lf 828759099600830600) (lf 828759099600830600)) (lf 52232775721031) (lf 206716307161176) (lf 8855247897879028072492))) (node (node (node (lf 14026940557) (lf 8412697181293080428596) (lf 14026940557) (lf 14026940557)) (node (lf 105015642841255) (lf 720652908340871180) (lf 105015642841255) (lf 105015642841255)) (lf 140202699579551) (lf 3440973)) (node (node (lf 972878685320454280) (lf 119859250413626) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 14161633475) (lf 972878684917268506) (lf 14161633475) (lf 14161633475)) (lf 127008828350631) (lf 6862891440528599253016)) (node (node (lf 15235113123) (lf 139653010145376) (lf 15235113123) (lf 15235113123)) (node (lf 16040730831) (lf 8560262138778398425162) (lf 16040730831) (lf 16040730831)) (lf 1657386792662138928) (lf 6715425576528734748700)) (node (node (lf 128655344099490) (lf 9371954912317672259668) (lf 128655344099490) (lf 128655344099490)) (lf 135804116066455) (lf 17114718431) (lf 136350985551916)))) (node (node (node (node (lf 1409359877) (lf 8412535051706494795828) (lf 1409359877) (lf 1409359877)) (node (lf 909355) (lf 9371981937213971415130) (lf 909355) (lf 909355)) (lf 119311441764505) (lf 3383707)) (node (node (lf 46732801155093) (lf 9371999930721760002100) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622809) (lf 999900281742016524) (lf 16711622809) (lf 16711622809)) (lf 15101272225) (lf 3318163)) (node (node (lf 2214830107) (lf 1785946) (lf 2214830107) (lf 2214830107)) (node (lf 179227241013314) (lf 8560262115688654241824) (lf 179227241013314) (lf 179227241013314)) (lf 16712016103) (lf 100065759117336)) (node (node (lf 8412526040113556504708) (lf 123159530176596) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1728595) (lf 1859795) (lf 112160655638556))) (node (node (node (lf 17716813828) (lf 128654940913716) (lf 17716813828) (lf 17716813828)) (node (lf 12148170899) (lf 9150666053121420951658) (lf 12148170899) (lf 12148170899)) (lf 1558295504352788506) (lf 3277083)) (node (node (lf 118209782145171) (lf 139650191573046) (lf 118209782145171) (lf 118209782145171)) (node (lf 483373) (lf 1044923081459761172) (lf 483373) (lf 483373)) (lf 8634112179769926238370) (lf 3506539)) (node (node (lf 14966579355) (lf 119860995244116) (lf 14966579355) (lf 14966579355)) (node (lf 129206375243971) (lf 7969849220534656024624) (lf 129206375243971) (lf 129206375243971)) (lf 130857655943338) (lf 117657945423896)) (node (node (lf 12416508041) (lf 136354072559706) (lf 12416508041) (lf 12416508041)) (lf 46734814781461) (lf 16712130775) (lf 8486457122796149047324))) (node (node (node (lf 112711552835717) (lf 8412670159695316156468) (lf 112711552835717) (lf 112711552835717)) (node (lf 1499191) (lf 8560009900915381501960) (lf 1499191) (lf 1499191)) (lf 1576329145188302934) (lf 3195205)) (node (node (lf 48930482233353) (lf 116560715481146) (lf 48930482233353) (lf 48930482233353)) (node (lf 139650796011678) (lf 8560036930209727168534) (lf 139650796011678) (lf 139650796011678)) (lf 1892455) (lf 3506553)) (node (node (lf 1008894837821505680) (lf 123159932829786) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1495237412451287052) (lf 1071975470918910040) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 140203773485263) (lf 9371909843336049639448)) (node (node (lf 1044936280432230536) (lf 131957099724906) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 103367511432038939215151174) (lf 16712016057) (lf 102266124582956))) (node (node (node (lf 11879587985) (lf 9150566944242804670516) (lf 11879587985) (lf 11879587985)) (node (lf 135801968320663) (lf 792710503452540940) (lf 135801968320663) (lf 135801968320663)) (lf 9371954918370892693662) (lf 3244369)) (node (node (lf 87421711769747) (lf 128655343566906) (lf 87421711769747) (lf 87421711769747)) (node (lf 55531042086981) (lf 828755800662294560) (lf 55531042086981) (lf 55531042086981)) (lf 135805189808295) (lf 8486204919017992585240)) (node (node (lf 11611185315) (lf 136354743648356) (lf 11611185315) (lf 11611185315)) (node (lf 14966972615) (lf 8781695132953935151192) (lf 14966972615) (lf 14966972615)) (lf 16175194321) (lf 7822230220953321111580)) (node (node (lf 3288703013) (lf 9150566962934502342742) (lf 3288703013) (lf 3288703013)) (lf 9076770979996205891734) (lf 140204310388927) (lf 119858310889516))))))
set_option maxRecDepth 524288 in
private def p24487 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf3a65fc30909b532f62e680b9050932ee0f682b88a5f151c2974cb9895e14ea65bc341089132d62e680b9083e0ff2659c109089532c62598018995f115421e4cad8dae175a655c18b04b532a625984b1003112361c3848c994f104c1e182fd194b04c41b78147070e1242651c3ab089105660ac815300dd32860c98254993f07b429e4c9d895e135a64dc1ed0565326611d82b2992f14c42e98c958db21aea649c601056932463a98c8f8d2e323636c85d6991712a42984c89874610fa643c5c50c093216039806e990700d4032462d8c5a1992640c2e718ff0c7c61acc35007d31f61ee8323177e02c263dc4b50a7531e6011831f18ef30d401e4c7588d631ce1d8844898e304ec047810e98df110c5c74c6d80d615a425a8566809f0ec42308448804f009c1ad804e98d7043c08980970891311e25e8c4689f313cc27c85a498d312fc2d242f585ea0bcc2d24c678d9e0c4a632c23904a9318e0a180c298c312bc26a4c5f85ba317616f82410571316e0a28bb898b301ec0234c578ad2159c25a854098ab0b8c18e4c538aaa01ba628c6cf062d31361c18c4c989f12bc2a0462f8c6218ba626c6030ad1312e31080409893113c2404635802e0c520a6c48707b2053431a80ac98330f740584bbd8c0612025c4c16b033d11ee1c0847a805f00bc02346eb870201ba373c60305bd1b96009809104ae067a36dc63317791b4e17483148da301dc1b380668077046c06d801f00751b3e17782ed0b491b2e01e8c0317791b262fc82de8d8302041cb42898512031235ec0d517790a262e6828285030a042ce828887f70fec1fe46b7970224aa1aec38906b91ad65c487ae8d5f1b6c367468f8db61a3a32ac6db0ca91aa636d86ae8ceb1b9c33a400b8da6002a318c6d30c611a9e35486a68d371aa434d468b8d521a2a33dc6a90cf51ac636486bc8d431b2435a46798d9219e234fc6c90d61185637586148d3b1bac35b465d8cba1a82340c65d0d01192634f864885931b04164465f8d821a72322c6c10c89196e372865e8b2f1b442cb46158d96165a164c65b0591002e30a800a977b0234055464385e22ef2074c03101d1052e321814a8077306401d4c0b8916302a623c4bb00312ff60168bfc988b02041cd4c4388fa11fc620c3b1089d18963698625007d202e22b880a8ce319743384c3f802a003418b4c3d8166026203ec03100f930ee15f87929873020c1b9806e986f125c1ff4c358cc61882619c63b0cc930c61498282985f020c037466f8dca19ba116c22d00dd30b601e8005063930ae13d82e098170104605814e9853120c1c64c27803a013a612c2e7063d308e06a80ac8d9b1b9c366859698430ba41944c1f804200ea60ec0230079306e244838c8cc31b4c330466d8cba19b260ccc0b0295244e025803d0f83244c3174753874a114c21d4717857a23a232cc6e70cb118d631a86428e031c0438b8863013a1e22380c7010136027c3e047018ea602843804bfb8746105c5fd461b8c361a2a60bc39d091d30562d485d48d2b1b9c34a46d98db61b62348c6910d521bca342c6e70d09304e2d984570bd930462888ba48dd31bac3748bee981f0ddc0374c0d828209bc0614c0b8c86244e3698624912f244c15e8896893b020424e81609813007c01d462d8dca18b2326c5970c9a1aaa333c6d30ccd0c8e17383dd06451b8e1b8806e8c6b1b4c31a46338dc618ca31fc6c10c7d192e371864a8c771b9431d4c0782d207da331c6e30cc530160a680fb08a602b2601c6330dc618825cdcb9b0daa193637586ca8c2f185c3264c018dda1ae637386b897ff023c08b46c78de215dc30cc6190d8d2ff60388046972f16a42f58b95972a174a32bc3fd07fe0dfc23d461d8b522e5a0b9c61d0cad05c60b881730b492fee1e28bf98d16175c30dc61b0dbd2fde5f2861f8c3e1ba25fac149091d2fce05c828697e3015c1b74bef8b5217b2327c6e70c9d187e30f86d50bad2fb611c825697d7051416e4be98b52175a5f3c3a9083a0f3a5f2c5b50bd9194e3758652853b08ec14e825697c705540954be18752107c1e74bdf85322f7611d825697b702a413246cf8d9e165a343c6db0d0d2f6634186938dd61a4a5ebc6930dd61b525eac5970d2e1b6c367468d8dd61a325e9c2b5056e091c0f94bd197a21692328c6db0ca12f460098015097d2f3e2dd840f01520f825e6c34106d12f2e2e986a5891a0e7636c86db0d490e561ca806b07392f261d083c2978f003400a8312978b0ae45e1c16903e52ec61788bb097830de41788350977f19a431bc6c10c6d05b611d825482d705ac0b685a487f717241fd837906552ef61bc832897770dec1a84bb9870601ba5dbc5990b3e0ff20b1c5bd0bc503a603c80e9008d05760b1806902b92ed61ba839a976701fc1184bb186f20d22200c4010b360fea5d6c2eb17592ebe1b9847b85d20caa23cc47b00da11e203ec07d008d2eb61b0837106912eae0ce818900312ea62d784190bad2e9e0b781f0974b17542648ba38dae1ab637386ac9743168c2cd829303560a1a5cfc333087d2e7627e8b84973712a42cb4b998b52141c285850d0a862e5e2ea85eb172b1b545c9c6eb0dd12e462d684110bad2e3e04b8110971b16bc2eb4b8b8f5e0b044754b89858e1fd25c3c3ad075e00625c2c16f035d2e0e22983a508712e0648e840d1241) (q (ReplayFast.packedGroup 6 0x26ca567c4070e7d2af620a8dec8def0af437b482981060634108482786de1e5e01b879584520842242c339067a017c02c84848f071e0c16282bd0f2d1e0e41482c10f051dfe3bf82bd058a1e523bfc77f0582209a55ccabb159e12245694485957212123cdc2c5057a1e6a55cc48b0f27042c037448b858a0af43c94487858a1eb2242ce1d021a2b421e0c405090e12142458b1307822af2243cab916de121c5884e1d803207a45684e1b8826101c438482d8826214a3c4c82d05821e2270cc843107e20ec4228d7b095232542984ad18ef20b044114ab987822b442438ab89c2f04cc0af4bf78b6a2fda6f1c37d1bc536362888d8c8caf107c32b4d038a8e340a698c5111a6134fe09c8d3e9bc304fc6f04c2b828230aa708c50f19fd1b9e0a286e6888704fc2214c6f827e31ba6a7cd4f1c22019a70ac033033d384e1a6834b07560bac1e84e11801e07ca707c109089938360848e0b8896168c15c4d4f80d607cc00b834a97f316b45fc8d4e9c131b642ea4e07821237a2702c2410505353e04f8d4e9c07323c5c14e01992a175a001c003034937fe2d085069bfb168c1434dfb84760ad26fcc37d0a6e15926fbc383028a180c23e4df5857a1c3a6f9c8df05821e826f8c2c10f4537be17f8d228fb30b1416387d89bdb294c53345b78b6e16b42d98a3c9bd7275c4ee854513c1275e2a5854713ad34be15c82031789276e287851513b5274e4e98d2f1399244e00e89128887025c2214de98756112a6f3c5a50d9e379625c8018972b16a45ca85e889df13bc6cd4de38a6e2dca180c16f03e500ae01584c5060137861bd844508f9377e0478c0c9bbb12ec19f853a9bb7376c4a0840912e9376e203840d129537660b381ae9baf07b41054dd5806a018a4fac40b081e10444fa4dd38062011a6c6c5ab094e36342ea4db79b6e17526e8c12900c9373e1d183c29b9b187c2f4402583a200926e5c3bb0b4937261ee80ac804b071426b4009804a00226e3c4d51b8b167c1e84dc387520f426e0c4ad09a936fe36e85d89b7b16b42eb461b8c360f0a32bc5cd0cad36ee12f82de9b3b0b2c0848d9c9b73174c6dbc6150da936d625684d68a13167c2cc83fe8a0b14242cc85048013048c0044ccd9b1a176263fc3a9199918be2d485e8814b0d0429d404d80c20dba004c04d0c5e0292001c009000631fa6d9c6030515196e180865b0c4536c625384c69b5f027c1e44c7985c631e206bca6701ae29426d6c0cf14a1294e52980d501b62aa2529cab701a22b5a525ca53019e292a6d5ca6915ce03445644da9821204aa555c0d501b62aaa66fccdf04a9369e25685069b4b027c67e4c2d8c4e19a46164da38a6e14e42804da18b3e168c0bc4d9f83ee367612082b48c4b0e2c312867e9b370e041954d9980da01ac07281609b2f157425a85009b2b0d946c9c2eb0691110e221811681fb10dc07e4d9180e604a40314d8f87661ef617c85a48e9f0ce463a471386fa14cc17c834a8dfb1c4c3a786fd013e1ef23a7c09b01421d3a389c7130f0a027442f4d8d8dae1ab42634d8b8b56174a6c4c3a91b0f17342d24d8587a60eb418a4d838952131a6c0c28f17d935fe1d8844919d6100a681c4551a0616442c78d7d8a5630042f44d0388aa340c6b54d7b8b52174a6bcc591077e132a6bbc34106d935d633d86b299c3135c26a803719c135ce2e683f89ae30cec1b54d6f8a8e12a4673852a9adb08fc12d4d6b88aa10e26b4c545095614aa6b3c061041935962128cdc9ac7089c2bb4d61831609726afc5c507f9165e2cb8d5d8d160f0a6adc6d717192ac62a185ea823b2adc558811d15013566166861c9aaf12a42644d55866610e26a9c4151aa30e8c1e24d4f8742102c1e24d4d866614c26a5c3ab089d05ce13281730ba91b862548515099105ce0b986e0984f115421d47c1803a00f43e08c269a931abc3774d47980602aa6a2c03500cd195e05c83a90cae0f326a1c17502ee16926a0c5a502ee0ae269fc49708fd34f6273832096e733c41a84b15890a1172589cb13090a122c58a4b1396e612245894d3b827a0abc0874d398b6217aa69bc07f1a2934d61018d3382d207c2698c51513b134be289851113a11ba637486d49a5b0e8c21d4d2b8a2a1334694cba30ba9349e1d88cb29a4b106c6604d238952132a690cc950a59347e2bb86190db931de63b831c9a3b02040398a8a9a3730d41904d1989fa06ba025c7c100950236044808d14e9345e04a81169a2b04dc0374d13806e0062688c4b70b961692687c06b0c06159a686c0590419342e09d808f019533ae1bc8cea9a1304f415782d89a0f0abc0f84d058a5a0b2c0f182b29a071a6c37986990d62151c295858d0bd12fde1668bf69a0301840984cff894e132267ec3a1080e0f1267cc3a119f133ee20384571826123c35386f299f3101c60983c50d0e1bba67bc29b04ad33d60c5825499e70a6412b4cf18762112a677c5470bd533b620e8cdc99d70bc41954ce98a1a339e26383198d521aea188c31100220c62672c07700cd338e01a836519c30bac1894cdf8b42136a66ec3ab079d336e34286ad098e16441e14cd987560f4266bc19904b533560cc8cd38476096a652c061194933460308ccf821204ba666c30907a1332e05c8cc98b9a100a663c5cd0509331635885309987167c26b84d5006e0bb41894cc18752) (ReplayFast.packedGroup 6 0x18244b289471d122f0430883a300c20cc442f88790b52397c743487980c228bc2098e77171a23642eb85d90b5614347458a3890bf18344c5485b891e051c6804821845608421c8c371072239c240bc1e9102e206e0308e7d009a0dc41a882f91579205e0f1833110f2205c427882110b621fc35c881d0d8a217c432886910ce145440d487f8a6212a444a852f1121216e43b887f10fa220434ec5150a5e206c34e86c290430cc4307885b106e207429884a911063934448481d80c20cc4451481b8a8e35bc2ba82fd070e013240bc87903c60cc43038821111639b440d860b103a217c4328867111a205a40ec061111e0e8c40e881f1cfe220a40ec4a90a621aec35f86d90d0e1a9c6538889103a14542d785d4911f01846448892903721dc43f887d1036223625485150b5e3824298488b80c20df46fc83510b860bdc17c812f05621692431c15100dd208643c860700c2223c43d8863113622741d18515111639b441085af0baa39dc737488b90f6226c03083310a860df41a882eb009a0e1c2ba8e850d8921e65e081e30c12227c74488330c221834030833110f20e8c445888d1ce6220c644c4a90a62228e35f869b1911223644a888d095214c435d86bf0d0e39d2445c8931146331444548798c1a0cc443b887f10ea220425484130a621aec36c8d7b171a1434288881b10f23a2e0d585049d130df41a882eb0afe013244fc87b113e218a743c5d70dae3a1634a8c8999123a0e07c812e8b0b018473e8061009a16141b884d51d030be41a84e7f882639dc5c64e6d85a639b273ec305061a39ee00c8e79820a04ba73bc6d70dbe1a1473ac6a7194d39ce1d18d6b0d2e1a5434386a3194d38b66b58455194b1a6c37985e8913f0cc43068611113a227c4438e2d082635ac17e86950d463292738c10100dd39be30588869b6f12ac2d58db69cdb171c3024e6b8d161aca734c5c30a15399e0bb816909ad39060fb801706a1216e42d8e4110c5399670d882e9ad316ac7008d689cc716a42098c8f991e35aa730ce4f1085209e41386ee9cbf104c4e24d8b8a26362a72ec59f0b320fe272dc54b0a262e5a72cc13b011e044272bce5304c916562ca83c49cab0bf426d4e53814e1002728c51b09a9393e16287b09c7f38fc4204e419c8221a2704ce090d75393643b8d03112933166628d6a9c971b5c2ec4e499c7a2112723c2cb01f20ad26e0c5191b81391635c8e438d8a15d2720c8651a062172243c487107d38fe16287ae9c7b0b143d94e3b8a8e153c4ec49e988aa115c4f447078142027c3834acf882a2b3a71cc40d133538de4b8898b128e263467d89649ad70e8c6b54e35906e20cc41c8843108a33ee1d18d6b0b5233ea719c019049238c61da85a497b30e8c5ec8c889c5f2e4c6094e2d90f6221c44e889f0746104c6b58bd997b20f0a501c459140521b62d485d3172e1b5c2a7869510da2e0c43c4e1d876a02fc66445858b0a0dba5ebc2c50f210f061e083a3171a2f5c6b54e1b858a1e7267dcbd70ba933162548cc50d31121667d84849bdb104c1e44cfb80c204bc19c833d020e040c0308cfb042208a40374cfb82d2325e0c6801895a3018409749df873a176230fc6e90bad1216242861e8af716cc2a1856b0af617a428386ef06361a3c1ef479b82d2136a30fc61f0916187c56847898f361e224ebc9d713bd21c628d84d68c3f112c1dc85a30b3e0e7c67881e9056a0b2c438861f0c22182c3078e1f067a121c00c8c07058a1ea43d987b10f5e1e8c28a84091737151c5cb461f83d2078c30f8b9b058a1eb419887a705961ecc3d787a3182630042974b9b867a181c1698e1f058a1ec43d387ad0f461e4400c84130b5a08d460385d717361ea230fc2cb0c12183470f82c50f621e9c3d987a30b52104c30f8c1290e3112c2d182b5059607a41dc859f19e20cf40f183311bda325c67d860f107e2114420852f0a8e1ac437885eb0b5216cc4384cfb867a325c1658cfa992f0cc430586071c3e20fc00c8c071072386c41d8843108220d425485150b5a325a6f6c44b0b460ad41658cf10c22182467dce1f19f32114638c8390ef220d467c812519f5301e18687938336136a242c4850f263892413c6d918291e4e0f4810d06720cf43c98019072201644134b138a9634e2588c13300dd1e5e11382108f070c341b746f79072161e16287a6890b161c3c181e9021a121419c833d0dee07a4086848506720cf41b787930f2e00622c3c4850b0d2af60c784da8b0f161c7124ab98dae35ea3bfcc951b15176e0c784dc86330c64264458783d204342c38339067a1dfc2ed839a9053104c495477f86720e4c3c946f78f26176e41480188b0f38743bf8e1d162231c41b78447067a2c4c71385991c2e161c55e85db1bda184c2e285c708522ae404f80a1180e03cc37b4c078542063c078821103a6135a55ec5990bb6184c2e28429031e084426b81d303a203bc55e87108b0f301c7168d350b0e135a716c21109a6162a603c581180e08422edc5990bb638ae0c784d69c531b5c2e94e279a8607da712c48b15a1388e0a4872e956f2b1455b848915912c4e58983169c3b07a4086836f067a3874710c30d003138761b78339067a387270fc833058a1e8270ec317006e1e543c94ded880a0fec5694b6f82de07da589c00f03ed2c4603481f70026043a569c413080e))) (q (ReplayFast.packedGroup 6 0x24ec1d180488cf308ac6b3404985fe0f0c344869f0cf21ac46f7835f191605ec02481e3041d3806162882e8e3b027438e4c1184660ae240fc111103e0ada449c3dd151d19ee22b85e8824f182409345b9894e16ac608457b846a16e430a41278cf6049c2bd88931cfa387a449c6110c1a0cc42bd8893128e1ed46938e0d03c6250c4a0894b129a24f464585a9081a3802658c4dd09ae0c346584893858a049c2bd88928b0f1ae455c457b9cfe049c33d857b1cfa161c6674e7f824e19ec2bd8e7d0b0e1de273ec3390212112c2cf85a3178a0ad426d8365025a353c68a4e7b848239d62e582869cdf0ec46b9457b8af6049c730c60d1c5f1fdc16188429c33027c37d457b8af6161c33d8339024e333c084844b0b460ad46a78d759a2a04aa6adc2c30fdd15ee2c3867b024e184441d8339066217443bc8845107204246938e0d0826112c41a81e3060238641cf859b0b3e115c28685110af6140c41e4d4f80ae04ba67cc22f00dd333e16187708eeb0b0c3ba467b824e19ec70685870ef20b0c70687708f7b0bdc3de4c718a2e38f428281b10b152ae6255854f0a5528e616187e691270b1c3e747818b96381233dc587024e353c3c0867a91070b0c3f947818586333c3b8467b999e1de22c3c127058a111e16387ca824f183433d8609024e220c22386110f4d111e3088447024f161c24181270efb08ac44941279106049c37b4447858a20e2093c883090e220c73085871472220c1988e0b088e049c16287a90f3e0bfc6ba4777898e2e8c6bd4127882622541988ab9024e1e143c7877d05fe1e043bb8b8d0dae1ab433a8def06be05ec024820e8f03090415982cb1cde33e43c08e2f0d05049e55c8413112a0cc4422883b10620bfc6388815024e356a6bac22b041608340bd80491bde35d41af4e739bde08ac0bd820a98e3090415982cb18e239be2e583f9080602e42194ab98826211441d8831107a0bfc2888cdb1571397e17c852119c1161e30685870cf7220c70f45878b0e220c24345878cf6161c4174e4d85f20bac43fc52109a9161e30881e903c6220c1988e351c9a0b143d887ab095616ac43f85869c9b12b428b84d709aa066c720c2eb003138f6256851709ad38d61dc810d0895388e1b8834a824f19d4342812697ab012410846bf85fe363233dc8831c3e2f540f18a3911060cc424382c50f521e7c64582ff0d761afc354867b1bde0d7c0bd804910412f563068bd499f31df43c08c5d85fe2f225eac611066228e444181e31086387c418883b10721de441f82ff1916104c35d86bf0d0e19ec093c3c9024e0d7a44dc2411a21225617883790695220e084844b1c160ee417b81e90032016c09743c1878228e4441806d06a20be443b488387220f042c4888306fa148446c4893831e082a43bc2eb1579207e0888c5c8783184470f8a390c12183419883c11c6a161a1e0ca391c4601b41a882f70c120e445e083c1059604f40a082b90b3a100c67c43c18c1201b41a882eb0c1a0cc415982b70466090444d8589107e20e41e084a9108620dc42285a907462f546b543c190ee224c44a83c1103d388e1c88e23056e0ae4120860905bd388e3068a390222182470f801506a20df41c783311c46161c198801506a20e3c1be8e231c6b0b1471e87b11cc61e92711c22b0b16143471a4d0d85723316159813d02212b46115820c8b130d8c2c4820c94730e4419e83391c16042c086822d0416083402f817f0031220e1168d0d00dd20761c8888313f22074414811715a228e2653c717107d32262e285a4947328e41c84bfb86e20e6a51cce2513f3220c73289f903d201845178a3585d639ea517cb8707a128a628a8850944f2e1c1e749f980220c2c02f89c386a20dc41b7495f8a1a2366115858a9147388c3d4489f80220c2c02f8351071e0dba1cec48f073a174a44dc13302be0444035801506a1222e22b89f891070eac19e83390896220c030810702061214445801891232234417488f8b523232441c3ab0896220c712488d857a236a445c169042201bc03f8d0091070cf408681e90756216e00c848586160f421c8c4851cca01841c8881d1052045c0974829802607da40ec06d1c81206e09e82dc902f0e8c3b4c0610d3b104c73b85d88723399424288291236216c493881703c6222c40d806106621a7440e8c8b072214bc4c043918662322c4c888830b5222247438769080a055c1c8469d92ce25ac34e89609117216c493806103c60cc4305881b1116207464585310b1a3a1c20989c29117259c44586bb0db225844af851508261762445cc8b12c1220e5138e73146921fe209887e90b7249c198885b110625244a5893f129a183c68189409107216c303894a90b7206c49381e30662220c48f881d10b614bc645897c9107078c198860712d2207429884a912fd21e611a825090bf055c6804391825a0e44251481b83d2206a414c4851cca07a40f183310b0a182442f88791052220c445894300c2078c25485310d7e1a6c4468611128122367418cae91170184198881d1ce6322c30889c29113027c5fd4883929a0cc440e885b8a6212a44c048298c1a264c4a58331103a322c306833110521844514482988aa35ac34a86a31052216a43cc1e90b0a21e44b5893f0b5218440f1833112be258420984a910ff380429848798c1a25a242fc4851cca) (q (ReplayFast.packedGroup 6 0x20ca3c1c05d0f053ace2a7852c9d6310544e4461b8c361762416c84b105a211a757c05d025d3ab61ba833906d13aae1bd847e9c730d441b54ad39d562b4c71c89a693eb091c15949ed9d562b4c39f875713ea27b2755c99f139210244d64bf181022fc2754cb2904422d1a46bc5a90b5e16ac46b4ea7818a0a02752c4b30306136a751cbe31a8a04ba750ce9b1d3f08ec74ec19304b53a6e4af882e9d3312ac2a2852c910316bc2d6881890d721ac440845310e521ae22b845510d521be4378c1311413a5e67482b51d2b04dc0954e938a8e2e52748c24705691cfe20c840d0e7d39fe1d48c889cbf091c00c8e51820a0f02673c843020a339a727c741082226b2673c84319ce04040624247848e092400c4dc7896605e26aec5d71a5316bc2d688ae99d304ac097807302c1270e4e1836c99cf090416985c710260a2a656c2eb069531c62a3862e9803091c25985a497b312ac2a78d051a712eb6161880695a314346e34a3588ae253a50ec39f0799281e2d182b293f3347c60a49478596162244fc4ad1ca1222e2838503110f0e041944885828a2f4a21fc0f9087d16262e0824105660ad41808101020a162243fc42707a521b621181638a3e058a421c24105a60ad240fc24105a60aca3cdc6970d1e2f3a36cc2eb069d0d3634786968093012472f834c8093018c41f86d9103e01840248e5f113e1e6c030889f170e07a40bf820e903f018c441481d9b1a287236cc48700c71834031469988aa222a2c4c28b1c0a0a5c06240639cbe0d3403188430092397c2c486d9113e207434c8b86903b162436c80610092397c44f879b8f36221c026479b80922eb41e846d980c639fa33cc5cb097216922c4c0631c9d161e22c8455140d0e462e4843080c7397c031834d869e0bac17b83d10091018e3048e5f069a004c00b835100da018c0f48679103d018e72f834d002e0d441be806d048e003c02480630c222f041988391108a161c17e86d90f3620f22c3c247108a005c1a8837d00da2f042c483d10b36167c2c3883c90270c041594391908a0e4441d479b9d2212a40f18301191633a428246d989522ae42888ce68b0f142c2c3830112d51626198877f080a0f4a2c3c59f0b363a4a1c8c01706a20e3c123833106122f643cd84b305661354165850d18fe0f4c600840510da22121a6c0491cbe0d3444f8b8713f22b441e8434d8092397c1a683910b0e2e1c24283d106ca28d22c3c05d088f0c2c1b743c183e60ae21c8c371175a0d4417b83d0869b111c031c6090c22397c031834f05f20bdc0088017069a0df40368bc100920cc41e08a27080a24b42d48391195a1ae464581e3102624921e0ce5f00c60d3c17582f90022005c1a6837d06e22f040248331144e10141e082eb05f20cc42c485a90bae1b5c36c86b915720be4198881d12c225e42c38946903b31c4492458990fe26021e0c97712da31c426a850d0781018e30480630092397c1628589103a257e16187e2910f28d434cc1e90cf1162625480490c220cc444389f90b121e9c3d987a5072211543d58d290a86147446c40638c22182402482c51cbe018c40e8d5b066235745ec8699191e39f422a82c312be1fc2031c04900c61ea240ec9f90cf1018e031881d0ef93a4625c8e910566166c16f8e93835a142a748c013048e379c15985cb05bd280622c8a0095a30d945684e8f8b420aca726cc170bad018e1848d5d1c9a0dbc1a8806b00da1e6c031800d103d3a363ec878c9d170bf46674e899746174a743c4b30306135a28bc4ad0a2e1352742c3d105fa348a731c5c90b49397e41780491c0e386a723c5cb1bcd38de20283ce9c130eac657c03707a1251e22a86970dde32bc093ce4717dd01260248127128d30062a78ab9180234e2093c60d024d380e12085c10b491e6e3cd81f2824f18240934d5d86e239341a84bd9978212b428b8c7109aa0df41828350824f1844093496b85be0aca1c8c5a90a22382455c412780922f64093896b072134a62958c010c5d25ae02482c312d61f9a15dc2410575333e6948d8287232f04198834d069e0df417c893f129a252c4a085a908aa257c4a283910b9224f42068e028eff2ae4288877e97b30124423495f957230042c240498c12012244ecd83113735743594899888e221e1628cce888f111c3bc487b85fe2f62409c89b05be0acc2c3c59d0723147428040498c1a184402481270b0e0e423cdc4b30f350e46198898d072225944b88e630586204a2c3c127009225ac198834d06e20df44af8e36872321ec44e8e63110d01263068611024e01241c88bc11c9a0d441be834f071e31c43bb8331113225a42c3897491330cc444c8e7d1cc6323a44cc837107235ac22a8e630d36226437985848b0f35ac22a869b0de626142c2c54f0b6217a21e0cd7b0dae161c4b743918092049c1c88e5f069d0e461e081270b0a0e440308187041d39ce11a86cd195937be17f8cda8f0306ac3c040498092049c19887771bde39ca73fc2c30fed39f616187ec9ce720dc4218e63107137be64782c30fda398c3fb4c8f85861faa3bbc8450d330b0c3fc4049824e01244b58331069a0dc41be877712ea25fc4b48d6b0d2e1a6435486b11916078c73989388eef24842d48413191e2584254893105fe257c3bb4049824e01244b5c3c1072219e2024c331132625dc4c0841312d6) (ReplayFast.packedGroup 6 0x35d422885430c0921fe679872a90df0a340f2483f8b5e39ca2ddc5bb0de621fc44188af0b76182441f82d30b8e339c14981e4907f104c41f82c30fd21fcc3fa85ad0a2a21bc127879a907f104c3e5883f1082220428a879b0ba607f436b86b90a9235d243fc883115e16ec30481091086104c43f82c30fd21fcc3ed87f50b5a0e8425482350a2a36e243fc109108620fc4208881106a12a428a83a10ba6227436b88310d9a08cc43f48af8b76038471748838b7620ca43fc1091e0e0ad416a8d4f00dd1e6e2e986e19746355a2ddc60901c208ec2dd879b0dc1206620b84090eb91e6e4b8895112e6376c2d687218a2a174c36b83178d5a0c5c6ab46e18b7603844ba45bb8c1208ec679879b1dda0384673881901f208ec2dd8721117a22c464888ae8b7716ec2d784130bae1b5c12d86ad02f6104c43f8c9112ae1b844ac487f92ca1b844b345bb92d21cdc4ad8453074610541a6c5bb069921be20985d70dae1a1467e83c50746253a3cdc23b19e6339c776881901f21e6a40cc23b1d2d1c8620984150e410d36054834c90270bfc4cb480b880a1a2c6e7434d869a10ea2cbc5bb0b2d079612088131c09038607081e50de51f4e0098e508de739f441c46c382120cf46a0465581f204aa1e0c33319150c6612483c0862f05ec12d429d9a060ccc48c40e19d4203840f28f00852f356c3e940e18c1a24a414b80e1062e0c6414e8efd0fc6108c14e85bf0d1e11542a382c30caa07fc3618d0517260904765881486330a5c070831703ca0c6438587eb0fe61f2c2548be70fce027c3798d530fb61a0c12086931dba3a5a18cc1e506311bce1d184550b6a3b2c37686950d9a309c11980f91d2d1a3e161883e86330b0c41741ff895215dc0fd81ff063235d232ac50d07770a7c2f142978c0e1ddc0f2c23b19ed03863068ea103ca25f40f28ea1062e181c07080f913020a5c14e86990fde1a3c4b0429793021a644a983bb12c1079607080f90c1a0c5c0f2829d052e195434dcbad1081195651a869b0fd21fac32a87f28d3728d42f7868f858620d441f86558b661d4c2a38ca48bdf0b0c41b42979d5e079607080f90c1a0c5c14b81e50bde1fa43fa83bb0fd5079614b80e101f20c5c0f2458988aa115c4fe41e58c1a195451a82c303ca16241dd88348cab28d44ac89670e6a0e943a986970d361a3c3798bcf1826251c45d4589847628d40f283bb12ae1624148c29104ad16262a38a35115e3b2c37686ad0d2a1ae4613843b1aea1e6c1cf81fd1d090eee2d983a50ea61a5c34d868f0de6304c2f482cb0a8e162445c8bcf0e65079651a894f12ca16cc2a385e90dda1ae40f28d74852f181c49640e181c2195414e8f0481c3195430680e10c0e0c5c32a8eef052e18341dd82cb056a08cc51a82c30fb61fa43fa87eb0fe616d478743bb8c0e0c5c32a8eef052e18341dd45ef88aa202a1ddcbad110628d425485470bde1bb437786b91aea078c15c823305861f6c3f487eb0b6a0e943574297853a183443588190482170414b858907760b2c43f8427107e0bf42f1850d1b061aac5c9886f0a8e17ba40cc29d10d6183460882cb056a08cc40c8837107e205442088351e1f12a476583a51a91304614e886b0c1a304441f48198b6616d440c4c11895220dc40a8841106a16d45f28547074a1bb435c86cd182235d2777c6551d5f0a747574be3884e0f3a070c2410b820a5c15c8bc506022f8c1188287025603840eb4bdb84763c0232ac65505962f4a32acf0f1dde0c5c74b8241046618345d68a351106151c2f786ef0caa0b0c3ed87e90e1616d45ed4f1188aa115c3ad4a3588aa28d2787ce971e1708ec4174eef9d2e08ec757c6070eed35d6254852c862f181c08483171aea349c1d8846b1dde113a6bac1091e1a168c1e0800f1d790c5e08483170b7e0ec4227833d110a35067578246910b35041e043178212181c7508f0b0b460eac1db83c1001e0c5c6ba88851d5a11fa6bac1090c0e3c2c2d18d4f056a113419c8d749e1b0424659844f110a3aaa785c109089e32cc19c888508fd3c2603c81308f371e6c49f4f0788e20ce4226434d869a0f82782cea11e013c0e07c87529a9704246a54f019ab620ea77fc883107d3bf664788369df7042474b448f88a6123a3cdc8ad0e5624f41d2879a87770f0415c801307751e6e229879b0ea53be617a832e8777005c1dd8d42913b0bfc44e4ef787fa0ffc1bf847c8b2f0e842cb499b9336103c39e4ef582123baa779c9ad08161d02778c06b08fd3bbe1a580111d793bb6084823b1dd532462d68c909dd72f1412d4ee98596078c64c4ee7876632225c1c34d17053b9614682569dc7064c26c4ee18766169276fc54713f13b7607c8c269db711542d48413191a1a5c3778c2717de03e41658dfa9db31a5c3438dce9daf0e244944ed59d7a3b4e01a812e9da30e942298bce9d9f0a542f14ecd85be0ad2682c6c50d861ae45c985e90bde16346824ecb8a8e16d42f44ec986f60d2a763c3b111153b162288d26835306a42834ec385262fca760c4ad09b130460f18c108d4b1a942eb4ebf813e1d2275ec12b025e01cc0334ebb87462e7a75cc00f002e0c4a75bc03103b5309e1d18c269d6311b46934a39860a136a416ceb10e91186e30d882d0bb21b5c34283c3108d186e51c861b1d6b104c20b87409a4334842ea48339472)))) (q (q (ReplayFast.packedGroup 6 0x104c4e5499b82ae128a3b0c9eb08b227c23aecf110ec211643ae4765959e266a3afc76508a61d7a631c103089d317e0608cc892d325a422a897497b717045ed4c1180d601b40b04bef879e03ac0984bdb848a0a0a431c15510c52f3e09b82dc945304e409547d1895e38ac257854106fa063c105857d0fa121de0ac806f104f015409848098772112a234c4690182100a402c83708b220d23e9c5ab14151f4626b851b0ad11b1625781ed0a7a1b140848e0b056e180c0a28c5e8d8b1b140f68061031e083a396c8270c5d1b160f684af0a8214f41be887706911a3e34784090d1e105c396468f927a10443954297934e256c205873683fb038430885ef0d8a0a5c0fe868f101220142d487d1080a2f6a347c5ef080a1b140fe87d30d1e2f3c2d482c3080a28a45edce8b07a52f3e14b877683fb1f8c5e786c51dfe0a5c3bb81fd058621025e7c23b0d8a17bc6798bc28e8b268c20b87449787246c20b8726903b15144c347218b92140a2f7c5ef0e42168c40e83ce928f0ffc63183f891ab247445480a90e4d20762f780e108361c8412086c511aa2f0c4a3881c97872354417481d991e3bfc25482c3103914c60f18530975b04242274531866214c25d1c06905bd2e36174832c946b12a42954a2183be00bc0ec48d58476095c14682970476096c5e2810103020b7c0f98c988fa708ec12d87d311a9220646b85d28bdf1c8411d8eff01c218442f747cb81522b922f7c8810e42090411d82330d8a251c3e585ef07460b0c2548841102a14542d78db891032204390c72113fb184407047219d361b1414b8720932f204412a47219252249c4cb87f90b521c824cbc1fd125925ee1d183a1129d25ce2a38d1f1af5256617f8998928f168c0708109196612640954881847620ca437c4611a4d1b16362892a8f931ab4721434d874219541a646c58c1e0382300c06b090110f616a810105690a5e30580e1887a1f2421e8ea112f610f47508bdb087a3a84780829704b618041d483d1006e330420287d301c21b1421e8ea110221b3c43785a70bae1b5c36a86b9172626045ec89788c0310f47508f010c020a5e07086c5087a3a8444082971e012206750843d1dea3c02300c6010d8a10f4750825b178a03e444042979286260476d896081c30384750843d17b50386750843d1ab610f4750883b0fa60a5c0708257128e096a440c9611102254a21ec43d12be3c2a4abc5c90b4a221625b8de48c03381c300846d110906a625c81a8910b0eac0848601110a17343ad48d5879e0eb440848b182120ad221ec43d1241049e22c8126911f2e1c441c30307a121fe34883e090df17246f3443d92be10f240ec7e9074a20fc3ed41fd8a8e07f2406c3a3024f1b5c36a86951726049c21d47dd8caa1d4a21ec43d105d187e2d4861e8faf22c426446ef9826223c377475b82121d6c6934601821218023adc46f1d99180615a83ab1c0e3c343008884887b10f436287d7101a1f7221ec43d04b62f1407c817b0fa621bc2d4875b08aa20441d683d1079e0bf420285d70dae1ab434a84cb0b2210ea3adccf3087a21bc2d4825b178a04240bd87d301c21d6c2eb86d70d5a06040c88019075a0f441e782fd0d9e348c21885c9103921be679825704b62f1407c843d10de1f4c070828d10fd22062068c9090ff21fc4a3898c90ff05ec43f83a919820f4420282fd1a461a7c36e88830bad21fe0c8818111aa2204648887f11a523562028a26910316bc2eb86d70d2a1d4c43f895c90df33cc21e825b178a042412b875b051a096c5e2810904ae1f4c0708181032221bc2d7888110fe2882440c5d70dae1ab412d817b1a460bf4517475b880a33043ad486f928e23523adc40d08321d6a21ec88101c2096c5e280f902f61f4c43784550302064400c83ad07a20bf418189391316348c19986ab0d2610f24a3c29910fd220612b829904b603843e9899310ff06440c08811170e0f441e786cf0b8a10c2437c0e104b62f140848968902306040c88018901b3bd476d891e8fbb3bd436287d71dca24fc456845510fe1b545c982cf17dd1f5e14b892c8d5f08d42da86ae8fab173476145bb8766344214bc5bb052e1f26750896c852f1f542dd8ea11286220414b8ea10fae08ec20987dd171a1b5c34a8eed10221f2440685c504ae096c5e280f91a5a22bc228886e91031f5475085bb12862204161883a91033a843eb823b082622d42d78eed12c2323434b8cd3178a03e43a989530b8a2204457cbc31931220611d8413116a16bc646869719a62f1407c8d2d08a21d4c4a9825710df0a6411d87d3181a06040c88e5f07660bd420147d785a6171c43747d58b763a84070897e8f9308ec3a980f91dd516ee49085bb1d62246c45786c5128e25642e287c9082617143f987eb12ae0e8c421881f01f2078c44086d70bb218243e8c5150fe91f2620987d10faa0e8c4b987c91086207c07c81e311021b5c2ec85150c121f5a4b9c4a90b5e2e3436b86cd04660ad415980f903c622024acc41305a61f2e3e589578fe61fac3ed84a9074620fa0fec51503f9251e161891b105e22be36288af19322f0c66948b18d3e36fa457c8af0c1224a2457c2d3124e14542098cd302f61e6c441c5af11511b16070892a83ff064412d41fd83fe1b1435686b91aae07f46ba46e18dc2176243fcba910fd220634a86b90876) (q (ReplayFast.packedGroup 6 0x32fa740c309009a31dc1b88cd11d02063c65f4fa98316082a7d3c50b0a4906960b281a49f4b0d8c03b837107313e8e22883f88c9b19342634fa186ce320a7cfc07f04211f1607881d501e503d614980f48ecf1f1404f878c8ebf01d4098475d8eba1d7c3b34f9d8b960a2a7cdcd9b08053e6625a853c9a4312ac2a285131a413e5e25a855b0a793e5611386b085ef0bdc22083509f27336c7144f9183d20ae27c7c55b0a0118d600786349f1b06646da4f8b86120f32796cf2d0031383e1a08e0e9deb04fc77a4f898b86156c2814e479a9e391a782c3b11dd537e61d48d558b9a02e41ff4bcb88aa18ba43fc5ad08a62f2a2f6c5b310fe17b2203c3a10b66304c22b840710fd01c621283d2805b00b40384cb5875232d2632c3a51aa903d605c80f48247151c2964121896a3c1208dc1230242046a2bec57d1bf12bd61468c64952f154c63d41238246046a0d4c5c903523d9c00c465b930e239c16688b68047008c17283590cb600fa54ac5211939046e54b811b152904860908af481af035c06f80d515c93e1e6a181f09f0b04f41578c6a9f070dec6c94f8180d201b41cc4cad86e232b27bec00d1ef93dfe0a180c89efb005418a4f7b802e005412586ce9ef3033c5404f7799d204d40954eef811e3bba7bac07902c13dce06480c700d20034023497792ee1ce40a487b29ee30bac7644871895a21c27b7cbfd03ad3db61a0844e9ed73d9c6a78ca49ed300dc0cf46ef881a1bba7b3c4b7064a141a7b2c59f0896113c17c8ec89a9335242f64d598a96144c6ac429184720a427b1c547199e28d41aa85749ec312d428146f18d421bc27afc4af10e13d2e1a384489c8b05ec5d246b189521a7c3588f4b099114ae722852a9ebb00dc7204f5b88da31ca07dc13301021b8a045c01f0116046c07d8623007900ae1aa802a94bb0f6452e41f585ce0c720bbc1f503e205dc29d4f59895e14f2130cb2904c22d1a7abc4b5193d3d4e7a9828a992716742cd8109192632ca1d3c089074e0f820d1c1a309d53d5621883ce9ea70b2c30f4f518a8634b2726c4131c99203622a880c94bf03440678a5e94c716842cc828694c329842738a629e9f08cc30a4f4d87ba30b267fc6ad0d7233fc7a5cd7502f6078c1054f499b8a136a7a3cc9f03da3a3a7a2c58104213d0e6a18d9e98ef01841b64c2d81aa30b431b8c23000e000463b4f418102303a79fc17b09993cf621283ce9e772b1c53380d115c91ba63748d7a97cb11545f24f3980d6159a79bc06d0acd155629085551e27064c6df45559e261554030818f1041155630885549e6b02fc1ff8eaf07f93cce05f82869e630a140d9828a9e5f02cc1434f2d9a9e37322aac89101c23c4c29084af09aa3a1c182830d1dc20064082812f0256015c1b28d150aaa32e2789c5211d0e3c4c0c7822b0efa137426b82110b42166425884af006a18446338e5f1a453cae2e581ab111501c603880669e5312c418384d49e4f137426b84b106253c260238bfd1e113c96492854f124d3c8e0dc828a9e4316842cc82849e3f069c0bc46238c76188a78ec4fb0b493c6e3608130979f2f3c0774f198892113c63a813f00dd3c4e78988909e2f172c2834f138a42184407084af09aa135c0ca81831e263c561838e5f848e397a789c61101c212bc2908ce1198613545d68acf0eee0bf44958be90dae1a14785c82f05863c2a6adc30f1ab504b609b813d0259397e5c38e5f00313c46259818709ad3c3e0998116942f041c09749e9848a045a2c3c58713d2285a770c019020a3a4243ac24119491f4e2e68ee08b6f16dc3e9485d90ba373c43a4f0d833a394276cced91ad536b648d84091239294e5298a591b5a2922785c7e71b9e1faa783c307075a0f42782c5530a7938c62e48e309dfb2e9c6c34de1826e376c0b04b7f96fe162a23ec47d1bc23bd60a282b49ae7353c6b94ec78b363b1a6c3c5050e42190a404c107101135ce1d88d869917322c6b9420196422a741008b3c9ddf04ec0624eed806e135255dc13b011e030a556c8f9082623ca52ac34f09620bac26d4a4d94aa2aec52680d51559297604480ac94ab297452a80db15b5297606780d114b93bae17b83489dcb0a1c141814101891f4625787d08c0301a43004edd8506039c1454ec39d56113a75acceb1d920fe2757c37f06553a8607f812b026a0262745c33d06d10a2614482809d0b2d1c5ad85e716bd39ce1dc81071ce639f6764844e9ce7112c08380189ccf040c2254e5f944e041404c812b01ca3a5a477c2bf11dd39466dc82569c9f172c721cd4f0b4938be1748db8931b23bc0f3898c8e7f1cfc7274e0b850e379604985a49bb701a416e4dcd8b9a38c26dfc4d70b42096a6dcc23d047e00626adc30719ed353e1218d4e8da300d436843e787de0f9c2d240b5816a03ba5bfc06b0ad51f463e8853c96fb2dfc5b485e716f9353e12280189a833ad439e8419133d21ae435884a9a5b16a46e64a29945233a2691ce6703ed27fe47682cd117927a622b89fe8ec327a43b049ef88a627ba682c0c3080120b641689a69a0723bc15e884499ef35b412d823d00311a3e094808f01dd0a5e347829699cf17341da82450b49332e098812f02a2045a4f5c9eb135132962e68bf2992301841b54c8f81720a02646ca6712262a72645c433199610a2567c92b13e3246c209892093d7) (ReplayFast.packedGroup 6 0x80e1118a9306fa2a241c08a8705ce0e0c547821b14fa085453f82211506021c009855f03e607dc10182a3055e29e453a816501fa18f400580211fb2291210fc223152600ac1bb8c2e82d317fc29a85a4829f11440158ddf04de303453a80c9010e02441da83d507da0fbc54385a5029e2a2421b81f50cca19a431d865f01fa117c15185e505c1053e6068015005609bc0648ddf029e29fc0b48a93044606e453d416986fa14cc5b9414f8432084c5498de314f9053610e8a7c81db088410b8fbd14f50236010803d836229e2015cbaf14ee053c52283e51506050409e814514e629d40468a8f05ca00ac546811f029900ae0a78a4501da053c5228277150e00f45458baf14ee0f945418145151e122410f8a7b00da01a40238011006208541948a8514fe088c0e98a93152205a401542e5843e29ec77c8f78829f2ebc53b821f14f61af454782211506050409e814f14e629d404680410c4e047c31f416984ee2a1c178821f14f6088410d8a8314fa04f40a28de2805700f4545821f14f62a241aa82e5071619fc33e86610cde00ac19a821b042a29e42938a7d14fe05a410181f284ef087c53d827714e6050413e4277843e29ec60183dd04ee2a3a601c21f14f6085453f8baf14ee30b46014baf843e29ec09b827c807b2ebc53f803d180730dc5224baf843e160e10a8a7a87cb087c1108a7a807b087c53d803d150e0884541814f1fb6300c020403d843e29ec01e827d029f04dc0a08a7701aa29ca01ec21f14f601b41118a93195a2a340a78c1d183e00f45428a79003630841748baf0b920f9427985a5042a091c10d8a7f1a6a29f20a7c21f14f601b403486270c8a088410a8a8314fe04dc2c18a770736120c0a74cad843e29ec35e8a8f0082188431982211506050409e8a7307b2023405649ff896a14dc28146bd843e29ec13bc14504f9087e10f8a77026e3e6a10fcfdd043e03545398a81028206e4611421f9f7a2a040df8cad13fe18cc35e8141027a3f6c539808d150e087c0568a9304ee34627edc141027a0514539808d1b922a3a4ffc62100823f7235ec9ff14f23f6c522802104be00f431086331f3604dc0a0813d14ee1af45394fe7959a2a0a7f2c1c114f50bce17983d09fc70f741904fe181aa3f767ed8a449f7b224c53f421f9fb6086410f8fdc8d7b1af453a4c2398462a0a7cdca831126308e10b8a7e912706e4540421f80da01a42868a45043e089410c8a7d150629fc0b78d15028204f40a28a7714e629d40468a8f01aa06c453c8021007a1b2c310825f0c6606bc6118dc903720f5454380ef09ee308426c8fbd0e8509de0b78a7d02ce29e413b84fd000e224c543427782de29f40b38a7907aa005c1978a8707ba0f6c5478a8d0706316c301814504ee34fc7cd8084865f0e041974dd9842629fc0038276863b0b9c7f084df170a06bc6ec8a7d002629e4109802114fe00fc3108663063a0f547f18a7307ba09dc62d8a8e9fc705040654fe1990200847e8400389ca000a7efc389029d3f7654881bd14fd3f667ec8fdb837e2a027ecca7b15023be60e78de5842a29fa68dc21b14f930a61118a928adb0744540427d84422a0a003c06b00d2001c5228fcf04f9001e010803f0c42001c13ec21314fd001e03f8a7700d218cc331802109be09f45438d1b063e0f54003821d043e2a0c54984f509f615b453980d507ba02ac547825f0dcd15b613d80cb0122379213ec4fd043e2a4a13bc07b148a01fc53b821b14f60354010806b0ada2a1c7ec81af04be00f4310821d0c662a0c057827704fa0f5477c456d80fe29dc03d8a4501aa020c545806b00d230b41ee8c1f07aa2a3c3158681043a087c5418a93189a180c2b68c2908fd3f6600b806b06553f5e06680d5018629ca7eac663159a2e745c28a871fa7137c19040df81be0102624c1450c0614dc6244fd1950206cc53c4fcf80f601ba071c0e315013f360738a80985f08546178a7e9f370ddc301849308fd344e3678d129ec32a041398a729beb0c7c2728a9080f301e45228021007d224e62d8892995b085c5414c37839e2a021c6c573071930161398a8095af3be454342f786f60bda05bc0b705092b361368a8081db03b45404a59950a0d8465649ff83662a024c9c1c1150120b661b84028f9f350441647bf87523e6a08ec22b1f51046e08d811c8ee72c2452c80d915ad1dbe4ff89928eb31c1c3ac470d9a9e331a384c0c10b9a0ff237ac6f50e121dcc04f876e8e13026c04e87ce8deb1c3437a80a10e111e3e16182bd0fbd0d666fa872286ab0d54566835915150d561ad8355151118fe31b863f0c8a30123c3c13d01311c762a98f6085670ae409e82b28dff1bfc3df809f0f0d1c1e383871d0f1d3f2e0bd8dd69f9302540874fc78752398a7e2c1ab03bd328611c8ca089230e242484fc3874210241e24bed851a2fb27e0c1931c793efe2ce85a10a013b3e2e08ece9bff16746ff4fbd94f213145424c338b9606ac28385a105050c8e1918c3301f93e3e2e184b51f1d3eee00b801504953ee65fe82109f6f0c246e28cbe888f0164107821103d2020c22380189d133a246c14d6f86de0dac17e83311add3ed67d981e913e93ece00c810d1d213ec6181833d06d93ebe257801503da092464f8c4f05720df408683488f270c3c3c94fad83da375c032c20f00ea01927d5c4b3030e))) (q (q (ReplayFast.packedGroup 6 0xf2046c0ed1506000c53d802b14e63f64522807914ee0354000800502de024453a808d0d95024669d88271a0d000e54082211506088c549821f151600ac5398fd9148a01e453b80d5012229e40108c1f0c4e18ac322868100061b9c547848918363f7c3124003842a29fc0e88a91005629cc7ec8a4500f229dc06a8001012229e460f86210c9618cc1108a8300d6097c1388267015e069400183d509be2b5a048c215038a29fa03cc00100fe29fc10b8a83042629f410c8a93042a29ec0158a73011e2a1c03c86211faa0f5413b83dd151a02b45474079800201fc53f821514f601e47e8408f842e2a0c1098a7d04322a4c10a8a7b159a2e72015c0011fb22914002802b019601fc53b808f1fae09a40a68a80811f032c0488001019601fc53b80831516023c7ec8a4501be2a1c1f68c0b1519037e06f86630196023c1ea8d3d03ea0c845498a8909be1394548857d1a35037e06580910c420004065807f14ee023c7ec8a4501be2a341f58a8f008203341108a81029e2a0a065ca7f0b06001401580cb180a030a065ca7f011e02e40658a8707e20fdc0b88d1904e9032e0668fd9148a312c04780cd14fe0f540008fd9148a198c54080e703662a3453c8c1f1fa603f2047c005005603147e680050056032c06280011fb2023c5458d1d010603dc53f82730b05023e002802b019603140008fd9011e29fc03f80f703720536137827d14f5038e20684131279023e7ec8387000a00ac0628001044e038c0424001800229ec10a814c80030004545814d005601bc1bb8274800305341138fd9148a00ac4c9806f055609fc54382191526080c1c1837d035e2a3c544825f1ec20f7404781f5000230d2155ca91029a0aac54384fd04e90aae26f8fd9148a05342b9802b04322a4c1c1837d151e2a2461286670cda19fc315838d183601042418a77019a05820a6ca7f0556053215dc165004200fc0be86490c510aae04882ab005613842728a930dd62a1a155c09118523f64522802b00de0e041be8a871512309433586171902008453c81b114f6088410d82bb150629f42af8d35055e0aac69742bb9fb229140158221000636ec541427f84fe29fa101c16f040509fe1c0827584322a4a134c0d51ec103f613f8a8304d229cc13980fc84d3188413f8a830c6601ac07e825f04ea09a405783d507b62b5a13fc26d170a080a13bc00500560f541ed8a7304f6032a117c4af09b508965408a911fca05346f24203842629f20f9c2e909dd05362b68a9081fb2e140a640b18106303a056c3830c0634fa055c53703ed02464498a7a801717f42d2400789ee13fc2d240058026002c07e8a93044a06bc0028a730122024c10140058056001c07e8a930026002c11281af0aba01bc2ad84df03e62a1c043800501563f6452280ad015203541908a8114ee19b40d9862b00f229e2056c02b1b9202b454783d507b611fc54684970926224c04240ab8056306405580b1151e0f541ed847f151a125c7f08a76800b00ac00380fd1526004c0058225035e1574278855b09be07cc5438015001a18e431b866d0c4e0c7c7f18321000a0b9c1718a8f07aa00fc5448a850902291422084451eda0c540da8db4844b002c4498a7f042e3f9a0f9c007001607cc544822501fa2a4a112c0150026346427e8533048a08ba07ec0fd001507ce00581f31fce0914003800b002a089410e8a9314fa13f429a822f9b9a0cba0f9c331000e002c00981af1a3231ea003c00b000e2a4c07ec2191f79023e0f980b0800f002c0438013000e0e041c1837d150e2a3c54480fd035e097c0478a7307ba30640f9cbbf03e9023e009800b01fa06bc047809304fe09ec5418f43029903f60038381150e0df454482e707062a3c0058087002a003426f831f0cca18ec0f982a3048e03f4101809714e907ce003856109be0df45448383151e0e04543800b010e004c01581f714fa087454182e11856097c63e8a72800f002c009802b00de07cc0fb8a7d042629fc11780071fa108be117856483e700ac037800b002a0034009824703e6080c0d785650ad608bc1698c22840713d478e41f3802a003412382a30016021c009802b01260ee404b83b514e60d4453a8a8903e6137c27e8a87056a0c8c5de8a8e83e706bc2b582d31b3e0aea005c087002a0034009802b14f6088c110821504362a4c5418a7f14fa087c545800b1a6e01bc7e78a77148a080c1518247055e29d413b81f31a5e08b453c8d0f0ace15940108a8f0bfe12241728093077229cc1a880d51512307c31180fc85cb137c2d284f9150e32043128a8906a61c4a13bca7b043629f41108a8304060abc00a800d048e002c1118a93002600ac29a8277151e0b941da8e3307ea0262172c60318920ee4240427794f6086c53e8223152614dc544852704422a0c10182af14ea0a8c10a8a7f001634dc53b821f1516021c00a8489086e03f432086710cba0cdc22d82e707aa221c543420394f6085453f802b00163f3c5228221150634dc53b821b14fa088c5498015002607dc29a82d905ba09146e6860302d2156c5478093065e29cc7a68a86801729ec1108a830056080c16e822315260df45448381150e0b9c1c18a8f043629f410a8a7f04422a0c0438015001a0a8c12382af14ea10dc07e863d0c82199c33883370a4e34bc53c81650016008452281d31be9) (ReplayFast.packedGroup 6 0x276e4ed825a8c8b144c3224a158316334a509c611086128360548ada8c8b16ac2a28644829710340a54a0180c2084224bc4971b5109861308ae4916308ec45849fb894e143c263488f821227a465d888f175927a62d183b903de0ae24efc1ed19760adc2d08241028a1b2464f447188e237a24edc5a3079d274e0db8fa693570afc400499f9f0e1502211c5a307a10eee21185bf0775265604e8fc2932730047194757848a1d5a0b3c4b302ce135a4b8cb6f04151e363c68902927b0de47828642888311041bd8eea8dd716b437547d38fa63cb248bc5a507730ee41db80188ae7167c2b9431f8d0a0c7a469c5ab0a8a22841098644914316ac690437d81960df464f4893844e3f2a447c347048d1e3616082bd0f1900fe3058430803b12f40f5853c800300fc00e801f0001221e0f6820c823f167c08f8e5c8c5b04341dc8098804f3154316802690db04f41568fc890d301a4036839a90cf2804515486188aa114c4da48219b16325474c45098a122eda40cc27b035d204e1d883fc8f9b00f42928b5c8e33190c285470385561c0c05087188f970b6c1238ecc881f020c1cd43d587aa1cfc4e4840f0e911f265af863784462ca2319c6370c651f1e2d183ad075e204412d47c38e7e26ca3c5c59d0b42140a3b9c36b1baa0da23b8c061138505e60f581788ecf0d0463d47659f16167c65f475b848a30f208ac1150226396404b801500da0cac2014759827e044a3abc0b90526331a3a8c37d06911c1e38387590f8e026c4344733817e0262284ceaf0a111c6e0bf8c968e0b1c143b3809d0136219a382c7570e0a028438d4573813222122b8cabf14be2b722b7c56f160615c458e456f8ae615bc58347158762385c0af846f08951bfe25785231c5518ee31d89708bb714842ed46f18b3a168c71346eb8b5e16a446946e7806a0f42372c587144919ee0598e468b6716cc33d4679802619e2338c59f0ce10a7e14f886c8643172419046db8532358235ec4b51f11007600e803e8d03107c6fc45b78b923d9a069c0d314b9102e2e885b6827704ec5ff407780ee3e821a6c40b069911f61bd847c8cff0ec478c467d848a382a33cc00d1ce519c61db8ec68cdf3ac43ad466d801a1b922dbc5a90b6d11a62e684688cd7104c40c4527848619e2031c52700c50bce17482f28cd326ac4e08457136d01ce0398c828ccf01cc6e84665806a0bac1b283148cc711145dd46618b3637f21fbc5990b420fda067c4a70a221024067463b8e6605243d6463185fe104c7c9448f8832277c5fa43e181522bc21d3c2cd1cb5052e60b8dbc823f225422440cf8c762f22051c753023e123a014c3a10b5a104c2eb8e4d0dae1b54342868d1f862f241f083a70052033c051863102950eee29183ba835b06b40bc465f84661b32325c157025519260d585648c8b347c2ea46418746195421d463f827a044a31ec4110f9518ee73584c68c6f18dc51d854f147d18de2a3854b146d18ce51e8a430a8a2902315c3410a8214fc2cf85f7089118a678c834500de189e2378e668c4b156c63d462382123af2310c5470f92360a30bc5690a75180e3b28ef3133d17fe2568e628bfb01fc0b04583857a1f322bec54b16261bc4275456d83de05e22b5c2370d9914d623683b1196d14ce252858d156214f227fc08d0a0513ee623854089e3204c4d2408b81b6022a277c3eb1efd139661d877089c30b1c3f642e786f60b9a249cac3042a2b021adc35b098a2652240c6ff09020274050871489031d4404d886088ff151c6ba4477859a24b2231c033025d0dce23284a306e6100222fc1ed1f5e1b14686445b9952066426d43ff833233da1fbc2f506590fd64bb815d16110fc66dc85a487df17240d58bf3191e02e443a85a307fa0ffc6ed837f028a01ba1f2c541041e0df46ca43db8b0e28ca1c6c4631ccd0e2e00b81f086ef0a6412e436383da083a1aac3890ae90be617c834e866f0634410433587520eb4795432f952e04845d88da28653154c7ab432385fe131a147c239051e0962190c4b7064a140218fc58f07890c760c58af485cf0bac1a842e5832e334a171c60b136d0b8623b8c5e85570aac04e809f0f150aae3e1809b10c909fe5718ac501a2299213ec917057a228213bc453141909d64fd8457142509ce50a8589144509c609f811681bb09044f440d99e76036455480dd14a1036606c80d3149109a62cd85a30509099e77784310b820a12112c4b5095e149206bc0d70ee508861d585a919ba0f4420282fd1d11087e304855484070ea47c541f5847e335a0d2c24101cd049e1d2812682e30d1c29d414f85fa0cc463b414d8812317207ec59d0b360f4412d82fd1e7d039e65980e7175903b6254883e81cf3bd475540df828a11fa065c1ed0a8102be00c84bd03de0242056ce0919a502461a08540811f223c00c408d8b4216641414079831e21c2020c36319ca0044711403d93a634c44ed89e2805700d472040058ac615a41be8540800701747704001800629ec7cd800314f6224c002825f000629ec0158a731fb2291403c8a7701aa000453f80850432084c0478a9314fa2a1c1128b85063a143426f84fb151231e46d18a58800b000c53d802b14e63f64522807914ee03540008005007a29fc109821714fa2a0c0b780410122188436d8a74807b000c53d802b14e600040468a7d1bb2)) (q (ReplayFast.packedGroup 6 0x7ce00187c70006182c16c81f307a233cc11e823f09fa0ddc0c88f5d011e1a4c651806900ce332a27ec0030c160b6436d81f38f8e0f3c1e884310b8a321c359840305e607cc6cd84f909fa38bc01a803700623b4c09881db070201fc58846b395763dda16cc68b17da0b62069c0d312051a4e0478e411d46328c08b43358b3e0cd221cc43912051a2e09e8e948cef027470c467381c218e232ec17b1491000e30480031235020e6c18d5705fa05ec04140a1947a249a04ec0a1013a1c42001c607000518ae084884289e312ec773448985fe1cea067ceef0509000e001879d0c720b1441780cf063a22a2067c0cf00061e74162882f0476248c494860b159e24ac27885af0c561e74162882f0c721224495440f84760a6467a40038c16103c0678eb109e2248c494892b02d22b3c490891f0746000c417876912bd000e0678eb10b8a19cc11d8eb1123e0e8c32e85ab0b5e249445485bb05a6207c0f780030d39197611d843d1d62247c1d185d30dae39dc356805719a605ec708865d124919ce0fe823b05ca314463b8d8f0ee11976312833b00dd103e48e892b019e103c49184f10c162b4c2d68e65047618e424489290c5714542e986d7062e249a244c23b03da32ec64c862b05662e3c2fa85f90b4a3d5c12d84a5007a3912207c91d0c161224067892315a6103c495464d8bf2327a207c3a10b5a103c11d865d03fa018433989c71cee1932339c5150ba61b5c73b83171389103e49485150ba620bc490840f12bd1976494823b049a16b408c85150ba61b5c356825b02f638443eb84a512422494014855b08a6029448f44898912248a326ccf317221d1a31cc79d058e1f8a067c609019d05360a689188bcb0b043ce414d829a2472067c607019d163e27984028b1b05ec6ab458398d61132067c0cf125503ee0308d01009a31dc07d812e819f033c494440f80c239da0bac1e3044e359a067c60b12461454067858311b62b3c207846d02ea0b0448d8921123a1e741d085ad00c239dc2e9440f9236033c46d89230b06182c28a8175058224843ce85d900c21b5c73b86ad19b60e7c2c882fd08921324026833902f6103c10843238b1a16bc19188c085c714541714583923613c6491860b091324644958acf02d22484241c2ff0c6216342c7889b098d11766f78e2888872ab4481443f85821eea21cc2bd10a50f660308c77025e0cc421f40cf8c12181c06743c7857e160a1afc2c31049034e47d85151201033e48d891f124605a406780d311b50a9e030820e82ef18647ca857682d324a428a892a8107013463b8a0101062fea069c3a3058205d4495879d00c2182c34e8920819f18243038919123624a448f80cf12460e8c493892b0a2a22743058ace819f181c48c891b02d2033c49180d3123e03e444881750db6189430587cf066221ea069c2a7019f246448d81690a4a00f409d80f90622179449182ff15de033c17f89bd13b2034c6d840cf82760bfc07c80cf0886025c5ba81171e1e3e043058b1716e2122449040d38d661a2c35586930746373c21d83c707b2034c31c865d08ba2c54241839516e1033e49289fb0d561acc495891f0d261a2c06783a30876373c48e840508a2357a0b4c60702d205dc2ad86250b3e166c7758bb1088201b4734860503560b62153c2a50a1a23ec4798903054e0b8e6f78e4a854f182c55642a59f1e2ec431241779232246c491892b0d7e24920b4c607123205a45d88177096a156c7348f8f0a1a06ac7cb860b054e26dc4dc899d137e0a9446242a7923612d42ad8e691f1e06f42e189d306622e9c305892305fe0a9c5ea835e854f0e8c33b86730d0e1a4c6e78439080a3e8c56942a58b5e18c20bbc169176200f40bb89b9133a26fc4dd85ab0c620b8a0bbc91b1356149401e8311074605dc48089e313b2274427885ab094e2bec59d82a70c9905de4d58525007a0c4449182ff15f62cec15282ff120623f40bb80cf13f623d435985c510160fe24d5c539123600f41d189ab13c627644e884f1019e129c2d589b10c9a08cc64449ab8a4a00f4188892305fe182c1ca8b710fff0e2449041698c0e05a227dc8db02eb0afc3f1416982d205d20bbc2ff120623f42d58631019e23e423388f482eb189429f8919123e149401e83111246246c17f85f702e905a6303816902ee13ec3fdc8f1057e1fea27dc16902ee13ec47b82bf0ffd13ee3128311007a149421b84fb0be723cc15f87fc89f70bfc0ba85f31f0d10de4d588fa82ef24643128525007a0c44491891b05fe2d9c5b5860b072a2dc41ab8aa5040a085c5a1417596ea2dac21b8afa82d313ec0f8817702ea05a227dc5f90a7616846558890815f0c0c18580ae80a73db40868cb706820abc27d853f18b60e4c029836a94cb07b474780ca94bb04246a583471d21296618783d094a3168c5d64a49853205b2447c88f055e3db2522c3831885223e1a080910a7e12d46264623996e383c2cf8a44815b02b41d58109111e3db43114497892e3372522c34101223e142264a4387723d2c00c4a4199a608ec0848e0f08c632ec75e40af862a3db408680ae947f311c2d24a3d8ab63d5a51bc2e5146d28ee17f891a8f87015444343d587aa1f0a51bce0d196607a41dc4a339e1e04c21eec2af0225009e1ee80269457004c0f48f0e944b06641084a23874215aa211c42304b5) (ReplayFast.packedGroup 6 0x51645882a90cde3b341128145148217ba166c3ab1c0e08ec24b866f01cd0aa6084823b116228dc0a28ecc84c7061449541f388c2204a0c2c0ad08e102c6334845508b226b2056c0b111b6000c0a988a903e6130c27d889112421bbc0568185123a101420f83cb17ee32ac22884550b3a08fc48f8c731cce0fc438841f39152000c0a984c304c602c427d8891159e24845fb86ef08a2115448e891f19e20ec463986db03e502c630880b084c702c400181530986184422188f90c3e1bbc228845511ea23dc1d88cf118e607cc27d86db112107ce2198abb08020fec1928cea81fb06ec10540b1816224aa069c7c7079d02c623880b1112102b6056806103e502c605888a90b5e130c49180d3057e03f420289db07a602b40f9817b05fa0184695880681fb24a416685150a9a2e5a069c0b11152130c49185af000624040698323080a35ec15486d711ee1ab41d580fd07a20bf46d884c711fa12942c9815307560f4417e8d7b0daa194c36b86750b5e2e5c37483bf04c6150c22888f10342328c28583310c860d7469288f88647276c1e9817b0af10aa600181531af61b545c986e917ca116447c8d2511e902c60588890844b2b4c3258296816311c4495834d01620c8c15484051b5a2b3c23b822485530afc2618d7b0dae19642f28641118626943fe8237059a0e9c5cd8b970dd2268415489a28c8322a449482cd172e150c2d4845d074e2e6c48c89250ece249a2f2cd7b0dae19644e888c7100208dc16683a717362e5c37489cd139e0aa62a184511f32007440481e314860aa402d8e828987000c4964323800623ec4798323080a105c2048aad0e4a23d423bc15708c2013c0988fa509450c8e45385af120a24046bd845d0dae23c466d82fd06450efe5cd8b971cb623fc2a1876711f90c8e482815309f62e6c0308d7711fd02c6238834d01610b8e2a1832081630b8c05840f382ae04ac09d80f285c713ec36d822592361c9c20b892a816313ec001815305b602c40c58b251246246c49585d905c61b5c3568cdb04b6130c1df8233047e1b340d88061064502c6001815305b602c4112843e816302c421fcd6109f50b8e2ec86d70d0a09966a8891e8163149414c81d10382072c21980b10006054c27d8923140224ac2ec86d70daa1a5432982e30b5e172412d85a30466168411f82650362029c02d8cf7064a100c5cc882d08a226a432089c085c7230c46582e3118102c605884708733157403740b1887e0a64001815305b602c41cc8cf3047e0ddc14c800302ae04ac09d811701de3cdc0da81cd0f1600f45a4443f8006054c16d8297085e2d1c1128b69069b05a4491415382a622a2058c0b100060a641a6839995a610a416d88a902a62d1a1a6ccf3047e0ddc0c886db0532055c6658e51025604ec68b80ef00da00b4699833f18ae3772058c0b109f508960e881c1039f2cfc10a8b2e82a711dc46d40b18006184c14b842f1ac208942f282290372073c0a98d0100060a5c454842f087e0d342518f8101620e641b88131040a14fa0a9c15302b2032438c803d096a15746c38c7a8e33235457945e580060a5c21788a9044a062c5008fa9042201545fe81db170a10fc2f2834d09460e641b8855d18f50d3616d84511efe0d322f2c1590bca0de221fc297087d0de62ae8d9706f231ea112c0030c26062c6b081d1140208942f2c59d04b510fe39e8747087e1d0a112c2250a4a062c21781d10382084402a83c70aba21dc0ac8399094604fc095443f8e920b8c39d434d869a11dc5758a6d01aa2c3a1a6c8f311ea0d3447b43c78e3231ea1afc43f1205065e42682c3100502861e3835e8007182430380030f3a38040cb8bdf124605a449580030f3a065c05087270c160574490814908322c7c58481cb19a515e617e8d2a899b0ea44ab40a18006065c491860702d224ac3ce84050bb21b5c35682c50c7220bc669817b0b72355c0508924832f000c238418587a2108c1d783ad032e061400c44718bca236a1f8c5a30b42220c24283f0873b170c2ad8604804f2d445508b6116ae2ba40138b4e82b701ac036815a83e733741e783af036328cc09740ad99ba0f3c1e983af075a0c543dd80351465000e303800303e602b423881b10c1603842bc8be1124624ac0b4891d0d6e248448f85ad08a6174c1ce86d7028e1a543ee40ad83e611c400181b10c1603845f08921124624ac0b4891d0d6e246476b887f12be247c056882e88e3000c0f981b10c162f8449086b7124624ac0b4891d0b5a174c36b869508e20184668812f1e06247a238c91908e23b5c43f891e88e304247038d4b08e2277c70941b1800607cc0d8892312561c9c0b487e3058620bc3058921083213322bcc3411a9513362ec86d70d5a08ec07e825b02f61f5c26684a505fa16941e983a9086106c60f98923125224ac39381690c16248420c85d90dae1ab42bc891900c2020c4938363110e07140d845798832176436e86191dae08661aa82190af106c61b18887147a07b40d8803d0a4a2ce410d8b2c9017101466083d48fc33dec18a41f38c0e07cc44847bb9da60c521afc35f0fc107ce0f9860b00061f1c1e784fb03161b6c12d8a29086204fc2368d168ed30bcc6ff471187a218d47ae866502621afe7cf816083e707cc44846939ba6075a27ec1dd03b200c462c41f397da07ca16cceef1eed))))) (q (q (q (ReplayFast.packedGroup 6 0x156419385048dd313443744045808a1bbc3048513924a06562898928816f0b5c05b4045808a12b437785c7032a06ac28681bf09a9193e7ac8c4f0abe0d220dfc4ad1b4e0ba444541958f76065402281bf0e221c92245c1e104da076a0dfc24d0dde171c022864f09161e3c18783071a9e362425984d1195202fc4af87f10bf60a2c38681bf0372082c3b38e648fe30654022848b0f1e1bbc18783071a9e362465480bf0b8e09343df8e6d112116de2368d7e89171bbc305878f008a065412687bb09161fc40c785b68fe3174421980450a1a1fc426b8f27096200d42e88433008a193c37785c70a1a135c661862f1d6a03047ad85b7041e08441148d2302c2210c0988e588fe30c1432c87dd876a1c22245c045091615360c7895e891702e414987bb0f1e01143278195049a1bbc2e387dd061a0c1432c870d0a9a0b4c5b785b7054e122a3eec0450c9e1bbc28680b90526171c26b8f2719863c84018803505a603bc0f08e27041e2eca3ddc6090ddd1e3e022850d09ba13542d084b103061bbc2e380bf1e620b4c0c7878e87670c1c1d94195832a0112392c8510a262132377c0450e221bbc39280450f6f01e474d46ef8dde24a2392c513124915e602788950af1193e2e6850d095e327463087251c563a1c0c18f5d1a260bb4120899e8b6f1a6c2898196832b143425681ab0b6e339c3274183832a060c00c464f8a1a21c47438195003116565c38f3c84a3175c36b86850c9e16541284799895a143426b43b3895a0c3c1d9478b861e2b423c2c55511311d9e28681db03c209b47708b6e8e4b12bc673471980ee1c62390c7eb058e1e9238ccc8300ea2dfa071c0e312a210244a046ef808a1bbc388c28d19411bbe2e886ef00891c262e68f348ddf155473246e987961692371cec900911ade28684dd09ae0c3c654469194ce2b1c06d8b088cd70c1426a46598a1a192e26e830519611906313836e8407107c101462f89621422313c393071e01ba30fc06b00da057a2f6c83d057a239a2f5c7f1057e239a2f2c22b1bad0116022892289f30b1c3f84045808a144449244f78752100a272c867142111de1d88626851f0a3c14343f380d23bc21f8c03502610f7e1d585a487672e1c72740eb85fa2f22072c0eb01ca0a1a1a5c1e904150c6e27282c705821f7a168c2d100dd09e62d1827908050a3e11c826f04ad09ae1e78b8706160f4a0d4c59f079d033e12080cf0569047e2cf84f7080501162f68045105e18241ef40458bda0a3c022811f0e4e10643088920823f17b4304824d076624b42f6828f0a1a172c0d5871d124206a4390878b0a0a167c1f9811f07da0a2c165861f08aa0c6c48f411f8b9606ac14785ed0a1a06a43c5850507e60c9c390859f12421c743848cf90b160e1c135811f123d09ae2d484550d49047e2c5859f023e11241c986e2835324842f6828f008a2fa436a8b930b5214340d585b70ba2150c2f58d2d17960b2c228891f076209ac21983f1035109ae1d8850d035616dc2e583fd0696353c135847687e711441f98f5286970ec427c8e6e83530ea42ac850d035616dc2e5871d194613e41a58e1d090a06a22abc0371d6d11de2ac81ab0a1a0a04060806f19f2010c7e243f19a9e14340d58dff0b961c746518485112901160d585cb0a1a02e414987d51ed6323c73d878b008a155c5e743df8356172c1f8428f8bda1824308828e876718442f6431b8892112c024881a851f06ac2e583df051e0ecc18d83f184720a3423b431b8e7e1434424831b10950ece5f68854851f0f7c0d58293051e2154424884b0a1a0eca1efc1ab0a1a0f7c39f892d1242247418dcbe90daa1a345c985a90dde16cc22b82cb0a861e2c18d850487c70cc4651431b86363e7405383e287bf09342e883f10a1a06ac14986b7125a247448d83df066a247c73281a51121125e1d584968ac31ea416387ee87e317b4304856107e20a3441745618ac219ac2f28be90dae1a1449087271b4a24721f8c1ab0b960fc411c847788ee0a0c143814105b90fc628683f08bcb1ce45fc895c8ac317b4304829303561434490891d0bca24b21f8c84b10aa1794424428f852606ac2e5854d0a1a0a3a1f7c29307dd0a3e11c828f110a0fc21efc3a50b96158422c85a107bd17b64918515125117961d08457081a172c1ef85a1011a0a1c16580a7080d0f7e2d485cb1e2e140c18d854307be1a44317459391d60af4420457988c239ba1fdc3fb0f0a0af43cc456188b20e9414182870596029c2f6454d848a3cba27fc56100dd0ece2e586ef0766150c16584fe892f38245c444438886239223bc16d03220c74120850d0b9606ac143866d132e221417a8f1688870af441d43fb85820b1441543f19e2e0bd479543bf8cfa3b92147c191051d0ece22b840d1a590e9e408834d8766255a191c6d517261b5c35c847f1dd233ba167c7b7058a2132166c05b062905a617f8cce828b05147328145115216bc13184c3124605a44948639182a1b5c35c82cd059632640f181ed08fe249a0a2c92302d2051426188a90b5e098c494882f05861f8c16782cd982a1b545c9861d162633bc2a189251eae249a0a2c92304c6000c11d832302120b340a24323924605a4131823b1246130c45485af182a1b5c3568929123e049c48e8cd302f638445d28925094a17242d283b3076a2042112c7c707a1) (q (ReplayFast.packedGroup 6 0x179a247c423031608ac2e8861108621de408e8b8510ce35b406381e3066e00a42e986d70d72123c255852d0a9e18240ae85e70e7228344ae45e789563acc4bb42c1949a0b02247c6090daa2e4c36e87ab12aa25e44b78731130e1ac424785e71825219e308815d086218ec243cb05042a2bf2211c5d108460a841d38779066e121c71f818f0052174c36e86a109d70b3c104c4ab1142151432281e309d6089c10481a11edd108e1d383ff831e108c183830f07fd2146451896c905b0bf421145138a262262317c4ad0c5d047e2cc811e84f3167413c44838826120a3f3cd5b03110f7609e83dc8cf3005433c47e580062752335c4b10cd51ede1d6888287cb0f9429e4629876218a23d6cf0d04b91de63bc85d1051e0a84014851d14262d723d3c2c30fb51de614787b7074d14c6153853118ed0e9e2e8814486471de4387814910710a3e2e8828f0db60c8c18d87671b0202b2191cbdf051f20b414787e501c213ea147c28f064634945e14323905a00a41d383230f4e05ec0c986e1086d1e9e41683a706361e9c43884368f4f2bd42608850874f20b4147823b0f4e334c0c88bc5020a0e9a3d3c82d0f5a00a4669817b03261b842b046738c1622fa147c029105a1f9c416828f0ce51e4618b88768e471e4416387da89c313843d346f98fd20b1c3d1431789520c5a160c6f905821c8a3f9cdf111c10a3e014882d051e1f9e1918bed10ce34a42e986d70d0a1fcc21b851b095a064c77182fd1ab61f9c15f88df179223823f3c7e717921fa23f9cd290ba61b5436b852f1d121e6c25482fd02f6108c3f982bf11be0c5c47047f38fce1fa451187de862f0e847a7831686471fcc15f88e8851f219c147823b105a00a4375832303fa254c39788b50152334c5ee8bc5039606cc0e28abb15be085457043238dd60c8a43dc10510210c8e41680290f5a158430886b5051e34a42e983230c1603b2375c51b0dd521de3f382c70f410a3e11d85cb03560a341478e048fcb20b431c479f8f3e0b1c3f247ad8fe60b1c3d648678ba21014069829690a31744056482d942a20b23cac12712c9141e02c879485f70bec2cd850690970acc4b543258b9216841928db8907707dc107482d863a01e4377405d80ba00e20ffc1ff18a1142e4da840913510c96192850a8b1b174420283cf052d0dde2c6837685cf2f0417384029057064412e4813847631440c88cd2824716bc2e986d70d7212a44b982130245202e16a806e87b30bf41ec480792a63f0c4a145b381c210da0cec5470b65062621183d1033a0622401c12f18222c42364c13d0d9120067388dfa8217042c400844d0b463bd2400c10b089d1ff64b881da8ff33bd476643378b560cda13ac27508aa280a3fac9fd014113e627c87aa8633043418c462d849218b23ddc23b17b11ece15f88e28f3b26343fc479984ba0644728478f814217bc780478b86ee096c38cc5a3047e251a2edc8ef0ff114be45282bf0fb5144e07080a081db1ecc16387f8805300a4076851287c738ac1e0c5a119ad03b630883e3005203b41e080450ba214340708f1301590f8e07680290c720f06022850d03b304740c5822b170a08440ed81d905322ff219bc5ad0b5e2342190c1051dc204bc095809900aa127c6cc8d14832b08ac2ed818f0422182438c40ed81da0654014892481db39942e8821f005224942888922817b02844fe8898805301142e8850d01da00a47c687ba805303b402285d10052184403c8144805300a40768e6511220f8c190817f031a2e1c0bd80451246249c25480bd1c6e0f446ae82fd0dae1ab426540bd87c62484001892d066e01142e8814517c202f44058f50866f114422a8e07123d0c8601480ed1cca22441f18321008a17440a2822b0a1a082c10881e303d2016c3378e5f170e2f841e88d291c6e0bac2eb8d4b0dae1ae4491892712320f0448f4321808a174401480ed1cca22441f181450456000c0308a01066e05fc72f830306420dbc2bf80bc87c71434788878b1e52397a076c029008a174407681451d36064c1f1418983122e1a1f1c50d1ab63b020c2cc710a5e11441f140ed830a38f40c985d101da061630880450ba219cc0c2476783260dda190c3031f620db423c8048817b17243b3818d02fe0ea411580450ba21434190858b0e36091c7198be1054202f43c2c31507a102f628685c90726189c51080bd1dea047a3b3c22b008a1744286821117c219ba386ca1b08a62822237c3a90892113c1ef846f1f9100a601480790e191c963fa82bf11d51c3674d802903261e62375c1931b690b8e228838713350aa66e7887c81db18243c24029800601142e8814505c61744014861115a500a6491891b125a0114171870d0ba2061437580ed049a1e3c392811905521844058891d00522482392c5d70dae1a1448e879d132a1c9a076c045115224744178927074203b2386c7250ece10da171c00305c61c3402287f18ba21eee50a81848f1f01142e8840f03091b0e108866f97fa0a840f042e3925a0b8c02285d1028a184456742e39246011445485d1008a2fa436b8185028a16a4286891b105e249c162823509521e74366839f0746247c6938bad0cde11443618d2d05c61b8a386c70d178601142e88725086e05143b3c7ef13fa0b1c3d44725808a17440c285ef0c711c3674d8bdf008a1bbe2e881848ab3) (ReplayFast.packedGroup 6 0x8410c40a98042020c5eb881481070084041828f024602a40b2819319a604720b2c021015219bc297411d8fb622ec45b8177114902a6091808301520a3c01080290c16220436b86b90239048e30880a9804207ec12881230042020c14780a9005217440c58165117622dc2d588210412078c1534251804207ec010808304330a3c01481d90456182444086770dad082645988ad116a18c4455412381060cdc1d380210052020c147812283f703842974123844a0bf419b8609116a235c74440838042020c076c7a71029020e0108029102a1c7c09188bb010619cc4b982171735020e01488bb0bb21b7430c86d70d721a144598083115a027c6f6831f04a20f1407682fd02f6164429888aa810700a42ec86dd0c321b5c35688b311760af407688a511563a0404188b48247174409188b5095217443eb817b0d861ce20bec2fd05910086010892681db0e2410c402181da00840be819303f6334c18d41fb84ca03b40be80a9005216bc0fd85d30daa2e4c36b86b900420aac1f18193051e00a4305877b1ac2334c0e8872b04110aae2e883e3032610cc15582c98782136a155cd6119ae07442ce8719144a0a8e01a8e2e84cb03b41ff817c84133a6410441fb82fa032407641a38e060aac3aa417d80422264014802101da17440c780790e7216bc2e986dd0d420a842758e3e804300a42d785510ba61b7430c86d701da02a4010828f03260cdc0be81a319a61c942f588210c8a1e740fd8d590fbd068e305802901c216bc39285f30bd612ac2a28d69104215dc19881fb1eb61f7c3f583a30ad505f619b81930b5e174c36e86a10dae1ae434285d11b7e05940be81a303a209720d1c1f5066e28947d4805b03c6116c17e8ce31b9e013c4b38e9912c505f62d781a31289059630981931b7e0cdc2e2860b086605940e88cdf0f5a0954174871882cb07d419b8193144a280402d845b06260ba43c540218aa203b42d7802102ca05f2104c9870cb62e6a0bec5d1054200a42e986d5172602a434d80a10eee151c4b98b9b18e2089c165845102fa065c28d85c916ca2f4c79c8567157628841938301140e100a0bec2131041059630585130043174415080290b5e15442e986d517261b7435086d70d0a03b426080a9031e01e424382270c6e1ac4010817d1082260c4c882bd02ca161476288ea82fb08244b9898682cb1cd44448966804316bc30586b103f217442198b2116ba074c0de8a67165200840b2817d0c8e17b41518eb103f20464164824f04c918de01485d1054202a4076818f00f2121c2d785510ba61b74350863d0ac6184c20d8b5d16be06f431b463d80f2063c2e882a10b8a182c31e85ed8b2608242f646b1929208244a2463d8752108c600830f1e29154607685211e26174407687f5024714840c780791b7e1ce2076c02901da15440918899051e13e446986b48aa3048c07685510fde25f43c7828f12f220840fd864483cf08dc411417783ce2082076c177024600a444c828f113216bc00185d30daa2e4c36b86b9063613e43dd80ec82ef048c2d7802902ee0a3c30485510ba61b5c36a86b9172625e44c087bb086d1546091863c82ef1e3c091c9230b5e00a42a8828f0ef2000c091822b0ba61ac436e41238b5e174c36a8b930dae1ae436e877b024620740bb477b930626443dd8b8a8ef315440c587790b5e00a41d3822b14021ca622e89188aa316bc01485d10ba61b5c3568d5702f61e6c01485af0ba61b5c3568d5702f602a43bc85d10e52154439cc2a10e7115462d785d30dba0b3c2a88e3e8e5316bc2e986d70d5a355c0bd8d8305fa1ae434286d508ba12a429888310e5224dc04f857b1aa20af41cf893111ba2eb475883310efe24ea3bcc91b0ef21fc431c8029015216bc3f885d30dae1ab41128d2505fa03846c184368d631ac4792892c8ef31de43c788988ef300a43bd80290ba21de43cdc3a70d8708ac28e86c28ef3174415087790ef705ec2d7879b12451de61d387398456121a054c0a9124d047646488cb0c8a047474c472b83c63ea20ecc52103b119de4648003118e33fc2a788ce8cdf17bc463409d813a19dc3bd463d8ba217bc131463b8f3612a474485e782f60bf429845518a8a05da08ec1e3044e3ea2054c8a9023a1744014842f01520a3c1508b5d0a3a146c1d340a981522472064c1930a4236fa054c727023a34a401485d30daa15442e8842f0152179c06481cb12360e844928d290ba61b5c255856b19a6236a064caf301923dcc09a8ad514e2036c58f45518ba210bc15085e70e561cc438783a10aa1179e2f38f730c79179e31e80c9026a1a422a8c4ab0af5068e25585510345123e5c381e91b41047608e88a88847063c7a4411d823a3a6c2e887c7066e0f3c50983a6866f064c3f3411d823a1de419b80290ba61b7435085d1124e249448e872708460a84247852d874e24a40c78208884717440c584230fce0e9a247c5d10c2210c4359863c82eb22840ba8644890f082c1088b851edd108e3e386111ea9047608e8638864718441d3411d8ef21744211822b023a063c290821103b219ba08ec779066e00a42e986d70d5a174408e82a1090e05742188b090c76214419184a91b060bf45eb8a1d107d121e3088422823b108c1158779066e00a42e986d70d72174408e81e3170a219c308815d0862123c45b84870c12))) (q (ReplayFast.packedGroup 6 0x1d22110c9dd135e11644dd4209845e3904627407380c601cc5124005800a14f2058c0b10cd221844e542039bd608220fdc1fb0405082671d89e484072814518845904e507ee2c4827704e506664eb89e0832b32a46a78d8883130c3c66c41759a8a339430084a282db12ac2a7858507ae13a20b4c3ab04420bac227413b8a8e0aac63840f3881205b2051cbe10311008601088a8808304247b240339f6e0c247d5819b145d00860108926805b0f646e740218042099401640218066010418d8041006615842d78021005a00a42ea86d70d5a19746ab4041806600b40518021027610840ab813100822f7c14c80f2827700cc010802d0b5e00a42ea86d70d5a0ddc2d940638332096c03185a11471018e0cc825b19ee1684603403380421b6c016c02d113200b401980a300420b8c289802d9cca0084016885f02ea00a401080a3005a00cc09d8169040601e40314175805a0084051847702ea055441341758e9e01ba0b4c203129205d403c8944827700cc1d340bd8952333c2f38d5680c716bc2ea86d5041205d44b1881712dd00ce05e861100660084051802d0b5e00a410185d1043e1bdc70f84130ba61b5c36a8b931c4a018c3048e49027633ec1d18bcb101a14a432f413b906e0b143d2406387621824724813b172a114403184488277153c03c82ce806700a401080a3005a39942d78be10c2200cc2ea86d7027625b44b08817128504ee35c85d1159e18ea019c4770e9e08b4500817b0b5e175436b86ad1aae3344221402d8042028c0fd825105ca00b46928168805b10840ab860b026204ac01680f1008204ec669803300ce2e8c45740418842013c2308041133505a62d7802910ee1e7c0b481950ac10b8e30584210b5e00a43bb869b05c61752128c02104a20b94207847085cb3994128c1fb014616bc01080290ba2094410f85d50842182c0148929125a0b8e36a8b930dba18642a38ecb05570b8c2ba4209929221044b382091305094648c82510b5e00a44918a3b199d09460fd8d25014507ee0fd802101462f844f8420989560e8c2bd4195832a0c6a0fdc02104121d9c0fd8e64847b24bc6e7893083f7082401489210b5e174c36e86190ba2087c0fd4209805208242d7891b0e52248a104c02117c2028a0cac193149105b60cc816c82fb168411f823d09b60c14710416d82fa2f22054cee1015200620a6c84708122122075c0790a420652056c5d1043d028e05680a30556008414c819302da0c6c14c80ea82970e9448f40a38646028a075c19904b9028e0568639015a0aac05180eb19aa1fca075c0a3055602b42d780291702174c36b814b03322e042e986d70d0a335c66985a11be603ac26d414b87fe1a5437c83ff0636138411d8cd3178a03e43a98721021a3c1c5d541259e0e0c3c6dc40a3805216bc5c085d30dae082448e80ad0daa0aac18f891d074e02b41048029055616bc5c083010ba61b5c342814d014625b4403812504a2052a051c5d30dbe1a9c36a8b930dae1a54667831705fa25046f980a305ca24fc304894d1826115c16586a51f6a0e1c74542098b5e0aac0568b8100520d2c104856086971b6c01042098952333c10487d6863f1e442b043018baa1b5436b87a30f520c5c3d042ab815a3992128c4570c1226020f3c01704561c6c1a540e382ae04c402d8d011e7a10946c240ad81c600842d780290baa1b5c05682510ece055c09581310ba2087c0c48dad0d0a079c34d80a11b5225ec1e182fd0c161ddc749889f100a065c255883e83cf16bc02d818f123a1a141d08bc91caa129465486cd020a079a128c91b0313055c79e8425026204ac1e98d0b061e0c240788b87005a1f1478840ad8b5e00a42ea86d70d2a1ab40718021031236b4056814c8313055c79e84251aca0e7c098812b07a603e417e8d8312c22e7c21d893508a20d9c4cd40e39242094401481891236038c15580610d3a0e8448e42ab85560082071c02104a21d9c0c480e30052094448d891d0b5e174c36b868507422f2417e85af0ba61b7430c81fb105e145c11a8db712490b263d987ec85571d9c28942658ece0082128c0290b5e0624071826504a2174c36b814d92461a140a6891a84cb00a42d780e30ba61b5c35c86ad128225444b6845d074212a46c18d57126615ac17e817b11c614c42f742518052038c2e986d50dae094407085130b6617cc18b88e1057e1fa2128c5d30dae1ae431d80611286254c1d0869c83132e040c44221875639f46f4420982f620b20c4c9210ba2062410482198aaa184a104c1890b5e0824056c0290ba61b5c35c85d1015a248c31d85ee841316bc01485d30dae1a5448e8923123224b422b822118ca247a0c4c02900063c1c30482090612062466c87710a2508262d785d30dba18640fdc929123215241aa4021924e22a401081fa82ef0b0c387402182ee08243858021080a0b0c069870e8413008420c841102ee10144908d250fd20b0c069883483f72f0c0104177804210140bb80d3178505de0bb872683cf08d40f34177804210642e882a10b5e00a40bb818f00f21ce42ea86dd0d4214b44924177864624820b2c3051d15048e2198946823b2eec02440a9820a1a2c3e54083809a39046484021804222e401080a901061c8a054c02900420474054828f031622dc45d8d8b0a8a208436e81e30c32358c105411d8152) (q (ReplayFast.packedGroup 6 0x334c2e88073063a098a039c0ab00c602ac0c5831d0042327428684af07c210fc17e8a9500ae17446b086db07fe335c0e881d51d722f1c2d1859d144a00ac65c855f00e6182c02a87cf024601bc2ec80c70dae1b7436f86850c321a9c63185d107fe10cc3e780211972150c64e850d125215d40648a4d04c903260a3823d09222482039c02107fe2f1c5128cd70b3a168c257843f0ba201cc64180690186095c1ff8cd30ba210bc14b82c0815703240558413051d02ae0648711019200841f080ab060a0c346dc8e9c815703240c98cd30192008425783e1087e015c2e881d9053202ac0928eb904362f1c75c85c50abe07c46278f0504af182c0914125824a39fa055c1d90532032401080570ba20cdc217829707c2064c19b8eb9193a07040e884af0156086e0f8853c8157096c2ce85a3133e02ac2fc8257043a086c5974257964e085459b4255966a08545a242258d9e372a0ecc0c9032600841f081d9024a09520ecc0c90326096401080c903260f8475c8bc7095e168c2ce882b074903260ec80c883eb206c0b8cbeb089504b662381710031032609680c903b308e40fa82568193015c30581f500421744064822507160762112c0210ba203240fa82c9044a097412b882b04e90b261d580210ba203240fa879904ae12ec1a383da844b00842e88224856b17142db422581920c6a0ffc28d0c16015a0fac28d00ae182414683a683b3103c16484370be6120c3fd40c980ae1824064412d8c12015a064cbdd00ae334c0bd8067025a0324669814500ae019c0e581c919a606440bd823b19e63bec6a081d90b7214544a289630e6225bc2ec8483074624dc73b8e970d66364406a41d9847633cc6698efb00ae25844b688b50e5e2ea436a868d1da2254c27881f4828b06440c0823b19e6015c0698e5f09e210c2096c97d0b72260a079cc93021227a42d240c997ba015c2b086b50a2a1c8c2d78cd302f60d2c033c1cb03661af202bc409053603cc02b806703262a5401082bf00ce03cc7e081d880cf102402b829b04c5015e50a80f3019203cc31c89fd0c720514204823b01e60a6c229861100ae096c11280d302f606040c880a905fa0bbc36782eb080a169c29d854300ce25fc09686ed0782279a096c6ad0996129c4c2406783fe175c36a8b930fca25845e5896c80af03cc308840905320a6c3e7812d08120a6c31c805708a603cc3088145053208ec15a84330622019c2a1894b10962e144bf895915da2ccc16d8cd3039229bc068874885b70f244c286890d06129c34f8b93098e0f1427183c080af015c16d412d8c7203cc308814508a6334c0bd812d03ff16e4492412d825a1f9202bc23b01e6212c29b840905360a643088433028a0ad42bf836906d607fc23d80570b9e314c77a840080cf18e4079861108120b6c669819103960714033858b09760f5c1b8853a85b703cc308823b08120a646ee8cd303eb21ec74b41cf8e6e0e443d84145942a073c079814513f9073e50a814508120a6c01082c6828b1024079851d0aa62a5c25a8d870366334a079c45905b605140c98409053603cc010876f039e18cc2b18dbf03a207045a082151661073e375814481e724a4204829b08b203cc0a2841307c2064c64e81c103a20a640e783ff057d073e3b782db095e10fc22d82bf144a07d45008ce300b60c4c65c861705da01b41c180c319ae1674201842f052e073a22dc2bf144a338c65c83d900c6320a079c459028a104c1f084af087e10240c98c9d03a2143414c88d70baa1b5c342845d08b60cdc2ed8a2503ea2804671805b062632e430b894d05da01b41c180c301e6335c2ce84031369116e0a2845908b610240a284130326327422c81d107c20c6c5128ce3006a32e41ec8c83060a33da22ec409028a104c46b8193193a14342ea86d5172611641f081d1066e11745128ce31972150c0a9861c88bb17ac0a98b1288b70ffc18d44599d3e0512229c23b02121fe4520412d9286258476d896c80cf334c0c8818104762044770810517463b34033812c8697175436b86b50ac20d2c27c42b595763b340a082b4858f1ec416387f6887f33ac23d853a84e71b442508130828b0514204829b12550516204829b028903a6074813081ab03541398a4e857f0afc3fb443b8e7a12243a14419957613bc6f4441383263d7a1b6cbfb06d909d60c5823f036209d475e806700d2045a15fc2bf11d9103e3928515086d10265ee843e84c304241db8347089d035e06b826087c3064c11743db8b3a267a1c5c79909760e2c19f43d980d615a217dc4b705f50f5e6728f1a878b27744f385110fc90f064b485e880cb019410543a5845e39044cf43a18ade263a1c8c14912e90e262de839080f701ec1084275847636e41c5827486ef147409084b5152e154c77e426184c21c7a1b2c069046109d62d0833f1b7107ee13a81fa869b07c4002431f88f20c7a19fc33f0a810d2e3568e1086473b0c225431f863e2d6a13ac32304ea143c34c870c84eb09d450f845314150c8e191850f09c90c8e13a8a2c863f161c1ed86e508a6283a18bc365041a14e441440d58ae2036c06a8aae860312d4718834d00310b966c9861685c712d47e342cf864e0e12155c3950e9226cc46683e104ef278c4cc8389139109ce52f8a5684cb1d1c39d83890e81080e1ea87cc8333080c0cc4251874e) (ReplayFast.packedGroup 6 0x10fc6454279989a110429d400f991e32f4120827908da003a07ac29310ea10840e180f485132dbc37881f700260a22146c3a9060e1c2412cc30f046f0c1c0ca421b971a1b641c24219875232d43408eaf060e0f320ffc9cb081a26d20f8c3ab03e20f7a0f7c00d036106b626d84dd037a02320c4c44f1ee2112a0a9c2430359050e0f08f2700621372076c0b9084218ba048c1431bd101ce0108051112201cc04880510d8a03b2039c0730041051e0fb8eb91d4903ce1238a27170e0c8400c407381e6024403985af00a207542e8822f0d8a0bf410f85d50b26236c15e8839046e20c2081c299020503ce010807301220144117815301e6051c0c4830f060e02840f78e5e831308bc07981d50b5e17440398a950baa1b5c34282fd00a21bcc34d8acf046e08f2079c153045e12bc048805103fe062418380a1048e03ca0ffc153045e02440288eb9178e02840848ed3018d054e0398091029b174410c40a98dae1a1442e828d046e0a42051c30f060e00640828ed480e7008405180910c160aa4202829b0b5e01440ea85d1045e12bc362823b0baa1b5432980a910e20b9421f814d178e054c039824b03fe08d42328e56829b1e4c5134073880a054c412814d00e6119472940a981460244305823b0d8a08bc154840500a2174443880a91786055c15f40a98312289a051c0210c160244257822f054a0a6c02885d1015221c412c82e5069a01ac75c823101460a8434940a98122174414d84af045e0a941548405015221c45e382e500d635146d6822f095e21c421f823304350a9615280208553008415480910c160a6c362888d05550afe413812b026218a4083805b0b9e3dec00c42ab80a221044388823108a356441e42a98042182c048829b00a20aa405080a9845e0c3c1838247015212bc2b6887104b10aa6152822f05fa07542d785d30dae1a140288f0a854b0244117805101420424130860b1da63a444f4838d0f950a6e056809085331b5c3428299046e24246e789068533243c6e7890a820724446e7890c803b04ac0988827020e040c02d80d3003a031a148c2a910c90a3e32a8eba846f1b7430c86d70cea08da146c8571b9e216212cc4af170a001210dc4af05ca01b4061821b08020e0c65c41f19f920c8a048c02110e22a540f88639095e09640488341014a032c30b838300da160a048c021095e08bc048863884b30084257822f03e20c1431c8c070016024623881ed07c9002e1a080a5012207ac00c83b9089e32dc04a800a841307ac00e8c4f0aba0d220f8c021045e18e423881b99f5a00d41b1400f845e12bc75c8bc70372003c0f88208846f0d741aa8331046d094e1b982e484a3128c1c28158847707ac3e842378a8632e2119c13102ae184a112c747082e269210dc2e51f0601b468241ff8b9e08920fec9a9082e1d2a0eac50d193a00a20dcc1f11eb106ce08b8ce883271b3c0a2419185ae0a2a0c5c76306661d320c0cceb1b3614fa0b9c59f0b8a163c302414582d631a2092c4631d79034e2af806e818f290c2fb812c815729c44898aa680e716bc11b817280cf16842b9405786823db4226859f0bee0292028cbed00ae181c06380570b86014411d8bdd19a606040c58067039606cc5e28073020a204468982f50f7a0bea039c1b900a301cc06380ab0472014414685bb0f3102ae0638057015601e4001405180a201ce14d840880a301440398d61057d014610d805103fe0492028c28d0532031c03981ff028a08cc12980d313da252c49c80ab00f201444bf898b05fe12a445e859712b5051665580aa80a3031c14680570b86156c7cc814518f607544ff8345068e01420bec035107505162ad82a503aa3e62063c0c70522031c3038056818f2fb402b8609032628540c9828f02fa01cc06381fd12fd03262a2876a818f064c06380570c160a3c11d8cf30d6605f40a28cd303222f7474b81c9020a311c408833f1bba032415785f11002204c5f8825904a1051611d814504b50a3e0c981b9942a06e20bec17d018d064e03982ab051e015a0bec19302fa096a155c21b018e182c092c0ab03161b6c09240bb81761e1c79840b78b8e02da151c22509b50a5e25d80e0818f031c204428f863a0afa13ac44b02860c8a12ec1a7069908fe2cf84bb0f09051e32782eb189d031e1468057018e051c0c58dbf0005051e1468057028e064c00140d385320a6c21880d283b32aac52540c7851a015c30480c6824718d436784be818f072c0e8828d00ae0a6414d81d904b60974305812300e60a3414d829900ae072c0ec825b047e097430580c6824708fc2d0859d0b4614940918a250546136a12ec29b07fe149212cc4330f9e2932063c4330f9e031c15542578b3217c429d421b80e60d7a0ecc1cb028f334c0a341b980e60b1a0a3c29b015701cc15f400f8022003c2af81f106921502039c0ab1ac202ac18e802100ae01cc2ad818b028e37740ec86bd0372084402f8cf683b3051c055831d0042015c039855b003a12d42e1818b03a207041e3821100be0c94180414781560c74010805700e618942ad8f990b86062c0ea86bd1f1e0de415282f100a301440dc821080a3156c7cc825b19ee168c028806f08e6051a0eac625096a170c2ad81c1078e39a45d8893d08da051e1ce8d09089504962838061100604c2064c3430abe14ea039c0ab0316)))) (q (q (ReplayFast.packedGroup 6 0x2a412389f50566202c069833b0a7d03561a083b10e9e310465b813f0c4e0dac063c05900dd02be1d580af1799014e1a080cb14ca167c02940b783da212a056c0150fb902ae25c8152815312ec19f40a380260c8203fc0511711014e029888f0c4501ce31581a480db07b47d681b9001a004466c804f0b42331465d404f81960df41a4403f83da327c1598399000900962568793060e009410483b2804b0eac727402390e2003a00ec5cd017e0ed477b400f80460a6403980250b8e003c0568395003a01b47a4830f060e013c6a7807f007e10141468a270e7e004c0d38293036230c405b805500de17ec2fc821a807f174402880730532009400780ad00460e5400e806d1e920c3c183807f1a9e171c02781d501520f2c2d284b3099e32a441d8ea100aa028c01f8bfd02c202fc06a835881470f2c7508c3d01460a4c3478b6f01f902a618783071a9e171c1468a270026069c15482d9032206ca051c5c717c23b7407285fb0bf2209c10d806e80ff207c0f480f280db17440118acf05320074012807300a201b444884db09623a9426e82d31dc2016c0d6821080db0a6400e8025004601cc02881d50ba222440fc85c702320904169843d18ce016c0188211026201fc0b080cd052630c465e81bd085202aa027c307061e353c33c8ca907bd0076007802300a2144a007c073004a171c11784af009e003c18783071a9e16940bc8b86801f0a640278023004a08bc257843f0ba2182400782fd00a2075475c8bc700da1f3c2ec80a9045e031c00e805b1da604cc35f406d845e2f1c75c804f0ba201cc14c80250c1212bc21f8023052601b4076840501462b4a076c22f001e182417e805103aa1764054c0a9057a1b5c3428102814702e46aa840104f209a2036c293019a07e411781190522031c2148ad300b600c4646404f8532008c012822f095e10fc27d800f80e608bc2e882fd095e171c02881d504821b1431582d3014616945e3839f0546186c149800e804b008c0a682988047182c039829903e602b4011805100da03b47a480f5004a340c0ea80510816175436e86a10daa2e4c2c9816d03aa102c2ea86d5172601446538c7112e6089c10581e310420882012c0ad03aa01cc0f980230532013c03680ed1e9203d420585d50daa2e4c36b86b9171a0c3c1838d4f0ac6014433c83ab071a32a400c81a71b8e078c16e8289004a084402a8cdd0b1a01bc24d8495070a0cc40a38ca7030a208442a82bd1229051e20585d50dae1ae413e89891572225a07ac307061e0ea420d8709046d03b61208f49061e0c1c07984b303d23c7a036c4fb00e607cc07681d500a201b2076cd250045013e2b1815717c2359479e84251e0e0ebc1e9832d069e0c3c09881750b2a04ac02781a7091d01b620585d50482065c3bb402380a2008c448404f822e3e0409f82508047008c6d6804f03e60a64039824100da295401180ad0ac6174407a842f01da136c1fb8147009e09cc076c5d103aa02b407a8023085e013c0f9829900e609040368a550ac62e3407681478942126412840ed88160bf42ea86d70d0a1a5407640f58532013c0ab80f504de136a07ac29903e602b4011840b03aa175436b86850d2a013c039824100da055c17e80ed925208f40cc80ed13c226a414789c081db187410b89f880db04247b282b909b607a40c48ed30771013e02880a103aa07cc0118dad00e6014412082528047008c03985cd03e60a6402880a1009e136c26e859f0b4212cc258883b00b6006405f8709092a3874195806d028e0b7410581bd0515013e02785cd178e06c402d831305da0ba423481170256127c24c83f8809f19e42bc804f093e0aac26d84b31952016c41d402380e6173405681f30532075412080f5004610140cc823309b6167c25880ed0e1208940fe8ca900b61e5c4fc4233815a07cc14c81d50ba2319c02d82110466089c3a282251dbe07f2011c29910de07cc07a8a5500e6173411d84db04de136c258859f09ba130424f87091952016c10881d103a6299c54e8b5300462d2a139c4db04de0a620d6c1d1035909be0958131020a016c654423b815a07540f9829900e609042b18c6700b63b4c107821102620abc24f8499125a2df40e88e8481eb01cc12081f300a2075411d8253178603b407a84d884a71ddc2ec81978daa2e4c36b86b91dfe2f640cb423b815a07cc14c886f00e609042e6856300a2075417e8c670db200d40988157178608ec1cf85a5099e09cc24f84990c5e2ddc5538b5d16f209bc1ab8b7d127508ee2ec86d70d0a08ea056c0ad053107ce305829900e601440f98891014708bc183830f1a9e12bc36282a5014507ce12981f31785094e12982bf80a22242155cce30261094e2e882990aaa0754117807300a21b1415585d90dae1a1417e825285571b1412085d90dae1a1417e84af0b9a16941cf823b878620ca0f9c60b0ba20a64257855500e608bc0ab81f3055608ec6d642ab853208bc2e884af0aaa01cc0ab81f3047601440ea82fd1122176436b86850d8a094e3bb88330d36065c6e78bc91cb636744a7423b82ae0c3c6b284250b2a08ec0ba813083e7173405c842103e6094a0b6c92d123a249c0b689248553171c1498c310bf21f220b4c10d02d1086620f821882f3069c0bc42a5834e15b214dc9b508221d2a14cc0511cc90a46257846d0762) (q (ReplayFast.packedGroup 6 0x2b1c02e8bfd03a60734021820104221bd202ec3cf0c062b1c04f805d05b201cc0fa828080bb180c5338ac7013e10d40ae82a90dfa2c243488b5f0116054c2b18af7014a3bbc531402f801210c4215860d005e07cc046821b0a3e17040a3822507a213f41428175002a09147be8e7501763bbc02e81df14422ff403e806b1c71017669782dc805f0024218822500ba00bc2158bfd01d20f42017c05d001222645fe8431044a170421583d100fe071c0178069045e0b741208887032501fe218842b044a0f442ee84fc80bb0024218805d044a0b641408a630d16380c16e405d801210c4112842b00ba1704048828114c60a1c4368e0302e1017603f8009086208942e081470c1a10ac02e87b7090a00646a78bdb05660a1c777814119760b7203fc0090862089430685c1085601fc048849714c6075c701836503e101fe23c84310b820024112860d0856017403f81d7036602c4110400980121744218873f008a2d740e182130ba210c439f804516ba070c043c15d00772c245338ac701123bbc01d8af6801300243048009014208ac043860d08620f5418f8cdd158e084c38240a19cc2002201cccdd158e08ec4d340098356080c00486070142031401c8e650356080c767842b05b202bc1d580731121031601c81ab0406070c73280c50856180c10940c585b202bc2ee8cdc815f11e4160826480bb057423c8265016229a456480db161500e60d58203034e00e4767805d1cc902860dd8087836a3ee202ec061085604c409780fb0f6e017409980dd0616397c133405d8406170405783ab0566216a01cc1bd036e28040ae850d0356068401c842b0c060fd45848ac7167a214424081a3094e085c1474039836e070c0d3805d02f200e202ec1ab0406069c1858b870bba0f3a004c1ab0406069c043800900ba3b3c050842b17fa06d41ca80c519b211e40588b6116462a7c5a6835b16a903160188f7d062a011c72082ef00d60fcc30b8ca3054902860d582031d9e10ac44c8ecf0356069c0c282d9033e09f4092826902ee038202ec05d010f06ac3038202801301740628bfd0012010e098812f02663dd2004c0c517fa06ac1018ecf0856069c0048a2f06de010c12940098356080c767842b0f6e05740628bfd03760ef42e08353034e0684018807d0796011c00c8d4f06d601a41f98087056616941a084a50a72028406782cb0012046c428897702921ebc3d5850f051d05260a486f282372c340fd8b0a80131d7400440a182ba099c16e811b014221443d5821d0a1e1ee210ecb39043a2d22062c1ab04063b3c21580c50b823b3c0d58185033e01fc12080e11d2e033c0bbc59f055e001202ec1c300ba10ac301817704270b64044417782ba1a4456381770de9080e2188202818b17040d587b702ba069c109807f092e38547b4859f13860dbc12e800510d2033c15780c50236294c37d42139d9e17040d58353077a069c0f0823100ea0fcc01c830b0796006404382b3015e02c45348ac91616036c00440a19602084c57f400995922a7c0048b0a80bb06dc0e181a701422e1c44c805d0756099423c80b105b236aa050c1ab0a4a17040e180a1052e226403980cf08f2099413d82c1816236aa132c479072a09943ae8b54852f06ac2928e03034e226414b81e6856709145e842679036099a007c00f05570c2426e42239f6e003a01cc039145d027e23c8b5b0eba21ac04f876113e627bc4fb42219656088c5b140d98b360882044cae514ce097c06c8ac7181202246a340c58cda0312154c1a30e0e152c24042a588f2158c0cc80b116c509d6309827508510a8e78880190336192a148c1330bf908de2e6823684eb171c2678274851f16c42be408d83e602320bfc24502fd0a362678dc48307170428c8dc11b6a12b40d58da70cfa0ba40c1428989aa135c01b87d2850b170420e8147044a09f67b483d0833f170420e8497028e067c70a81ee84f30c141868d4e84eb0c3c1e583071c8509ce3ec877484df013464882fd06623b620a7c621029e14aa129c36d072900fe12081ad197608f401f82290f85094628786c71a7102362e081ab02c6147c1408bdb011a30cc28183ed1e6e031211ec4bb020a311c38d805b06c508ee75f8852846f09147994139818204e41348cc884673b4c1e8422f97b63a9a113ceef0645086e0d5821b1dde09d4112c5c10443167c2d183be832f0b6410d40919dde02440cb421b8356082673d82810cc207d2057c3ab014a32dc7b685a107e63bbc5da8285015e2faa0f9c5c102c6147c0d584b50a060efc2d18f17070230841e8842a83cf121472f41d58482326a0c4c5cb035606220dcc4bb0a1106ce1ec8230835b09041698c9a834b079c00c40a5996e02947b683f3027e2ee20cbc3ab064506462138ece80ff121403f405d861601720c4c51d0e3906160f0823117661d7a0bfc3b50e6505e602f8a2e82eb1c6c3b48d1282db016c0f741618b9a108405c8ba107fa119c1f74153872a1304188843b04ca2db20a6c1d3039a28020a3c0130486069c772410381ea040c14c802100c208ac44384c10ddd03d60288e9a81e705fc0c68a2e80af015c07a859f01e5040e26083a680af042402b40fd9012290a07ac341175903ce1a080a51c1e04240858a4481a7034c7a3402b8c6a3df401540ed821229747698cd881cb07b41b1805f00b2) (ReplayFast.packedGroup 6 0x8a02fc133190900ce01986e28077025401d4043826e04e2018c4b5037100961848024803f12bc11f401b8eb20452000c8a9124600044958e1b049a015c74d4001911a090430785230b820a547678e87000212bc64e8c611c06012414489170dd2344c049842b016211e433e8097019a2b2457381b515f229a400f86ca80030a540c1860d0a46183c0cc80790a9a137400080430d6e0aac0b482a48003017c291854d09ba183c3068295030606642b184d703f200045e3800b049a2b2c01783bb016618b415240019952006c01a8031154629ac162800080bf148c2a684d709ba183414a8183033201e42b18e870b82183c12680e103ca02ec02f8ca90cb200c4565814303ba00bc5d9881901dd017e07085630332093402f82a515960eec01740bb833201e402186b700be0a92016c6850d2a00b203cc60700f102be14a8182814b17143df804b9f7613c2000c04b000102765c18ed0806700cc08e408583161daa024ceed09ad00ce02880490c2200cc44c405f80260c62024c085013a042c063822b00920e0c0428c751d5a0e3c05786090c22027402f80a500c2042c02c815f0c1a162c10581cd01760b7c6858fb50606072c0db8ad3085203c406b40bb8c1a1844042809d00be02940308049015e0e3c1c1858b04163ab4269805100b2073463a810d0216057c38d81cb060610a407b8008815f02143048611013a017c052810d00c20124637810b00b2057c029860d03d20ac41028bb90032189c03781651d1631d418186cf00a2162c057851d0b9d02be2148ad30b16344405781c10526095424984810e02153c38340af80121f240e180f6814b113c2d18f91077102161158085067a1c6c108820b00be07a400c408599a20d0402482f7067a0ce42228013001a09247d98ef500de08b402c83930422190430486110f96029406f8d730b9a02fc04284d1028a07240da8e7a814b092477a8609001a004c7d987cb0c221d6c0ae4049809238d422483b7013a017c0d2409d8216189c1b5404980a60144024409b8212151c23f8a3503c60cc452882b880fb151c03e4043883a010a02bc00b00ad02660148cce805b0e8c0164083827e026400c4081855e07da03ec4a900c235bc1c3814e80f3158c5b24063821207b40524057831e008a026c1ab0e9e0fac1f68cb70ace1412019c05701c100be04e873d0f6a026c423401195662ad415d8a4680173404026807d01760184097813300c60044019804d00fa12bc60386c5005e184c00581b11a2e004c04b85a51912171c2e185f504ae06bc19d8863085a27b41508ea8809b004403084a11ae20562017c6ff002300440a88155005e1e0c0c78061025e0dac153806f067228ac41d8105010500be026802f00c2063c2918f1101020a8a017c04d00c2087c03c802f025e063c0a68f110546041441d40798022055c0aa8061025e01840c78293054e28041298d0903a20c346918f111dc100be0088157043e01340aa80cd00c204640fc8079015e00bc5008fb7037a094c13c8ca504ea2b4c646407980c23c44151812f020a063c41d402f804200440268151019a01841a981f9015e280461c81bd00f226147a0802f14d61f04551402f94c21f0401740af80c2134c0448a170ee1013618284b1157900be54d84e715310046017804d002e005400884a10105013601784a1031e01340098061010339e441d404d80c20dac017878302b20ce40448019054e28ac097402f80fa01846088081015e181c05d8351006600bc3e78433009a285c151404d809a134c50081d1037a01e42b287c88177018400b801500220c140418bf104a502be03e861300fa304404085230cd602ea040cc91010202ba05dc0c5182202ec1a840c58a460a8a05dc061142d02be1cd8c90814b277c70640a19bee11f429f409f80aa3e7c4134005993607b42d080048133167c2d08098812309cc746408d80a22122045c2950f0102260cd8187003101fe2cc85a11e463c82015c02b0042172c03f4087806e05f203fc07f07a214740158335004101fe01580210356147403f80870a06147401580210356021c78b84c10da616042ab40878b3e0f4417e81a9080a1294666407f8056008403f859f07a200ac010807f0b3e121425b81ab010e0a4c33d8a62810f1744015802100fe021c2cf8485096e12e42d081a9110a022450981ab0a3a15640bf80ff19f1022630481ab0a3a18440ed81e7086202ec05f82dd1f39021e2cf84851e1101fe28e8335090a220c727402b8312154c54b851d00560ddc115858b06e201fc500836101e501fe30883970d82209a015c051096a1474304807f152e154c26085d10c22040c0438be10c8614047df859b07a2039c0158f8317de02c45b04087952e04841508b5d071210c41978da307d2349a03fc51d080a12d42a98a97024201fc1e78cdd0b360cba03fc26b02de361a03ec60d043d01a665d85a1019501761d48307061e264a021c5bf0bc500ee156824a807304c4148812e805f30446224009800600bc2e884310e7e01140048b290086036402e873f0ba210c456383cf013e01cc01c803a80bb00bc022873f0ba210c40048b29010e010e5ae81d3042a2cf201cc0391bc20a0201cc135044d00be001802f0072058c1ea831f19ba2b1c0cb8704807300bc004804307aa00e418f40438c1a089476783cf0c06))) (q (q (ReplayFast.packedGroup 6 0x17141d48a01090a01840b58a27003204bc04a80311911005e0018470802701440254003802207b451e86070c16171400383a90006014c07280a902d632bc4fa818117c2397c2fd801709ed000e00881ed000632ec15b85a10c99000e00880031d6200343058609072a181c51e86c5007a14940038be1012601440fc8abb0202004c2d0803b009e327c06580d305d617dc5d88055004d004e0018011075208f46444003802228f4003806d1982004c00d845f0005006e2e283a902d600442d0824901963d741e8401783da396465d82b704920b540614013883e106415a40118c0e001c007c0211255003600b84bd03d60052003c007001a003c00d80130b9a0ea40c983d0800f00340c6801b1b12173400683a902d63444008801d035602fc1458237000e003c5f380131a4a0f440338037027a00cc08680350c263d6c33281c5041900d630482dc806704f411b80bf0b9a0b9c089881f0c26189c1b5805905a2072c2ac4007800e006c1d48a27014600c200ec01b099900461d4801b1a22003c3c240078036195c34083a9000e1f52006cdc3003a006c00985cd075200341058211006a350c6f381ab006d00361d483cf0066007410280ab001e199401a80750086006c6928be70b9a0ea46c48d111bce0c5405f817f06ce0184023800d0022020c0374011803636242e68ca3023e004431f828a801b003416740478b9a13cc27a84031b6602ea019c3a9079e010c00e801b04b634945f380130b9a083c6c48d111c4e011c019861310860b4c33181731cda02fc0608713088e13fa023c5cd1c4e149c02381ab0023173428283ed0021011e27984f51e8a00dc30982e109fe210c7ad809f0221010e00e801b075234440078043041e082c023829900bf0b341e840478036362427685cd0752370c2428de703a208da021c01d0036362427683a90a4e004c01b84cd0086011c04082330531011e2e681d10505010e1d486e7042100de2e680bf02fe0204145401d9a4a003c5f3801b002617341d4801d0f6e362425f8d430416000c05d401d801e006c00985cd0752362409183d080230c9c145822905a1003e00780bf04b2370a007c01b1b1200dc0c7800f09660ea42ff84c117ce004c0fc862f083631fc1118423061e133c12c801d02fe010c1368081027a122c032877d0bfa041c1ca827705f200440ec87368023004456c8a5b1632034404240438b9a006c1d485ff1b1212cc01b818f0c5e108c12c817f061e0074267822318fe106c2588be7002601fc14582110ffa199c72f807701d6073c641827700d62c6c32483a0806f02e420f862e801f0ea452c801b075217fc6c484b1031e0654056841b017e331c11b8219003a2f9c0098037037a08ac00782ab0c26261413b83950bf209fc5ac80c90ed900de0c7828d03c1006e6e1824500be011c1218e41048216842e6801b08de11dc63a805500dd006e0238243048a00641748043075200dc095801a80bf33041218241008604c4202841d002620ec0bd818f048208e43c68241047201141fd86e10f11011e12182410026021a021c0130482090c02180871b85010e6928d4f17c2057402f824100260ea43db82f3008e010c33385fd012d017e12282430482004c1d4801917c2023c0ae883b00be0bcc023408f8482004c2e683a917c205743db82f3008e07143338e270419005629e87510a81004e00a801304820a6403dc05b03de382404f8628802b3494009824504860ea400a80191b86390417486810532027c33f8037008f28a462f8ce8806f0914120827118be045a00ecbfd00f6011a00ac0130b42090c1228241002a11c41d483d1025e390410385408037090423840158026091412183a90032005409f8c5f05d20f4200ac013048609141208051021e045c07e8ced025a11442368543002a011421c401588721cb468140138b9a0ea46c482e3097a12ec692801d002a06b40f681d5030232bc00c80131c39005600e8cc1083a00546928d89097612f417185cd07520f4401b801f00a600c400d817f003100c61d483d11a4a0184680808f1d4212742fe831706d50076660841d002a34946c484bb095e0b8c2e683a9003a28fc0bf8dc3062a00c4029801b1a02280475085fc80a714d406a8612806306b42f28612803b36241d483d1006a0d8c10785390532027c33f81ee802b362405c841f0061004e1d48beb197607b40508109021a014c66c8a3f006e01b2006c17f027e1194235847502260dd41bf838306f601ac122800d0026187c00a8681178e30fc04c8cd3003a1d5c3ea83dd0376082c44c401d852602d200ac01d017e003402380150bc2294c3934015803a05fc0898433016200543b98f7c802b0ed412285ff002a088c6698090817708ac30940b191b2184a00ac015001a004c2688f2c813309e426887d2812f1bc410640718a1e24a2011cb810c16025c6d680211b022e04202891d1d36008c72481571e7a01c41d680b31a020fc418a40239b5a101404c818f0045026604b8dad004236045c0840501763cf43088d6500e20bf42d180290b5a175404c884f0f2a1c5a04cc0290b5a175404c80b10886049c50c40bb8042025c6c08e6481670ebc1d68089004502c660a86dd0daa18645c9813a812f1c9c208891c80bf017c094815a812701441504079808a1752004c29500a2107400440238eca) (ReplayFast.packedGroup 5 0x150c1988e2c80370ef4003824f19fa247414f8727082a354c6d7891f147613143068063123224a403e892680170afc1de8051105e0054496800d000e1464256895f000e1834494800b0d8a007c6618ce11759005e22a8016801b2494002c29900320014006801d124d0036003860f000a0064494801b001a007e493891f053a2482006c019072a24a40068007002a001426f80190332158c5ac85df16f603d400c800500e2248c1f18e2b0082224200ec929003603d4005892300e201f2002c005003700544964005803224a42a580f5003609340028b130dda224473286ad0d8a248c708889304a1001600d824d003203d400a84df05960014448401b80a220ba00cc60d000d005e1d18d48802b181c003400d8ffe2462003c92b001a001c36a8b930dae1ab407a8051002a0a6400b892b112207b43628923001a075400c82cb06c614cc0bd80450991003614c801701ea014444886c5001a24aa00cc05500b6075412082d119760df40828c46802f014400a80171cc9005600a84c10985005e028889100a23a6c49580150042001c36a8b930dae1ae4493824117b216a435680291b061b7430c80bd123224947b18a3b005624a200ac92300a23a6c0288e6500ae24aa006c00d1245001e00a80450bb2001c01180790b5a005c16182bd0fd206b4470401780f2001c2d6808c802b01142ec8c15000e142c0288007008a305403c85ad10e60b0c40780150bb20a6c0ff80e31c91005603c85ab008a30542d68007141617640118405004a02cc1e64007802a01440038e9a802b01142ec89f10c1601e42d58045182a261c02285d9182a00540b081fc802b01142ec8c1513d5004e1f383ed18da1412008c02d04de1a8c246400f821209841d5801101da08cc23b87ca801b13042e882990042040c00780f5001a0f447be863504c6004c3328f5d06c5004e0f68a6500d21b2429f400d8b3e0ebc1d583ad001a013c0b68018801f003c08189190042130451d8d8d074e1bbc3f18329124900461d582610212039c1198246801f07e407a4003800e000c5f3800e80072f9c00383a907a2349400186130aaa004400982eb05de032c131401387520f4418a805f00f632bc1b1401180062f9c69286130aaa2f8400380610072221c1314003800e182c00880030026005c5f0801b003a2aec01c807b00c2081400f8f97056a005200ec0170022001c0018be10c161714028801c8037005c5f0860b0022001c00185c500a2006c00ec6b319d228a4345839d014a181200dc3a907a2006c00b8011000e000c00985c500a201ec00f87e11cfe0254125808903d6082a00dc01717c2004400380030026)) (q (ReplayFast.packedGroup 4 0xa5400481628003248400084c31236002c48f82990026006449480f5001a002c0018007052a058c202801f08aa0042009c0070c1a014473280f50006014401f889080030014007800300a2213412f84c1000e181c000400f800602bc003400b802a000c0038295000e002c00180af00161304001805104be0014000884c8017014470084c31242001449280511122000c0d580070a3e0824053867101160b2c005891d00e6101c3da400b800606ac003851f0ce2380c25a82410412058c306805110ea01341f58013072a010438a802f156d000e14c800d000e16f4028882f0016246c00189231b8214642568049060e0af446d805d1cbe059c0df400380a22244005891b115201444178235002a24b42da8921000e1834494800f124e038425485470006247422b819d1afa1bb419886cd1a96052a007c00d0016246c028882f1152248400a8007096a003c48f895f000602dc065891d0b460cc45f1809d0e4d002e028882f1152248400a892d001a0afc005892312be08d42da80170ca2008200bc01d0d2e1aec011891f0746005c6b58c270c2a0b2c19880f90d561a0c15b8a650036078c49384cb1a9a0bf463b89188047001c30680631252026c49340218b6a257c00e86a90d0e1abc00d8d7910f1007625284a9124e018c7ab80cb123e) (ReplayFast.packedGroup 0 0x3860f000a249400780010006001c00581910011002e28f80068013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24487 : (runProg 6 (evenMask 217) (s24487,get4 s24487 0) p24487).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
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
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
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
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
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
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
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
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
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
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h23 h28 h30 h32 h36 h64 h74 h84 h96 h100 h128
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u20 := (R u84 Z970 84)
  have u87 := (R u23 Z1129 23)
  have u94 := (R u30 Z1500 30)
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
  have u67 := (R (R (R (R Z4422 u32 32) u36 36) u96 96) u100 100)
  have u69 := (R (R (R (R Z4424 u32 32) u36 36) u96 96) u100 100)
  have good : Claims4 f s24487 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5252 u36 36) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1088,Z5796,Z1088,Z1088⟩,Z2240,Z3256⟩,⟨⟨(R u71 Z369 71),Z5396,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1388,(R (R Z6891 u28 28) u74 74),Z1388,Z1388⟩,Z2453,Z3696⟩,⟨⟨Z628,(R (R Z5529 u36 36) u100 100),Z628,Z628⟩,⟨(R Z1735 u36 36),(R Z7434 u28 28),(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2660,Z4747⟩,⟨⟨(R u84 Z892 84),(R (R Z5642 u32 32) u96 96),(R u84 Z892 84),(R u84 Z892 84)⟩,(R u71 Z2022 71),(R u128 Z2913 128),Z4943⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5323,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u23 (R u7 Z1146 7) 23),Z5834,(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,Z2275,Z3351⟩,⟨⟨Z459,Z5416,Z459,Z459⟩,⟨(R Z1443 u96 96),(R Z6999 u28 28),(R Z1443 u96 96),(R Z1443 u96 96)⟩,(R u128 Z2500 128),Z3757⟩,⟨⟨Z657,(R (R (R (R Z5591 u32 32) u36 36) u96 96) u100 100),Z657,Z657⟩,⟨(R (R (R Z1790 u3 3) u36 36) u39 39),(R Z7527 u28 28),(R (R (R Z1790 u3 3) u36 36) u39 39),(R (R (R Z1790 u3 3) u36 36) u39 39)⟩,(R u84 Z2705 84),Z4811⟩,⟨⟨Z917,(R (R Z5667 u36 36) u100 100),Z917,Z917⟩,(R u57 Z2086 57),(R u121 Z2962 121),(R (R Z4981 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u20 20) u36 36),(R (R Z5349 u32 32) u96 96),(R (R (R (R Z166 u3 3) u8 8) u20 20) u36 36),(R (R (R (R Z166 u3 3) u8 8) u20 20) u36 36)⟩,⟨(R u121 Z1274 121),Z5871,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2332,Z3449⟩,⟨⟨Z538,(R (R Z5443 u36 36) u100 100),Z538,Z538⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z7103 u74 74),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,Z2560,Z3823⟩,⟨⟨(R u71 Z748 71),(R (R Z5610 u32 32) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1905,Z7704,Z1905,Z1905⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4842 u36 36) u100 100)⟩,⟨⟨(R u84 Z1005 84),(R (R Z5686 u36 36) u100 100),(R u84 Z1005 84),(R u84 Z1005 84)⟩,Z2151,(R u121 Z3048 121),Z5017⟩⟩,⟨⟨⟨Z293,Z5377,Z293,Z293⟩,⟨Z1358,(R Z6808 u28 28),Z1358,Z1358⟩,Z2428,Z3635⟩,⟨⟨Z577,(R (R Z5512 u32 32) u96 96),Z577,Z577⟩,⟨(R Z1605 u87 87),Z7246,(R Z1605 u87 87),(R Z1605 u87 87)⟩,Z2620,Z3864⟩,⟨⟨(R Z809 u96 96),(R (R Z5626 u32 32) u96 96),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1951,(R Z7766 u28 28),Z1951,Z1951⟩,Z2868,Z4876⟩,⟨⟨(R u84 Z1022 84),(R (R Z5704 u36 36) u100 100),(R u84 Z1022 84),(R u84 Z1022 84)⟩,Z2212,(R u128 Z3116 128),(R (R Z5223 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5257 u36 36) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1123 u94 94),Z5806,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2245,(R u128 (R u126 Z3292 126) 128)⟩,⟨⟨(R u1 Z389 1),Z5400,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1392,(R Z6895 u74 74),Z1392,Z1392⟩,Z2463,Z3712⟩,⟨⟨Z635,Z5534,Z635,Z635⟩,⟨Z1755,(R Z7449 u28 28),Z1755,Z1755⟩,Z2664,Z4768⟩,⟨⟨Z899,(R (R Z5647 u32 32) u96 96),Z899,Z899⟩,Z2044,(R u128 Z2924 128),Z4948⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5333,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1220 84),Z5841,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R Z2289 u100 100),Z3357⟩,⟨⟨Z503,(R (R (R (R Z5431 u32 32) u36 36) u96 96) u100 100),Z503,Z503⟩,⟨(R Z1473 u61 61),(R (R Z7043 u28 28) u74 74),(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R u57 Z2512 57),Z3763⟩,⟨⟨Z680,(R (R (R (R Z5595 u32 32) u36 36) u96 96) u100 100),Z680,Z680⟩,⟨(R (R Z1813 u67 67) u100 100),(R Z7593 u28 28),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,Z2731,(R (R Z4827 u32 32) u96 96)⟩,⟨⟨(R u84 Z947 84),(R (R Z5671 u36 36) u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,(R u121 Z2112 121),(R u57 Z3019 57),(R (R Z4985 u32 32) u96 96)⟩⟩,⟨⟨⟨Z247,(R (R Z5354 u36 36) u100 100),Z247,Z247⟩,⟨(R u121 Z1280 121),(R (R Z6738 u28 28) u74 74),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2342 u110 110) u125 125),Z3495⟩,⟨⟨(R Z544 u67 67),(R (R Z5449 u36 36) u100 100),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R (R u30 Z1521 30) u32 32),(R (R Z7134 u28 28) u74 74),(R (R u30 Z1521 30) u32 32),(R (R u30 Z1521 30) u32 32)⟩,(R (R Z2582 u54 54) u58 58),Z3830⟩,⟨⟨Z771,(R (R Z5614 u32 32) u96 96),Z771,Z771⟩,⟨(R Z1919 u69 69),(R Z7739 u28 28),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u23 Z2829 23),(R (R Z4847 u36 36) u100 100)⟩,⟨⟨(R u84 Z1010 84),(R (R Z5691 u36 36) u100 100),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R (R Z2162 u46 46) u58 58),(R u121 Z3058 121),Z5193⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5381,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1369,(R Z6845 u28 28),Z1369,Z1369⟩,Z2434,Z3647⟩,⟨⟨Z590,(R (R Z5517 u32 32) u96 96),Z590,Z590⟩,⟨(R u65 Z1689 65),(R Z7255 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2634,Z3880⟩,⟨⟨(R u65 Z843 65),(R (R Z5630 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1971 u110 110) u118 118),Z7792,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R Z2876 u87 87),Z4891⟩,⟨⟨Z1054,Z5753,Z1054,Z1054⟩,Z2220,(R (R Z3232 u61 61) u64 64),(R (R Z5238 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5286,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5817,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,Z2252,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨(R u65 Z427 65),Z5405,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1424,(R Z6899 u74 74),Z1424,Z1424⟩,(R (R Z2480 u46 46) u64 64),Z3722⟩,⟨⟨(R Z647 u69 69),Z5563,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1759 u100 100),Z7463,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2668,(R (R Z4787 u36 36) u100 100)⟩,⟨⟨(R u84 Z904 84),(R (R Z5651 u32 32) u96 96),(R u84 Z904 84),(R u84 Z904 84)⟩,Z2071,(R u57 Z2945 57),(R (R Z4953 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5341 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1232 u87 87) u96 96),Z5851,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,(R Z2293 u100 100),Z3415⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R (R Z5435 u32 32) u96 96),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1490,(R (R Z7058 u28 28) u74 74),Z1490,Z1490⟩,(R u121 Z2541 121),Z3780⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R (R Z5600 u32 32) u96 96),(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨Z1871,Z7604,Z1871,Z1871⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4833 u32 32) u96 96)⟩,⟨⟨(R u84 Z997 84),(R (R Z5677 u36 36) u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,(R u121 Z2121 121),(R u57 Z3029 57),(R (R Z4989 u32 32) u96 96)⟩⟩,⟨⟨⟨Z285,(R (R Z5360 u36 36) u100 100),Z285,Z285⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z6754 u28 28),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2401,Z3566⟩,⟨⟨Z548,Z5476,Z548,Z548⟩,⟨Z1591,(R Z7164 u74 74),Z1591,Z1591⟩,Z2596,Z3840⟩,⟨⟨Z785,(R (R Z5618 u32 32) u96 96),Z785,Z785⟩,⟨(R Z1923 u69 69),(R Z7752 u28 28),(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u23 Z2838 23),Z4863⟩,⟨⟨(R u84 Z1014 84),(R (R Z5695 u36 36) u100 100),(R u84 Z1014 84),(R u84 Z1014 84)⟩,(R (R (R Z2187 u74 74) u110 110) u122 122),Z3071,Z5200⟩⟩,⟨⟨⟨(R u71 Z361 71),Z5388,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1374,Z6879,Z1374,Z1374⟩,Z2441,Z3670⟩,⟨⟨(R Z594 u74 74),(R (R Z5521 u36 36) u100 100),(R Z594 u74 74),(R Z594 u74 74)⟩,⟨(R u65 Z1698 65),Z7283,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2646,Z3884⟩,⟨⟨(R u65 Z851 65),(R (R Z5634 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2007 71),Z7810,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2885,(R (R Z4924 u32 32) u96 96)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z5761,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,Z2230,(R u128 Z3242 128),(R (R Z5242 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5318,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u23 (R u7 Z1139 7) 23),Z5825,(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,Z2261,Z3335⟩,⟨⟨(R Z436 u74 74),Z5410,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u84 Z1434 84),(R Z6961 u28 28),(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u128 Z2490 128),Z3738⟩,⟨⟨Z652,(R (R (R (R Z5587 u32 32) u36 36) u96 96) u100 100),Z652,Z652⟩,⟨(R Z1764 u100 100),Z7474,(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2694,Z4796⟩,⟨⟨Z908,(R (R Z5661 u36 36) u100 100),Z908,Z908⟩,(R Z2079 u100 100),(R u121 Z2955 121),Z4973⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z5345 u32 32) u96 96),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u121 Z1265 121),Z5865,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2316 u46 46) u61 61),Z3430⟩,⟨⟨Z529,(R (R Z5439 u32 32) u96 96),Z529,Z529⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z7077 u74 74),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u121 Z2548 121),Z3803⟩,⟨⟨(R u71 Z740 71),(R (R Z5606 u32 32) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1899,(R Z7650 u28 28),Z1899,Z1899⟩,Z2764,(R (R Z4837 u32 32) u96 96)⟩,⟨⟨(R u84 Z1001 84),(R (R Z5681 u36 36) u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u121 Z2128 121),(R u57 Z3033 57),(R (R Z4999 u36 36) u100 100)⟩⟩,⟨⟨⟨Z289,Z5365,Z289,Z289⟩,⟨(R (R Z1338 u74 74) u122 122),(R Z6783 u28 28),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,Z2413,Z3591⟩,⟨⟨Z555,Z5505,Z555,Z555⟩,⟨(R (R Z1600 u87 87) u96 96),Z7197,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,(R Z2610 u122 122),Z3860⟩,⟨⟨Z799,(R (R Z5622 u32 32) u96 96),Z799,Z799⟩,⟨Z1931,(R Z7762 u28 28),Z1931,Z1931⟩,Z2857,Z4867⟩,⟨⟨(R u84 Z1018 84),(R (R Z5699 u36 36) u100 100),(R u84 Z1018 84),(R u84 Z1018 84)⟩,Z2196,(R (R (R Z3097 u28 28) u58 58) u64 64),Z5206⟩⟩,⟨⟨⟨(R u71 Z365 71),Z5392,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1381,(R Z6887 u74 74),Z1381,Z1381⟩,Z2448,Z3675⟩,⟨⟨Z599,(R (R Z5525 u36 36) u100 100),Z599,Z599⟩,⟨(R u65 Z1704 65),(R Z7359 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2656,(R (R Z4738 u32 32) u96 96)⟩,⟨⟨Z859,(R (R Z5638 u32 32) u96 96),Z859,Z859⟩,⟨(R u71 Z2016 71),Z7844,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z2904 u54 54) u64 64),(R (R Z4939 u32 32) u96 96)⟩,⟨⟨Z1076,Z5790,Z1076,Z1076⟩,Z2236,(R u128 Z3246 128),(R (R Z5246 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5253 u36 36) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1103,Z5797,Z1103,Z1103⟩,Z2241,Z3257⟩,⟨⟨(R u71 Z370 71),Z5397,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1389,(R Z6892 u74 74),Z1389,Z1389⟩,Z2454,Z3707⟩,⟨⟨Z629,(R (R Z5530 u36 36) u100 100),Z629,Z629⟩,⟨Z1743,Z7439,Z1743,Z1743⟩,Z2661,Z4748⟩,⟨⟨(R u84 Z894 84),(R (R Z5644 u32 32) u96 96),(R u84 Z894 84),(R u84 Z894 84)⟩,(R u71 Z2023 71),Z2914,Z4945⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5327 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u23 (R u7 Z1148 7) 23),Z5836,(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,Z2278,Z3352⟩,⟨⟨Z461,Z5417,Z461,Z461⟩,⟨Z1447,(R Z7000 u28 28),Z1447,Z1447⟩,(R Z2502 u110 110),Z3759⟩,⟨⟨Z663,(R (R (R (R Z5592 u32 32) u36 36) u96 96) u100 100),Z663,Z663⟩,⟨(R (R Z1791 u3 3) u39 39),(R Z7528 u28 28),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,(R u84 Z2707 84),(R (R Z4813 u32 32) u96 96)⟩,⟨⟨(R u23 Z935 23),(R (R Z5668 u36 36) u100 100),(R u23 Z935 23),(R u23 Z935 23)⟩,(R u57 Z2089 57),(R u121 Z2963 121),(R (R Z4982 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z5350 u32 32) u96 96),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u121 Z1276 121),Z5872,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2334,Z3471⟩,⟨⟨(R Z540 u67 67),(R (R Z5444 u36 36) u100 100),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z7124 u74 74),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,Z2570,Z3826⟩,⟨⟨(R u71 Z749 71),(R (R Z5611 u32 32) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1909,Z7710,Z1909,Z1909⟩,Z2825,(R (R Z4843 u36 36) u100 100)⟩,⟨⟨(R u84 Z1006 84),(R (R Z5687 u36 36) u100 100),(R u84 Z1006 84),(R u84 Z1006 84)⟩,(R (R Z2157 u46 46) u58 58),(R u121 Z3055 121),Z5018⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5378,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1363 u28 28),(R Z6841 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2431,Z3642⟩,⟨⟨Z578,(R (R Z5514 u32 32) u96 96),Z578,Z578⟩,⟨(R u1 Z1663 1),(R Z7252 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2622,Z3866⟩,⟨⟨(R Z810 u96 96),(R (R Z5627 u32 32) u96 96),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1954,(R Z7767 u28 28),Z1954,Z1954⟩,(R Z2873 u87 87),Z4881⟩,⟨⟨Z1023,(R (R Z5705 u36 36) u100 100),Z1023,Z1023⟩,Z2214,(R Z3121 u122 122),(R (R (R (R Z5235 u32 32) u36 36) u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5277,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5810,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,Z2246,(R u128 (R u126 Z3293 126) 128)⟩,⟨⟨(R u1 Z392 1),Z5401,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1393,(R Z6896 u74 74),Z1393,Z1393⟩,Z2472,Z3713⟩,⟨⟨Z641,Z5544,Z641,Z641⟩,⟨Z1756,(R Z7450 u28 28),Z1756,Z1756⟩,Z2665,(R (R Z4771 u32 32) u96 96)⟩,⟨⟨(R u84 Z901 84),(R (R Z5648 u32 32) u96 96),(R u84 Z901 84),(R u84 Z901 84)⟩,(R (R (R Z2052 u8 8) u36 36) u39 39),(R Z2927 u118 118),Z4949⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5334,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1221 84),Z5842,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R Z2290 u100 100),Z3359⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R (R Z5432 u32 32) u96 96),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1484,(R Z7048 u74 74),Z1484,Z1484⟩,(R u57 Z2518 57),Z3775⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R (R Z5596 u32 32) u36 36) u96 96) u100 100),(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨(R (R Z1814 u67 67) u100 100),(R Z7594 u28 28),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4828 u32 32) u96 96)⟩,⟨⟨(R u84 Z952 84),(R (R Z5672 u36 36) u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u121 Z2115 121),(R u57 Z3020 57),(R (R Z4986 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R (R Z5356 u36 36) u100 100),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1282,(R Z6743 u74 74),Z1282,Z1282⟩,(R (R Z2344 u110 110) u125 125),Z3498⟩,⟨⟨(R Z545 u67 67),(R (R Z5451 u36 36) u100 100),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1553,(R (R Z7136 u28 28) u74 74),Z1553,Z1553⟩,(R (R Z2585 u54 54) u58 58),Z3833⟩,⟨⟨(R (R (R Z779 u8 8) u15 15) u32 32),(R (R Z5615 u32 32) u96 96),(R (R (R Z779 u8 8) u15 15) u32 32),(R (R (R Z779 u8 8) u15 15) u32 32)⟩,⟨(R Z1920 u69 69),(R Z7744 u28 28),(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z2830,(R (R Z4848 u36 36) u100 100)⟩,⟨⟨(R u84 Z1011 84),(R (R Z5692 u36 36) u100 100),(R u84 Z1011 84),(R u84 Z1011 84)⟩,Z2164,(R u121 Z3059 121),(R (R Z5195 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5382,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1370,(R Z6847 u28 28),Z1370,Z1370⟩,Z2438,Z3649⟩,⟨⟨Z591,(R (R Z5518 u32 32) u96 96),Z591,Z591⟩,⟨(R u65 Z1692 65),Z7261,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2635,Z3881⟩,⟨⟨(R u65 Z845 65),(R (R Z5631 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1974 u110 110) u118 118),Z7806,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R Z2877 u87 87),Z4899⟩,⟨⟨Z1056,Z5754,Z1056,Z1056⟩,Z2222,(R (R Z3233 u61 61) u64 64),(R (R Z5239 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5308,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u23 (R u7 Z1132 7) 23),Z5818,(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,Z2254,(R u128 (R Z3315 u96 96) 128)⟩,⟨⟨(R u65 Z428 65),Z5406,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1428 84),(R Z6900 u74 74),(R u84 Z1428 84),(R u84 Z1428 84)⟩,Z2485,Z3733⟩,⟨⟨(R Z649 u69 69),Z5578,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1760 u100 100),Z7464,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2671,Z4793⟩,⟨⟨(R u84 Z905 84),(R (R Z5652 u32 32) u96 96),(R u84 Z905 84),(R u84 Z905 84)⟩,Z2072,(R u57 Z2946 57),(R (R Z4966 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5342 u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1235,Z5852,Z1235,Z1235⟩,(R Z2294 u100 100),Z3422⟩,⟨⟨Z522,(R (R Z5436 u32 32) u96 96),Z522,Z522⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z7068 u74 74),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u121 Z2542 121),Z3782⟩,⟨⟨(R u71 Z733 71),(R (R Z5601 u32 32) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1879,Z7608,Z1879,Z1879⟩,Z2757,(R (R Z4834 u32 32) u96 96)⟩,⟨⟨(R u84 Z998 84),(R (R Z5678 u36 36) u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,(R u121 Z2123 121),(R u57 Z3030 57),(R (R Z4990 u32 32) u96 96)⟩⟩,⟨⟨⟨Z286,(R (R Z5361 u36 36) u100 100),Z286,Z286⟩,⟨Z1316,Z6759,Z1316,Z1316⟩,Z2402,Z3572⟩,⟨⟨Z550,Z5480,Z550,Z550⟩,⟨Z1592,(R Z7167 u74 74),Z1592,Z1592⟩,Z2602,Z3854⟩,⟨⟨Z788,(R (R Z5619 u32 32) u96 96),Z788,Z788⟩,⟨Z1924,(R Z7755 u28 28),Z1924,Z1924⟩,Z2852,Z4864⟩,⟨⟨(R u84 Z1015 84),(R (R Z5696 u36 36) u100 100),(R u84 Z1015 84),(R u84 Z1015 84)⟩,(R (R (R Z2188 u74 74) u110 110) u122 122),(R (R Z3092 u58 58) u64 64),Z5202⟩⟩,⟨⟨⟨(R u71 Z362 71),Z5389,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1375,(R Z6884 u74 74),Z1375,Z1375⟩,Z2443,Z3671⟩,⟨⟨(R Z595 u74 74),(R (R Z5522 u36 36) u100 100),(R Z595 u74 74),(R Z595 u74 74)⟩,⟨(R u65 Z1700 65),Z7288,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2651,Z3885⟩,⟨⟨(R u65 Z853 65),(R (R Z5635 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2010 71),Z7812,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2897,Z4927⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z5767,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,Z2233,(R u128 Z3243 128),(R (R Z5243 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5319,Z35,Z35⟩,⟨(R u23 (R u7 Z1141 7) 23),Z5827,(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,Z2269,Z3337⟩,⟨⟨Z452,Z5412,Z452,Z452⟩,⟨(R u84 Z1435 84),(R Z6994 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u128 Z2497 128),Z3739⟩,⟨⟨Z653,(R (R (R (R Z5588 u32 32) u36 36) u96 96) u100 100),Z653,Z653⟩,⟨Z1765,Z7481,Z1765,Z1765⟩,(R u84 Z2696 84),Z4797⟩,⟨⟨Z909,(R (R Z5663 u36 36) u100 100),Z909,Z909⟩,(R Z2081 u100 100),(R u121 Z2956 121),Z4975⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),(R (R Z5346 u32 32) u96 96),(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨(R u121 Z1268 121),Z5866,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R Z2318 u46 46) u61 61),Z3443⟩,⟨⟨Z531,(R (R Z5440 u32 32) u96 96),Z531,Z531⟩,⟨(R Z1499 u125 125),(R Z7078 u74 74),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u121 Z2550 121),Z3805⟩,⟨⟨(R u71 Z742 71),(R (R Z5607 u32 32) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1900,Z7665,Z1900,Z1900⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4838 u36 36) u100 100)⟩,⟨⟨(R u84 Z1002 84),(R (R Z5682 u36 36) u100 100),(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z2131,(R u57 Z3034 57),(R (R Z5000 u36 36) u100 100)⟩⟩,⟨⟨⟨Z290,Z5374,Z290,Z290⟩,⟨(R (R (R Z1339 u74 74) u94 94) u122 122),Z6788,(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R (R Z1339 u74 74) u94 94) u122 122)⟩,(R (R Z2423 u15 15) u39 39),Z3602⟩,⟨⟨Z557,(R (R (R (R Z5509 u32 32) u36 36) u96 96) u100 100),Z557,Z557⟩,⟨(R (R Z1601 u87 87) u96 96),Z7198,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,(R (R Z2611 u118 118) u122 122),Z3861⟩,⟨⟨(R Z805 u96 96),(R (R Z5623 u32 32) u96 96),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1937,(R Z7763 u28 28),Z1937,Z1937⟩,Z2862,Z4868⟩,⟨⟨(R u84 Z1019 84),(R (R Z5700 u36 36) u100 100),(R u84 Z1019 84),(R u84 Z1019 84)⟩,Z2198,(R u128 Z3102 128),(R (R Z5209 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z366 71),Z5393,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1384,(R Z6888 u74 74),Z1384,Z1384⟩,Z2450,Z3677⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R (R Z5526 u36 36) u100 100),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨Z1706,Z7375,Z1706,Z1706⟩,Z2657,(R (R Z4739 u36 36) u100 100)⟩,⟨⟨Z864,(R (R Z5639 u32 32) u96 96),Z864,Z864⟩,⟨(R u71 Z2018 71),Z7848,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u128 Z2909 128),(R (R Z4940 u36 36) u100 100)⟩,⟨⟨(R u30 Z1078 30),Z5791,(R u30 Z1078 30),(R u30 Z1078 30)⟩,Z2237,(R u128 Z3247 128),(R (R Z5247 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5254 u36 36) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1105,Z5799,Z1105,Z1105⟩,Z2242,(R Z3263 u125 125)⟩,⟨⟨Z386,Z5398,Z386,Z386⟩,⟨Z1390,(R Z6893 u74 74),Z1390,Z1390⟩,Z2459,Z3708⟩,⟨⟨Z631,(R (R Z5531 u36 36) u100 100),Z631,Z631⟩,⟨Z1744,Z7440,Z1744,Z1744⟩,Z2662,Z4749⟩,⟨⟨Z895,(R (R Z5645 u32 32) u96 96),Z895,Z895⟩,Z2024,(R u128 Z2921 128),Z4946⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5328 u36 36) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u23 (R u7 Z1149 7) 23),Z5837,(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,Z2281,Z3353⟩,⟨⟨Z462,(R (R Z5418 u32 32) u96 96),Z462,Z462⟩,⟨(R u30 Z1455 30),Z7014,(R u30 Z1455 30),(R u30 Z1455 30)⟩,Z2507,Z3760⟩,⟨⟨(R u30 Z664 30),(R (R (R (R Z5593 u32 32) u36 36) u96 96) u100 100),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1805,Z7537,Z1805,Z1805⟩,(R Z2713 u100 100),(R (R Z4814 u36 36) u100 100)⟩,⟨⟨(R (R Z941 u3 3) u20 20),(R (R Z5669 u36 36) u100 100),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,(R u57 Z2095 57),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4983 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z5351 u32 32) u96 96),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u121 Z1277 121),(R Z6713 u74 74),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2336,Z3472⟩,⟨⟨(R Z541 u67 67),(R (R Z5446 u36 36) u100 100),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z7132 u28 28) u74 74),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,Z2576,Z3827⟩,⟨⟨(R u71 Z751 71),(R (R Z5612 u32 32) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1911,Z7729,Z1911,Z1911⟩,Z2826,(R (R Z4845 u36 36) u100 100)⟩,⟨⟨(R u84 Z1007 84),(R (R Z5689 u36 36) u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R (R Z2159 u46 46) u58 58),(R u121 Z3056 121),Z5019⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5379,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1364 u28 28),(R Z6843 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2432,Z3644⟩,⟨⟨Z579,(R (R Z5515 u32 32) u96 96),Z579,Z579⟩,⟨(R u1 Z1666 1),(R Z7253 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2623,Z3868⟩,⟨⟨(R u1 Z814 1),(R (R Z5628 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1957,(R Z7768 u28 28),Z1957,Z1957⟩,(R Z2874 u87 87),Z4882⟩,⟨⟨(R u23 Z1027 23),(R (R Z5706 u36 36) u100 100),(R u23 Z1027 23),(R u23 Z1027 23)⟩,Z2217,Z3211,(R (R Z5236 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5279,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5815,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2248,(R u128 (R u126 Z3301 126) 128)⟩,⟨⟨(R u1 Z398 1),Z5402,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1422 84),(R Z6897 u74 74),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R (R Z2475 u46 46) u64 64),Z3716⟩,⟨⟨Z644,Z5548,Z644,Z644⟩,⟨Z1757,(R Z7451 u28 28),Z1757,Z1757⟩,Z2666,Z4774⟩,⟨⟨(R u84 Z902 84),(R (R Z5649 u32 32) u96 96),(R u84 Z902 84),(R u84 Z902 84)⟩,(R (R (R Z2055 u8 8) u36 36) u39 39),(R u57 Z2939 57),Z4950⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5336,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1224,Z5846,Z1224,Z1224⟩,Z2291,Z3373⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R (R Z5433 u32 32) u96 96),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨Z1485,(R Z7049 u74 74),Z1485,Z1485⟩,(R u121 Z2535 121),Z3776⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R (R (R Z5597 u32 32) u36 36) u96 96) u100 100),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z7595 u28 28),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4829 u32 32) u96 96)⟩,⟨⟨Z958,(R (R Z5673 u36 36) u100 100),Z958,Z958⟩,(R u121 Z2117 121),(R u57 Z3021 57),(R (R Z4987 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R (R Z5358 u36 36) u100 100),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨Z1288,(R Z6744 u74 74),Z1288,Z1288⟩,(R (R Z2345 u110 110) u125 125),Z3505⟩,⟨⟨Z546,(R (R Z5452 u36 36) u100 100),Z546,Z546⟩,⟨Z1566,(R Z7158 u74 74),Z1566,Z1566⟩,(R (R Z2586 u54 54) u58 58),Z3835⟩,⟨⟨(R (R Z780 u8 8) u15 15),(R (R Z5616 u32 32) u96 96),(R (R Z780 u8 8) u15 15),(R (R Z780 u8 8) u15 15)⟩,⟨(R Z1921 u69 69),(R Z7745 u28 28),(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R u23 Z2834 23),Z4857⟩,⟨⟨(R u84 Z1012 84),(R (R Z5693 u36 36) u100 100),(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R (R Z2183 u110 110) u122 122),(R u121 Z3060 121),(R (R Z5196 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5385,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1372,Z6852,Z1372,Z1372⟩,Z2439,Z3651⟩,⟨⟨Z592,(R (R Z5519 u32 32) u96 96),Z592,Z592⟩,⟨(R u65 Z1694 65),Z7268,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2643,Z3882⟩,⟨⟨(R u65 Z847 65),(R (R Z5632 u32 32) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1975 u110 110) u118 118),Z7808,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z2878,Z4901⟩,⟨⟨Z1058,Z5759,Z1058,Z1058⟩,Z2224,(R (R Z3234 u61 61) u64 64),(R (R Z5240 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5314 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u23 (R u7 Z1135 7) 23),Z5820,(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,Z2255,Z3321⟩,⟨⟨(R u65 Z430 65),Z5407,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1429 84),(R Z6922 u28 28),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u128 Z2486 128),Z3735⟩,⟨⟨(R Z650 u69 69),Z5580,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1761 u100 100),Z7465,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2677,Z4794⟩,⟨⟨(R u84 Z906 84),(R (R Z5657 u36 36) u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,(R Z2077 u100 100),(R u57 Z2947 57),Z4969⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5343 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u57 Z1239 57),Z5861,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2295,Z3425⟩,⟨⟨Z523,(R (R Z5437 u32 32) u96 96),Z523,Z523⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z7069 u74 74),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u121 Z2544 121),Z3789⟩,⟨⟨(R u71 Z736 71),(R (R Z5602 u32 32) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1894 u5 5) u39 39),Z7629,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,Z2758,(R (R Z4835 u32 32) u96 96)⟩,⟨⟨(R u84 Z999 84),(R (R Z5679 u36 36) u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,(R u121 Z2125 121),(R u57 Z3031 57),(R (R Z4992 u36 36) u100 100)⟩⟩,⟨⟨⟨Z287,(R (R Z5362 u36 36) u100 100),Z287,Z287⟩,⟨(R (R Z1336 u94 94) u122 122),Z6760,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,Z2404,Z3575⟩,⟨⟨Z551,Z5487,Z551,Z551⟩,⟨Z1595,(R Z7168 u74 74),Z1595,Z1595⟩,(R (R Z2607 u118 118) u122 122),Z3858⟩,⟨⟨Z795,(R (R Z5620 u32 32) u96 96),Z795,Z795⟩,⟨Z1925,(R Z7760 u28 28),Z1925,Z1925⟩,Z2854,Z4865⟩,⟨⟨(R u84 Z1016 84),(R (R Z5697 u36 36) u100 100),(R u84 Z1016 84),(R u84 Z1016 84)⟩,Z2189,(R (R (R Z3093 u28 28) u58 58) u64 64),Z5204⟩⟩,⟨⟨⟨(R u71 Z363 71),Z5390,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1376,(R Z6885 u74 74),Z1376,Z1376⟩,Z2444,Z3672⟩,⟨⟨(R Z596 u74 74),(R (R Z5523 u36 36) u100 100),(R Z596 u74 74),(R Z596 u74 74)⟩,⟨(R u65 Z1701 65),(R Z7297 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2652,Z4734⟩,⟨⟨(R u65 Z854 65),(R (R Z5636 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2012 71),Z7815,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z2899 u54 54) u64 64),Z4935⟩,⟨⟨(R (R Z1073 u69 69) u87 87),Z5772,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,Z2234,(R u128 Z3244 128),(R (R Z5244 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5320,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u23 (R u7 Z1143 7) 23),Z5828,(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,Z2271,Z3339⟩,⟨⟨Z453,Z5413,Z453,Z453⟩,⟨Z1436,(R Z6997 u28 28),Z1436,Z1436⟩,Z2498,Z3754⟩,⟨⟨Z654,(R (R (R (R Z5589 u32 32) u36 36) u96 96) u100 100),Z654,Z654⟩,⟨(R (R (R Z1787 u3 3) u36 36) u39 39),Z7482,(R (R (R Z1787 u3 3) u36 36) u39 39),(R (R (R Z1787 u3 3) u36 36) u39 39)⟩,(R u84 Z2699 84),Z4798⟩,⟨⟨Z910,(R (R Z5664 u36 36) u100 100),Z910,Z910⟩,(R Z2082 u100 100),(R u121 Z2957 121),(R (R (R (R Z4979 u32 32) u36 36) u96 96) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u36 36),(R (R Z5347 u32 32) u96 96),(R (R (R Z163 u3 3) u8 8) u36 36),(R (R (R Z163 u3 3) u8 8) u36 36)⟩,⟨(R u121 Z1270 121),Z5868,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2319 u46 46) u61 61),Z3445⟩,⟨⟨Z532,(R (R Z5441 u32 32) u96 96),Z532,Z532⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z7079 u74 74),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,(R u121 Z2551 121),Z3806⟩,⟨⟨(R u71 Z745 71),(R (R Z5608 u32 32) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1902,(R Z7693 u28 28),Z1902,Z1902⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4839 u36 36) u100 100)⟩,⟨⟨(R u84 Z1003 84),(R (R Z5684 u36 36) u100 100),(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z2136,(R u121 Z3046 121),Z5015⟩⟩,⟨⟨⟨Z291,Z5375,Z291,Z291⟩,⟨(R (R (R Z1340 u74 74) u94 94) u122 122),Z6789,(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R (R Z1340 u74 74) u94 94) u122 122)⟩,(R (R Z2426 u15 15) u39 39),Z3613⟩,⟨⟨Z561,(R (R Z5510 u32 32) u96 96),Z561,Z561⟩,⟨(R (R Z1603 u87 87) u96 96),Z7200,(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,(R (R Z2612 u118 118) u122 122),Z3862⟩,⟨⟨(R Z807 u96 96),(R (R Z5624 u32 32) u96 96),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7764 u28 28),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2863,Z4869⟩,⟨⟨(R u84 Z1020 84),(R (R Z5701 u36 36) u100 100),(R u84 Z1020 84),(R u84 Z1020 84)⟩,Z2207,(R u128 Z3114 128),Z5216⟩⟩,⟨⟨⟨(R u71 Z367 71),Z5394,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1385,(R Z6889 u74 74),Z1385,Z1385⟩,Z2451,Z3690⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R (R Z5527 u36 36) u100 100),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨Z1712,Z7419,Z1712,Z1712⟩,Z2658,Z4745⟩,⟨⟨(R Z887 u20 20),(R (R Z5640 u32 32) u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u71 Z2019 71),Z7849,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2911,Z4941⟩,⟨⟨(R u30 Z1081 30),Z5793,(R u30 Z1081 30),(R u30 Z1081 30)⟩,Z2238,Z3254,(R (R Z5248 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5255 u36 36) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1108,Z5800,Z1108,Z1108⟩,Z2243,(R u128 (R u126 Z3291 126) 128)⟩,⟨⟨Z387,Z5399,Z387,Z387⟩,⟨Z1391,(R Z6894 u74 74),Z1391,Z1391⟩,Z2461,Z3710⟩,⟨⟨Z632,Z5532,Z632,Z632⟩,⟨Z1746,Z7443,Z1746,Z1746⟩,Z2663,Z4750⟩,⟨⟨Z897,(R (R Z5646 u32 32) u96 96),Z897,Z897⟩,Z2030,(R u128 Z2922 128),Z4947⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5330,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1182,Z5840,Z1182,Z1182⟩,Z2284,Z3355⟩,⟨⟨Z493,(R (R Z5419 u36 36) u100 100),Z493,Z493⟩,⟨Z1464,Z7032,Z1464,Z1464⟩,(R u57 Z2509 57),Z3762⟩,⟨⟨(R u30 Z669 30),(R (R (R (R Z5594 u32 32) u36 36) u96 96) u100 100),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1808,Z7574,Z1808,Z1808⟩,Z2719,(R (R (R (R Z4826 u32 32) u36 36) u96 96) u100 100)⟩,⟨⟨(R u84 Z945 84),(R (R Z5670 u36 36) u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,(R u57 Z2099 57),Z3018,(R (R Z4984 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R (R Z5353 u36 36) u100 100),(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨(R u121 Z1279 121),(R Z6733 u74 74),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2339,Z3493⟩,⟨⟨(R Z543 u67 67),(R (R Z5448 u36 36) u100 100),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z7133 u28 28) u74 74),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R (R Z2581 u54 54) u58 58),Z3829⟩,⟨⟨Z758,(R (R Z5613 u32 32) u96 96),Z758,Z758⟩,⟨Z1914,(R Z7737 u28 28),Z1914,Z1914⟩,Z2827,(R (R Z4846 u36 36) u100 100)⟩,⟨⟨(R u84 Z1008 84),(R (R Z5690 u36 36) u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R (R Z2161 u46 46) u58 58),(R u121 Z3057 121),Z5020⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5380,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1368,(R Z6844 u28 28),Z1368,Z1368⟩,Z2433,Z3645⟩,⟨⟨Z582,(R (R Z5516 u32 32) u96 96),Z582,Z582⟩,⟨(R u1 Z1672 1),(R Z7254 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2632,Z3875⟩,⟨⟨(R u65 Z840 65),(R (R Z5629 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1963,Z7774,Z1963,Z1963⟩,(R Z2875 u87 87),Z4888⟩,⟨⟨Z1032,(R (R Z5707 u36 36) u100 100),Z1032,Z1032⟩,Z2219,Z3231,(R (R Z5237 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5284,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5816,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,Z2249,(R u128 (R u126 Z3302 126) 128)⟩,⟨⟨(R u65 Z424 65),Z5404,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1423,(R Z6898 u74 74),Z1423,Z1423⟩,(R (R Z2477 u46 46) u64 64),Z3719⟩,⟨⟨(R Z646 u69 69),Z5559,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1758,Z7457,Z1758,Z1758⟩,Z2667,(R (R Z4786 u32 32) u96 96)⟩,⟨⟨(R u84 Z903 84),(R (R Z5650 u32 32) u96 96),(R u84 Z903 84),(R u84 Z903 84)⟩,Z2059,(R u57 Z2940 57),Z4951⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z5340 u32 32) u36 36) u96 96) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1227 84),Z5849,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R Z2292 u100 100),Z3375⟩,⟨⟨(R (R Z518 u3 3) u15 15),(R (R Z5434 u32 32) u96 96),(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨Z1487,(R Z7051 u74 74),Z1487,Z1487⟩,(R u121 Z2538 121),Z3778⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R (R Z5598 u32 32) u96 96),(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨(R Z1817 u67 67),Z7601,(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R (R Z2743 u54 54) u61 61),(R (R Z4832 u32 32) u96 96)⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z5675 u36 36) u100 100),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,(R u121 Z2119 121),(R u57 Z3022 57),(R (R Z4988 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R (R Z5359 u36 36) u100 100),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R u30 Z1305 30),(R Z6746 u74 74),(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R (R Z2346 u110 110) u125 125),Z3564⟩,⟨⟨Z547,(R (R Z5453 u36 36) u100 100),Z547,Z547⟩,⟨(R u23 Z1571 23),(R Z7163 u74 74),(R u23 Z1571 23),(R u23 Z1571 23)⟩,Z2589,Z3837⟩,⟨⟨(R (R (R Z783 u8 8) u15 15) u32 32),(R (R Z5617 u32 32) u96 96),(R (R (R Z783 u8 8) u15 15) u32 32),(R (R (R Z783 u8 8) u15 15) u32 32)⟩,⟨(R Z1922 u69 69),(R Z7746 u28 28),(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z2836,Z4862⟩,⟨⟨(R u84 Z1013 84),(R (R Z5694 u36 36) u100 100),(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R (R (R Z2185 u74 74) u110 110) u122 122),Z3069,Z5198⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),Z5387,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87)⟩,⟨Z1373,Z6859,Z1373,Z1373⟩,Z2440,Z3663⟩,⟨⟨(R Z593 u74 74),(R (R Z5520 u32 32) u96 96),(R Z593 u74 74),(R Z593 u74 74)⟩,⟨(R u65 Z1695 65),Z7270,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2645,Z3883⟩,⟨⟨(R u65 Z849 65),(R (R Z5633 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1976 u110 110) u118 118),Z7809,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z2884,Z4921⟩,⟨⟨Z1067,Z5760,Z1067,Z1067⟩,Z2225,(R (R Z3235 u61 61) u64 64),(R (R Z5241 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5317,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u23 (R u7 Z1137 7) 23),Z5821,(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,Z2258,Z3326⟩,⟨⟨(R u65 Z431 65),Z5409,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1430,(R Z6936 u28 28),Z1430,Z1430⟩,Z2487,Z3737⟩,⟨⟨(R Z651 u69 69),Z5585,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1762 u100 100),Z7466,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2693,Z4795⟩,⟨⟨Z907,(R (R Z5660 u36 36) u100 100),Z907,Z907⟩,(R Z2078 u100 100),(R (R (R u57 Z2948 57) u58 58) u61 61),Z4972⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5344 u32 32) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 Z1248 57),Z5864,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2310,Z3427⟩,⟨⟨Z525,(R (R Z5438 u32 32) u96 96),Z525,Z525⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z7072 u28 28) u74 74),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u121 Z2547 121),Z3801⟩,⟨⟨(R u71 Z739 71),(R (R Z5603 u32 32) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1897 u5 5) u39 39),Z7639,(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,Z2761,(R (R Z4836 u32 32) u96 96)⟩,⟨⟨(R u84 Z1000 84),(R (R Z5680 u36 36) u100 100),(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u121 Z2126 121),(R u57 Z3032 57),(R (R Z4997 u36 36) u100 100)⟩⟩,⟨⟨⟨Z288,Z5363,Z288,Z288⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),Z6762,(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩,Z2407,Z3579⟩,⟨⟨Z553,Z5502,Z553,Z553⟩,⟨Z1598,(R Z7192 u28 28),Z1598,Z1598⟩,(R (R Z2608 u118 118) u122 122),Z3859⟩,⟨⟨Z797,(R (R Z5621 u32 32) u96 96),Z797,Z797⟩,⟨Z1928,(R Z7761 u28 28),Z1928,Z1928⟩,Z2856,Z4866⟩,⟨⟨(R u84 Z1017 84),(R (R Z5698 u36 36) u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z2194,(R (R (R Z3094 u28 28) u58 58) u64 64),Z5205⟩⟩,⟨⟨⟨(R u71 Z364 71),Z5391,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1378,(R Z6886 u74 74),Z1378,Z1378⟩,Z2446,Z3674⟩,⟨⟨(R Z598 u74 74),(R (R Z5524 u36 36) u100 100),(R Z598 u74 74),(R Z598 u74 74)⟩,⟨(R u65 Z1703 65),(R Z7358 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2655,Z4737⟩,⟨⟨(R u65 Z856 65),(R (R Z5637 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2013 71),Z7838,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R Z2900 u54 54) u64 64),Z4937⟩,⟨⟨(R (R Z1075 u69 69) u87 87),Z5773,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,Z2235,(R u128 Z3245 128),(R (R Z5245 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5321,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u23 (R u7 Z1145 7) 23),Z5831,(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,Z2272,Z3341⟩,⟨⟨Z456,Z5414,Z456,Z456⟩,⟨(R u84 Z1440 84),(R Z6998 u28 28),(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R u128 Z2499 128),Z3756⟩,⟨⟨(R u30 Z655 30),(R (R (R (R Z5590 u32 32) u36 36) u96 96) u100 100),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R (R (R Z1788 u3 3) u36 36) u39 39),Z7484,(R (R (R Z1788 u3 3) u36 36) u39 39),(R (R (R Z1788 u3 3) u36 36) u39 39)⟩,(R u84 Z2701 84),(R (R Z4800 u32 32) u96 96)⟩,⟨⟨Z915,(R (R Z5665 u36 36) u100 100),Z915,Z915⟩,Z2083,(R u121 Z2961 121),(R (R Z4980 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R (R Z164 u3 3) u8 8) u20 20) u36 36),(R (R Z5348 u32 32) u96 96),(R (R (R (R Z164 u3 3) u8 8) u20 20) u36 36),(R (R (R (R Z164 u3 3) u8 8) u20 20) u36 36)⟩,⟨(R u121 Z1271 121),Z5869,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2320 u46 46) u61 61),Z3446⟩,⟨⟨Z535,(R (R Z5442 u32 32) u96 96),Z535,Z535⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z7080 u74 74),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,Z2556,Z3808⟩,⟨⟨(R u71 Z746 71),(R (R Z5609 u32 32) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1903,Z7701,Z1903,Z1903⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4840 u36 36) u100 100)⟩,⟨⟨(R u84 Z1004 84),(R (R Z5685 u36 36) u100 100),(R u84 Z1004 84),(R u84 Z1004 84)⟩,Z2145,(R u121 Z3047 121),Z5016⟩⟩,⟨⟨⟨Z292,Z5376,Z292,Z292⟩,⟨Z1341,Z6791,Z1341,Z1341⟩,(R (R Z2427 u15 15) u39 39),Z3633⟩,⟨⟨Z564,(R (R Z5511 u32 32) u96 96),Z564,Z564⟩,⟨(R (R Z1604 u87 87) u96 96),Z7225,(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,Z2613,Z3863⟩,⟨⟨(R Z808 u96 96),(R (R Z5625 u32 32) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7765 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2865,Z4875⟩,⟨⟨(R u84 Z1021 84),(R (R Z5702 u36 36) u100 100),(R u84 Z1021 84),(R u84 Z1021 84)⟩,Z2210,(R u128 Z3115 128),(R (R Z5222 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z368 71),Z5395,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1387,(R Z6890 u74 74),Z1387,Z1387⟩,Z2452,Z3691⟩,⟨⟨Z626,(R (R Z5528 u36 36) u100 100),Z626,Z626⟩,⟨Z1729,(R Z7424 u28 28),Z1729,Z1729⟩,Z2659,Z4746⟩,⟨⟨(R u84 Z891 84),(R (R Z5641 u32 32) u96 96),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u71 Z2021 71),Z7851,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u128 Z2912 128),Z4942⟩,⟨⟨(R u30 Z1087 30),Z5794,(R u30 Z1087 30),(R u30 Z1087 30)⟩,Z2239,Z3255,(R (R Z5250 u36 36) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24487 ok24487)
