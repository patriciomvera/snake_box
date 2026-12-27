import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s36327 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473785) (lf 909820588183601174) (lf 90117)) (node (lf 90067113590792198824411146) (lf 7527172396562072010796) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912455614661) (lf 954873080621727816) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129856913489) (lf 1130507971080994852) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 94568470126724) (lf 112158642372619) (lf 7453313359374526644262) (lf 94568470126724)) (node (lf 12148170915) (lf 9150485879449511854132) (lf 12148170915) (lf 12148170915)) (node (lf 131955422757064) (lf 9150611998930776129622) (lf 131955422757064) (lf 131955422757064)) (node (lf 13872496543862660726840) (lf 1103486374658949176) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 101715094446217) (lf 125354526933056) (lf 936856481612562500) (lf 101715094446217)) (node (lf 105016045559979) (lf 9150548930943806783542) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610245066955) (lf 1130514566271811592) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326231) (lf 134705073422430) (lf 3326231) (lf 3326231))) (node (node (lf 123156108116120) (lf 8043600157037493141532) (lf 123156108116120) (lf 123156108116120)) (node (lf 55531042086981) (lf 918844280247222336) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616135) (lf 138000118136854) (lf 61029942616135) (lf 61029942616135)) (node (lf 3227975) (lf 7453205258689818394636) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597587) (lf 85766202163211) (lf 792718203792261146) (lf 1597587)) (node (lf 1351106279510458380) (lf 963864886713696300) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 99740291179273090748661770) (lf 1080973870188331080) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974899) (lf 1130504672680280102) (lf 974899) (lf 974899))) (node (node (lf 5435957261) (lf 1080990361923141643) (lf 7231979454286396899370) (lf 5435957261)) (node (lf 99517816152213) (lf 8412724202890844700724) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698569923) (lf 1117012562812010586) (lf 14698569923) (lf 14698569923)) (node (lf 69826438225983) (lf 1130512370872401982) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10404369013426299748362) (lf 1026937273474383956) (lf 122052770775128) (lf 10404369013426299748362)) (node (lf 12684992669) (lf 1116992771199942710) (lf 12684992669) (lf 12684992669)) (node (lf 69825364418639) (lf 1130491476795719692) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195173) (lf 828737105206640648) (lf 3195173) (lf 3195173))) (node (node (lf 55528894275619) (lf 1026906483658850332) (lf 55528894275619) (lf 55528894275619)) (node (lf 125908377182341) (lf 112158642372672) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365720846502) (lf 138003608223766) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342673) (lf 8191120057635816423436) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074117765) (lf 900818886352863243) (lf 7305703374689027883040) (lf 11074117765)) (node (lf 8707655931444491223180) (lf 9150666019036560490540) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724082885) (lf 9150611993433217990732) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056371) (lf 1130534359494672422) (lf 2056371) (lf 2056371))) (node (node (lf 46732801187861) (lf 94568201060396) (lf 7305766438277950718008) (lf 46732801187861)) (node (lf 105015777091751) (lf 7527109351664846848054) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106488855) (lf 1117018060370149476) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227907) (lf 1103503967650562116) (lf 3227907) (lf 3227907))) (node (node (lf 1279038238836817932) (lf 123155503726688) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819325111) (lf 102263037624378) (lf 12819325111) (lf 12819325111)) (node (lf 53332287299617) (lf 134699570364428) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178801) (lf 936823495189987336) (lf 3178801) (lf 3178801))) (node (node (lf 8412526040113556504708) (lf 85770363551772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118210990497987) (lf 117656200593472) (lf 118210990497987) (lf 118210990497987)) (node (lf 13282196222757368004680) (lf 1103490770692259866) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3277151) (lf 909804096448970764) (lf 3277151) (lf 3277151)))) (node (node (node (lf 10268778629) (lf 117653516058635) (lf 936836690403262496) (lf 10268778629)) (node (lf 62126769446957) (lf 9150422829054728552500) (lf 62126769446957) (lf 62126769446957)) (node (lf 6375989319) (lf 9150611997831264501844) (lf 6375989319) (lf 6375989319)) (node (lf 7986798679) (lf 1103483075587145776) (lf 7986798679) (lf 7986798679))) (node (node (lf 117110136283269) (lf 837769596450062390) (lf 891817185730150462) (lf 117110136283269)) (node (lf 101717107974297) (lf 1035927976698970166) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287332425) (lf 1130491476527284232) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244301) (lf 134703731114058) (lf 3244301) (lf 3244301))) (node (node (lf 1319067) (lf 7379472334386467536924) (lf 1319067) (lf 1319067)) (node (lf 5570650179) (lf 8265123232001670463546) (lf 5570650179) (lf 5570650179)) (node (lf 15504007331) (lf 1130511268542185492) (lf 15504007331) (lf 15504007331)) (node (lf 3309881) (lf 7453151215494289850380) (lf 3309881) (lf 3309881))) (node (node (lf 11879637129) (lf 7527109346167288709164) (lf 11879637129) (lf 11879637129)) (node (lf 44535120453641) (lf 126450951569472) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826572574827) (lf 1130500274231050272) (lf 69826572574827) (lf 69826572574827)) (node (lf 3359083) (lf 7674584206371291693076) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 286727) (lf 3219847) (lf 104459510726678) (lf 286727)) (node (lf 102815948431523) (lf 8043699245025388494892) (lf 102815948431523) (lf 102815948431523)) (node (lf 936859236700815496) (lf 9150593976835685220424) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7584161841) (lf 1130512369127571492) (lf 7584161841) (lf 7584161841))) (node (node (lf 918828892453707908) (lf 1008923970718318603) (lf 855775195645329446) (lf 918828892453707908)) (node (lf 12282388627) (lf 8412634130898297126964) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 1080981566769725526) (lf 5839167571) (lf 5839167571)) (node (lf 16712106168) (lf 1130512370469748792) (lf 16712106168) (lf 16712106168))) (node (node (lf 101165808427156) (lf 136349643374656) (lf 909835983359918150) (lf 101165808427156)) (node (lf 105015911276715) (lf 9150566945342316298294) (lf 105015911276715) (lf 105015911276715)) (node (lf 1126021967331868826) (lf 1103503963624030216) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3277083) (lf 138004682096744) (lf 3277083) (lf 3277083))) (node (node (lf 2886000675) (lf 819740902544556060) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289283) (lf 1008916274136809536) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214782563847118798918) (lf 138001057775638) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457353) (lf 7010501415318493364236) (lf 3457353) (lf 3457353)))) (node (node (node (lf 872488965) (lf 837764092583575559) (lf 855768597501820954) (lf 872488965)) (node (lf 97318390292621) (lf 8412724198492798189612) (lf 97318390292621) (lf 97318390292621)) (node (lf 119860459299010) (lf 8486457149184428113996) (lf 119860459299010) (lf 119860459299010)) (node (lf 1666396739890462770) (lf 1103490771497566246) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3288604689) (lf 136347898544139) (lf 882798991359115306) (lf 3288604689)) (node (lf 9002839869819446395028) (lf 8855464075059188760628) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1531272257522516036) (lf 123153758896224) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1040481) (lf 138001460691006) (lf 1040481) (lf 1040481))) (node (node (lf 120409073885339) (lf 116558434123860) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356244527) (lf 1116992771602710582) (lf 35738356244527) (lf 35738356244527)) (node (lf 123710025195735) (lf 1130496974353940492) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227943) (lf 855758701897170952) (lf 3227943) (lf 3227943))) (node (node (lf 12148056227) (lf 85770363207708) (lf 12148056227) (lf 12148056227)) (node (lf 8412670170696942895236) (lf 1026937269984591936) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870067985174806694) (lf 1103469879971020826) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473749) (lf 792710506137124876) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13221798021) (lf 1026919677798285323) (lf 828750298272432160) (lf 13221798021)) (node (lf 3288719403) (lf 7527091336166825705524) (lf 3288719403) (lf 3288719403)) (node (lf 130306155323533) (lf 1117004865827848268) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224480056518695862450) (lf 1103489672254357546) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 99516339626131) (lf 94568201404460) (lf 882806687940509752) (lf 99516339626131)) (node (lf 1107986675685277862) (lf 8486340043499488362550) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1108007568553951430) (lf 1080990362862747750) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3293443) (lf 1130534361507938372) (lf 3293443) (lf 3293443))) (node (node (lf 103914654638235) (lf 125354526982244) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738356162593) (lf 8043699252721969889338) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101313184) (lf 1130534357749841932) (lf 15101313184) (lf 15101313184)) (node (lf 3309873) (lf 999873891047030792) (lf 3309873) (lf 3309873))) (node (node (lf 10847144912192639614982) (lf 7822230229749414133804) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117661167575234) (lf 1117012562409111616) (lf 117661167575234) (lf 117661167575234)) (node (lf 1630363545429098538) (lf 134700509888538) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3375461) (lf 999876089399148556) (lf 3375461) (lf 3375461)))) (node (node (node (lf 106507) (lf 126450682822667) (lf 765702103586127908) (lf 106507)) (node (lf 91882494649641645491191824) (lf 963869282075672628) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53331750412361) (lf 116556689129556) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712130775) (lf 1130511270421233712) (lf 16712130775) (lf 16712130775))) (node (node (lf 7822230218758660702340) (lf 100065759707190) (lf 909831584239665214) (lf 7822230218758660702340)) (node (lf 136901614297241) (lf 100064014368822) (lf 136901614297241) (lf 136901614297241)) (node (lf 103972048137830297584173128) (lf 1130494775062216712) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3211535) (lf 138002266128458) (lf 3211535) (lf 3211535))) (node (node (lf 1826971) (lf 8855211860285916020764) (lf 1826971) (lf 1826971)) (node (lf 14161584323) (lf 981886981804605498) (lf 14161584323) (lf 14161584323)) (node (lf 57731139018789) (lf 1130517865612050452) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473723) (lf 666609717644263436) (lf 3473723) (lf 3473723))) (node (node (lf 12416491657) (lf 900814488306450476) (lf 12416491657) (lf 12416491657)) (node (lf 48933703852101) (lf 131948912394304) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826572574799) (lf 1130511269347491872) (lf 69826572574799) (lf 69826572574799)) (node (lf 3506539) (lf 7231979442191768993812) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 286739) (lf 94568200896523) (lf 1071965570347876374) (lf 286739)) (node (lf 102266125508770) (lf 918828890439909420) (lf 102266125508770) (lf 102266125508770)) (node (lf 1663051) (lf 8855464086054305038408) (lf 1663051) (lf 1663051)) (node (lf 132507191877809) (lf 1130517866685792292) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 647185) (lf 1080983764853276683) (lf 909818391173873702) (lf 647185)) (node (lf 1482805) (lf 7896161325630509187124) (lf 1482805) (lf 1482805)) (node (lf 6107586579) (lf 1008926171754922074) (lf 6107586579) (lf 6107586579)) (node (lf 2056381) (lf 134702523154488) (lf 2056381) (lf 2056381))) (node (node (lf 1269787) (lf 1008916277895102536) (lf 1071965570348023878) (lf 1269787)) (node (lf 9224227824150619963546) (lf 1026920777712959542) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826911) (lf 1103512759717183496) (lf 1826911) (lf 1826911)) (node (lf 3473693) (lf 693629116385280008) (lf 3473693) (lf 3473693))) (node (node (lf 15235063971) (lf 837755299711893532) (lf 15235063971) (lf 15235063971)) (node (lf 125907840344261) (lf 109959619084352) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143526599) (lf 138001863180310) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375437) (lf 8191093036038052151308) (lf 3375437) (lf 3375437)))) (node (node (node (lf 2483134469) (lf 918828887084204043) (lf 84669375381530) (lf 2483134469)) (node (lf 103915460059277) (lf 9150611975841031946284) (lf 103915460059277) (lf 103915460059277)) (node (lf 14631395522) (lf 9150548943038434689100) (lf 14631395522) (lf 14631395522)) (node (lf 2007251) (lf 1130517866820010022) (lf 2007251) (lf 2007251))) (node (node (lf 1543675923) (lf 900805697582202908) (lf 1071950177185234986) (lf 1543675923)) (node (lf 34638441930791) (lf 1035926878798266420) (lf 34638441930791) (lf 34638441930791)) (node (lf 117112149942421) (lf 8855473108646722584676) (lf 117112149942421) (lf 117112149942421)) (node (lf 991297) (lf 1130534361105285182) (lf 991297) (lf 991297))) (node (node (lf 981886983818403986) (lf 1117010365533585494) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 34638576148527) (lf 963872580610555962) (lf 34638576148527) (lf 34638576148527)) (node (lf 123160269373654) (lf 1130507969470382092) (lf 123160269373654) (lf 123160269373654)) (node (lf 3162411) (lf 7674728314962298044424) (lf 3162411) (lf 3162411))) (node (node (lf 12148121765) (lf 9150548916650155622428) (lf 12148121765) (lf 12148121765)) (node (lf 47834058006599) (lf 1117009263874179136) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642343) (lf 1130496975293464602) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211609) (lf 7453340366678639755276) (lf 3211609) (lf 3211609)))) (node (node (node (lf 319495) (lf 100059853537291) (lf 7674728328156437577760) (lf 319495)) (node (lf 3154468903) (lf 8486322028001467220020) (lf 3154468903) (lf 3154468903)) (node (lf 1062963875027648652) (lf 8265105231896812109908) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2007221) (lf 1130514568553513002) (lf 2007221) (lf 2007221))) (node (node (lf 99516339658901) (lf 819754098428919860) (lf 891813888269008952) (lf 99516339658901)) (node (lf 35737953558581) (lf 837769594705231926) (lf 35737953558581) (lf 35737953558581)) (node (lf 135254830145734) (lf 136347898544234) (lf 135254830145734) (lf 135254830145734)) (node (lf 3178761) (lf 134703462678598) (lf 3178761) (lf 3178761))) (node (node (lf 103914654638229) (lf 126454038773862) (lf 103914654638229) (lf 103914654638229)) (node (lf 4362543153) (lf 8043735281518988918842) (lf 4362543153) (lf 4362543153)) (node (lf 1859683) (lf 1103472078591655956) (lf 1859683) (lf 1859683)) (node (lf 3424565) (lf 6051198665889813790732) (lf 3424565) (lf 3424565))) (node (node (lf 15503515811) (lf 6863008545114027376684) (lf 15503515811) (lf 15503515811)) (node (lf 126458200121538) (lf 123152416636992) (lf 126458200121538) (lf 126458200121538)) (node (lf 16175177933) (lf 134700510019610) (lf 16175177933) (lf 16175177933)) (node (lf 3506533) (lf 7231817312605183361044) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1155085) (lf 131948912050187) (lf 7305793448880598712356) (lf 1155085)) (node (lf 16107577516) (lf 98963160563764) (lf 16107577516) (lf 16107577516)) (node (lf 101553901350691461298487312) (lf 8265123247394833252438) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16577650871) (lf 1130517867491098672) (lf 16577650871) (lf 16577650871))) (node (node (lf 1252030384766599174) (lf 1116994972370796602) (lf 999903577189843006) (lf 1252030384766599174)) (node (lf 16711622809) (lf 8043699250522946633782) (lf 16711622809) (lf 16711622809)) (node (lf 12691900407449987498056) (lf 1103483072902791176) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3326223) (lf 1130525566220091472) (lf 3326223) (lf 3326223))) (node (node (lf 53330676293661) (lf 810733699129049116) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235342531) (lf 9150611983537613340730) (lf 15235342531) (lf 15235342531)) (node (lf 1603338648727093284) (lf 137998642249748) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3277119) (lf 6272586616372495335436) (lf 3277119) (lf 3277119))) (node (node (lf 101166211170440) (lf 981879282807078956) (lf 101166211170440) (lf 101166211170440)) (node (lf 48933166948361) (lf 131949851967552) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826438324271) (lf 134700912541728) (lf 69826438324271) (lf 69826438324271)) (node (lf 3359091) (lf 8191237155624174780436) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1204357) (lf 123155503644683) (lf 7231844337501482516506) (lf 1204357)) (node (lf 26941055131661) (lf 8043744281021662281772) (lf 26941055131661) (lf 26941055131661)) (node (lf 58829979623499) (lf 9150620998433449492552) (lf 58829979623499) (lf 58829979623499)) (node (lf 1085498367919390896) (lf 137999715991588) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 9961593105863934033926) (lf 123153758814219) (lf 7453277332776530870314) (lf 9961593105863934033926)) (node (lf 1387139475112869908) (lf 9150539922645040398388) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14295916691) (lf 1035947769519194202) (lf 14295916691) (lf 14295916691)) (node (lf 137455329968316) (lf 138001058168888) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 50031738707987) (lf 1117004867975446604) (lf 111057654448202) (lf 50031738707987)) (node (lf 12685107373) (lf 8855473083357955145782) (lf 12685107373) (lf 12685107373)) (node (lf 69825498701903) (lf 137998104707084) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211553) (lf 7453250292487068925960) (lf 3211553) (lf 3211553))) (node (node (lf 12013887651) (lf 954848888547180572) (lf 12013887651) (lf 12013887651)) (node (lf 125907571875973) (lf 1026932871938015296) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805726941351) (lf 138002265882646) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490125) (lf 7305676342096147333132) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10000343173) (lf 94566456066059) (lf 7305658338692754096160) (lf 10000343173)) (node (lf 103915460010125) (lf 9150620983040286703660) (lf 103915460010125) (lf 103915460010125)) (node (lf 1495239061920104516) (lf 1008918475173527628) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2023635) (lf 1130525563401519142) (lf 2023635) (lf 2023635))) (node (node (lf 12013707411) (lf 85772108382236) (lf 891809490222497840) (lf 12013707411)) (node (lf 30239992635415) (lf 1080962875072053300) (lf 30239992635415) (lf 30239992635415)) (node (lf 134154714382484) (lf 1117018059967381604) (lf 134154714382484) (lf 134154714382484)) (node (lf 3162371) (lf 1130514570298343492) (lf 3162371) (lf 3162371))) (node (node (lf 15944730714125) (lf 1117012564556841050) (lf 15944730714125) (lf 15944730714125)) (node (lf 11732417495893935570990) (lf 1035930175722225722) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 6510338129) (lf 1130512367516958732) (lf 6510338129) (lf 6510338129)) (node (lf 3375405) (lf 7674737322161552801800) (lf 3375405) (lf 3375405))) (node (node (lf 15369412773) (lf 9150611967044938924060) (lf 15369412773) (lf 15369412773)) (node (lf 98531217785703672605851654) (lf 1026938369496236096) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454227529) (lf 1130504671874973722) (lf 62129454227529) (lf 62129454227529)) (node (lf 3440987) (lf 882782498684698636) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9740205138888510980100) (lf 1080966172666970123) (lf 7453376406470775062560) (lf 9740205138888510980100)) (node (lf 7449468967) (lf 819754096684089396) (lf 7449468967) (lf 7449468967)) (node (lf 7449747535) (lf 8412724220483030745172) (lf 7449747535) (lf 7449747535)) (node (lf 8121147447) (lf 1130525563669954602) (lf 8121147447) (lf 8121147447))) (node (node (lf 117110136316053) (lf 1026919681288339508) (lf 7305793463174249873470) (lf 117110136316053)) (node (lf 1405158271937331252) (lf 963870381587300406) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 66526426882133) (lf 1130484879457419272) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293449) (lf 138001997692998) (lf 3293449) (lf 3293449))) (node (node (lf 846764701413228692) (lf 1117024659184746608) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1597507) (lf 8043744288718243676218) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 1103478675661520916) (lf 15504023779) (lf 15504023779)) (node (lf 3424567) (lf 6789068428839538032652) (lf 3424567) (lf 3424567))) (node (node (lf 11879637157) (lf 9150404810258172526636) (lf 11879637157) (lf 11879637157)) (node (lf 57729259987013) (lf 125351439925312) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906480301) (lf 1130493677161185312) (lf 15906480301) (lf 15906480301)) (node (lf 3457383) (lf 720657310145576980) (lf 3457383) (lf 3457383)))) (node (node (node (lf 81000834017446539126980612) (lf 1026930672914726923) (lf 891802893152731172) (lf 81000834017446539126980612)) (node (lf 3959873587) (lf 7527172400960118521908) (lf 3959873587) (lf 3959873587)) (node (lf 132506252353741) (lf 981902374967394390) (lf 132506252353741) (lf 132506252353741)) (node (lf 8121032793) (lf 1130525564072607792) (lf 8121032793) (lf 8121032793))) (node (node (lf 1252047979033059334) (lf 116558433779776) (lf 891820484265033796) (lf 1252047979033059334)) (node (lf 1414164371814629418) (lf 8265096208204882935862) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558297154224275482) (lf 1130511267736879112) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211543) (lf 134705073340504) (lf 3211543) (lf 3211543))) (node (node (lf 10805813401) (lf 810733703289798684) (lf 10805813401) (lf 10805813401)) (node (lf 1613893) (lf 1080966172667363386) (lf 1613893) (lf 1613893)) (node (lf 1099004218327990436) (lf 134700912082966) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3547567) (lf 693631315408535564) (lf 3547567) (lf 3547567))) (node (node (lf 32438747504683) (lf 94565114052652) (lf 32438747504683) (lf 32438747504683)) (node (lf 57729796874249) (lf 918844283602698312) (lf 57729796874249) (lf 57729796874249)) (node (lf 1966319) (lf 1130494776941264932) (lf 1966319) (lf 1966319)) (node (lf 3252619) (lf 1071938082557329428) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155653) (lf 3506553) (lf 909828284765110294) (lf 155653)) (node (lf 90068884478223274941366282) (lf 8412616112101741101100) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 110514274869385) (lf 8265105225299742343240) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856913457) (lf 1103489671851704356) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 112160656171140) (lf 116555346771979) (lf 828753596807315494) (lf 112160656171140)) (node (lf 12148170899) (lf 900818889976905780) (lf 12148170899) (lf 12148170899)) (node (lf 131956429430988) (lf 1026938371241181270) (lf 131956429430988) (lf 131956429430988)) (node (lf 16712122612) (lf 1130507972423172152) (lf 16712122612) (lf 16712122612))) (node (node (lf 101715631349897) (lf 126454038577216) (lf 999906875724726340) (lf 101715631349897)) (node (lf 105016045559963) (lf 963870384271835190) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245001371) (lf 1103496267042521096) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162395) (lf 138003608305758) (lf 3162395) (lf 3162395))) (node (node (lf 1335331) (lf 8486322014807327686684) (lf 1335331) (lf 1335331)) (node (lf 97926681115943860034904068) (lf 954873077803057216) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 61029942616103) (lf 134701985955862) (lf 61029942616103) (lf 61029942616103)) (node (lf 3260743) (lf 7674566187574735667212) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597603) (lf 1080949679992307723) (lf 7305739400187512029210) (lf 1597603)) (node (lf 1351104630041640972) (lf 8412697176895033917484) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 99740291233317385855918090) (lf 1117002667207360584) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 811091) (lf 1130507971215212582) (lf 811091) (lf 811091))) (node (node (lf 2214731785) (lf 126452293746699) (lf 7453340383171314171946) (lf 2214731785)) (node (lf 103915996881045) (lf 9150593965840568942644) (lf 103915996881045) (lf 103915996881045)) (node (lf 14698569875) (lf 1026943867457142880) (lf 14698569875) (lf 14698569875)) (node (lf 14093884494345342271550) (lf 1130514569895690302) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 12550643867) (lf 116558433960020) (lf 1071978764487606360) (lf 12550643867)) (node (lf 851282596235411612) (lf 100064014712886) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 12913153249393756520526) (lf 1103472078054785036) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3227941) (lf 7231979435594699227144) (lf 3227941) (lf 3227941))) (node (node (lf 55528894341157) (lf 85769021030428) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172896167502018) (lf 963886874261880896) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1071983720075411622) (lf 16442523670) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3375445) (lf 765688909446594572) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221601413) (lf 918833285130780683) (lf 7674638256163890004000) (lf 13221601413)) (node (lf 8707709976289488486540) (lf 1080958477025542188) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724082829) (lf 1026932873683042380) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859795) (lf 1130500274902138922) (lf 1859795) (lf 1859795))) (node (node (lf 10182836931262867980292) (lf 954857689203769388) (lf 7453340390867895566392) (lf 10182836931262867980292)) (node (lf 855785096552530086) (lf 7896044233139708969014) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 52232641372183) (lf 1080990361923174502) (lf 52232641372183) (lf 52232641372183)) (node (lf 3252619) (lf 1130525565414785092) (lf 3252619) (lf 3252619))) (node (node (lf 1279039888305586188) (lf 1080987066072694880) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12819316918) (lf 7896107285733515526202) (lf 12819316918) (lf 12819316918)) (node (lf 6510223393) (lf 1130525561656688652) (lf 6510223393) (lf 6510223393)) (node (lf 3211569) (lf 936823496263729160) (lf 3211569) (lf 3211569))) (node (node (lf 1368103) (lf 1080949680932519964) (lf 1368103) (lf 1368103)) (node (lf 127007083520195) (lf 1008926169741606976) (lf 127007083520195) (lf 127007083520195)) (node (lf 13282196226605860044872) (lf 1130512368456482842) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3318163) (lf 8191264172823892541452) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13490004101) (lf 119852807749643) (lf 87967910264864) (lf 13490004101)) (node (lf 11215908654132681342992) (lf 900818886352961588) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449731143) (lf 1026937271729553492) (lf 7449731143) (lf 7449731143)) (node (lf 7986798647) (lf 1130504673351368752) (lf 7986798647) (lf 7986798647))) (node (node (lf 6641530511650192507012) (lf 100065759199286) (lf 8191246185913173721150) (lf 6641530511650192507012)) (node (lf 136901614297269) (lf 100062672191542) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526963769429) (lf 1103472077786349576) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260685) (lf 138002265997386) (lf 3260685) (lf 3260685))) (node (node (lf 1564833) (lf 7895981168451274506268) (lf 1564833) (lf 1564833)) (node (lf 6644392003) (lf 8486484160886587736122) (lf 6644392003) (lf 6644392003)) (node (lf 1035953273856082082) (lf 1103490770289606676) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3359035) (lf 7674512144379207122956) (lf 3359035) (lf 3359035))) (node (node (lf 12416508041) (lf 8043618180232095678508) (lf 12416508041) (lf 12416508041)) (node (lf 57730333745223) (lf 1080990361923141696) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129856929871) (lf 1130504672277626912) (lf 62129856929871) (lf 62129856929871)) (node (lf 3391851) (lf 738671708655091732) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 155659) (lf 3416479) (lf 999903577189629974) (lf 155659)) (node (lf 102266125508770) (lf 8265060173910305767468) (lf 102266125508770) (lf 102266125508770)) (node (lf 110514207752328) (lf 1008916276150272072) (lf 110514207752328) (lf 110514207752328)) (node (lf 62129454063665) (lf 1103492970386636836) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 139275) (lf 117654858416139) (lf 8781505954281794551846) (lf 139275)) (node (lf 12550824099) (lf 8486421107193269551156) (lf 12550824099) (lf 12550824099)) (node (lf 6107603027) (lf 1117010363788755030) (lf 6107603027) (lf 6107603027)) (node (lf 2056411) (lf 1130514569493037112) (lf 2056411) (lf 2056411))) (node (node (lf 101165338624136) (lf 10201579584) (lf 936857580050448454) (lf 101165338624136)) (node (lf 105015911211163) (lf 981884782781349942) (lf 105015911211163) (lf 105015911211163)) (node (lf 1126021967331803290) (lf 1130525561388253192) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3293467) (lf 5460866824533992112136) (lf 3293467) (lf 3293467))) (node (node (lf 11208532131) (lf 7379535384781250838556) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311491) (lf 1026930672914726976) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798886) (lf 134702925594646) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490121) (lf 7305649320498383061004) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1409359877) (lf 94562295316487) (lf 855768598575562778) (lf 1409359877)) (node (lf 130304007577771) (lf 9150593961442522431532) (lf 130304007577771) (lf 130304007577771)) (node (lf 13691871426) (lf 9150539935839179931724) (lf 13691871426) (lf 13691871426)) (node (lf 2023669) (lf 1130512369261789222) (lf 2023669) (lf 2023669))) (node (node (lf 5436088337) (lf 774704908015599644) (lf 909820589123387434) (lf 5436088337)) (node (lf 9002857884217955877012) (lf 9150611980239078457396) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1531272257522515988) (lf 9150666047623862812768) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1040449) (lf 1103503967247908926) (lf 1040449) (lf 1040449))) (node (node (lf 12550627475) (lf 981902376712224854) (lf 12550627475) (lf 12550627475)) (node (lf 69823350956091) (lf 900822184887844922) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101321435) (lf 1130500272888872972) (lf 15101321435) (lf 15101321435)) (node (lf 3260711) (lf 8191210127429340741640) (lf 3260711) (lf 3260711))) (node (node (lf 15369281699) (lf 918820094346887196) (lf 15369281699) (lf 15369281699)) (node (lf 8412670172895966150788) (lf 1035944469373550656) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129454243941) (lf 1130491477735243802) (lf 62129454243941) (lf 62129454243941)) (node (lf 3490133) (lf 792710507210866700) (lf 3490133) (lf 3490133)))) (node (node (node (lf 7231862348606289805445) (lf 98963160465419) (lf 7231979448788838760480) (lf 7231862348606289805445)) (node (lf 3288719399) (lf 7822239241346715402292) (lf 3288719399) (lf 3288719399)) (node (lf 1062963875027697860) (lf 112158642618444) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2040053) (lf 1130511270018580522) (lf 2040053) (lf 2040053))) (node (node (lf 117108525670547) (lf 1080958478770372652) (lf 8781532985775163473976) (lf 117108525670547)) (node (lf 1107989974287311014) (lf 837769593363054646) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 122060220809414) (lf 1117019159881777254) (lf 122060220809414) (lf 122060220809414)) (node (lf 3318163) (lf 1130514570432561222) (lf 3318163) (lf 3318163))) (node (node (lf 86322065875085) (lf 1117018062114979940) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362592305) (lf 8486421110491804434490) (lf 4362592305) (lf 4362592305)) (node (lf 123709957996704) (lf 137998641578004) (lf 123709957996704) (lf 123709957996704)) (node (lf 3326257) (lf 666609712141336588) (lf 3326257) (lf 3326257))) (node (node (lf 10847144912193109417990) (lf 8043591158634331406380) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 126457260597442) (lf 119855223881792) (lf 126457260597442) (lf 126457260597442)) (node (lf 1630361895557480490) (lf 137999044771866) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3391845) (lf 76972793987084) (lf 3391845) (lf 3391845)))) (node (node (node (lf 221195) (lf 7114063879) (lf 792723700276658212) (lf 221195)) (node (lf 11216124835161333678096) (lf 1008905279020466228) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 44535388905489) (lf 9150666041026793046100) (lf 44535388905489) (lf 44535388905489)) (node (lf 16712130743) (lf 1130512369932877872) (lf 16712130743) (lf 16712130743))) (node (node (lf 7822230220957683957892) (lf 102264782454842) (lf 8191264200311683235902) (lf 7822230220957683957892)) (node (lf 12416622745) (lf 7822320307239519846454) (lf 12416622745) (lf 12416622745)) (node (lf 12691792317210438565960) (lf 1103475376321282056) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3244303) (lf 1130534361910591562) (lf 3244303) (lf 3244303))) (node (node (lf 1827007) (lf 9150359765465805717532) (lf 1827007) (lf 1827007)) (node (lf 15235326147) (lf 1008908578226700346) (lf 15235326147) (lf 15235326147)) (node (lf 1603338648727339076) (lf 134700107235348) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3506491) (lf 8781316788803793485836) (lf 3506491) (lf 3506491))) (node (node (lf 12416589961) (lf 918828887084367916) (lf 12416589961) (lf 12416589961)) (node (lf 57729796874309) (lf 136347495776320) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826438324327) (lf 1130512368859136032) (lf 69826438324327) (lf 69826438324327)) (node (lf 3539307) (lf 7305766418486741418004) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 548883) (lf 100065759117323) (lf 122052099637270) (lf 548883)) (node (lf 12483649698) (lf 8412670155297269645356) (lf 12483649698) (lf 12483649698)) (node (lf 50033081294923) (lf 9150611991234194735176) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507057660081) (lf 134701180977188) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 385035) (lf 119855223881739) (lf 91266445148198) (lf 385035)) (node (lf 31339638579237) (lf 8265096207105371308084) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430150867) (lf 1026940568922259546) (lf 14430150867) (lf 14430150867)) (node (lf 2007277) (lf 1103503966845255736) (lf 2007277) (lf 2007277))) (node (node (lf 32437539397651) (lf 1117002668952191048) (lf 999907975907491910) (lf 32437539397651)) (node (lf 9224218816401005428890) (lf 8855464076158700388406) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690034775) (lf 1130534357481406472) (lf 53332690034775) (lf 53332690034775)) (node (lf 3490077) (lf 7305649318299359805448) (lf 3490077) (lf 3490077))) (node (node (lf 11476983971) (lf 837755301054070812) (lf 11476983971) (lf 11476983971)) (node (lf 112713432342661) (lf 954875276826345536) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407143526567) (lf 134703462531094) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391821) (lf 738667311682322444) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483200005) (lf 981879282806915079) (lf 1071941381092212762) (lf 2483200005)) (node (lf 130303739125901) (lf 1026915281496997932) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679437) (lf 963882478899740748) (lf 1679437) (lf 1679437)) (node (lf 2007219) (lf 134701315194918) (lf 2007219) (lf 2007219))) (node (node (lf 1812111379) (lf 963856092365504540) (lf 7305739412282139934768) (lf 1812111379)) (node (lf 34638441930775) (lf 1116991671688314932) (lf 34638441930775) (lf 34638441930775)) (node (lf 134154714497220) (lf 9150621013826612281444) (lf 134154714497220) (lf 134154714497220)) (node (lf 925793) (lf 1103490773510832196) (lf 925793) (lf 925793))) (node (node (lf 1286173) (lf 117657945751638) (lf 1286173) (lf 1286173)) (node (lf 69823216705591) (lf 981886979388473402) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843297) (lf 1103489670241091596) (lf 1843297) (lf 1843297)) (node (lf 3195179) (lf 882780299661443080) (lf 3195179) (lf 3195179))) (node (node (lf 11611185285) (lf 963856090620674076) (lf 11611185285) (lf 11611185285)) (node (lf 56630687899719) (lf 116556688949312) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243913) (lf 1103478676064174106) (lf 62129454243913) (lf 62129454243913)) (node (lf 3342681) (lf 855760900920426508) (lf 3342681) (lf 3342681)))) (node (node (node (lf 581639) (lf 100064014286859) (lf 882793493800976416) (lf 581639)) (node (lf 4228243499) (lf 819754095341912116) (lf 4228243499) (lf 4228243499)) (node (lf 5436465227) (lf 8412679184486756958292) (lf 5436465227) (lf 5436465227)) (node (lf 8523817079) (lf 1130517867088445482) (lf 8523817079) (lf 8523817079))) (node (node (lf 117108525703317) (lf 98966247571508) (lf 909828285704781880) (lf 117108525703317)) (node (lf 66524279136309) (lf 900819985864589366) (lf 66524279136309) (lf 66524279136309)) (node (lf 1108007568553951430) (lf 1117024657439916144) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3211529) (lf 1103503967784779846) (lf 3211529) (lf 3211529))) (node (node (lf 103914654638221) (lf 131951596798058) (lf 103914654638221) (lf 103914654638221)) (node (lf 4362543137) (lf 8412670162993851039802) (lf 4362543137) (lf 4362543137)) (node (lf 6913040483) (lf 1130493676355878932) (lf 6913040483) (lf 6913040483)) (node (lf 3473717) (lf 6124985642184786214924) (lf 3473717) (lf 3473717))) (node (node (lf 15503646887) (lf 819749694476828716) (lf 15503646887) (lf 15503646887)) (node (lf 1646665) (lf 1080987063388209216) (lf 1646665) (lf 1646665)) (node (lf 16175177901) (lf 137999044902938) (lf 16175177901) (lf 16175177901)) (node (lf 3539301) (lf 693635712381304852) (lf 3539301) (lf 3539301)))) (node (node (node (lf 42334217805837) (lf 136347495432199) (lf 8191237164420267802660) (lf 42334217805837)) (node (lf 1466419) (lf 1080962874132135988) (lf 1466419) (lf 1466419)) (node (lf 101553901350691461298454544) (lf 8412697199984778100822) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1117028512710705334) (lf 134701986283568) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1252047976952643590) (lf 102264782962746) (lf 104460584681534) (lf 1252047976952643590)) (node (lf 1116994424628740248) (lf 8486421108292781178934) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1794139) (lf 1130504670667014152) (lf 1794139) (lf 1794139)) (node (lf 3178773) (lf 134704133898320) (lf 3178773) (lf 3178773))) (node (node (lf 1297071879269613584) (lf 7822230220953321111580) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 14161633475) (lf 1035930175990972474) (lf 14161633475) (lf 14161633475)) (node (lf 125909316706469) (lf 1130534358286712852) (lf 125909316706469) (lf 125909316706469)) (node (lf 3309887) (lf 7231817308207136849932) (lf 3309887) (lf 3309887))) (node (node (lf 101166882275464) (lf 1008900880973955116) (lf 101166882275464) (lf 101166882275464)) (node (lf 57729259970569) (lf 136347898544192) (lf 57729259970569) (lf 57729259970569)) (node (lf 16108085478) (lf 1130525562998865952) (lf 16108085478) (lf 16108085478)) (node (lf 3391859) (lf 936830092259754004) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1335429) (lf 125354526933003) (lf 720660608680460314) (lf 1335429)) (node (lf 24741897609229) (lf 8265105209906579554348) (lf 24741897609229) (lf 24741897609229)) (node (lf 58829979639883) (lf 1080973869248757832) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507124760752) (lf 1130534359360454692) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1140957193) (lf 125351439925259) (lf 792726998811541546) (lf 1140957193)) (node (lf 1387137825643986964) (lf 954862085505450036) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14698602707) (lf 1080983764853407834) (lf 14698602707) (lf 14698602707)) (node (lf 8523735135) (lf 1130534360702631992) (lf 8523735135) (lf 8523735135))) (node (node (lf 10404224881745549475850) (lf 112160387612748) (lf 1071967769371279434) (lf 10404224881745549475850)) (node (lf 12685107357) (lf 9150620988537844842550) (lf 12685107357) (lf 12685107357)) (node (lf 52232909938767) (lf 1103466580496564236) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244321) (lf 7305739390291907379208) (lf 3244321) (lf 3244321))) (node (node (lf 15235113123) (lf 963856087936139292) (lf 15235113123) (lf 15235113123)) (node (lf 125908377247941) (lf 112157300195392) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143297191) (lf 138002668584982) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539277) (lf 7453250294686092181516) (lf 3539277) (lf 3539277)))) (node (node (node (lf 11074084997) (lf 819754091852234763) (lf 7674593220167616217120) (lf 11074084997)) (node (lf 130303739076749) (lf 1035922480751755308) (lf 130303739076749) (lf 130303739076749)) (node (lf 1495239061920104460) (lf 8486529206778466173004) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023603) (lf 134701315325990) (lf 2023603) (lf 2023603))) (node (node (lf 14161191059) (lf 1080949682677350428) (lf 936845485422542896) (lf 14161191059)) (node (lf 34638307581975) (lf 1116991672091082804) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761367) (lf 125352782151780) (lf 1761367) (lf 1761367)) (node (lf 3187075) (lf 1103496271069052996) (lf 3187075) (lf 3187075))) (node (node (lf 18143888187405) (lf 119856969007194) (lf 18143888187405) (lf 18143888187405)) (node (lf 11732696719620923932718) (lf 102261695447098) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 53332689952801) (lf 1130514566540247052) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457325) (lf 891787498916200456) (lf 3457325) (lf 3457325))) (node (node (lf 15369281669) (lf 1026906485403975708) (lf 15369281669) (lf 15369281669)) (node (lf 98531217821732469624815622) (lf 1035945568885194816) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500738633) (lf 1130507970409906202) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473755) (lf 8191237151226128269324) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9740205138888510980100) (lf 102263037575179) (lf 7674737335355692335136) (lf 9740205138888510980100)) (node (lf 7449600047) (lf 837768491032854580) (lf 7449600047) (lf 7449600047)) (node (lf 5302214727) (lf 9150593983432754987092) (lf 5302214727) (lf 5302214727)) (node (lf 8523800679) (lf 134701583761450) (lf 8523800679) (lf 8523800679))) (node (node (lf 99516339626117) (lf 98966247915572) (lf 882809986475393086) (lf 99516339626117)) (node (lf 1405189058262908980) (lf 981884780365217846) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 53332287348809) (lf 134699301388296) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326217) (lf 1103512763877933126) (lf 3326217) (lf 3326217))) (node (node (lf 846764701413228684) (lf 131951596912752) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 4765294659) (lf 8265105217603160948794) (lf 4765294659) (lf 4765294659)) (node (lf 15369789635) (lf 1130500273425743892) (lf 15369789635) (lf 15369789635)) (node (lf 3178809) (lf 7010429357724455305228) (lf 3178809) (lf 3178809))) (node (node (lf 12416508069) (lf 819749698637578284) (lf 12416508069) (lf 12416508069)) (node (lf 40136939708425) (lf 1080989262411497536) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080994217999302828) (lf 1130494776672829472) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3178857) (lf 8191075026037589147668) (lf 3178857) (lf 3178857)))) (node (node (node (lf 95118293049477) (lf 1026932871938015243) (lf 936838888352776228) (lf 95118293049477)) (node (lf 3959840787) (lf 7822320306140008218676) (lf 3959840787) (lf 3959840787)) (node (lf 132506252353737) (lf 8412724221582542372950) (lf 132506252353737) (lf 132506252353737)) (node (lf 8121032761) (lf 134701986414640) (lf 8121032761) (lf 8121032761))) (node (node (lf 10256777044238822162438) (lf 117657945423936) (lf 891820485338775620) (lf 10256777044238822162438)) (node (lf 1414164371814629402) (lf 9150539923744552026166) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558297154224209946) (lf 1103490769484300296) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227927) (lf 138003608223832) (lf 3227927) (lf 3227927))) (node (node (lf 15100813469) (lf 6863008536317934354460) (lf 15100813469) (lf 15100813469)) (node (lf 46734412161093) (lf 1116994970223198266) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003074083391570215076) (lf 137999446966294) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195205) (lf 8781343810401557757964) (lf 3195205) (lf 3195205))) (node (node (lf 58827026571307) (lf 1080958476085624876) (lf 58827026571307) (lf 58827026571307)) (node (lf 57730333745161) (lf 7896161336625625464904) (lf 57730333745161) (lf 57730333745161)) (node (lf 16108085478) (lf 1130496975964553252) (lf 16108085478) (lf 16108085478)) (node (lf 3375481) (lf 891803990382395414) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 286725) (lf 3539321) (lf 891817184522125334) (lf 286725)) (node (lf 90068884532267570048622602) (lf 9150485875051465343020) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114912455614601) (lf 9150548940839411433544) (lf 114912455614601) (lf 114912455614601)) (node (lf 7584210993) (lf 1130511269615927332) (lf 7584210993) (lf 7584210993))) (node (node (lf 112161729912964) (lf 1080980466318344203) (lf 7305766428382346068006) (lf 112161729912964)) (node (lf 12550856883) (lf 7822338320538517733428) (lf 12550856883) (lf 12550856883)) (node (lf 131956429430984) (lf 1035945569153761366) (lf 131956429430984) (lf 131956429430984)) (node (lf 136905708437688) (lf 1103489673193881656) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 828750302635262088) (lf 10201415744) (lf 107759119564868) (lf 828750302635262088)) (node (lf 103916399648923) (lf 8486484158687564480566) (lf 103916399648923) (lf 103916399648923)) (node (lf 120410684874907) (lf 1130517864806744072) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195163) (lf 1130534363252768862) (lf 3195163) (lf 3195163))) (node (node (lf 2617548835) (lf 819740901202378780) (lf 2617548835) (lf 2617548835)) (node (lf 117111478853827) (lf 963880277192015936) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731273252903) (lf 138000520839190) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293511) (lf 720652912099065868) (lf 3293511) (lf 3293511)))) (node (node (node (lf 106663500726404) (lf 85770362912779) (lf 828746999737548826) (lf 106663500726404)) (node (lf 1351106279510409228) (lf 981879283881033772) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 99740291233317385788735498) (lf 7896161338824648720460) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811059) (lf 1103489671985922086) (lf 811059) (lf 811059))) (node (node (lf 3288473609) (lf 131948912394251) (lf 855777393594843178) (lf 3288473609)) (node (lf 9002857885867424759972) (lf 1008905281033994292) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 9150612004428334268512) (lf 1744981) (lf 1744981)) (node (lf 1040505) (lf 1130517868430622782) (lf 1040505) (lf 1040505))) (node (node (lf 14698127515) (lf 1080980469002928212) (lf 130849266532440) (lf 14698127515)) (node (lf 1564735) (lf 9150666024534118629430) (lf 1564735) (lf 1564735)) (node (lf 12913288357932669026382) (lf 1130493675819008012) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3162407) (lf 7305766411889671651336) (lf 3162407) (lf 3162407))) (node (node (lf 10773348923200854310916) (lf 1080949679992602652) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7822338331541218279556) (lf 981901273039798336) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108012517094375590) (lf 16845176854) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3391829) (lf 8781415867995595816972) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074183301) (lf 954862082686615563) (lf 792721501253402656) (lf 11074183301)) (node (lf 8707709974640019669132) (lf 1116987274044571692) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713566560397) (lf 8855473095452583051340) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859763) (lf 1130504672948715562) (lf 1859763) (lf 1859763))) (node (node (lf 99516071190675) (lf 963864888458526764) (lf 855785090176237624) (lf 99516071190675)) (node (lf 9076653869361651925158) (lf 8043618185729653817398) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976631495) (lf 1117019159479009382) (lf 122609976631495) (lf 122609976631495)) (node (lf 3260675) (lf 134703328591940) (lf 3260675) (lf 3260675))) (node (node (lf 88521223397525) (lf 1117015863091724384) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356228145) (lf 8412616119798322495546) (lf 35738356228145) (lf 35738356228145)) (node (lf 123710025113761) (lf 134699570495500) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244337) (lf 999873890375893000) (lf 3244337) (lf 3244337))) (node (node (lf 10846928735012479320070) (lf 1116978477951549468) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127008023060679) (lf 119853881704512) (lf 127008023060679) (lf 127008023060679)) (node (lf 61030076604459) (lf 1130514567479771162) (lf 61030076604459) (lf 61030076604459)) (node (lf 3342687) (lf 909804097522712588) (lf 3342687) (lf 3342687)))) (node (node (node (lf 13490135177) (lf 123151745286155) (lf 999887085186564128) (lf 13490135177)) (node (lf 11216124835161333678124) (lf 918833285130879028) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 7449862223) (lf 9150621005030519259220) (lf 7449862223) (lf 7449862223)) (node (lf 7986667575) (lf 1130507971886301232) (lf 7986667575) (lf 7986667575))) (node (node (lf 7822122132367603810436) (lf 100065759543350) (lf 891817186803892286) (lf 7822122132367603810436)) (node (lf 12416639129) (lf 1080963973643763766) (lf 12416639129) (lf 12416639129)) (node (lf 66526426865737) (lf 1130493675550572552) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293453) (lf 1103503968053215306) (lf 3293453) (lf 3293453))) (node (node (lf 1826977) (lf 8043555121041219354652) (lf 1826977) (lf 1826977)) (node (lf 13356277955) (lf 981886980462428218) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 1130512368053829652) (lf 1876069) (lf 1876069)) (node (lf 3391803) (lf 666609716570521612) (lf 3391803) (lf 3391803))) (node (node (lf 12416589989) (lf 837764095804915756) (lf 12416589989) (lf 12416589989)) (node (lf 48933166964745) (lf 1117019159478976576) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129856929839) (lf 1130507970812559392) (lf 62129856929839) (lf 62129856929839)) (node (lf 3441003) (lf 8191093040436098662420) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 286731) (lf 3359103) (lf 104460584468502) (lf 286731)) (node (lf 11544125602) (lf 8412634126500250615852) (lf 11544125602) (lf 11544125602)) (node (lf 114362699792520) (lf 8486529204579442917448) (lf 114362699792520) (lf 114362699792520)) (node (lf 132507192107217) (lf 1130514568150859812) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 139271) (lf 117656200593419) (lf 891803991590617126) (lf 139271)) (node (lf 12550824083) (lf 9150503893848021368884) (lf 12550824083) (lf 12550824083)) (node (lf 6107619411) (lf 8412724223781565628506) (lf 6107619411) (lf 6107619411)) (node (lf 2056379) (lf 1103496270263746616) (lf 2056379) (lf 2056379))) (node (node (lf 101165808427144) (lf 954873082366558280) (lf 936857581124190278) (lf 101165808427144)) (node (lf 9224227824150620029098) (lf 9150593966940080570422) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1126020317460381850) (lf 134699302060040) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3375389) (lf 7010429355525432049672) (lf 3375389) (lf 3375389))) (node (node (lf 11476967587) (lf 7527109337371195686940) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182403) (lf 109958276907072) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214755541699262988326) (lf 138001460477974) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3195211) (lf 7453223273088327909388) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483101701) (lf 94562295316491) (lf 891797395594592282) (lf 2483101701)) (node (lf 103915460059301) (lf 1008900882987483180) (lf 103915460059301) (lf 103915460059301)) (node (lf 14631403723) (lf 954875279644983372) (lf 14631403723) (lf 14631403723)) (node (lf 2056437) (lf 1130514568285077542) (lf 2056437) (lf 2056437))) (node (node (lf 5436219409) (lf 810733705034629148) (lf 8191264189316566958122) (lf 5436219409)) (node (lf 9002857885867424645268) (lf 1026919679543509044) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1531270608053633044) (lf 1080987064327864416) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 991345) (lf 1130525565012131902) (lf 991345) (lf 991345))) (node (node (lf 14698373275) (lf 1008923974476496982) (lf 14698373275) (lf 14698373275)) (node (lf 35738356211759) (lf 918836583665762362) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101321431) (lf 1103483073171226636) (lf 15101321431) (lf 15101321431)) (node (lf 3309863) (lf 855758702970912776) (lf 3309863) (lf 3309863))) (node (node (lf 99517413499043) (lf 9150539909450900865052) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412670172896167501956) (lf 116555346772032) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66527500755045) (lf 1130493676758532122) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539285) (lf 828739303156154380) (lf 3539285) (lf 3539285)))) (node (node (node (lf 73735) (lf 1080962874132037643) (lf 855771896036704288) (lf 73735)) (node (lf 4228259887) (lf 7896026217641687826484) (lf 4228259887) (lf 4228259887)) (node (lf 1062963875027697804) (lf 9150666036628746534988) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2007269) (lf 1103490771766001706) (lf 2007269) (lf 2007269))) (node (node (lf 117110136283283) (lf 1116987275789402156) (lf 7674737348549831868472) (lf 117110136283283)) (node (lf 1107989974220161190) (lf 8855274924974350483510) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 135254830145746) (lf 1117024657037197418) (lf 135254830145746) (lf 135254830145746)) (node (lf 3350935) (lf 1103496271203270726) (lf 3350935) (lf 3350935))) (node (node (lf 103914386186389) (lf 125354527146084) (lf 103914386186389) (lf 103914386186389)) (node (lf 4362592289) (lf 918836585679126586) (lf 4362592289) (lf 4362592289)) (node (lf 123709957996704) (lf 1130488178797658132) (lf 123709957996704) (lf 123709957996704)) (node (lf 3375413) (lf 5682263784414951669772) (lf 3375413) (lf 3375413))) (node (node (lf 88859811120685952352403462) (lf 9150395803058917769260) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575462789314) (lf 1026943867054456896) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 13355938164155175485482) (lf 1103503964831989786) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3424613) (lf 1071933684510818316) (lf 3424613) (lf 3424613)))) (node (node (node (lf 352267) (lf 7114063883) (lf 792723701350400036) (lf 352267)) (node (lf 11216124835161333661712) (lf 1026919677798383668) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 101553310987325458780586000) (lf 1080980467258097748) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577781975) (lf 1103492971191943216) (lf 16577781975) (lf 16577781975))) (node (node (lf 7822230220957885309060) (lf 963872585039921210) (lf 909831585313407038) (lf 7822230220957885309060)) (node (lf 16711622837) (lf 8265042165009354391606) (lf 16711622837) (lf 16711622837)) (node (lf 12691900407449987498068) (lf 1130496974085505032) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3260687) (lf 134704133767248) (lf 3260687) (lf 3260687))) (node (node (lf 122058542678170) (lf 774704906270769180) (lf 122058542678170) (lf 122058542678170)) (node (lf 13624729795) (lf 1008908579568877626) (lf 13624729795) (lf 13624729795)) (node (lf 1603338648727339044) (lf 1130525562193559572) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3162431) (lf 909804095509020684) (lf 3162431) (lf 3162431))) (node (node (lf 101166882275492) (lf 954857684640202796) (lf 101166882275492) (lf 101166882275492)) (node (lf 44535120437257) (lf 8456585280) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076833871) (lf 1130514567882424352) (lf 61030076833871) (lf 61030076833871)) (node (lf 3285391) (lf 855765298966937620) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548899) (lf 102264782405643) (lf 6980042774) (lf 548899)) (node (lf 1417261) (lf 9150539918246993887276) (lf 1417261) (lf 1417261)) (node (lf 58829174317131) (lf 1026930674659786824) (lf 58829174317131) (lf 58829174317131)) (node (lf 132507124990160) (lf 1130525563267301412) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 647179) (lf 123152416636939) (lf 999890383721447462) (lf 647179)) (node (lf 31339638464533) (lf 8412670159695316156468) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698586323) (lf 1026940570264436826) (lf 14698586323) (lf 14698586323)) (node (lf 2007229) (lf 1130525564609478712) (lf 2007229) (lf 2007229))) (node (node (lf 50029725442067) (lf 109961364357192) (lf 8781650087062056714310) (lf 50029725442067)) (node (lf 9224227823600260169882) (lf 1026920779055136822) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825498701915) (lf 1103463281961631756) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522845) (lf 7674584199774221926408) (lf 3522845) (lf 3522845))) (node (node (lf 12013854883) (lf 900805692213428252) (lf 12013854883) (lf 12013854883)) (node (lf 125908377215173) (lf 963882476215304256) (lf 125908377215173) (lf 125908377215173)) (node (lf 127008828350631) (lf 138001997414422) (lf 127008828350631) (lf 127008828350631)) (node (lf 3440973) (lf 7453232280287582666764) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4630814725) (lf 94565113888779) (lf 7305649331493499338784) (lf 4630814725)) (node (lf 97318390243469) (lf 1035922479409578028) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921869) (lf 981896877409255500) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056439) (lf 137999850078246) (lf 2056439) (lf 2056439))) (node (node (lf 1812127763) (lf 1026906487148806172) (lf 828759094365454384) (lf 1812127763)) (node (lf 31339772698647) (lf 98964503085108) (lf 31339772698647) (lf 31339772698647)) (node (lf 134154714497172) (lf 1035953267077333092) (lf 134154714497172) (lf 134154714497172)) (node (lf 925761) (lf 1130512371275055172) (lf 925761) (lf 925761))) (node (node (lf 18143888236565) (lf 1008926173499752538) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823216705583) (lf 1008908577555349562) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690018385) (lf 1130511268005314572) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244331) (lf 882780300735184904) (lf 3244331) (lf 3244331))) (node (node (lf 15369347237) (lf 981870489130188828) (lf 15369347237) (lf 15369347237)) (node (lf 56630687883331) (lf 981902372551442496) (lf 56630687883331) (lf 56630687883331)) (node (lf 66527500755017) (lf 1130500273828397082) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359067) (lf 7305793435686459179020) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1122313) (lf 102258876825607) (lf 8191237162221244547104) (lf 1122313)) (node (lf 7449468971) (lf 8855256909476329340980) (lf 7449468971) (lf 7449468971)) (node (lf 5436465223) (lf 9150548947436481200212) (lf 5436465223) (lf 5436465223)) (node (lf 8121147495) (lf 134701583630378) (lf 8121147495) (lf 8121147495))) (node (node (lf 99516071190661) (lf 900818891721736244) (lf 936849884542795832) (lf 99516071190661)) (node (lf 66524816023607) (lf 918834384642506806) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332287348821) (lf 1103458883646619656) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227913) (lf 1130525565549002822) (lf 3227913) (lf 3227913))) (node (node (lf 103914386137229) (lf 136349643374698) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362477601) (lf 9150539925943575281722) (lf 4362477601) (lf 4362477601)) (node (lf 7181475939) (lf 1130494775867523092) (lf 7181475939) (lf 7181475939)) (node (lf 3506485) (lf 6272559594774731063308) (lf 3506485) (lf 3506485))) (node (node (lf 127005875298467) (lf 8043600165833586163756) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535120453701) (lf 1117015860944044096) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676941) (lf 1130534358689366042) (lf 15906676941) (lf 15906676941)) (node (lf 3359079) (lf 7231844334202947633172) (lf 3359079) (lf 3359079)))) (node (node (node (lf 80999653353768227677749252) (lf 136347495432203) (lf 7674737337554715590692) (lf 80999653353768227677749252)) (node (lf 3691421747) (lf 1116991671687970868) (lf 3691421747) (lf 3691421747)) (node (lf 123709085556937) (lf 981902373625217110) (lf 123709085556937) (lf 123709085556937)) (node (lf 2039929) (lf 138000521166896) (lf 2039929) (lf 2039929))) (node (node (lf 1252047979033059346) (lf 109961363914816) (lf 999903577860980798) (lf 1252047979033059346)) (node (lf 1531963) (lf 9150503894947532996662) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 1130507969201946632) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195157) (lf 138002668781648) (lf 3195157) (lf 3195157))) (node (node (lf 1297089471455658000) (lf 8412526031313100505116) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 15235375299) (lf 8855473085556978401338) (lf 15235375299) (lf 15235375299)) (node (lf 1099008066820260036) (lf 134700509380630) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3350935) (lf 7453178237092054122508) (lf 3350935) (lf 3350935))) (node (node (lf 101166882259080) (lf 1026915279751872556) (lf 101166882259080) (lf 101166882259080)) (node (lf 57730333810761) (lf 8486421118188385828936) (lf 57730333810761) (lf 57730333810761)) (node (lf 16108085478) (lf 137999447556128) (lf 16108085478) (lf 16108085478)) (node (lf 3424627) (lf 8191291198819703324692) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1597573) (lf 131951596797963) (lf 747682207518474266) (lf 1597573)) (node (lf 26941055082509) (lf 8412679162496524402732) (lf 26941055082509) (lf 26941055082509)) (node (lf 58829979607107) (lf 1117002666804592712) (lf 58829979607107) (lf 58829979607107)) (node (lf 132506990543024) (lf 1130496976098770982) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 2214731789) (lf 1080989262411497483) (lf 792726999885283370) (lf 2214731789)) (node (lf 1387139475112755220) (lf 8265105214304626065460) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14430134467) (lf 119855224012890) (lf 14430134467) (lf 14430134467)) (node (lf 8523735103) (lf 1103489673596534846) (lf 8523735103) (lf 8523735103))) (node (node (lf 10404368996933625331722) (lf 963886878691082324) (lf 114356189331536) (lf 10404368996933625331722)) (node (lf 12685058221) (lf 1035927978309894198) (lf 12685058221) (lf 12685058221)) (node (lf 69825364451415) (lf 1130488178260787212) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277089) (lf 7674674271766769500168) (lf 3277089) (lf 3277089))) (node (node (lf 8338730055520019054755) (lf 981870486714056732) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747289221) (lf 1080976068271767616) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805189808295) (lf 16442392598) (lf 135805189808295) (lf 135805189808295)) (node (lf 3178833) (lf 7674611223571009454092) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221568645) (lf 837768490630152203) (lf 7305676353091263610912) (lf 13221568645)) (node (lf 6936768500368374268044) (lf 1080958476085968940) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1495237412451287052) (lf 1026932872340865100) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056419) (lf 137999850209318) (lf 2056419) (lf 2056419))) (node (node (lf 945853788618653843) (lf 1116978479696379932) (lf 96764003287088) (lf 945853788618653843)) (node (lf 65424633159703) (lf 837769590544482358) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232775721031) (lf 9150666049822886068324) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195139) (lf 1130517868833275972) (lf 3195139) (lf 3195139))) (node (node (lf 1279039888305635348) (lf 1026943870544150624) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 11732696719620923899950) (lf 1080966172667019322) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 6510338081) (lf 1103496267310956556) (lf 6510338081) (lf 6510338081)) (node (lf 3506477) (lf 891787499989942280) (lf 3506477) (lf 3506477))) (node (node (lf 99517413499013) (lf 8855473069064303984668) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821735768226848774) (lf 1080981565829988416) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66528037642313) (lf 1103489671180615706) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490139) (lf 8781532961585907662860) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1188989884648439812) (lf 112155286831115) (lf 891800694129475616) (lf 1188989884648439812)) (node (lf 1450033) (lf 8043618184630142189620) (lf 1450033) (lf 1450033)) (node (lf 6375989323) (lf 1008922873220038740) (lf 6375989323) (lf 6375989323)) (node (lf 8523800663) (lf 138000118644778) (lf 8523800663) (lf 8523800663))) (node (node (lf 117108525670533) (lf 1116991673835913268) (lf 882809987549134910) (lf 117108525670533)) (node (lf 1405189058732695606) (lf 1008906378532094006) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 66526963769431) (lf 137997836271624) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178765) (lf 1130534361642156102) (lf 3178765) (lf 3178765))) (node (node (lf 846763051944411276) (lf 136349643423864) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5033730115) (lf 963872581952913466) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 1130507970007253012) (lf 15369789603) (lf 15369789603)) (node (lf 3227961) (lf 7231790286609372577804) (lf 3227961) (lf 3227961))) (node (node (lf 11208532105) (lf 837764092986343468) (lf 11208532105) (lf 11208532105)) (node (lf 48933703852103) (lf 1117018059967332416) (lf 48933703852103) (lf 48933703852103)) (node (lf 1957999) (lf 1130496975696117792) (lf 1957999) (lf 1957999)) (node (lf 3309929) (lf 7010501419716539875348) (lf 3309929) (lf 3309929)))) (node (node (node (lf 112710479093893) (lf 112157300195339) (lf 7453250308979743342630) (lf 112710479093893)) (node (lf 12282405043) (lf 8265042163909842763828) (lf 12282405043) (lf 12282405043)) (node (lf 1080987069898653896) (lf 9150593984532266614870) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 8120901689) (lf 138000521297968) (lf 8120901689) (lf 8120901689))) (node (node (lf 88520954912905) (lf 119856968712256) (lf 936856480538820676) (lf 88520954912905)) (node (lf 1414164371814563866) (lf 8043744286519220420662) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1558295504352788506) (lf 1130512367248523272) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277079) (lf 16442523736) (lf 3277079) (lf 3277079))) (node (node (lf 15100813465) (lf 819740898383806492) (lf 15100813465) (lf 15100813465)) (node (lf 55530505183301) (lf 102263037968442) (lf 55530505183301) (lf 55530505183301)) (node (lf 1099008066820014244) (lf 137999715434518) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3162439) (lf 7231844329804901122060) (lf 3162439) (lf 3162439))) (node (node (lf 58827831877675) (lf 1116987273641459756) (lf 58827831877675) (lf 58827831877675)) (node (lf 99135754527527676485877828) (lf 8265096218100487585864) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1958118) (lf 1130500274499485732) (lf 1958118) (lf 1958118)) (node (lf 3408249) (lf 909818389160312854) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 909831583300042774) (lf 548869)) (node (lf 90068884532267569981440010) (lf 900814491930394668) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912455598217) (lf 963880279876485192) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129856716849) (lf 1103490771363348516) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 112161730035853) (lf 116556688949259) (lf 7453340380972290916390) (lf 112161730035853)) (node (lf 12282388643) (lf 8265060178308352278580) (lf 12282388643) (lf 12282388643)) (node (lf 1728595) (lf 1035945570495938646) (lf 1728595) (lf 1728595)) (node (lf 136905708437688) (lf 1103490772705525816) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 87971199090824) (lf 131951596798016) (lf 1071964470836527172) (lf 87971199090824)) (node (lf 103916399583387) (lf 981884781439172662) (lf 103916399583387) (lf 103916399583387)) (node (lf 1126021967331868874) (lf 134699301928968) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3244315) (lf 134706147213416) (lf 3244315) (lf 3244315))) (node (node (lf 2885984291) (lf 9150404801462079504412) (lf 2885984291) (lf 2885984291)) (node (lf 125907571876035) (lf 981894675969933376) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029808136231) (lf 134702522892310) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342663) (lf 6272631652368769122316) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1089541) (lf 810742494416699403) (lf 7231979445490303877146) (lf 1089541)) (node (lf 97318390292645) (lf 9150566939844758159404) (lf 97318390292645) (lf 97318390292645)) (node (lf 120410282221763) (lf 8265096220299510841420) (lf 120410282221763) (lf 120410282221763)) (node (lf 679987) (lf 1130511269750145062) (lf 679987) (lf 679987))) (node (node (lf 5435957257) (lf 131949851967499) (lf 7453367404769078444074) (lf 5435957257)) (node (lf 9002857885867424759956) (lf 8486529193584326639668) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972254741) (lf 1026943868799320160) (lf 48933972254741) (lf 48933972254741)) (node (lf 1040497) (lf 134702925807678) (lf 1040497) (lf 1040497))) (node (node (lf 120407060603027) (lf 1117009266021957716) (lf 1071978764487688286) (lf 120407060603027)) (node (lf 35738356244535) (lf 1080963974583681078) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913288357382577635406) (lf 1130494775330652172) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3211559) (lf 7674701293364533772296) (lf 3211559) (lf 3211559))) (node (node (lf 11611185315) (lf 1116978477548437532) (lf 11611185315) (lf 11611185315)) (node (lf 8412634141899923931268) (lf 1008922871206674496) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365720617126) (lf 138004682096662) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424597) (lf 7453277316283856453644) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221666949) (lf 981883680853491723) (lf 792721502327144480) (lf 13221666949)) (node (lf 8707709976289488437388) (lf 7379517383576880857140) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724033677) (lf 9150621000632472748108) (lf 114912724033677) (lf 114912724033677)) (node (lf 1728691) (lf 1130507971483648042) (lf 1728691) (lf 1728691))) (node (node (lf 117108257235091) (lf 1008900884732313644) (lf 855785091249979448) (lf 117108257235091)) (node (lf 1107989974287311026) (lf 8264979114614571089974) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 135804653068487) (lf 9150666050922397696102) (lf 135804653068487) (lf 135804653068487)) (node (lf 3285391) (lf 1103512763743715396) (lf 3285391) (lf 3285391))) (node (node (lf 88521223397517) (lf 123155503890528) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356228129) (lf 900822188511789114) (lf 35738356228129) (lf 35738356228129)) (node (lf 15101313232) (lf 137998105378828) (lf 15101313232) (lf 15101313232)) (node (lf 3260721) (lf 74773770731528) (lf 3260721) (lf 3260721))) (node (node (lf 10847144907794593103878) (lf 810742495222071340) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127008023044291) (lf 1080983764853276736) (lf 127008023044291) (lf 127008023044291)) (node (lf 1630363545429098570) (lf 1130517866014703642) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3514795) (lf 8781559983183671934988) (lf 3514795) (lf 3514795)))) (node (node (node (lf 109961364447364) (lf 125351036977163) (lf 765702102512386084) (lf 109961364447364)) (node (lf 11216124826914795126800) (lf 954862082686713908) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1712209) (lf 1117009263874359380) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 1103489672657010736) (lf 16712130791) (lf 16712130791))) (node (node (lf 7822230220957885309074) (lf 1116992773347541046) (lf 8781541996272953114686) (lf 7822230220957885309074)) (node (lf 16711622839) (lf 1116992771199598646) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769417) (lf 1103473177297993736) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162383) (lf 1130525565817438282) (lf 3162383) (lf 3162383))) (node (node (lf 1564827) (lf 8412490002516081475612) (lf 1564827) (lf 1564827)) (node (lf 13624713411) (lf 9150566947541339553850) (lf 13624713411) (lf 13624713411)) (node (lf 57731139264581) (lf 1130514567077117972) (lf 57731139264581) (lf 57731139264581)) (node (lf 3440955) (lf 8191020978444014092300) (lf 3440955) (lf 3440955))) (node (node (lf 11879620745) (lf 9150422824656682041388) (lf 11879620745) (lf 11879620745)) (node (lf 57729259986953) (lf 126452293746752) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826572574823) (lf 1103489671583268896) (lf 69826572574823) (lf 69826572574823)) (node (lf 3457387) (lf 828743701202665492) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 548875) (lf 3383707) (lf 108858631045142) (lf 548875)) (node (lf 12483657899) (lf 8486421102795223040044) (lf 12483657899) (lf 12483657899)) (node (lf 114362699776136) (lf 1026930673317609544) (lf 114362699776136) (lf 114362699776136)) (node (lf 132507192107185) (lf 1103496268921569316) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 385041) (lf 119853881704459) (lf 8191246172719034187814) (lf 385041)) (node (lf 6863008549520194945170) (lf 918833288486420532) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6107586627) (lf 9150593986731289870426) (lf 6107586627) (lf 6107586627)) (node (lf 2056429) (lf 1130517868027969592) (lf 2056429) (lf 2056429))) (node (node (lf 828750302635262088) (lf 963880281621315656) (lf 108858631192646) (lf 828750302635262088)) (node (lf 9224227824150620029082) (lf 1008906380545622070) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956382669815962) (lf 137997836943368) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3440925) (lf 855758700152012808) (lf 3440925) (lf 3440925))) (node (node (lf 12013838499) (lf 8043618171436002656284) (lf 12013838499) (lf 12013838499)) (node (lf 117111747322053) (lf 1117002666804314176) (lf 117111747322053) (lf 117111747322053)) (node (lf 108203214782563847118569510) (lf 134703328296982) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3260747) (lf 738667310608580620) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4630585349) (lf 900814488306286603) (lf 999883785980543002) (lf 4630585349)) (node (lf 95119232770189) (lf 8486529189186280128556) (lf 95119232770189) (lf 95119232770189)) (node (lf 119860459299010) (lf 8265105227498765598796) (lf 119860459299010) (lf 119860459299010)) (node (lf 2007267) (lf 1103496269055787046) (lf 2007267) (lf 2007267))) (node (node (lf 1204243) (lf 85772108038172) (lf 999892582073565226) (lf 1204243)) (node (lf 1499191) (lf 9150620987438333214772) (lf 1499191) (lf 1499191)) (node (lf 1531272257522401300) (lf 1117015861346893920) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 991329) (lf 138001460822078) (lf 991329) (lf 991329))) (node (node (lf 120409073868947) (lf 1080981568514555990) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823350956087) (lf 954865381221597242) (lf 69823350956087) (lf 69823350956087)) (node (lf 14967070935) (lf 1130504670935449612) (lf 14967070935) (lf 14967070935)) (node (lf 3326247) (lf 7305793433487435923464) (lf 3326247) (lf 3326247))) (node (node (lf 125905692565667) (lf 954848891365916700) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630279) (lf 1080980466318344256) (lf 1630279) (lf 1630279)) (node (lf 57731273498697) (lf 1130494776270176282) (lf 57731273498697) (lf 57731273498697)) (node (lf 3178841) (lf 7231979437793722482700) (lf 3178841) (lf 3178841)))) (node (node (node (lf 188423) (lf 98964502642699) (lf 855771897110446112) (lf 188423)) (node (lf 7449485359) (lf 8264961099116549947444) (lf 7449485359) (lf 7449485359)) (node (lf 1062962225558880396) (lf 1117004866230616140) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007253) (lf 1130512369530224682) (lf 2007253) (lf 2007253))) (node (node (lf 86321931657349) (lf 94568201568300) (lf 891813887195267128) (lf 86321931657349)) (node (lf 1515577) (lf 9150422830154240180278) (lf 1515577) (lf 1515577)) (node (lf 135254360342726) (lf 131949851967594) (lf 135254360342726) (lf 135254360342726)) (node (lf 3383707) (lf 1130517868967493702) (lf 3383707) (lf 3383707))) (node (node (lf 88521223348365) (lf 1080990364607578214) (lf 88521223348365) (lf 88521223348365)) (node (lf 35737953509409) (lf 918836587021303866) (lf 35737953509409) (lf 35737953509409)) (node (lf 15101198496) (lf 1130491477332590612) (lf 15101198496) (lf 15101198496)) (node (lf 3391797) (lf 5903624713299868942348) (lf 3391797) (lf 3391797))) (node (node (lf 12282290339) (lf 810742499382820908) (lf 12282290339) (lf 12282290339)) (node (lf 126458200129735) (lf 1035951066443415616) (lf 126458200129735) (lf 126458200129735)) (node (lf 16175177957) (lf 1130525562596212762) (lf 16175177957) (lf 16175177957)) (node (lf 3457381) (lf 6789095454835348815892) (lf 3457381) (lf 3457381)))) (node (node (node (lf 614411) (lf 131948912050183) (lf 855774095059959844) (lf 614411)) (node (lf 16174686381) (lf 1035926877187342388) (lf 16174686381) (lf 16174686381)) (node (lf 101553901283135817486237712) (lf 1117009264277127252) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16577781943) (lf 1130514568956166192) (lf 16577781943) (lf 16577781943))) (node (node (lf 47832446984211) (lf 102264782798906) (lf 936853182003937342) (lf 47832446984211)) (node (lf 136901614280857) (lf 9150485880549023481910) (lf 136901614280857) (lf 136901614280857)) (node (lf 12691900403601495457864) (lf 1130500272620437512) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3293455) (lf 138002668650576) (lf 3293455) (lf 3293455))) (node (node (lf 1318945) (lf 6715425576528734748700) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 1026922976736215098) (lf 14161600707) (lf 14161600707)) (node (lf 1603336999258325028) (lf 134700107366420) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3244351) (lf 6125012663782550487052) (lf 3244351) (lf 3244351))) (node (node (lf 96768164659336) (lf 963864884029161516) (lf 96768164659336) (lf 96768164659336)) (node (lf 57730333745221) (lf 1117024657037197376) (lf 57730333745221) (lf 57730333745221)) (node (lf 69826438324303) (lf 1130517866417356832) (lf 69826438324303) (lf 69826438324303)) (node (lf 3482023) (lf 7305793440084505690132) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 10201071627) (lf 130849266401302) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 954857687458938924) (lf 26941055131685) (lf 26941055131685)) (node (lf 50032947060803) (lf 8855473093253559795784) (lf 50032947060803) (lf 50032947060803)) (node (lf 132507124990128) (lf 134701181108260) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 647215) (lf 1080987063388209163) (lf 8781650069469870669862) (lf 647215)) (node (lf 1387139475112869924) (lf 954862084163272756) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14295916739) (lf 8855473103149164445786) (lf 14295916739) (lf 14295916739)) (node (lf 1941693) (lf 134702523285560) (lf 1941693) (lf 1941693))) (node (node (lf 50031738724379) (lf 954875281389813836) (lf 999910174259609674) (lf 50031738724379)) (node (lf 12685107381) (lf 1035927976967716918) (lf 12685107381) (lf 12685107381)) (node (lf 69825498701911) (lf 1130484879725854732) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178785) (lf 738665111585325064) (lf 3178785) (lf 3178785))) (node (node (lf 15235080355) (lf 918820090991345692) (lf 15235080355) (lf 15235080355)) (node (lf 117111478853765) (lf 1008918473160097856) (lf 117111478853765) (lf 117111478853765)) (node (lf 135805726941383) (lf 134703730999318) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457357) (lf 7231889365801174908940) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9463472261) (lf 1080958476085461003) (lf 7674584212968361459744) (lf 9463472261)) (node (lf 130304007577741) (lf 8855473077860397006892) (lf 130304007577741) (lf 130304007577741)) (node (lf 42336231399437) (lf 9150593979034708475980) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023651) (lf 1103503965637296166) (lf 2023651) (lf 2023651))) (node (node (lf 10403094675) (lf 1035913686403563548) (lf 855780692129726512) (lf 10403094675)) (node (lf 65424767508503) (lf 9150666023434607001652) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098995421161226388) (lf 1080989262411546724) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 794689) (lf 1103492972534120516) (lf 794689) (lf 794689))) (node (node (lf 18143888236557) (lf 119856968843354) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216672815) (lf 1026922976333267002) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690018337) (lf 1103490769752735756) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309867) (lf 8781532959386884407304) (lf 3309867) (lf 3309867))) (node (node (lf 12148056197) (lf 1008892086894460956) (lf 12148056197) (lf 12148056197)) (node (lf 98530627489893313900199942) (lf 1008923970718318656) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642341) (lf 1103483074110750746) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391835) (lf 7453367388276404027404) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1188959098322862084) (lf 102258876825611) (lf 882793494874718240) (lf 1188959098322862084)) (node (lf 4228243495) (lf 9150404814656219037748) (lf 4228243495) (lf 4228243495)) (node (lf 6376005711) (lf 963886876946251860) (lf 6376005711) (lf 6376005711)) (node (lf 8121147479) (lf 138000118513706) (lf 8121147479) (lf 8121147479))) (node (node (lf 117108257235077) (lf 918833290231250996) (lf 101162049798200) (lf 117108257235077)) (node (lf 66524816023605) (lf 954863182198341686) (lf 66524816023605) (lf 66524816023605)) (node (lf 48934106603593) (lf 1130480481410842632) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260681) (lf 134703462809670) (lf 3260681) (lf 3260681))) (node (node (lf 720662262378037388) (lf 10201579626) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11806208975238511067168) (lf 954865384040333370) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 7181492323) (lf 1130496974890811412) (lf 7181492323) (lf 7181492323)) (node (lf 3522869) (lf 6493920523659648335884) (lf 3522869) (lf 3522869))) (node (node (lf 126456052375714) (lf 819749697295401004) (lf 126456052375714) (lf 126456052375714)) (node (lf 48933166964805) (lf 123153758814272) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676909) (lf 1103472079396962336) (lf 15906676909) (lf 15906676909)) (node (lf 3408231) (lf 7674566191972782178324) (lf 3408231) (lf 3408231)))) (node (node (node (lf 81000833945388945089052676) (lf 8456241163) (lf 891802892078989348) (lf 81000833945388945089052676)) (node (lf 3959857203) (lf 98964502741044) (lf 3959857203) (lf 3959857203)) (node (lf 132505178579145) (lf 9150566962934502342742) (lf 132505178579145) (lf 132505178579145)) (node (lf 8121147449) (lf 1103503966308384816) (lf 8121147449) (lf 8121147449))) (node (node (lf 10256777044238822162438) (lf 112160387203136) (lf 1071961172301643838) (lf 10256777044238822162438)) (node (lf 34638576050203) (lf 918834387998048310) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224275530) (lf 1103489669972656136) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162391) (lf 1130534362313244752) (lf 3162391) (lf 3162391))) (node (node (lf 1297089473536073744) (lf 9150395794262824747036) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 8338874188302428700867) (lf 1035930177333149754) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1099008066820260004) (lf 137999044263958) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3408193) (lf 693631314334793740) (lf 3408193) (lf 3408193))) (node (node (lf 1400875) (lf 1035922479140831276) (lf 1400875) (lf 1400875)) (node (lf 48933703852041) (lf 9150503904843137646664) (lf 48933703852041) (lf 48933703852041)) (node (lf 16108085478) (lf 1130534359092019232) (lf 16108085478) (lf 16108085478)) (node (lf 3506547) (lf 999880487445659668) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1335443) (lf 10201579531) (lf 7453250302382673575962) (lf 1335443)) (node (lf 1351106279510458404) (lf 9150548925446248644652) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 99739700883462732043010058) (lf 9150666034429723279432) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974931) (lf 1130500274633703462) (lf 974931) (lf 974931))) (node (node (lf 3288473613) (lf 125352782102539) (lf 828755795830571050) (lf 3288473613)) (node (lf 103915996995733) (lf 9150548929844295155764) (lf 103915996995733) (lf 103915996995733)) (node (lf 14430134419) (lf 1080983765792981082) (lf 14430134419) (lf 14430134419)) (node (lf 8523604031) (lf 1130511271360757822) (lf 8523604031) (lf 8523604031))) (node (node (lf 10404369013426366930954) (lf 1008922874964869204) (lf 1071971067906162768) (lf 10404369013426366930954)) (node (lf 12685058205) (lf 1080963973644107830) (lf 12685058205) (lf 12685058205)) (node (lf 69825364451407) (lf 1103469879031496716) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293473) (lf 828737104132898824) (lf 3293473) (lf 3293473))) (node (node (lf 1351717) (lf 1008892084880932892) (lf 1351717) (lf 1351717)) (node (lf 125907840311429) (lf 1117004865827602496) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108016365720846534) (lf 134705073340438) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3244369) (lf 765688908372852748) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10000375941) (lf 98960341893131) (lf 7453250305681208459296) (lf 10000375941)) (node (lf 8707709976289488486564) (lf 94566456573996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1495239061920055308) (lf 8855464088253328293964) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2056403) (lf 1103512761730449446) (lf 2056403) (lf 2056403))) (node (node (lf 1220629) (lf 85772108546076) (lf 1071953475720118320) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 7379535399074901999670) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232775720983) (lf 1080989263351119972) (lf 52232775720983) (lf 52232775720983)) (node (lf 3219847) (lf 134703328460868) (lf 3219847) (lf 3219847))) (node (node (lf 1279039888305635340) (lf 1035951069798908000) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 11732696719070832541742) (lf 1116994970222854202) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 6510288977) (lf 1130517865075179532) (lf 6510288977) (lf 6510288977)) (node (lf 3522861) (lf 909801898499457032) (lf 3522861) (lf 3522861))) (node (node (lf 125906229436549) (lf 1035913684658733084) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821735768159698950) (lf 1117010363385823296) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282160193960349040712) (lf 1130511268944838682) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3539291) (lf 891789699013197836) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1188989885118226438) (lf 116553870213131) (lf 8781541979780278698016) (lf 1188989885118226438)) (node (lf 35737416605713) (lf 837768493851426868) (lf 35737416605713) (lf 35737416605713)) (node (lf 7449731147) (lf 8486529211176512684116) (lf 7449731147) (lf 7449731147)) (node (lf 8523800631) (lf 1130534359763107882) (lf 8523800631) (lf 8523800631))) (node (node (lf 117110136348821) (lf 98966248079412) (lf 7674737351848366751806) (lf 117110136348821)) (node (lf 12416639157) (lf 1026920777310011446) (lf 12416639157) (lf 12416639157)) (node (lf 66526426882121) (lf 1130488177992351752) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195149) (lf 1130517869235929162) (lf 3195149) (lf 3195149))) (node (node (lf 846764701413179532) (lf 774704902110019612) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 5033746499) (lf 963872583295090746) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 1103489670777962516) (lf 15504007363) (lf 15504007363)) (node (lf 3277113) (lf 7305577262904345001996) (lf 3277113) (lf 3277113))) (node (node (lf 12416589991) (lf 7379535393577343860780) (lf 12416589991) (lf 12416589991)) (node (lf 57729796874311) (lf 125352782102592) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129856929895) (lf 1103478676466827296) (lf 62129856929895) (lf 62129856929895)) (node (lf 3342697) (lf 7305649324896429572116) (lf 3342697) (lf 3342697)))) (node (node (node (lf 112711552966797) (lf 1080976068271767563) (lf 7010591501604692099110) (lf 112711552966797)) (node (lf 12550840499) (lf 8412616116499787612212) (lf 12550840499) (lf 12550840499)) (node (lf 123159329734856) (lf 1008923972731666518) (lf 123159329734856) (lf 123159329734856)) (node (lf 66527500640313) (lf 1130534360165761072) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 101715631349909) (lf 123155503644736) (lf 8191291225207982391364) (lf 101715631349909)) (node (lf 1414162721943142426) (lf 8265105215404137693238) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12765570287405265141786) (lf 1103492968507588616) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293463) (lf 138004682096728) (lf 3293463) (lf 3293463))) (node (node (lf 123705863938201) (lf 7527091322972686172188) (lf 123705863938201) (lf 123705863938201)) (node (lf 55531042054213) (lf 1116994970625966138) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 137999849668630) (lf 1892455) (lf 1892455)) (node (lf 3211591) (lf 7305631306099873546252) (lf 3211591) (lf 3211591))) (node (node (lf 58827831894059) (lf 94566456229932) (lf 58827831894059) (lf 58827831894059)) (node (lf 99135754527523827993837576) (lf 9150539933640156676168) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1974385) (lf 1130504672546062372) (lf 1974385) (lf 1974385)) (node (lf 3449251) (lf 91266444738582) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p36327 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13c01680a31d1f015c160c099235a1b42046c6c7234647ac0c3816302ce05ac348868f047e1a3410b82c1011a1a341a182af1d1d0236345808d015202b45128def237e37b2747c25500da1a2c7478dab1af637cc05a804f08ca289404c8ded0dd6311c3618deb0df6130c07d4e8f84aa01b474787410d761b9c398820323e60d3c41589ff0bde02628f9cd891d2a013c23280989d1f0954345826304ce0d3c3038d891d1e013c51291bf1d1547ae0b1816702d61a347218db11b0239646ee824f00d602d402784650152026437586c30df60d0c15780f0a397180c72e47098fda1c22512c25500da1a2c22f85c5144a080c39986bf0dd202640548dab09ea37ca702ce0519ca0f6c70451a38d1a47ca363c6910d1e1a3436391a3239647ac8fac23f23e7064c10951eb8d1a0d0c8e581631bee468c70d82af1b4e013c8f580f10dee1aec36881e11a2600b48f8c0a300ad47be0c3806d088e110c7648eeb006a0d7400b51ed8afe0efa8f5c0b502ce37528f4c68d05830b041a151e7a2de098a8e5ce4123ce39fc8f486c7239608a472f825100da0144346816b1e0a469c8f1c0990dd61b0c39491e2a3d3479c73f81631bee1a340518d130686190431a81eb0591479e8d18e1b1c8206140b38dd500d6479c8f280a902c637da8f3d1a702d63c128f2c24b00a21a3404c86eb0d860d0c39482af0389468e8e586c70d1a08bc11a8e5f1cfe01b4124816b02c63c146d38df7234e013c05480990dd61b0c39491a31c82478e8da91e1855e0d0a8d1d1cb0d8e08bc72f806d046a39fc124816b1e0a469c6d3804f02c637dc05480990dce1aec3a0821504c6058c6fb91cb0d8e08d473f868d069e468c1a1483390661c928dbd1b3234e46da8efc34f04c5476e4038724a397352436391d902c637dc04e80690d221a3c8ed8e5f048a05ac0b38f051b4e375409b804f234e472c04c825103b239028eec8090e09476e6a486c723b2058c6fb809d00d20854346868b044e084c70d80230062059c6ea813700ea1b7435d870302d610c47828da71dd602d427a811ca3b31a44347868d0486475e12391d5831a084a363c1630d8d1e3e403877c8d8f1b1c8e18e5f00da37dc0b581671e0a369c6ea91a7235602d48ea809d014602ac6a48d131dee00dc04284330886111c7758ec909ea0d7408e841f0e121fb43c751d5816a013c036868d0d16472c04c81f903f62df408d8b650e06145435d871702e9472e05a804f2395474e0368249069e02a40b9809923a346b438b51cf8d761b4402b51cd816a02648e5c6e70dd21bac35d86bf0d861c5c38286fb02ea047428980f2a39307148e2c6fd0fda1caa50cc0f100ae258e37b8833900e1b42363c9630d1620cc8e18e5f0c7e18d40b5816702c63c146d38dd5016a1b1c7758c471dba134c2618a1892c7258c8e251c7901e1fc28e2c68b0c7e18d40b581671e0a369c6ea84f51dd6311c76e84d3098628828e1c68d041d47060558ef6a37f110c2164a1b8d961cb24b1c6910d1618fc31a816b02ce058c7828dd51bee147428a84f523563bac623842d09a6258c50d815b0886152a8decc4709a51f8e40587e2a3771cb48dcc0990d961bba8dbc1651e0946d60c481c4a367098c8d8c099235f1d048d6c8070dcd259634580ad04c61d0435d86e70132114c22a91a48d8f37546fb91ab234e01ac348868d0d1613d451289e303fe259408e815b02b21c14384803f010a1afc36384330dd21e3c20f809906ba02ac76484471ded46ae0998135026e35cc6a491a9807e02028d3c68b08c211748d2cedd188e3baa8d1c2c11d3546862fe8616a33f193c1c784b2a327464c3b141978c9e1a1a0cac195032e19228cec11702791d3e405874ea337194413e82a6a333063c012519786360344325827f05de0a9a8cac64f0926034c25a5193901e1d328c8c48b09551fd63fa86288f6b1c3c3d3c7ff0f4d1c363da880f0e19463e32586848d9f1b3c3da84f6a31b13e417d918b8f7a1f1c3b551898f46461e40787b4a30b192c34143118d1a0c3c188828b04191d463ff8750a307007c0108562a30318dc3178682a2ff1934259517d89ae45ee24484a8a2f3006401083a4a2ef45b48bac18d041908b60c6822d041545ce15080b901c531361b68428988f0db42184c3f987e31342d585b7188d313662685ad188930fe6208c3f0b6230ea79ccf391e820f7c79d4f39a2d63d0c1f18f38a2e3099c8b7c725100e1d02189c68d06320c4a8b6c68d06251db6403876ca2d70fd41ee8f3ca2d30f2c33683c8a2cf03f403351658f06458e3f686fc83230c5c13f82a4831f063c0c88648899719b41e584caa2c31a0c333866907a1457e31b8643099911c62298470a2bb05948a8515b93fe0c645a0515993fa0c6459f46898c961a228abc68d16f94556403879ca2a706b40124b5d8c6a13345ae44d189a218e426551519a0213d4685514f8ca206e42be4b5d8d1a2d728a6c4cd099619b48a5514386ce450a8a5c40122930d941e55147880a0f2a8a2c40700cd450e2208428a28310141e4513f86421a6289ec193041544ee3fe87cb90161f2a89cc6470c720b9489bc1d3059144d620c84fca267166c897480d901e2032898c497093200922f2c5e30bca0262897c19303ad44b6289848d09ed44ae26e84df15d944a65df8bd509b62e3a1fec3b307f9) (ReplayFast.packedGroup 6 0x3ba48f281c70c061c9435d874102c6099c0548dec9d731a2c6238ee923ca180c2c18a25196247642b480371d72100c03351e5842a085c661d1c31ca126f6052809f23fa46fc66b46bf8d8e47ac04686bf24de35fa35fc08d23d6097c31a86c70d1618f48f28c470b521afc4de4c8582ce36ba4dec68f0c2e26f235fc08d0c6a18f434586c723d6097c3468343055e321402791e5188e16a4036824f031246d439386bf0e66080c347861723c649b41308ed90b0e330a8f2c68f0c7a18d471686170b4249b47744c858d8e1a3493b91e50d8e1a2c31e8635188e16a43458c470d1a18fc31a816b0862134c0118213190a387293bc68d0d1636646c092758426008c218526b856a2c5a642ce4f1cb2161c2618c84a3cb3944716821302c6060c6f6816701523714035816b23ca119477352618d16311c2168d3908863b3a4dec68b1c5a38f462386031c56160466146c381520294670425f937a498436181890d8e1714935805100de47ac127868d06860abc17391b50e4e1afc399820304be49ce5f586a517d926f636386c324c2117c03789bd23d5478e5f092150bce2fb2622c68d05ca0d0a4dec051049e1a348f146c3a4d6498402886c708be01bc8f5824f137a470c62280990dd61b0c394927119da07a472e8dfb0b0606140e3527180a2026437586c30e521b9c35d86d100ae001472e8583038d31168e180a902c637724ded26b24c20144363845f00de47ac12786910d1e08544de823f03d239746768603014a46c24ded1d924c21b1c22f806f23d60234347868d0d1618f431a821302c6060c0b391e5015236ac30b85a11bea180c2c18c97137a330c20c807f188949be347863d0c6a185c2d08da524db180c2c18cc2a4d702349145269897e31d2933c2171a49459e01c9166a4cb2c8c58f85e7162d498e0158056a4c31b1c04691eb24c238742e2868f0c7a18d430b85a11c7a180c66786ab242949866bf804f08be01bc127868d041e08540b18ddb015246c43018e3ca4bf38b42c38ecaa36346c4133525d815a027c71891bf1a4d496e2c385831db1496605481651bb5495e71585811c7949563738098a38f18a48e387c8a4a71a6c64e525180820202927c06d00a2062490f82030e4e2024399524d806e492e2028066a4134824394524980a2487a906c68d241a330a51aca35147617845125247826e026403b92458dce201c36e5243813e08741335241806e020291fc68d16ee17845b949bd8d1a1a2c64b8b75022e26f291ec691247700dc01c815ca473117c2318eca8d9b1e1c04c86cd0de11b2e392872d0d761b2c36887850e6148de3758098a46b026437386eb0d761b0c36887810e631cc402d523381320ee437592318ff21e02917ce5d1cae19fc722522d80a2014c715522b8306084a90fc189038d46fe34591bea41b07f45ba51eb9b0a483404591eb0d8e290c0468e1f04b218f431a816b02ce058c73c8db51bc202d405580a31ce233bc91481e90b4239f42c1921ea4531a34320863505920d0a90fc03700a21a44347868d1bfa06140e387270e5a1afc36586bd0f0a487c01183590426005c11f8035010a111c734521f8d1610c48a38e6f1cd648461af84c3077d48363638a43011a387c12c80510d1a059c6da806b01321bac36187291cfa160c0e381830312084c72151eb8d8e290c0468e1f04b201448ec8d2b2386390c8f5818904b2014437586c30e52071c8f9c5831cf947ae0348163013202746f04a438d16117c2318e6f188e39aa51bc6070c063bd2512ca37148628f2046c6c723d602340b18a24948717ac5214a25a3b2470c34691e906860abc0b58167144a47cc6954a258d22056c12a806d243e086404f920d2422119402780990dd61b0c37d8a24a44f311c76a51eb811a47648e191eb0d8d489637d80f0a44702d40b38db0a41b37cc6e7920d026e257a512c04f0d1603c407c8011016a130c51292219b86311c6e2521f9a4234646a18d1d0152013c23280b5240d486602b800301e148169028098a42f1b7c4048742a3e709540368de1013a05ac0b38d851cf236d423281372399023604681db011a01048d186c70d1e1a340b5816702c60d0c15781dd03a6185c8f98d7b1b0a36246d2834f242d47ce90c846523fe013c8f98de11b6a390c67780b504aa028c903521da41602628f9c04f23fe093c8f9921d069e484c90a82150c06020472e813323a548760278dab19c202d40529207a40e026290dc7f90df5486673c8f03241a485e301921597e22fa42f58be2a42702a41a791b2a42335ec6c48da101520d3c2328008a41f37ac1a78e88a41b37cc1a78e94a3e7093c6c48de31b72013c05a80a901e247cc905c6fb24131fe437552078dda458c07852058dde09a4901c6cb0e911cc600383b88013093c345826323661d04004804f00a61aec6c08d950e62311c10192018b8a36628ffc06b00da36c28fec0ad014a34128fdc14f235147e6027829505b203c43ad91f7900e1bda046c6910d1e468c11f86c702d6059c0b191eb00da09540468dfd1afa36b46ec8e15015211948e68c93826604d4040803f1aa5023636391a323d60954036816302ce05ac348868f047e1a2c31e862d011a37846da8d851cf211948d68cef006e02140408133239a02ac7388443088e39bc2bd8e690b8a13d464985691cf9473602791cca35b)) (q (ReplayFast.packedGroup 6 0x18d434781df03ca0b342bb8acb16de0cbc75785ab16e60ade2fc85a083f31a345bc91570686059c2fc81f90d8e0adc2f381d316e50ade6bb8db90c8218d43468daf05920ad456541f98d1a311447740c3818607e213dc32f159507e68ab868d0d562cea061c2b702ce07e40618b23056e09ec320863505921a4431686410c7a1a3c93a81d9253236b20fcc215056e470c6d881f904f647fc061875b042e086c6da8d1d02c636ac6bb804f0e3e1f0c39691b51b5e078466f80a3005a46b402b86d1100e05ac37b8dcf0a4203e238fc1631b5635dc02786410c6a1a3437f871f24ce00fc04081330d5205d4051834319be0784164475b842a0adc8e18db103f209ec8ff80c31b5a35dc34586410c6a05ac0b18dcf1b561d6c58382c903a607643b1c5fd04bd1d6e027851d0a3e03e437e87ed0dda1cac04c91b5014636bc0ee8cde84f70adc10a91c3018609ec3b1880f0e9a1a2c1678c4502c6059c0b58dab1aee36c48ff8dcf03f24a4c66f895711ca24dc16f851f11b646b43acc277052d0ade061928b0eb60adc732875903ca3804355929a8eb3030c3ad86ab25290ade061928b1b76363402782152386391c0fc82b71c4646d439687c30dfe0864698814b1aba0afe05880f0856f08548e18e470c8218d49528e83058e0adc7328ae3069e4a4215bc6910c5a190431e868f03b23804152857714a6068c58840c3a51609ec3b387ff0eb21d8c407874d042a09e495181671b1a470c72381f90186388c9528e83056e0afa952c1db03be380410b8e648187059c10a91c31c8e01b46c682b51d06030c10b821b1cca07ac67a816902c23ab46f291ad08ba118422b9285a4c23a8a4decea308be3ac2061ce83042a1a34700829703d2079467a8e65018634c410c8e470deb063410840c3814a4a346c6814b1aba02c44de928501850afe0b38d8d009e085431686350d1a388c15f82cf254a38040ee818b03b233d410886851cca4a3472380a50432015c69886d3029620246ae86f50162030c16882d317d54a961678167042a1a4431686410d1a067c1528161041e391c10b821b1cca34c40f0814b020a357414a88da95671a1455952a3855e4a2c34683431b7509ee945827aa5430fcc94fc02f00b54a762d68beaa53718b431e868f0aee2b8c16f8a7103462f6294cc2a5156a068c2bb8cbaa5174a2c94bc333064e2fb2945c3250eb60cac94552958c8218d494a528b8c8218d49459295858e2b8a945c75b15c60b9c3528bea8eb7190431a8b23058e0b9c5f686f38d62334213dc2fb05fa09ec13c827703f24a2c379816719be4a4c0b1875aa52707ac0f48db5251f085c6d6475b9b5636e46bb804f01e21bdc37e88070fda1d6c39582d9236a0d3c6d781e11b691bce10a8dbb19ea4a3c6988d8d0296357402780f10dee1bf440387ed0de61cac06191b50066388c0ee8e00a51f086c10c8e0103ce3992945d28b1b764a3c948c1611bc94a3e051928d009a085402b86d10da6201c40487250dea46d471180c31a62086c10c8e0103b23992061c68b0d1a052c6ae80c3026604c400c808082971a2c346814aa51b1a2c3468029005634c46ae814b816e052c098528b809a01b40b3816b02c635dc6e78dab014603c437b86fd100e1fb436886ed0132118422e8457241a3712944c27906660bea943c44701094a1637a88090da54a0e6d885c51b8945468a88cdea50318742fc524d8d1a0d0c92692790c8218d4164527f8c7a18d493ec5a50bf949ee124824b1c3949e612e927584be49be346834303a617f2926d1c304ba1a34926825f02c6059c0b585fd0bf247fc2ff926f03a60d0a938c04f24ee09248d892711daa342c93a8f02a4ef013c6768e5d1c9e49d61f3805ea4e3118422e8cfd241a3b2a937c68b0c7a18d46bf8e1d1bb638e42d2804f049202a462391b108ba38b2450c46108ba22826a6d26f1a9a345c09a8d1c9a9b04ec09b8d4ca4df353c6d581391a414936622924ca4db02a4690524da4e249b40b181c3238618f431a926f013e02b405485fd1a4237bc92685a4a4e349b40b191c30d8649be12581c300a218f431a816b0bfa17e42ff81670b4a47fc1d7926f236247ac22e8e58a4df092c02885fd0bf215fc2ff9171243d49b612e825ea4cf03c405a80b11a99497635889fe946b28d49338d28a41b49848fec02900ad47ae3458e51188e393a642c68b085a49842198077805201da51bc7f90e5128d610e82191bf528963fc86d4937b0144931494f8d16117c23188a19c5a311c71546bf809e026490580fa8d7702d4642425f811a1b1c345863d0c6a47ac12f86bb1c5a35fc92e8c470b5238ac8f28e1d00da118c027824f0d1e185c71e86030b0248348d846bb811a48a435f825f0d8e47ac046868f0c7a18d462286bb0c2e16844508ee90c06160c4a748a183d20144127868b188e26f492d8a25146a47648df8a37199222842f791b09d73203c3b14a258d16311c92d91e5137a093c5128603247e07f472e4a259992228490685ef24e233b235dc6bf04be47ac04686c70d221a3c31e86350c2e168435d8e0d1c3247943018583047e37ec9068a348d7718f4316868f0aee07bc62286911d721aec8f2823f144a180c2ef8e5d042e28d2512ca25042e08747278d291cba161c01b8cb1010a15a42228e4aa3cb1a3434592748d770614028824f24be) (q (ReplayFast.packedGroup 6 0x2bfc6c6825702c235ec05192630c8218d40e182cd0222030c0268d85069221445884aff82c2015457f92c725af028c3618de0a58f498c96392d584ae4b42969c68d236a07149158ddca5a3013490c87c30e5a0714008800514312bfe9318169009a1a34963825725a22bfc90c87c30e5a46d40e2922b1cb1486602686d90dfe4862968d2c704ae498c0b0804d0146026c690814b2536353c6ee80b1236a4aa68e280f095ff4b1c12b9263009a2bfc3f686ed0e5607140e5800d25514b3e23291a695ff4b1c12b926302ce190431a81c3059a04440618161009a4b3c9648aff10a64b4413785f9164e37dc2ef85e5241348240e552d18d1a2b448e189db03fa377257fd26302ce190431a81c3059a05840b4863d0d42147428a8df70bfa17e43088df50b4a37bc2a583f915fe0f1457652cfa58e498c0b386410c6a070c166868b259a2b6a963d26302ce190431a81c3059a05840b4804d0d161a349468de51d5a028c02b86d10daa1b5c40387f90fda1bdc38d92c901e203e458580af0a2e4b1a966c68b0d1a2c2c1958ac4a59737b46238deaa5931c7437e804d0d161a3407880f9015e144c963c131026605d2962c099067a1bb495dc7ed0ee14ae6026868b0d1a03c40b980af2571498e95d9262a3a302648e88176a4c70444061816102ce01343468d7b1b1a028c12b9263256e0d245888857066621da588c1611af6059c6c6834902d2368495e868d013246cc3738215100e470c3a08d8104d607f42ff8b1116814b0e6cd8ab31b4d498e9318d19005205a46d092bd02ce363412b81611af6028c02692c11d1d473e8e786e6a4c705a46d092bd02ce363412b81611af6028c02692c101321b9c40386d10296498c6a552c180da01a46c092bfa536346295ec68b08ba11846cc8c471b294aee0b08167009a1a2c34682bb251a379405180570da21b4c40388090dce1bdc36f8c850126092c1288e651c8e470c94d8213042a34c400f8075257304cc0984c8582ce05846f280a302d23ab4026868b190a357405880f309863a846238ea300de117404c4c8582ce05846f280a302d23ab4026868b0d1a052c05b8d31026201a4099809908ba115c2308c851d454ade73282bb1b094ad605a806d05ee0aec08d92792567486c38352b184f62cea957c6ef04021cde3e18736a55b1a346fe91d51c854aae3b787730ff21f0c39486ef039a4aa604c857f08ca17f48d352a7a54e3752113c18d044d4a9e17b8e5ea54710c4737529d8de20ef43c3c7750f0d4a6e3468229041d49169228098a2ab026423991550dcd4a6605181611bb54a5e0588d7ea52b390c17b8e64844f1a341138210856f18f431a82b6a5270bdc08d5291809a026c9484d53805200ac6a98d171642356a948c07500b24a2e51286e0a4f302d4078526f85ee0802933c513194d493e0368200a2af1a44345868d003201140208131199f05840af476590161d92654c04d014605cc0788be1a4361c6a5b7c73716471f0c3724b21846a4942491c923018222e258fc737002e1f0c3644b1182d217e4583cda10d42369a571c019006e057c0984ab38c2217e252fc68d06851ede40587b693af1adc65448c98dde02623d2c80b0f491c7e13b829884bf09dc17d40c38d161a3406181f904be232438f8e651b1a013c0b08de5015205a475689d71c8e084c8d180231c4610c41258ea300de11748d885ff0bf2254e4a98eb093af02a4036824913ae3ac42fc85fd0bfe15fc8d8924f08c2388c2cd8ea093af11944eb4a5388623a8a4ebc24900da02a48d889538c063aba3adc2131c8d1c7e38f88e50d22190431a868f059a0b1c8d181db047e148238fc6910c8218d4347852104f60b3416391a30e3d09ee346875b04f6455a472c68d12a5148634685209193097c0fc80c3119236ec34691a311ca074c4eb85218a4227924ebcdb51b761a4431686350d1e08fc0ed81b51b721a146e9834517b24a745f048e59b6a36ec348868f0d1a239411f81db1b720d144a9c75b1675239634688e513c92526028868d236a07149158db09193097c6d78dbb0c8218d43468d77059a0aec3ad8aca84bf07e4061868d04be059c6da92791b5e014412583430bfa0abc0b1857f0bf236ac0e585ff015245c238fc1db047d07e606181f902ce030c0fc868d0686030c0fc862d0c8218f431a868f0e3e0b2462281e505ce374c2bb89491192255413785b712a51c7e0b58dcf1aee058c6d581d903c249bc8d18dad19be1b1c6d891ff08ca09548d64521947e0cac4fc41f983f2190431a852103be0b343ad871e91cb28fc19989d68eb74a5c591832b15c51c7e2908eaf0e3e1aac51f826f0d6a333a38fc63d0c5a0794347857703be18d44fc8bd904de2fa42d582b717c114863208635058e07e438f826f147e275c4fc832b0a42363238fc6410c6a0b1c0fc862d0c7a1a3c38f8ae317d22fb41998d8d1d060ad471181d90d0a15dc7578beb0b6e2f6238fc6410c6a0b1c0fc871f06560c9c591471f8c8218d4163862d1b1a14844eb871f036a1a147578b11164216dc58f471f9d061a4431686410c6a0a9452982d70d0e2c82290ce830d2218b43208635056a0b4416a8e2303b20a9455941f98d2218b432086350d1a455c4f2826f167607e429082c715960cbc6c68e83056a0b447118a5f03b20a92290c68d16f2455c31686410c7a) (ReplayFast.packedGroup 6 0x376c93892a11c3a470c1098215003e008c0988431026638b403786df06924b3470f92c925361fb469386e300e91b7e938929902e632a438e92970fda3554371814b00ea349a0fdc73102c205a40b386910d161a3c8d188c5066a07ec22e846508ae11848d391eb0bfa17e42cd8ed91bd63a847678ecb0c2210b493091bf0882090c73584771d6a0d2410c83f313d10cd634586350c7e01b4034806f1bba34a472891eb188e46fc26184d30a96394c29d888883f723148d180ef0e6205840b48167009a07ec7238ddd01460cd404c86eb0dbe1fe40019224866b468c6ee86350d1a18fc12d824d1cbe390c2fe85f90c22166c2a58e5309a6393c29d84c318fe0cd45ad46df82c2468c6ee80a3009a473a0fdc6df01de1cc40b3804d03f6000c94680f104a648720fdc6df01de1cc4026868b0d1a07ec09880af14311b7e0b0805501461b0c04d8c851bc107ee0b0805503f64b5c0b381fb25de04cc46280ef0e6204440618161009a026437386eb0dda4ae440387f90fda1b7c38b86fb0ee208640fe80f91bc239940ba8517067d4bbe12982491cc907ee09988c50e620444061816102d2059c02686350d1a18fc0fd8c8525720264129825503fe379475885fd0bf218442cd854b1d4a134c750853b09862d6a95cc0ef0e62058402686e70dd6201c3fc87170df603c4058929125721adc0ba52919a42052c6a74c858222030c0b080a3014e37bc69091bf190a37b20fdc1330222030c026809b0dbe07ec74746df81362314077873102ce013403a92910dc21b7c1e987f910121bec37480f9013212ec261825304aa3a8475892ed8b360f3a462d1a301de1cc40b0816902ce01347568df31cb2028c0368253118a026437386eb100e1fe438b86fb25720d1c1a48e9503be39e2462d1a302d23964036868b0d1a4bac7738c4708623b54010836708aa118c0988ec31de23c14099802f07b646fc2fc8d430c224a4410c8e7881df1cc457f816102d2059c026868b055e231471c8ead1be6468c15980a31cb23a54036825303b638540168187235a015c36888070efa1ae49758ee7188e10c476a802306b20d9c0eb80171d8615fc07783db07754bae22d845f1daa3c14974c59b0bf94b9e78292c18b8a3b9a462caff02c2059c026868b0d1a231494c8e231bb6228493892a11c3a470c1098215003e008c0988431026638b403792c110121b7c03a8d272536387c1a4824d23654b06374871901320cb40b952a195fe49c445081671c464a64026806d04a63a3a938c0290056349c0a58d54a3e3013495048a18d162282462c68b0d1a468c462809508ba119422b8461234e47ac2fe85f90b363b2c76c8ecf085a10c493084410c2200840148eb51cd604c41f9821902664a42462c16102ce0134960877d100e1b44462802d24e247c46f25271918a00b4960877d100e1b448d18161009a49c48f88ddca5cb096c72f5271a5821e043fc86eb0e620584026805500da094c973809901461b0c0ef8de0990b17145598df6918b4b043c087f90dd605840b3804d118a0b3c0ed92e11c023764036825325c9231696087810ff21bac8d1873102c2059c97188c500da4b9c70048c582ce1cc48d192e325821e0c3f686fd0f021fe4375877d100e1b4436e82af0222030c0b0816900aa1a3c0c581d703b22314476806f0b8a4b6c2fc859b0bfe187423392e71bca321473280a303f649c2973c04d0566094c6f192e581460262971ce470566391296fd1a30d1e17fc30b859b1c9e39ac6f58ea104a602948abc34904d523163988111018605a4345863d0c6a1a3c346863f188e10b421884d30b3e10cc01085f9026218744628133237e130c69c8069013601da476cea305663a2a462c68f0c3a18b431a868522ae0584348868b0c7a1a342168431237e110401082430aea04c40e0815f01a224c447688c503fa48ba960c2af0e62059c026868b258247b415992df1c0a062c0ed81d71d1615fc62384311d323a241ac83e70771381602680550d16383462384311c120d641b384c31c0a0eda970d1a31c8a076c6fd52df8e6201340b382af258247b48d1868b25c239448f58431098639741ac92dea3db1a2c7518c4708623a840118359098647b40eb52e180da4b043988161009a1a2c12991ad1bda311c2188df51bd60d6426192df87ce0eda96ec4c316bd4b068d187310222030c0b0816700de4b042e28e471bba0acc12d8e4503b64b668d68dfaa5830abc3988167009a4b0496c857f24224b6c2cd8ea11c120acc0ed8e88a5b73ac470d82b303b63a6a96cc1d70bfa062c70d52c180de468c398816102ce4b642fe806f234601342bf92110b363a846f592c11c9d4b667588df71cbe4b0612991ac8e632bfc08880c302c205a40b3804d1afe35ec6c68da12346028c95e8d8100da094c04c86e70dd6201c3fc86d10f024b0415792d91b3217143988da6a5b301343458c4708623654011835906ce075c6c8857f258f0f6c1dc52c182d2368495e81671b1a2bfc6bf91a31b02094c0b08d7b0146013403680990dda1fb43b886eb0ff21e0437388070da21cc46d386a1067a0d1c1a48d8903be3612398c04d0bfa166c2bf8d951b4a0f9c39852638a7611ca57fc16102d2059c026926315fe35ec6c68da10146095c95e92c72582026437587f90e5248ae34691b5038a48ac6c052c782ce)))) (q (q (ReplayFast.packedGroup 6 0x1fce40587f30c514b263ad804d2592071494cc72d0f864a62964c68d0496094412c8e65255b391c75892ad041d4ae611781fb0d1a058c1a182af237a092c12882591bc237746fb91c3255b09bc2fc51bd809a46f294fcead02c637ca398c22f03f603bc3208635064a095c15d82cd259a09ec3988c45251a4a7c73c80a525a14a8634592a103961cb43e186ef0132106c2f78ee71e0a311c93f529f8576095c026868d16462b4494f87c30e5a072c950c57f0bd617f4782529f809a4a6637f9278964701ac12b804d0d1a0bdc08b8e590426083c94d8183042a350c0e2809b005201d4591872ca51b0aec12b804d02ca46f68de9278a4f7085410051bd8dfa1fb439592d2988b373c0b28daa8e630aec96686350d1a18fc28891bd188a0cac3984c4581de311425f8dca988b144431a863f188946f619280ef0a2205b496686350c7e297c1958117131205ec5878513188b13345814a5f8a2218d4346863f15a21cc628e84cd158508be0fd80ef0d16190431a868d0c7e36bc6ed816302ca0b347118e39045e1aec27a8e2d188e10c471584d30046130c1098e1d05ee2b0c1978b5e8d771a2c34692cd064e0cbc5b4422f83f6376c0b28e3902c6388c3208635059a03bc6d7868b0d1a08bc70e8213004610c471684f506531a2c3468adb17960ccc599422f83f6376c0b28e3902c6388c0778daf0d1618d4346863f05ee2d0459984f50a3a38b48de8b3083f708bc0b581fb065238e435d80a3009a48a471e873100be0fec71a47318da21b5440387f90dee1c6c079873102ed231610a91a88e631a2c2898517188a24ea194c329055e297a160c04d129d08be0fd80a301de0134160822f118a1cc46dd8e65016a49e465486f7026604dc40380771a621b4402c8b21005a3802398c2c1045e028c96a422f858205bc077816d03f6028c0268daf1c4602d493c873119521bec6938133026a1fe46aa876f235208bc70e825316af0bdc19c42c182de03bc0b681fb01460b046d78e2305661cc46938b57026604d46aa91a9045e03bc6d78e231c3a0bdc710868d11d61a345a082f10d4a2cfa117c215009a4a6c1178e1f1bf20934016826300ae49c6512874496af1cc469380ef1b5e07ec051804d0d1a05cc35c871d06620bdc3f68e1d0e8e083c94d821504c6387a398c0ef1b5e01ac0fd80a3009a1a3409b81730d721c7417b87ed1c3a1b8c1078215005201d235cc0b500d61c6408d42c196ae03bc15d8dbb00d61d6c051804d00ee1ae475291cf004e00a4016802f1a62380474f808101062c8410a8445256e3a8c1258453236507ee05180ef009a1a340fd82af06861cc415d8dbb00d62d5c03b875b0d723a948e78027005200b40178d311c023a7c0418b21088a4adc751824b08a60b0402f51cf81de36ec05a816f02da028c026868b00b21b4440386f701e612ec2a785308d7301dc0778dbb016a01ac0b7816d01460134345922500b21b4440386b90dee005c0798359097610c42988ea30a66473a912c027005200bc69891fd1d3d473e0778dbb00d6028c02680590da21b5440387f90d721c6c00b817506ba489474f475b8d1a060c0c4875a80ef0f4c8e78ea500ee3a7c1f88ea8a39f0fdc754407781de36ec05a806b014601348e780f30dee201c36e8717244a05d4299847f0866111c03b8d30a44b04d409b8d5d1a6200fc8fec4470105473e25d8ea9098232147504b5781de1a341578343057636ec05a80a3009a04cc5ab81750e361fe436a86fb168e03cc1e984bb1d5213041f88ea11d3e32161b283c896af1a440b780ef02b61a341578343057636ec05a816d009a1a2c2998531097603cc37b88070da22d1c75483d30a66150475283f108fe111c74f4b4781462866026805e8e331a2c38387050ff2202437d871901e6264e0ba88a1897614cc29847318d1a07ec1578343014605bc077804d0d2236bc711806b016a0c9c19788f30e6204cc0ac811b01a61c1c3828b571c6a1fe440486fb0e3203cc26a81748e6303bc6d7816f0d1a264c09a813702e235546938b6d007e020c71a854f088e11d471383f1168d07ee05180ef009a07ec1948daf00d649e437b86fd100e1fb436886ed0e6202644508df9129f00b402b48a18146013402b80270052349c59080811c3e08bc93d488980522862398c68b0c8218f431a894f1142390471c85fd02d60b3471192cd04f6106c7168c470b490ca605180ef118a0ca46da88891b5a089c3988db09113028c077804d030a4b4490c82590f8637543968c848653231419480a3009a49e437b88070da222248fe8d2a918b028c12592d09113013493c86fd0fda1cac37b88070da2028c44492d100ae0964002802d118a32160e48aff8afe17f250cc13700e9231672f82271c352226051873184a24b4236fc5fd1cfd07ee0fd869102de03bc0ad8329809a0ca493c86f7100e1b4437e87ed0e56028c02692d100ae092c1288259000a00b495681c9253615fc2fe8e5e8653028c07792d1049609446da929b1b6107ee348816f01de056c09980a3009a1a2c6d7806b016a49e437b86fd0df6201c3f687f90da21bb4383811b023a07ec7168c47085a46fc2228e2b1c62389c1f0929e83f701ac320863509ea38e40b582cd1c4609ec194841b013103be34586410c6a1a340b3816902c22bfc39880ef03f60b3494c8e231c72) (ReplayFast.packedGroup 6 0x4a8412191bf04d239647278e5102d6116c93a91b084d31a3c0fd861d0d22468c9508243237e17f42cd89610bfe03bc8ff804d04924ab40b5928d04d20d246e18dc508b64812956c1fb0bfa166c07791a323fe013476a8ee708b646c2134c2490d1e07ec30e869123464a8412191bf0bfa166c2ff80ef23fe0134345868d251a0d2417b920504d22ccc59d87450e86106c3fc88091dd23b2c36a873307ce0804002805aa54307ec2fe85ff23461a349269275251a0d244ee89ff0666074c4e9528d83f617f42cd804d1d5e3a841f382670e92017c3e186d8a4570d2417b89dc92c305bc0fd91a301de1a44345868f2456115c232845d08c248848d391eb0bfa166c30e8ecb1db210b48df914324c211dc0ad82431d6a04dc10c83f312c148ae2ff80ef03f6468c8ff804d245649d404c92530dce201c3a0915704d60d3c0ed8e82a4eb4bbc1268e46a4a702648d886e7100e1d048ab8e47042e3802915d27503f53a668d18e5d0492026437388070e82455c1358eaf069e47a474c52278a760fe42395225a3fe36c40c4876ea4431a2c22e84612441483605280a71bc218446f743638d1a060c0c48362a35f02641a491af04d546f6345845d08c23a8c6238ea0a37709bc1074b239646096412d8e229647390412b8eb09113489c7734777a58e3b0a1b0c4f51cdd0ae635084f50a7a1492117c5c516c907ee11781fb01de01343468d771afe36840358361257a0ae46c0821300461ddc6d3825911121dbc052809b257e3612444c6350c7e15fc2c38d95099a0f423bbc1fb01de35dc1178da10d1a0ae46c08d7f041e4af41b0806b009a17f42fc857f0dca1dbc125826f1b091dbe8dd81c6857307ec1178da1257a35fc1b080ef1aee01ac02682510572369c2fe85f90afe071c39687c30dde0264372c0a5014e36143088d9a857307ec6bf8251045e368495e80ef1aee1a2c15c8d990bdb13d42f2c5c524a50ae61b0804d0d16311c2188d9506b20d9c2c38d9107b60ee43c287c30e5a071a117c1fb1afe0d840778d7700d605ac6c6825702ca35ec05186410c6a0b34026868b0c7a08bc1a4827b0d76361415c8da70bfa17e42bf8611038e16946cd872d188e1f0c6cc86ef083f114c04c42b986c203bc6bb806b04ae028c02682b90e5a1f0c37786d90132106c22c8463241a366215cc257038e160c6d2422f83f635fc1b080ef1aee01ac0b58d8d04ae05946bd80a30c8218d4166804d0d1608bc0e3857f083e17f46c28da70b0e36546238d9908be026437386e9100e202436e87330572360417b85c5040d107e1b080ef1aee01ac6bd80a31b1a0134472916f1b4e17b491243618d1a060c0c482131b0108be02681fb02d636340778d771afe05946bd80a3045e01ac12b86410c6a0b3439687250f86201c377874106c24adc13588e50bfe17942fc8da686c307ec0b28d7b014603bc6bb806b1afe05ac6c68257009a1cb43e186ef01321ca43fc876f0e6a1b94345863d0c6a0ae46c0818905ee0cec10385ef1b4e17f42fc86110b4a366c62384531b310ae60778d7700d605946bd80a30d1a083c94d821511123462117c06b04ae1a2c346922b0e5a1c9439487c3100e1fe437787410ede026419c82f71b02084c1078023042a10c41318d991b0a117c22992c283f7190431a81fb045e0ae41b08325059a107c3bb4a5f8e5a1ca43e187f90dfe1dbc07d833d0a3a0ca23bbc2bb14be0c9407791bd02da1ddc59151b78d16117c23192ca96471a3473c832916462af220fc1fb045e0ae41b082bb0c8218d419282cd14be095c02680a50e62107c8de91b71e0946f615d928d14bd46de03582570d161a348db8e5905ee2b1456892a1159546de345868d0426083c0118215086246cc22f8ee6883f013412b82bb014a1cc452f806b01de46f420f91b70d42119496251b78d1a46dc9538bc5842a083a398c5fd0bf215fc2ff87310395297e12b80ef188a252439687250e521f0c40387f90dde1b643a0876f067a1a846ea85f90bfe297c6da80a504d5297e2fc80ef009a18446e38dd3014e115c1fc80990002016a3bbc41f06522ba408b851512fa05ec56e441f8d161a3452f8ac486c303bc20f8dbb03f608bc3ad82bd253e0ae402692c906c23ac43bb92b7014a45ba3bbc5f90bfa1a2c31e86350d1a16946238ea309ea2ccc5e2826f041e27c40fe8e4686c303bc6dd806b0eb60134345825908ca489495b8361038e1cb43e186ef0f0a02643bb809b1d4634c427a929b178a1714723522584b2013405280990dce1bac40387f90e821ca413581c70bfe177c2bf91e2a2df092c2fe85f90afe17fc0e38731a2de09aa20fc1fb01de058c95c8daa86c7084c6ee42b983f603bc39882bd057236ec0b18daa857b05940b58de4857307ec398929f045e1a3495c92c90572092c1288259255a4ada15cc75b016a01ac026868b05723a94053845701321b9c37486eb100e20243fc86d10d7a1c143c68729038e15fc2fe8eb10b0e3a846238ea309ea047409982bd06b2001c1e5835787a6016a15ec04d002e107c01380290866020c69842b9a5920ad415e82b90eb602d40268363038e1cb43e187850eee3a8c22e84f506ad1dde3458c4708623a841ac84c308c20efa1b1c57f0bfa3ac41b0c5831d5d0d5e035804d0dde1b243858099023a0294099922506ae005c3bb836106c6)) (q (ReplayFast.packedGroup 6 0x1e843fc87750f021bc41dc809906b20d7c12984311ca1023600485f90c2217f42bf81fb075e03bc8d191ff0c6a1a3431f808d018636ec6d88dd31b8e058c0b583e71b56152c2698d771b9e14ec26185ed03fe2d6a046c0090bf218442fe857f077e3abc77a816b07c236940468f02877f17f42bf804d07ce0efc3be88891b1a02d436f488987ce01340b18d7b016a130c02f896301e51df615e929e877f0f9c00485f90c2217fc2fe857f009a1a2c1df816b1b1a3a9405a888907721df43c188070fda1e7437e8473114203ca444c007239d0efe1f385fd0afe01341df805f0da2201c3be83b906be1dda1dfc3e70bfa15fc1df808d816a02321dfc0090bf218442ff804d1b3614ec239805f144a1e7a046c04d0dbd00260fd80ef009a00246da83bf1cca05ac0468d851cf217f497480b50afe39f473583e708c21b7e26180f322ca0ef21dfc1fb2346002472180ef1b6a1a44345868f0d1a0bdc1df8a431cfe17e4974861d1cfa39ac1f3846108b639e47378165085a46fc6f0847702b634ac09b898a877f07ec8d180091c8603bc6da82f70d161a341df8e6b188e39bc9748e7f0d9b171434e8b7c8bd3094c17b8013002a048420e8206877f03bc0fd91a323fe00247218253009a026437587f90f021a2c73e83e7077e0ee41ac835f25450efe2bf85810dbd09a626186a116bd002607781fb234647fc026868b0d1e09a400485fd0bf215fc2cd85ff0c3a119c2f4824d1112059436680990dd61fe43c0896512d23c0c6d2921109863ba41df8359086125a61f385ec92cb03bc0fd91a323fe093402680990dd220243828dc31daa393c6ca82f7016a04848d884f50432498476546cd8d1e187423381fb234603bc348868b0d1a1b346e18ed51c9e3b6422e82f71d9610b493091bf228611dc10c82431d6a0fcc4ef46cd8d1e18740fd91a301de1a44345868d08c2116c6228e591e063b9c17b83e7085a46fc23b8d4304861b32444c5e9049a00242fc868f03f618742fe859b0afe09a407791a323fe1a44345868d1b5637746fa8deb05ee0f9c2f6845b1bda10b48df847704863484366c21913bd17b602692348bd300240fd85fd0b3615fc13480ef234647fc02682bd0bd237746fa8deb1be609241f384611af60264261929c8bd309a415e800903f617f42cd857f01de468c8ff804d02c6363493a8eaf1d423ab41f384c308c21b341de400984d203bc0fd91a323fe0134345808d24ea002415e8dbb1d62391c7568d8d016a17b42f140098bd207ec8d1808d24ea09a407791ff009a1a34529833b013200243758dab1bba1fe417b8b4116761e042e289648677117c444400982ca09a40fd808d234649d42f48a5301de47fc02680990dce1bb440387ed0e821dc400486a1188a39646d082f706720acc74a81db12d23852004c0ef03f6468c8ff808d24ea013404c86ed0fda1dc42f4833b0012360417b8d76801303bc0fd91a323fe023493a804d01321bb43f687710bd20cf419d86e7100e1b441348a53056600244a792e0801303bc0fd91a323fe0bdc06181fd0011294e07781fb234647fc0268df71cbe4a9c0b28da71e0a469c04c86e70dda201c3f687410ee20ce496d8969842e098a2f4c04d01de07ec134808d234649d41a585e892cb2224026868b0d4217ac3bb81651bda311c2188deb06b20d9c1dc83db1bd11dde026868b1dce311c2188ed506b20d9c3bb48898d1646dc232846302ca22224a9cc471dcd17a68d191ff0d160af46dd8eb11c8e3ab46c680b50bc6171427a86ab1939178e8de80990dd61fe43c0868b1d4647b462382af1d42130c35f420383f6468c72380ef23fe0134345802d030e005c10183590b8a294a134c1fb04d217e404689690bc60d244a945e384d207ec2fc808d0d2225a45e391a324ea03bc8ff804d0d161a3c34685e90bc6375472f92a724562ccc59d82432366259420d8ef7237e3baa2f1c0ef03f6468c8ff804d0bc517a607781fb234647fc0268eb10bc746cc2f185e917d92f1e2fc895304c217e40fd91a301de1a345e38b3b11ca4a9c0e991e2978f098410a85f903f6468c077804d0d161a345e38b33168217846ea8e5f2356085c10c8e1b1a92076c7848e9b0c163bdc8e991bf08363baa5e3c5f901de07ec8d192a703fa472a4b4c1fb04d217e404691a301de1a2c34689691a8e2fc45e38b3d17d207f46d88e470232045c1998ca91b01351e8d18349069e391c9528e8292d307ec8d182690bf2023493a869102de03bc026868f1d320d246a38dbb00e204dc0ad824312d13a668ff868d240a2fc459e8be90bde4a9c7584d4786923ac46a3845908be118c9424d4781de07ec8d191ff009a46c2134c68f04d2185a4b0d2391dba116c775426992c203bc0fd91a323fe013434785fd0b361874134821524ee092410c8d4702d63c0c6a1928d237e1b44773880725d649526a3c26924ee086410a868f03f618742fe859b0bfe03bc8d191ff009a4ab49468ed91d32351c22d91bf1dd14ab613492770432092434781fb0c3a17f42ff816f01de468c8ff804d0da21b5440387f90dce1d1404c92df22ae116c69892a1a37e3a8a946c04d00be47c402b83e71d6a009c9438d38a4ef07ec2fe859b12c217fc8d180551cb205ac93a8e471b02455c938927684d31a3c0fd861d0bfa166c4b085ff01de468c8ff804d0d22) (q (ReplayFast.packedGroup 6 0x38446f783e100b1384607781fb234647fc0ff804d011a1bc404c86e7100e1c5c1a68176992707ec8d180ef23fe023437881ff009a026437488090e66045c00486eb0ff20ae4654811502661bec3458c930a6212ec7088e1901e635ea70cc1351a5e352a708c0ef03f6468c8ff8d2f1beb360468c8d7d2352351e0c3927a9a5f01340794ca9826e37746ec818704360802649c0ef064a05b25adc68b085a020c69d84f51a8517b60fd91a3011a1bc40ff80ef23fe011c01f83311a690cde1b38430857307640fd402781de07ec8d191ff03fe013404686f101321bb43f687c10dd61fe437d86e7100e1c5c2f68a53004e397c72888891bba26d415c86e7100e1b4400481fb2346013409981351642355c6fd803f005a47f419b8e4a804f02342f68a5301de07ec8d191ff03fe013437880990dd2202439982f716b6080410a802696b7023407781fb234647fc0ff804d0de2026437388070da200240028b5b07ce016a013c027011a17b452982f701de07ec8d191ff03fe013437880990dce201c3688009178f1b7c1f38b5b809a07644a78e188dbf03bc0fd91a323fe07fc026808d0de2026437488090e0a1b9c40386d10012076402d8003005200b408d8dd919263492198c04d0dbd009e04685ed14a60bdc07781fb234647fc0ff804d0de2026437587f90f021ba4404878d0e661c140b2802706623b0c6d08f051dce0d7405a85c5023608142108133042a10cc03980871a850cc60268b450d423b247758da707b60d7426183b6804f059404685ed14a60bdc07781fb234647fc0ff804d0de2026437488090e0a1af41988027008e012402189df168a1a847758da71c360d7c05a8187002d277e6d08d6d1a8602d409c811a8663059404685ed14a60bdc07781fb234647fc0ff804d0de2026437488090e660cc40c1820716b64b9a198c165011a17b452982f7066203bc0fd91a323fe07fc02686f101321ba44048705004a02bc09089df168a13d43508eea93bf02342f68a5305ee03bc0fd91a323fe07fc02686f101321ba4404870506620094057811b026647f437587f90df61e343998bc71dce350c1af8ca8866302342f68a5301de07ec8d191ff03fe013437880990dd61fe437d83af0c7a1a3431f801d06b20ddc4ef82f716b62f1c19881650d9a3b9a198c2f701de0c94346816d06621b346cc433185ee03bc0fd91a323fe013404c86eb0ff21bec37488090f1a1ccc38280b5023604cc8fe83311a4237b4654c5c5040a01cc2104331801207ec0268330978f0bdc00481fb009a3c140b28df71b4e0cc435c813323f92d6e17b83af0d1618d4346863f0a22134c5a286a11b4e3bac26184f516b12d1631f85110c6a0ebc269868b0d1a2da45af84f509863662529c1fb234603bc521c0c325063752212c5c50849277e31e83af0bda18fc1bb801d01de07ec8d191ff03fe013404686f101321bb43f687c10dd61fe437d86e7100e1c5c72f8db11ca222246ee89b5088e020c09982b993160ae472c498b81de07ec8d18db1009a262a4dac1fb234637740778db1009a1a44694815b026e259472c898b9b0249e435c832702e5259634586a109ea26d2444c1651b02396426186a109ea149a378c25325c917b60ff808d01de07ec8d191ff009a1a2c2168441237e10cc2f68e5f1c96096c36fc3bf013117b60ff808d01de07ec8d191ff009a094c04c85ed077e3b246df86a105ee14441d786350d1a18fc26992dd1b210efe37388070da201341df45ed81de07ec8d191ff03fe013412980990dce201c36885ed02ca0efc76145ed81de07ec8d191ff03fe013412980990dce201c36885ed077e37a22f6c253064a07fc07781fb234647fc026816d0bda364468c8d77005e491a2f6c0ef03f6468c8ff81ff009a094c04c86eb0ff21bec37388070da200241988dbf077f00bc19bc3db00b10cc617b92790d720acc09b81df1a5d07fe04683af03f6468c077804d08c6118422a89611baa397c3638f051dee46fc75881651a920bdc6fb8da7026e1ae2046c3af001207ec8d180ef009a0154316868b0c7a1a3c34685f90c220234230845b08aa3bc47298dc71dea3b7c0b2816b07ce10b42188def1d4a366c1b382f7081215d475e84510d722d14099856916423842046c0090bf218442ff85fd0afe07ec07791a323fe0134345808d0662397477a825307c202640ff86eb08de1fe42198781085a0ee41af8ee88663023400485f90c2217fc2fe857f01de07ec8d191ff009a1a2c1f381ff077e0cc41de83b909860d641af84311b310cc68ff868b0d1a1e043c187f90fda1bac37e809904a636c4729846f1b0210cc05a84c3085a03ec7288337066213d45b443bf809a07ec8d180ef23fe17f42bf808d07ce07fc00485f90c2217fc1df81651cb217b477843bf877e01340fd91a301de47fc2fe857f011a0f9c0ff80090bf218442ff8ddd1bde17b61298473013214cc37887870dbd0efe02681fb234603bc8ff85fd0afe02341f381ff0bf217fc34585ed077e11cc29986df0f021e0c3fc87ed0dd61bf404c82531b6239642988d8109761dde05a80f28dbf013434583bd077212ec1af85310eed0efe1f3808d001217e430885fd0afe03bc0fd91a323fe0efa2f6c04d03f6468c07791ff0bfa15fc04683e703fe00242fc86110bfe498c1dfce5304a617b20ffc68b0f3e) (ReplayFast.packedGroup 6 0x47fc026868d011a0cdc0b681ff0d8e095404c86eb0ff21bec15c85e31b410ae615c81fb2346009c04680ef02da07fc363825500120cdc8ff868b09ea11b46238ded239a3662236c02701de07ec8d191ff1bd647346ca42b981de07ec8d191ff0012009c19b804d011a05b40ff86c704aa026437488090e661a2c099811708da0ae476a446d822e04cc07781fb234647fc0048027066e0134046816d03fe1b1c12a80990dd61fe437d87810dd22024399868b09ea11b46238ded1b3204d409b8d671a762c848d482151a4911b627a8115022e1a346f58d951d9634bc09b92610a261474233854b16d907fe00481fb004e0cdc02685f925d207fc3088ed90f3e3b3c3fc83f900bf1b5402f43378d160cdc9678ed525d6254a19bc5f925d2184476a84571d9d0ae66f98c47026a04dc7738d6d1a8617148d482150409080e34591a483ff009c00481fb0bf24ba42ff86111daa37ac76c92271d9d044e3458ea11d5a311c27a8ea2811b47ac27a8e58804f03bc0fd91a323fe013404681ff004e37546d8846d04aa0262013c027011a07ec8d1868b0d1a0cdc089820316ca0ae40b58e471d62149c1dfc5c51d450ae6345833702261a341018b6516d202341d780ef0c7a18d40b686c70bd6167c5b14203866e044c013804d04060ae40b582bd0d72363215cc33703fe023407781fb234647fc026816d0d8e0ae404c82550dfa02d46c042b984060cdc2f880b5077d080e19b81ff011a0454101816b0dfa0ae219bc027011a0ebc0fd91a30d1618d431f816f02c605943be8e471d62149c6c684d309863a8c2e284f518e9044e089802703fe023407781fb234647fc026899313be02644a783af0d1618d431f84d302da0cdc36349df81de07ec8d191ff009a1b9c374880710121b44382811d000602d402c83e71b49264e089802703fe023407781fb234647fc02681190be2026437e894f82d6231672382551d611bf60fd91a301de0134345816d0d8e09546c08e59098613d46978e510dfa10c43f6835906ce1e0c1db83db1c9517c6013868b0dce1bac40387f90e2e1bec2f8816b057a22266c689931a5d17c637587f90df603bc026868d02da0efc2f1d1e124f10efe3458da109ea366421883bf06ce3642293c0ef03f6468c8ff81ff009a009c0468eb11c8e095404c868b08620efc1b38e9e8227009c04683af01de07ec8d191ff009a1a2c31a863f022e044c293816f02c605943be8d8d09a6391c75884c304aa31d42e285e28a4f080c0b5808d04061b1c1d781fb23461a2c31a863f09a60ae419bc2551b0239642618c750be231e215cc00903f604cc01381ff01de468c8ff804d01321b9c37588070ff21b4437d82b9026e0cc469784c31a862c848d68e148663013468c8b21129e35f215cc04d0efa35ec26180f2840704cc01381ff011a002407781fb234647fc0268e471d62379412a8135026e02646ae8d310dd22c848d488091c02085435e87330405009e0ff808d001203bc0fd91a323fe013437880990dd21bac37688090ff21fb438287330f021f04013846d0572059419b83310a4e046c4628011016602d41008d4b042a07648fd8d7d04363462293c16503f6468c077804d0d164a9c17b88891ca6360472c8e5107c2130c2188359076d0cde8ff868b0d1a0cdc5b48121016a2c1a19bd2a705ee360472c86a10986149a198c13301de07ec8d191ff03fe013404686f1013211b415c8165004e1bac3fc87810dd2202439987050012045c4628331066e07644ef8b5b042a080469281871af92d6e345868f0102021c00e80430862112a4efc63f0c6a0ebc269868d13be35241348d188bdb1a8419f43378c7e18d41d784d30d1a01c409c89df1ae609a46a5433183f603bc8d191ff001207fc04686f1009a026423682b902ca231419880270dd61fe43c086e910121ccc345868f03b232a42f68df516b6349410a91a91a6a0cdc2264d2581de07ec8d191ff040208140c38e1b1c2a17147024ca98052009c65483e507c23bba654c0ef03f6468c8ff81ff009a02343788bc781321b9c40386d100b5231631f8635075e134c3468e5f1b0209a472c446d811a03bc3458a5308620efc1b38dbe8573009c07781fb234647fc0ff804d011a1bc404c86ed0fda1f0437587f90df61b9c40387170572231472f8e531bba11b44c58e590d4214ec29248c5857203bc0fd91a323fe07fc026808d0de2026437488090e661c1437388070da2002417b811b0022080410a8bc688db0ae401380ef03f6468c8ff81ff009a023437880990dd61fe437d86e7100e1e7438b868b1ca637741f0898b1cb213d429d8e5108da1b7e219842c857303bc0fd91a323fe07fc026808d0de2026437488090e661c1409988c50572353436f82f70662048400880b30402358410a8c938086020236fcddd026a355a15cc8c50266009c07781fb234647fc0ff804d011a1bc404c86e910121ccc382800919260bdc15c8121195200442f68201042a020436f83e11a7d324e099802701de07ec8d191ff03fe013404686f101321b9c40386d10012394c6ee83e1026e34a45908dfb005a0162462c13301de07ec8d191ff03fe013404686f101321ba440487330012097408b82b91952324c002802d1aa637ec69288c50401324e01380ef03f6468c8ff81ff009a023437880990dce201c3688c930a66))))) (q (q (q (ReplayFast.packedGroup 6 0x28c04d8d21014e37bc8df8ded03f6468c6ee80271bee1714345868d1bca01dc17b835d16ca37a420b8447169901de00480a3013634840538def237e37b40fd91a31bba009c6fb85c5014a378404780ef23fe379417b8d7b016a017c0ec8dd880bf01340168187163e081a013c009014648342fc400983f603bc34580270012370c62392e914a50026013800901de07ec8d191ff009a045402f816302ca104c19b80990dd21bb440487ed0e0a1ccc3c687c102324ba43458119188e047403b8331016a048417b8ead0bca3a8a03bcda700ee3ac208ec68b1c8e396472f86a10a4a1adc5e541199b2a393c7508077816a0bdc090405f822a009c07781fb234647fc026868b0d1a04640b5841300be01dc15e8c4703fe047438288090dd2026437889bd05ee2da45b286b90bde37da08ec11d023e02d417b8d8c83ff07ec013816b082603bc8d191ff009a108419d809880ef017c08c816b022a009c07781fb234647fc026868b0d1a04cc0ff8077040a311c37889bd016a0bdc5b48b65024217bc3838df704061fe409b8453082a1b0437d8d4924f23bdc5a491ef25b5081676e8deb12c2116409b926080ef04cc0ff805f03f6009c08c816b0826045400480ef234647fc026868b01321b9c374880710121b4438287330f1a081412a8c47066202d409082f71bca3a8c03b8425000e0162198cd8d1b3217a421242559d420bdc4a741ff80be07ec013811902d6104c8d184210df9017e0fd8027023205ac20991a325d2393c15e8ea105ee017a08cc115004e03bc0fd91a323fe013434681ff0232104c36382551b02488c198811d0e0e1fe437d85e2866307ec8d1811903fe009c20986c704aa37746c08009009a1a3409981371a522c846fd802d00ae1b4440386f70bc504660ff81fb0012009c19b811501de468c8ff804d0d16026437488090e0a1e3408c86c70662047400980b51b2a36046238356866303bc0fd91a323fe013404c86e910121e3408a80090d160cfc2118c470662004c05a8357884a3662198c68b0846311c004833f01de07ec8d191ff009a026437587f90df61ba4404878d0dce201c3688115066235ec6f6842501e612ec1ab43318d16311c09980ef03f6468c8ff804d01321bac3fc86fb0dd220243c686e7100e1b4408a8009026e0cc469784bb06ae109469d8b21235a38321abc04d06b2001c1ab83c8884704cc013800901de07ec8d191ff1bd6365409b846c867f04cc07781fb234647fc6ee8d81026e17c469441198dda1fb43e086e910121e34399870523fe1a2c08c811f023a004c19f82f71d423ac462384251d450cfe37687ed0f82391c6ee8e591cbe1a8429285371cad046634581330232081419f8ea11bca311c09a81371d46357469885c5007e108c2198082867f1a2c34682f7129e2da45b28c470d424b02102cdf71d6246ac17b82150242004410041198d16391c6ee8e591cbe1a84292817117950456013800901de07ec8d191ff009a1a2c08a816302ca044c209808d066e026437687ed0ee204641028c47057211bc17b86cd1dce1a8419f81df11d91b3617b868d0d9911be6d084f51b310ae678284f5040508168d1808d05ee3b7476a8d950d420cfc15981df1d11046607781fb234647fc013811502c6104c026800902ca0cdc04c86e7100e1e7434585f925d217fc3088ed91daa3b3c1fc84f508de1b7c7654115804e07ec34582b902d6045420981190daa0af462392e9137a0bdc37886b904091bc66d3845f1b311ae602686b8857b05ac01380ef03f6468c8ff804d1bd6365415e80b50e311b568d18e4f25d21082209c41304a6095475092e91d61104e8d18e471c9e4ba43784119822a0ae40b5802701de07ec8d191ff009a1a2c04c86e910121c1439982bd188e4ba419d81190236004405a82072402369a08cc2b9022a0cec37587f90df61b9c403871702d61a2c08c82f71112379219dc6eb0ff21bec37388070e2e05ac0fd91a31c8e262c6ee42bd9b2a393c75080b52525045608b82bd012e017c08a8205867637da08ac1fb2346009c2108097022a045c099800901de47fc0268135026e081422c845f24c236646b38d3b1d962c848d48e0d042a00b40c382010e6a1fe436086d50df6005c02c8d2f06b20f4c25d83c8840b04dc04b8115022e1a3410191ab1a92114c20d8413042a08d477b8b4d040a386c8f787350a4f1fe43604421a3d6117c72f405f804e002407781fb234647fc02685f925d2184476c8e4f1d9e0fe44a787350ff2017a15ec2b902d607ec8d18527057a1bc446242bd857205ac29381170266009c00480ef03f6468c8ff804d0d16026437386e90dd6201c40487f90da21c5c38287330f1a1bec37e894f188e254c6fb82bd1bda17a42e28421040a10cc0398215010e34824a9c115022e04cc0b5800901de07ec8d191ff009a1a2c09a813712a634bc93c84bb055e14c42998177132626d42e2834d1d4526d607781fb234647fc026820704f6001403b805893270d3475849539a9634645908df4929f04cc6f58135026e359469c8b212352351c70446fd81de07ec8d191ff009a026437587f90df61b9c4038717004e002472391eb1bba360472f89b50be32c8496c45278266009c00480ef03f6468c8ff92e91bd636547278ea1026e094c236cd39164246b470442b9804e002407781fb2346) (ReplayFast.packedGroup 6 0x16a44ef411d8c6a49fc31e85a90c821a3408e8e2d1dd6497c383411da4fe2c8c31a863d0b522584916806b0d22190434682cd04aa0594529811d03ee089c94d820f0426056c10a8183023e11bc7158d7f1bb6108c6fc835f016a04dc018809d002e149c03a446f857636546bd8d190b0e02743b7411f823e495c92d811f8d161a345648b05022e260a08ec6350c7a16a4346846f023a38ac70e8e3d05ee171408f4a538c6a18f42d486910d161a347208da71dba0aec784858515922c1495381172536056c4c142558c8218d4166927f04a91c1e1668d9905762b2458e832b15c1047615d811d05ee3602237c68d0e0e0cee17b833a867f002467682f7067d0cde3478615089a11bc19b897d16860aec2f28e310c0238f24bec97d24ca17ac2ef8b26866f390415d868b1dee0cdc15c843515e125f63458b05162e10645794255968a18d431e85a90d1609547208e2b1c7238f427a85811609095631f863509a61a2c4be8b0515fa496c12a8edc92fb13d4782925b14a51b86346898912f60cac4be45278a4e1b82237c68f089a1a2c346846f1b36346421a8b49186a0ccc5784b4ba48a01e207dc7c30dfe03ea5a2c329168713d423782bb1c71277e4ef8b16823b1a3415d8d951b4e1c6408e433f80121a346748cdd067e344a58fc68b1cb20234583c6a116151c1e72f863d0c6a393c2d4870714a71a7458e49df856a07ac74149c39afe0ac46c446c18c8218d416680090d161a346748cdd19ea454436043bf8b8a0efa4dfcedf015637b24dacea5015637924c9c00919c202ac682498b8c022c6237bc6f704a6094471146f78dee391a4b2ce2d05623a2a4a9c201002206240908e2d09ea38e215bc2b70be9253e0268e8e926f116c9748ea08e331c646d348ef9cde390c2e28e7e918b11ec30e4889a5de49d472147c18c3a17d23c6c5351b951bf631a863d075e16a472c87070df91c662e28d808e0f397c2c38e1c8dfb397c70e8d810d420aec58e46f784ae3872378c78f0da11b961a48b328dbf08644f143298d760ca236ac34906511b1e2d08c988d830bdc15d8ac48d73083c72345f18d16181c3508c9e8bd31a3c94045e58d16327c64d85eb192d178e345868d05ee1a845b4452597c205da236d2090131109609b896480b7013404c86e7100e1b4402d80050edd108e70e929b1a4d1086698929b1c8d105e04c920b01e5001e04c86e70dd6201c3fc86d10f02016400383b6882b18442a744138d1610c21dfc36116fa179c5bc43618d1a48fc5ba43578d1e01c421a844d0d1a2d345a785eb16950cfe15d833b8b8a2b2a19bce5f25363522198c68d1cd605946f5832586922cea15ec4790c3907fe03581fe84d3060c3b7422f85764b42102c205004e393a102c3af08b6009c7284203849a095c70f41ff816a0aec35f41fb8bd62de208fc58116e504762c38b7282331b1c7584113805201e2077c9c31382177c4df40779a76090c02fc2192455009e31e8635234649f2004c0ef0012029404d80a7004e36d468e8dc7237e2acc52940278012029c04d80a503f61a2c346802702c6059402f926100ee044c08e81191d5a3b9c78282f7045d046608e80770012026c053805f24c2009c0b1868b0d1a047c5b28b6902321a841df411980ee1a34345811f03f6002405280a700be044c6d3811916b212fc77f411f823a07ec00480a5014e017c089807701364984013816502c61a2c31a863f05ee36347588ea30b8a13349348ea8823b07ec00480a5014e017c0898077004e05940b191a30d16391c6c08e591cbe1a8408c8c79097e395a08cc02702ca18d431f84cc822717e49748e6b0c223b3a03bc0090136029c02f9261004e05940b180a503f6468c31a868d0c7e044c046811d05ee01dc15c81191dce1a842668ee3097e2d7a08cc05f004e05940fd8009014a026c05380770572468c046816302260bdc32086350d1a18fc27a85c51df62d74477817d16762dac13d84dd058e0ba45bd40778bf24ba408c8ece80bf009c0b281630012029c04d81fb23461a2c31a868d0c7e0ebc269807700be047c10282f716ca2d645b482550b8a1a840ff82031b41095678284c31b4d081631f8635075e134c3458ead1b1a3ac47528d31098646fc1df8c74823f18fc31a83af09a61a2c7238d811cb2397c26186a118f1017e03b863f004e059431a83af09a6058c00480a7013602940fd91a3022a047408f82f7040607fc27a805f1cf1080e10182051a8646fc77842058d1a09a2101cd49237e3bda0ffceeb1dce1a845a2405f83f6468c004809b014e009c0b2811502c6047c17b811d016a01dc04780ef23fe0d7c27a8f050b8a017c0ec8e14823f3ab47528d3109ea4a8208ec46f1a3246fc6cd41159cb234a472984f5237e394203bc63f004e059431a83af09a6058c00480a7014a07ec8d1868b0d1a17e43728077022a047c3089295023a39e208fc68b0d1a3a9477882f7023b130c5ac411583f6468c00480a5014e17e403b802702ca058c04d81191d4a0bdc08a41198c2234ac73c91bf06c1045601380090bf21b9431f81650c6a0ebc26980a701360154345868d1de234fc77a84f509860f9c76f8b43085a111420440779c86184472940278012029c04d80a303f6468c02a868b1bba34846f791bf1bda009c6fb85c500ee0c948f4877d09ea043449b40778012)) (q (ReplayFast.packedGroup 6 0x1a443478243001233b408e8cee822b0234347861d022a38e427a833e884702b422b8098877f1a2c3468b3316823b9c28a8549166901de7288e6f0d221a3c346807685730bdc046820300d61a44345868f0d1a090c1df82b90432027c4f1882913ca13d420d8e390132062495743bf80121a2c34691510dbe335a19bc2f70d16059400486910d1e1a3431f8cef1cf213d40bc810303d208fc6fe89e3043634ac01b808523f6019c8a2919f1ab639a473a84a716a10476004868d19c2017c66b411580a20234101806b0d1a047419b811505ee0efc19f84f51be60d240548b3b0836026437486ed10121fb438287330ee2254c5ab8217056238540f48e94867f190431a833e877f190431a8e7906af13d419fc2cd0651045603884670c8218d47218ddd022a0b3436a43378d221a3c346824302b60cdc17b833f06ae13d46f9805f1a850d5e345868d1666278c1a482191a410cfe345868d1bc234ac73c813709ea263a19bc68b1c8634a46ee8e59026e0d2427a899c823b0024345868d19da33bc670915105ee1b92077c6910d161a3c3468243089a03bc17b82b9023a39c4778821909ea278a15cc6910d1e090c345868d1a56350c27a89e3146a07a40bcc6410c6a0b14194411d8d161a3421a89e11692086427a8e7881df1a4434782430d16190431a868d1c8634a472c8e5309ea10d45048b49186a28d419981e9058a2bc2046c6410c6a1a3431f808d1b7637146d7806f00a2095c0778a431baa089c94d820f08be36b468e8215006204745a5809d188a144435082cd1aee372c26682bb097e2c0a08ec00919be10cc21b84351b7e371c203826f090103be6d7825700a23714037868d156617f46e3857f08a6047494d82131a3a060c077411d9b8a2acc6e384530bfa15fc93f8daf0012337c320863d0c7e047405080ab1a3a05e46d5411d84ae0144912408d801218f431a868d00d604740468cf51c4601443ad82b9164604644de83371c8e108410980230b423abc8a3858301de3a9219bc08d057204647118ea3001233d4320863d0c6a17141668d8d0b423abc0f5858324d63a0a15cc68d0bf246ec0468ea315663a9422985fd0afe388c3ad805100d61bdc15c8165136a1dba15cc6f7011a17f42bf8ab31d4a388c751800919ea0474320863d0c7e05b415c8d3102f300dc19b8179029e019c0f380bd0786067401243378bf22acc3bf42b988a61d6c028806b01df02843b7408d823a0024320863d0c6a1a3404680ef1a0238b477582cd1b320aec15c8e510426008c2d08ee9228e160c237898b1dbd0ae6775863d0c6a1a3417b8ad1159617ac2d08ac881df0234591811d0d22190431e86350d1a0b3415c8165066e089c94d821302b6008c077877d00d600243458ce919ba344c6708ce519ae014415d845f006204dc04e8985248e10644c040ef866e1a4415c81652536056c11381f70c8218d4166808d0c5a18f4347844d0c2a16842bb8683067e25f407785a9057638c41ab842281df1a440ad833301de045c194433f8d1e185477b8d491e1210d461f4337857205943208635059a0234591811d0d2218b431e868d0c7e0cfc19b8405077e00dc0f380670b4207ac8a3914b054a0084259810901d604cc38382f712c239046d3805125691c1e31686350d0a18f434785771cba37ec7258e57245e15a41f78c12877f190431a82cd0d221a340ad83bf05ee1c1c4b0c5c525611c1e3468e411bee35246d382bb0bc704dc4bd43bf9cbe38746948d811bba0aec09b869d13110cde19f863d0c6a1a3c34686150b420cdc17b83bf0c7a18d42d0868f0c2a1a347208da71e120aec564811f159a112c2d98403157d0cde72f8e1d0e0e160c72e42b98c8218d4166808d023a0ebc31e868d057207dc94d821300460cdc2f1877d8b42451a2f1c0090d1633a466e8d1322a2342c15d8b06866f0ebc31e86350b420cda15cc5e305ee2d1415c45e39cbe38746c082bb163d0ae6345868d15962b142e282b8884b00243488d1322a2342c67085e319da4a6c0ad842519ad02362fe85f90afe0234716805104ae366405a82bb08de062495481cc88df1a348dd8e5081f70aec05a825700a21a2c34682f703122b1456881cd0a3a03ec396408d8bf21a348dd86410c6a0b342fe857f0bf22acc08e806b0dee02340b2846f0e0e0bdc3be8d7f1c62376c02780b508a602ac04c86e910121c1408d81330eff09bc5ad477d82ca00243be82bb056233740f58d888efb062402885fd0afe2acc316868b0c7a1a3c346811f15962b140e6844b08361cb4394836500861f0c3fc86ef0e6a02641008993042a100c5ad806703ce0f248ca857707511c1e0b2806b1ca6377470e8d8108a602ac293c051057611b2237c6910d1e1a34226815b0a4e0bdc08f85a9057638c46ed846f1a4d16a63468d7b1b3611bc68c45279ca6377470e8d291b0210d409b82bb12fd02363208635059a2acc08e83af00121a3c31f832922a202345a182f7023e112c2018365099a0f22237c137086a263212ac54b00121a2c34691511a163414670853b16c1047e345868d15962b1420c8ac0823b01ac916927f12c22c8c08e8ea31c460464750875b06be161c6c680b5023e17147238421044e380401880170d7a2024374877f0132484404e877c823f36343208635059a388c93f81191d42161c0048cf50c7a) (q (ReplayFast.packedGroup 6 0x1fe43ce878108e622841de4269804e17f42bf92e91566468c8ff81e104a902861348def01423482134c0ab013a34fa12ac00919da264c6828cfd1a1e094c229805306be0f7c919405f804e002402f820183c233d202fc0270012017c0bcc1e11a01017e013805f03c2109202fc02723462acc0f0800919da0bdc12a402780be0594013408d8b061dba013c05f004e36bc0288dc500de02346dd82031b6a190431a8dcf02f23754350820104d20b146dc8345064909a66ea8db50012337c316863d0d1e040c0f483571b5a185c6e985771b7e180c2b48cbe840337546e2806f1b6a030c34786191b8e17c405684230c0e106437388070f3a1e3423841799b9e36d46d78dbb0c8218d431f826904020b146dc8179068a0ac4574851d099a2b62100cdaf1b6a373c910800919be080c08181e91b5a080404f8d1d006e019c202927e8403061410042699b9e48846dd8daf00a2080c6da800919be1a3c6e380ad08461bac3fc872904d207a46d6861d030a1dbc2bf85f484d336bc6dd8db90562252202fc0271b5e01446e2806f011a36ec1018db501861a346d583490152017c5218dd508be026437388070e8246cc8ab82150bbe09a4108405f815236ec1a48daf00a2030c02f841b0daa0abc398405f80de017c19bc5ff0bf1017e0548051235d009e046805f1d460cdc0b2833b02ca009a100c0510401009e711806b1d5a117427a80271d06190431a82c509ea388c316868b1d521a1c757867f16120ad46c64027801233d4316863d0d1e1a3408181e9067e0d5c74f857b06c2009c109840508df006c03343619c023994348868b0d1e391c11f8217144615a47574357807a451219fce65001233d40f48e01030a092c028868f1d4a02b43b7857f0f810cde02f808d1bca0cdc08c8e650c7a18d434786170b423abc301835524290cee75684f50232399431e86350d1e185c2d08eaf0c06179219bce651bca388c19b8e83069e1d6c054805122dd0cde7328de50152388c1258051001233d434681e91c0206142fc85ff0bfa15fc0e38725100e1d041338215042e1ae2100caff0edd017e100816500bd0c961588ae8823f047c1958af684f71a3417b896083f71a3413d833303f60d8213dcb190bd6499202fc05f011a09ec7758ee70d423bac7378e2d0c7a18d4347833684f7017c046833b04f60c9471c863d0c6a1a3c30b85a11e06180c2c1921506c20cac66443258c7a18d434783248677190431a83571e090cde30b85a11dd2180c2c18cc8864b185c2d0868b09ea1a842f28c9d0bbe326213dce7f1cf213d43508e7f1c3e1a2c31e863523e61b1a103c21713c5080602f808d040601ac32086350d1a08047168e6f1dd637b4028834901520b346cc88e505762af457482f70bde17847288bc524090806046805f0c8218d4347868d059a0ca4103820f01f60cdc6ed8df71af60aec100827b08320c9456886170bc22b3219bc2150c8218d41668329040601ac19b83490152239420d833f067635fc027860524090cfe720833b80a246ca19bc6410c6a0b3470f8e7f256e0d3410043258652045c19586e100fe2bda103c6410c6a0b34101868d0572081c6ed8ddd1bee35ec15d833a840f0ca403583490152239420d8719009e026437687ed0ee20c942e282071c390c967208e5f05762d5a15cc68d11de4a5495842078576080634e8ae8822b01440e340fb8d221a3c34691d7041d03d635489a881df00243468d1319da33842e282f70649017e347808d00be1a3410980ef0306008c10186410c7a18d431f81650bfa17e4166857f01ea18742d284cd228103d60b2800919d245446858cdd00a21aec0e380b50576297a077c691011a1a3c02f868d041e084c0c682470306008c00d8215040618f431a85fd0bf215fc2ff816d01de03d430e85a5080a450403384bb0a5a07b423f8101088e01fc07d8ddb1c7a38d46aa8e27069204d41f7899481f701440e3872d0e4a1f0c40386ff0e8209941a487771af503d60048ce919c21b0c028834922dd03be2bf81830046080c004863d0c6a1a3c6778e1f1b0a4adc02880b5039a18742d2872d22821f0c25d86ff01e9017e04686410c6a17f42bf805f1c5a39440778165059a366407d8ee681df39440c480511cde37b41a480a922dd017e2fc85fd011a190431e86350d1e1a3431f805f02ca0b34077811505ee1b0401b861d0b4a10148c284cd00ce05f419484f516863bec567912b158504560b2857f0406387472c8d8100a213d405a82bb0d76297c0e540ef811a045415c86c1066e03ba08ac6910d1e090c3208635059a00243458ced1c86387472c8d8109ea0aec0bc89d503d228d202fc5f90bfe17f42bf808d040601ac32086350d1a0454166832900be0cfc17b846f0b5208046ed92591afe0d248ab804f16761d2420d91b884030bdc03580510312487c39687290f861fe43778735040e080420d8215013249040548133256a35ea2d4c2031c3e361495b80512532487a237c0090d1a33a46778ce119ba0d2415d8abc80bf1a4404686410c6a17f416683290afe080c035868f0d1a090c0ad833f05ee11bc2d48ddb00be349a2d4c051243e0624028872d0e521f0c3fc86ef0e6a081c100841b043249b404c446f8c8218d4166868d1c3e378495b85e31a550cfe1018e431c3a37746c08051069202a415d8730823b) (ReplayFast.packedGroup 6 0x80601083aa806700cc00b41fb80de468c9748ab315fe095202fc02702c2017a08fc68d0425023610289c280bf009c03b81110186002402f8d8d19ea3a8c7118de500de07ac0f38e831c023abc15a8185023e07dc8e1842104de027415b8b23023226f4046411f80de388c37b8e47236a171439681190f862acc3778ea5136a107a050c6b502ed017e01381110c8218d416680c30d2218b4345863d0d1a017c1298b23057207ac0f382a50b42047c8e1929b042609bc00f8183026205a40af80a1040e01942a48484814301dc347844d014205e47168ded1dd63a2c4b28d3b1dce07ec1a3806925560cf20bcc2010651047e31680270c8218d4166805f03d6094c34881e7054a05e408f82698c5a18d4342863d0b420ae408880c30c7e02dc0b4820700ca13342a483cf04d20c942e28ded1d163ba414a8ee2864b18b431a86851bee3a6c7848eff052b0d1c33f9128840f18b431f8357096603a208fc1090c7a19040ce82b90222030c31a863f00ce0d5c2028377099e0094057811f1bda3a2c7068d9912ca0a546b3411f8d161c6408f820508ea14c413485c51bee35cc74d82951c3505e63488b23004e0444061868f040e09140a581791bda3a2c7068d9912ca359c1a380b123f10b1605b8024857300e4348868b0d1a2b8a134c6fd1c9d07ee2f081fa823f0ca438c841904d2047a0bcc07700de1c640bc83250b8a35cc16280b105710c9670e8ddd1cbe394c72e82bb0156160c23642b980ee01bc38c817901321bac3fc86fb01e209a615d8e1d0b8a3902129c0270c8218d4166805f156607ac0f382b704de470c103c0270222190431a82cd01861a3437b82071bda39447458965044f0d1c1134207865201dc08880c30d1e01bc20d8419040e094c102811f089a052c15c91b50e5a1f0c13442b9840a376c6aa8e211bf24a5c14ac34723f109a637786ff013203c40588d4f015635a2129c68d1afe35ec6c483470562089e55e81fd13a5081e31e862d0d1e15dc31a868500ee38746ee8d811ca639146fd8e5d057602ac1a381850ede2b9c2d68ade84031064100811f040b0acc15d8e20823f047c56a42019afe35ec6c4834705622b5203bc04f00a235fa02fc111018600243458ce91a02338466e805104ae01bc15d805f1a26117c2e28ced2386089c94d821519ca335c04e8031169610640b48b0b0d42342a02fc06f00a200243468ab31a0a264c22980990dd61fe43948aff039a060c0c4821319d9009e00486910d1e009c8d1805f1b76371466f8db114864ba46e1845b00ee36d410081e303ba05946dc8dad047e373c1a282170d3e27fa100cdb525d2370c0298dbb234636c4129800919be47fc6d580a90692077494791b280ef017c013800903c2337a02fc02723460024348862d0d16190431a868f00be01dc67a8ea31c8e080473281e303ba1a147418e01047e0a9410b820509ea059475642059396289c16b89f084030024100407780be009c8d186910c5a18d43478077040a0bdc10381e303ba1a1411f829502ca09a214ac68d1cde3a2c15c8e0c84d31904348862d054a0bdc345868d052a0c9427a89e304d20cc610b8dfe864b1a3474a8e1505730d1410b89dc852b39e473184f504d1081e10282f700ee017c01391a300121a2c3468cef052a081c0ed8cf3068a2cca103c00919de1a44345868f0d1a339411f8206852b00248ae4205804e468c03b888900be47fc00486910c5a190431a868f19da390c72881e303ba1a14722823f1bf60a941a2820523f6355c14a922f14e908163458d29146a027c29089f11056106c8d94077804e017c03b81e1040909ee01183aa840b0bdc00486910c5a190431a81d903be33cc34282a5040a09a6345868d16662d9c16b8a5c840b05948a84077804e468c00481e119d9017e01391a323fe017c03b8ea31c8e081408c85c50232468c7238e65001233d4348868f03ba185c7578e01047e180c10b8a3c840b39946f280a9001233d48d1888925d224dc75080530bf217fc0ee925281df32443558bc280ef017c01391a300121a3c34680ef1a0239bc6f68e5100ee0d2417b8b4116760efc1028eeb0bc2185c59e4205806e468c348868f25d217a42fc8325023b077411f40ef8d22017c01391a30c8218d4347868d01de047410281e303ba08fc16382b904f637dc70d8217245508168d1888923fe1a3c7218e5f1bba117c054834903ba185c72e860310de494a0bcc45308be3bda08ec02700be1a4407791a3111247fc34792e9023a17e42fe85ff02da05e417b820503a6078c0ee8329047e0cec198832504d20cfc6f0809f1a410cfe054809d1a550cc622d841b06610cee346805310aa483c73543258d1618d431f808508f20c92134c0990dce201c36e82691bc237f469581370062086c03a4269946a46c2102c68b0d1e1a3401c8037247a00f46a6844f131e264420c898c82f3390c6ee82051c9e02a402991ae823b017c2f440efa3460024345868d19da33bc670811d05ee03bc1a492e916762ccc2f485f919fa10645968d0f08ee111c59583d919f1017e01380090402009c004817900be009c0f08268864b133c29842c5a38237da134d1a30012344c3668cec80bf009c0048201004e017c2fe857f0bf217fc9748ab3234647fc34582691ca23b7c4df8ecb1dd2094c029845507be026437386eb100e)))) (q (q (ReplayFast.packedGroup 6 0x156c0e04743857603c239fc49b0a520cea39dc4bf01ed16462c885970c911cd634b86148e670674898473186e20dbc324472d863e0a92394c833022903ee15d80fb238a0712392c6c707491c8e24982be8e431a1438ec7b909ed1c6630885fa8e2b122c27b4713830a0b0441981c48e0f09f415246138c261a62382c5530add1c0e04d802900ad1bf6249919e8df701241d246f7856a107a377c27705f11bb61b283a48dd7008c1d346e98c961a62373c24b0b06180c8b881148dcb130c07b46e186ca0f4236fc18f03811b76328864b05e50906211874c847b090434b823c8dab11dc30e46cd808208e40a9c15301011b2e1b283a68d930d941d446c786d60da432442cb80ae258c20f42c3858618ec16546c58cfe0b72361c0510edd1b0602986ca8997132c26646bd80da49ba35dc45724c50cd628883348d7309348ab41ff84ae07fa34ec64b22c1044e03481128d0f0fdc8b54057809a015a02ec04d00b901660268058823701ac08d41c580a2071203cc06900f1048603581208777014c1dd43b980a60ee203ac06900e90ede02983b6877b014c1de41c980a207220e6c0510399072e02881ca81e7013c07940f7809e03da07cc04f01f1052e325814a8d0b1ffc3fa46838ffe1f32314c80b0f2518163fc875c8beb201c92a45f18ef21d5a2f7c7790e7d17a63bc87148bcb1f1c3de45e38f8e1eaa2d4c7c70f3115f63e3878a8af71f1c38945798fde1f9a2bbc7ef0fb115d63f787968a431fbc3c4451f8fde1f3a211c80f0845143e40787e08a1b203c3ea450b8eea1f7a284c7750f89141e3ba87b289731dd43d044b78f861f7225ac7c30ec112ce3f6875e88e31fb438e442190121082236c8090ef5114e4048720884b1fdc31444238fe218a200bc6c5002d108635e8016883f02d4078c04f01e1107602191fc832f19a40cb441b808a45ca1dfc64d0aed0aa632882a885571944155430f8d1a0c3a1b1c64f09690d86345850886bf1a2c285433f8d16143219dc68b0a0d0cc63268574865319342be43258c9a15e218ac64d0af50c3632784b8857f193c25942b98c9e12da153c651054d0ab632882ac854b194415242b78d1a0c5214ac68d061909a6345850e84ab199c8c241918ca20642129c36d0791089e0048cf8840f00246794205801233ba101c00919d907ee0048cd683f3002467a41c78012343a0bcc75302e71fbc39d414b8cd21a0a08ec0510e6a071c3994119849a02a41a4826281f7014415d92788187486404cc7c30ee5023612580a5056a4b4203bc0771ffa0acc840407785760ac4801405f88ee112a019c8070e05009e00486910c8218d4347868d004e044402f8173058e030c0198d011d4639bc7458d9911da0d1455e808d234639440fe811d00ed02360138033011a05846f6408d8066017c73781731c5a190431a8027058e36644768ea31d160d14574868d157a2144027824d0652044406180a9011a39448e182152426147c0b48ee6811b46d40fe91e68067009c0b0803280ef1a344e989d10656276a019c06f004e0444320863502e60b1c061805f03f200cc6c68de51d06399402780771c46468c0ee88891c8e38042e28217023224dc9094077869e04446c6804f00de030c345868d056a092c56d8abd0836484c10a81fd2386391a019c02700be05cc0fc806f0222190431a82c701861a4434783290836106401991a303ba222411f8077013202346f18dd91bba0d14159821713a5023602788890222190431a82c70186094c0a5808c81331a346f08e631c860acc113408d809e02a41a4809923660acc19892e280ef01bc6bd8d85040a0d240fd4033804e0444320863502e60b1c061805f0652106c0fc806f0d1a01dc046820302f200cc0b4820704aa03ec13491d5013109a66ed8d4f25a602c495440998d1a02a41a491b301322af437581fd0ff2355c37d82be81f7190431a802702e60b1c02f868b0d1e1a3431f814b016e03ec226844f02620d5c0688269099a49fc1b2914084ab37847318e79068e1a7c57442079af636140548b1082e7009c0b0802700be05cc0048d0103c638b40f48e0d030a3a8c1018d99009e0aec0e28725100e1d043208635059a39bc08880c30d1a37b40548349157a098c0fe8215198505ce0fc81e303d205840b941c78ff2202439187290e8606940e385ab04cd05ce03b806f0066388c6f28e651d5e380412580a9030a05a475691bd0ede15fc2c185fd023100ce03b86410c6a0b340fc806f0222030c10183290836107420c820502e637846ed8dd905760d8c969872d0f861bbc3648099013e4a44058803282e7080c03b82530296081c0548349013246cc3738215100e490438b813302e5094e19f80fb04a60d2451a91b284a734ac6fe8e43043600c45a5420780ee387c6ad8dfd256e06148e482be840b35ec6c28d7d01520d248d98215042e470c6c041f980de044406180090c8218d467a8cef19ba0584126804f0d8633840fc83492386468c10a82cd2366106c36a41fba346014c4358d9525d21c620fcc06f001233bc3618cdd19c2013c1a481f919b202c40b48d0b08ba026437386eb100e1fe438b86fb02ee03c407982af0a260ca20fcc00919da33bc348868f0296335c121821902d227fc34f8d0a80bf009c088800900be07e40f08cf502c2017c8d180091a0233b40fd85c51a25) (ReplayFast.packedGroup 6 0xafa3b0c761108e21323b0c84b0b9e21243ad87e90b5201bc03485d1108610f42e9882700da1fac2f787610ad2088a3b0c5cf1092212c3ad87e50d0615542e888430ad61fa42f2806b00de0de41c088450ec20afa689c6392309211e353884e8ec3121c24a84fd108d001e0038001001e1d82687c6450b49342e32382c88ee30d6c1dd46c18ee21b02682c04501d5337e1c0897a93c7278c81448d58182235427288dc93b7337c4ed901a9a03198432b865d199530862dc85b30b7a32ca5bdcb7b1e711a1e5bd8f430d0e3d1a5bdcc2116f5306633882c8981b16ac2dc85b7183126266098989181933f62c281c90e56458c07c4cf9830a095c0e24cf5892a0d82679c6490d8e33be2b08024978b0c845e24ced8316075a674c24d015a182c8aa4ce5891612a2180c727022908b6180822c99c301a40378f9499bf04ec09a8f7699bb130c0794cd983ca0efa66bc3f31d65330e0518056995301b40c48420993f19c41664c9d8c860ae2401c68110060ffa03cc21d00f1326e0c281c499331eb42f8829c992f0f8c1f78f2e98f3058c0134c7598ea43e41fd90fa98eb0fc41f9910e988b30fc76883f11d6530fe1ed83e707ca441261ac1a3053a297c2b84c2187ca0f9c1f0911c982f09449244c1180520b2a5f0cf3d07ae3cd25e2c5d30d312f0e79d8f3307b23d1a5becd0707c633ea5bdcb7b07ee0fe48874b7ba2160fec8864b798ab20efa5bac6430c6e133a401c57d10052dce12b822e8b4f1d3c14e45a38b4e18dc2d148ad830a22b25b7c1a30ae12dae2e8842a8ee30054002877096d3173c1984b678aa615aa5b2c5d70d310ba633582e9231d1fd63fa883296c749c41334b6185e21a225aec1cd238a03da5adcb59212a423c2c0909696b32d64889858322292d662c28587224d2156190885494130c5c34c48ed94121c7a457c5590b4922b612586c28d831b0408a473786320c3a385c18504b20452384c03700cd1b8e45e88af05ae22b235ec367085101d617b821900ea046c001801111d901d638587090e6e1b8c35e800500e92d5e1a2826a96a30c6c34c4b4f89ea04822f6c25b0bd923b612488ec969b02d407b48c9809e23225a5c3750c912d26023840d074d2d161148b438326083259dc37508552cce0bd854a965b15e43dd49218822171a2b3c74d0be2108c40285670d01236646c88b501822482386c70d027d2b8e0398ae29647124c58fc6710c912c661e8840a962f125c1d34b118cd60b9c8c74a2786fe18862aa856a8c3f187c3108a2696170b844354b0986fa16ec2b547ef86fe1fba583c69702b60564582c03f01092bf62ac833095ef16bc2a9856b08722bce2d487d08ff30efc19880490ff12bc633884c88733143c2e34387870e0e640124ae382861ed425642018032080256fc5550ada1fd63fa87d295b70de415c47298e520162568c5af0ad52b3623a854e95971094562c5e309512b062e7869893bf277c3aa4abf8ada297e28f875294bb09d414c4a538aaa15b227bc41909ed290e0fe84192146400415d907c947b15540fe8a358832172a513c4ab14470a64504c5f10f5927c62bc876893cb147c2b549e39fda04e47d949e1896a1b624efc5e30955277624d833e93b704e47c249d58cd2463a4e9d1f112c603c24e8c0430109272e0cc819b0c91270e04283210105105e05a8416937f412c09b9026937b03b421849b584ae48da4cec0d50559264e4c985350a8241524c9d1030a76414a4c8c03b00cd263e1bf9104931b1a943588be6931716ec2db8c16931316c42da85ad1821261635686a51841260e4bf89830d4e1aac5f7498399a61ad45f9498198de1aac5d8497f8d5a25f635286b117e11df6249877c92f715542b74965a25e07ba4b0c7a70fc9254e58c86b515c11d863b083b69293141c36d4937a01e40442c18ffa91df085c92748ed843201d45b7924e91cb166c0eb4435806210d2451c0b1016a3d3220bc04f082d228608d92b301e522262af866f0c9110d621a821d00f2485c133486fa43a03e2435c27d063e0a9a434c30b04150b8e33582e3231d1de6039843f0ef2050242ac07f02bd214617782a69067154c2b6482b89121354255482981a20a9a407c66b231d03b624d836081cf03b400c80e69017125415f480986da0f2a403c6830fc91ffe2e7861c835f15740d783be875b1ecc21e43a3874600741d647f986ce0e923fbd1850c6e0efa3fac5f1052d1fc624a83628fdf1e943e5856b0c4612a227fc51d09fd1fb624a82b885fb0cac17e47e783720aa23f0c49305711f7e0b285468fbb11ec2a747d98c860efc198804906d20e923eac49306c51f3e13e82a88f9b143c39c47c787360c523e2d1930e3d1f0e33882c68f83119c2a347bd80ca103a3d9c50f0f211eae33884cc8f4304a41b0479d872a45fa3ccc55d00491e5e2ae855b00491e4e24a833a8f1b0c6434c478b81be0aaa130c0d306c5088613082208f1303040a047858bde088a3aec27705fd1d6e037806d0f0101de3ae80770eb6421a3c0c5550b951dfe43486ab11451df606f83628ef7122c27e47798aea1c423bbc0510f0a48c450d9237001a04523bac04301051dce216843106ce11423b8c76107711dbe01780a507e601623b0c6f100b11d7e01b80828ebb01dc803475b85760ad486147578bb2113a3a4c2b301e1063e324818f004a)) (q (ReplayFast.packedGroup 6 0x20da5e9cbd30d6a1ac435b8caa97a7353435786ad17a535365f786b317a91bce93986ab0de535266a48d4b8d5e1ac43528bd69a93352435586b7195d35265f986a917a9351e6a387858d621e126a3cabb0d5629d2417cd470d5e20ba6a3caa30d6e29d26a1c4e515052fa63588be89a7f12740124d3b8bc61f4269cc37506ce0cc269ac39115f934c61bc83309a571ff43a787a50532189c2554d27836a0ca2692c669099134861a082c69a33199c2cf4ce18ea20a7245fc0c1117d2fee26e84e717f532b6012828d16f7127c32448078aaa201c513468796f61a1a654c48b0ef64624254475b8d4a26a2253c4a70eb5326623c877298eb18ac34c4c6d8c96260a5e6cbcd0d561adc6534bcd97be1aa45e64c5d8d561ac45bf4c3f8eba464c3ac4807900e172a602cc0517661a9c5d74c058d561ad46364bd197a22fc635586b718b92f465d386a917652d5e5d186ab18ad2c8e3558a668b9b155c2f585cc912f2c8c35a86b7112d2c8e59186a90d4e2f4a591cbf10d662f5a585cbc10d522eda43fc87f154a1aac53549d786fe45f24c5c98b0d56275a4c5c98b17a12bde23a8546936b0b3c8c7499385a229724c5c6a917d923661698a5c914b17c452e48a188f2151a44fc1610a9522765b686ab1669226e13785ec912f32b43558bd290df013c437489589c2138c60947b5818212bc3da813c91233264257488f8d6e22165d988838d4a2ec2440c6a517bd21fe35b86a914ed21ee4e5821290f3138427184d51809219e27084d5121d212e26e891c906f316c3528c5c905f1a94552482d8c9a1a623adcfd91fe614ec7fb44a78eb614d42a08993094e3f6a3adc75b21fe14dc828482989c6135454f482389c2138c54047bb94ea1e163528a768eb7129c7fa85371fad01d612680748e9709345ab473d86fa2bda39cc05113691c4605491de81f7095c07d4079806201e236ac05119511aee61f8c748d73193c591461b8b5a262a307c0b5114113fe24684fe8bdb174436a45db81561aea185c0a90d71099e18f88288227026c089423780d601bc6e2806d23ca36c2115c68b0d1a04c4010843102ce009a0a3c0d1161502562e985d110fe10b42158839003a0222045c7cd0ec21e14219806b00de01a4036887b0e72051c11b8fc31f363dd42f6808b106e176c4338769111621641858fb10d3e229a045c06900da01bc7cd87850116025404982150bae08ac44e8fa70eb6099c3f4874b0b5212e421e843b06fa11cc29a8fc08bdb051c11b887b00de01a47e1806900de174c0368f9b0ec2186c034806d00de3e6c2e98b4319c201ac7ba860f1f8e3f142c1870b041e059c39582f51eda3ec495d82bb0bd9186e8ba8f8c8c1f173c2e9806b00d201bc7ba806d1f36183c107830b02c220b211bc7610f9a21ec39c8785086601ac037873d046e20dc2ed88670e221da43dd888b10b2186c411850510722244217877b06ce0dcc15f88848c3701ac0348141018202fc442842d085612541b382b8846f051c036806900d61d843c2843310f61f3439e82370a0a3dc4092842c8a0b10b4215802306e61e8410842378b9e051c3b087cd10f61ce43c2806f00d201b411b8fa10a0a119c306843b1f4a1e44287875b0d36227a282c7610f0a10cc42581470ec21f3443d873d0f0a10cc282453d83d6186a282c06900da3e740358f710b9e1d84216842b0a0a008c010836706da07047cb8f991f0e0f5429e840900ca3e8c07185691eaa0ae446c453d90f2068c41742378ec21f3443d873d0f0a10cc119c20d004610aa0a3c7610f9a21ec441873904661e142198085006e021c099808b000201ac037806d110242b480f8f19028e40fc02b81758dae11c429e817484671e140458095012601bc034806d042a175c2e982370466227485690990eb61fa413385a90e9610f421d84b906fa11cc29a90aa91071d843e6887b0f0a10cc39e80851097007421548398d2e20d609483610c8e45b239ec7390f0a01bc03485d70ba622743ad87e90b5210ec2338547112e01bc03485d30bae22743ad87e90b5210ec29c884a8e731e14037806900da229441a85cf1136068c11187390e7a461c2d4843d08760de41c084671106151c44a82bf0926125441c488b80d601b43ae487b8f9a1d843c2806b00de01a4036851110f6229441a85cf1136068c11187390e7a461c2d484fb087a223c1bc83811016220a43dc87b1116346268ec04101093466035806f00da05a480f488b8ec21e143e68511109621ec445884780d201bc03581691ee920b603780691f623e9c7c08349108e20b2445c785110310cc43fc08510fb006c106487b8ec21f343c28511109610cc035806900da10ac2168023003a140c10680851ee1219e037806900da05cc2ba8579044610f42e5819f06f21544192485d84aa1dfa425c06b00de01a42eb85d3113a1d6c3f485a90bca10f427d8379070222444058884906b22942e98834908f068c433483980de222c896888e9063068c11147cd8d4e1ad443b47858f0a173c2ea884b10fd1e163c2887b0ba22274353889e8f0b01a40368839108e1f342e888a5106e1d6c0d187850fd51f36423806900da20c40d1887d04461f343ad48478ba6176443f4839908e20e2425c6b510b9211e03680690346088c39c850f0eb61ad4436484596c2204241cc6a710721764440482786f2) (q (ReplayFast.packedGroup 6 0x174c4e748398a0a20e253fc43d15420dec6198a7e95e309d433184228f3316bc557423386520efc1cf8798827b04f411988a117a1236613a8296831f297c14e413d8466362409e818f11b20c6c09483610c86191c8bb830f062a11144efc16302b5063e11988a1031d26be14283058cde0b220c7c68d1b1208cc6b9813d031e1934213841110fe35244c58699018226bc57886a913be126c33480ed231e0c1416786490aba15640128bcf073e371c19487e5033e33824efc6a9171235245858b110912197426b8add095609d43d187ad084617c44ef4af1935e352443f80c102962f5c6a48b0b162212244158ae90f5a178c13a86650be210944efc29b0aa2067c1df49af9a9221fc0a586ab0d6e302c0608c7f1622122426b89df1b21063e1c88477066219140c747b589362bc20c7c64d0722114419883290c8618dc020818e827b08cc09e87b511b3228407ac8d901ea267a46cc6ab0d6e26da3dac68d063604a46da413d846604f4450898a827b362411989af082204f446c8d951baa1ed40d188a1018210446558dc5053609d457486a915b91ed6450868d05ea288437487b522b5375635586b71baa068c45089ab8d6e1aac2aa80c11b221d4c28f857912f6171c1bf85dd1356302a6eac8a1145937162aa87530af2171c2ee851f12f60dfc6e286a913562e226e5c9b5053937165eb87550bc620ac0a58b0a9b2b2c4465548d991422f3209ec0c108221ac435286af17be155409e89ff034623642ee85c71b2a1f9246cc0c111b21d4c28f89b30c2a11e423b8c0a91b32364574413d8aaa1a94358867513fe068c09e8d958ea21a0c14e867b0ad904f614284110e1e1f943c081f71a9211e42a5816f02c604f408882b6964711e42a54af38c8e0ada541cab1150628fe2d78a26938311e430a49b38b76289a4d7c8a110fd26ae23b8614934709d41688296933309d416881a3052d150e21e8af30add0d361c080730f350c0e21e8af30c4108ce1198543069a0c0c4cbc9af0d562662181cdcb069a265c18189a28c33119c2ee86188d3f010404443038d5608cc2a18d890d1a220c4f68b93175210ac03981a30dd2008c00e8373011207041b08f9106061a7c7c449a3869a362411984a9132e150c6168c6f142e318c03981a31ace10ac011801d06e602240e08d251f223e2c62b84bd1f1d265e5918a9a895319d4441434d8466150c1a684a912bf270435589a28953372c6c482330a860d3441a8a3f12be10444b684a90d5626842aa81a30702337c21587c9004600741b3850f038241cc34d85c6895325b46b389c51376068c1c0842b19be008c00e837306ce1f440e08d2520e241cc2f189b3091212f4254496d93561aac4cb495f92da1aac4af4a3f8a861d6a4fcc6a512ed20d64bc86ab12e1150e18d8834869b372c6c4834d14e203040998411156a150c4f58073147e1aac4fc8bd8947f32ec4fcc3810f3527ae51f86ab13f1150e6c489eb187a150c6254b4b86e62d2a55ac6750de529c655a86ab14e10d366e5834c944329143548a2a869b36246e28a210d560d342088dd5018204cc6ec80731b2a1e6c1bd8ddb979a30cc5c54dd98d562e642a1c1a31ae636243468d7d0dd210ac011801d06e603ac0e083611fca0c0c34f8fdc887710ec2a1814294430d342088d891b8a375406081331ae628840398d950f360dec60a8bcd186711ec2a34a219ace313c62181a30856008c00e83731a4a03ac0e08c331fbe3f9425e8fe28f6b1aa44f9434d9b1237142088dd513d60304099834d0d5627d41c086ab1ae6362434689fd0dd210ac00e837306ce03ac1b08ff106061a7c7f4434d9ae636244f580c10266359c3468a4514661ba41c089ff085600741b9836701d60d846928fef1fe204441818a21097a3fa41a687b48f37030421e87950f361e9c2f484ad0f12121c088836093d7284435589ea9bab1ac43528dd3174201cc5ef8d9583460e046ca4dd38d4a49726e7c4d909c631ea6e2cdc51b9734e42154dc78aae17ac2e34dc59b121a340998d670822351c43f86e91b7e15546e18381139e01cc21e87950f221a0c287856b0b8e177439a808708f610ac1d183751f6a3eec68c85810d362ac24e7c9cf0d56271a6e1ca8f0d5629926dfca6d0d562ab26ddc073087936e623d86149b6b0d846d8c6310d3136be2f8829a950f2a3c3548a8695432ab43548aa0846736241194dad804608326d5ca5f0535369e6c2875b8d621d6a6d0c7d10fa617c42f18da105353696137823e848708fc12180410105368631384ac9b37178c2574d998cae2f026caccdf15e610f26c4cd4d08560dcc6c44d918d56264c5874d8d86ea158a29fc6b70d5226a45d080c1070212bc29f84389b1304b41b04d85938a1aac4d34d7f8f8210e26becb9f0d56313a6bdc1f50ebe091a6bbc367085535ce251812f06c1229606088a49adb329426a8c809ad30e048bd4d6786da10aa6a6c3191a9935965e5912d17810c4e18981670529358635b86a910ed1e36346878c927b05c449e4d5d84de18626adc0cb0049355e341897a917305c445c42c5857e0d8c1b382c498e7145c6394c1d8b6e16e460e4d5586ce0afa589c2d31625354e05b80e29a9f05842a44d4d8d1a1a643258cab91423522447c88f0d561a945e4488f97961ac46504883911e1aac441488f97661ac46374837911e) (ReplayFast.packedGroup 6 0x247648e890c95af2b5c4884505a2da0c44282835e864b06e41924af9893a1922571d18709f12b5e26b892c923b136c48e41bf81b606fc15542f185e2463a568c63b231d2b161bd917c9583173c5bc4aa78b9e0ca2550c48b22692a5e00d802307492a5601e81ee951f06ec1944a8985ae2b5a535c4e309ca2442527ca6b05aa293a543c55d03560c5253ecb0d09c22bba53dca87174d208e4118a811546138454c482394fa208c2738a7a94fb29f42728a92950f139c5c14a7f95f2139457648e7928a244c270892691a3239c46888d305aa2372525ca9914ce0b545254a23944629fa43cca8910f22fec5434a8b85160a52544ca8f15162a22547cc5118b6137c5fe4a8b89b213946014a838792168a473ca8311ce2422544cc0909ae31f2543cc5509b62ffa487c4dd09ce243a542c91109be24b2145c28b051a0092473c2d705a2239a541c2d305ae238a53fcb0d05a22f5253cc1bb064928fe3268ac094771934346828b0aba1922519c31b0c9a1a3434c85cf112d28a633781d30ab21682511c2d305ae2b7250ec3c90b490c460b583109423175469a4409a48210221bac3750661283650685b70b7a303a506ccb70b76306a500c0d306191e362e9878c858b1a345004095812a0b145064a0f8a2a31ca506c43106e63552162c095092a0b146aa842a858b0b1412a85d1012a193c3468699101611042fe87348a7f0e6c15f42c5858a352429f85469417147428a8c7c940f08348b64a03a30e3592500c2850d7126ee28e8c7a936f1d44341829b136e15ba3f5c7eb0fd217a42d489ba93f344ec34049f7892a0afc3f889f386ce011c1d349eb8aba06ac1df49d98b9e2bf24e7cba100e627fa4e4c2d113b1063e0c7897a858b32ac04a849506c210ac011801d058926ee039843d028226de1bc80bf0571265e05f87f08f4f125421dc049008a0ae207ac5cf1a7102564db843b132e03d404a868d0ba21e9c5e849b7887617446a649ab8b9e18524cfc5cf1a7210ba4cbc0f5110525e614282b692e725cc310497589120dfc5138973958a1f423c8c48b091231da1a6c0c115c503d604a80f50ba210b20a9c9671af903d604a868d0f22192c07a853f0f1a054a07ac7910c960d3407a88358d1a2d423c8c0950f22352429f88350a9525b64fc897892bf2ccc6d3483999821aac5ee483588621dcc00e817b010120ae02483a88feb0194206434d8f220d3404a868d0de6262c3d3c1530a7f11e4216415382a610b229cc13908790d3604a87a708761e4429f80c1012a1a3420885390d561aa43fa834d19551fd65e68d4913e6068c6e2829b1b9609d43358adc8a7310ec3c8853f012a1a34208853908f211dc5e6882b1b2a068c6ea897506fe2e4229cc13308221fd42188023004200740e080eb0a72054e0a9854a8a7303045e6882b03463f947f0853917ae2c444d5482b93fe1adc51647f58a8e35223d3cd3908611e4604a8d4d0859054e374843102a6326229fc0950d1a10ec6a68d47069a21fa21dc09508590e66315862f0b3d0d362188c9908f2152c3748153803a054a09ec6b113da2ea45d58ad7034616b413a82d30fe902561a6809518d21aac5d64095827a174c2e88839069a265c04a813d069a10441cc85550876068c29f80730a860df43c8479b89863d9a3c8cbd1186630043558b828a7f174461686ab172510ee2e98a170d5627b21ccc5cf18c61aac5d44095827a174c2e88839069a173c04a841113922a1454b897315362a5403985550d522a4c61983a314f60df421e8fbb0f221a6c1cc434d827a17442e98411107210ec4af85d114e214fc3cd834d18961aac5cd479b8ba2173c61e8cbb00e61aa43cd8ca306f630cc607453f8ba627aa21dc13d0ba6174441c8411106a1e9c4b6843b03460e0466f89750fa216a42f1843908ce14fc35586a90a8e267a29fc4670ba2151c29f89b6887704f42e985d11072173c21d89bb0d562682257ca23095d10ee4b688350f4e04f42e7841100e61e6c1bd843b0d56376a21dc13d106a1e9c4b6841100e61e6c1bd80c10b9e30544e78cc11866052c6538c8310561ea43d685750bd210ea4e7c96d082204f441a87a700e61e6c1bd85cf182a1abc6198ca692db04f42e985d1107225b441a87a7027a17442e789cf13ee068c4ba837f0d521aac2e88b8118662e5a4fbc6ab1731273e2e885cf1886068c4ba837f17f230cc61c86b7174125d60608da112f5259e3588ba08f83366c3e847a7827a174c2e88839106a1e9c3e086a50d56174c12a89fc8f8304f441a85d30ba220e43d389ff0ba61ac412a8a448f4f17446b384110f4e259c1c084110f821aac35485550ba627dc4f98dc718661f944f4868315a11f062e98a3b13fe174c20886b7145a30cc50387c10e79259e2e885d3141e28446e387e50d521a0c5058c33147e28023d3c5d10b9e174c5068a3312ce28bc0608dc70fca1e9c35286a9146228a46198a0306f645f42568a1d090e349241ac13d0ba6174441c8835082204f42e985cf0ba220e44e789751b7e2a841c0855500e610f43c8850f0b8e17742e88d671a8e2cec68c497594f225d441a838100e610f443f87950f2230cc341850f1506371c3558a6e94f325d42e88a8f1516371c3f28683150e30cc51f8a7892eb17442e78a89155a2a9c4ba8dc700e61fa42d48a7e954317446e149cf827a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d48bc83790fb219347068691024a380405f804706d20e94011855b051e0efc324819f153632a433685fc9bfb2b9c59f8b9f148627f254dca9b053a1d542f1888f1106350e24584ac95372a6c6a18aba99531a94102c6ab1bfa220a092c5cf06f2049405f8047074a156c1df819f040904962e78d49161a1874515837902fe055c08881251c3e1bcc44786a50d56220c6548419173d2c366a491791bfe2744505ca0b0b9e0b9470e83a50ab62c3461f4125824a055a70ec17f007a011c0824dff93a235248bc8e1d03ce079461f8a0b941637ae0bd8dfe987f05fc086495782ae04446f586a511e6255c4678c3f11bd238619588e09c3b35242e7864d16f20efc31e86450c6e157439281d7007a011c0f88e1d05e5387e379888f110632a420c81529c3b05fc08346ed8b9e2de42ac81d31c2a06ec3764e1ba1ae433c84f8fad1e3e434c841845b07ce161404d82510d8138660b4833e9c2b19bc2d24a7f8c9a173c41a4a7d94fe29f2647c6450c6e0b22505c04701d1145e5058517191d384631e869895db2bb45f94e0d82fe1a640ad868b02ce37ea57cc67115f136266808d889c13084c1224e0581a638060bf8dff8a9205a40ab4dfd971e135c5df4369808e05341d28369067d087e0fe821e99df33bc26c84e5170903b629480ec840b351c448888284071a94358890a83f7081410181fa9bf710b40134df98766322a6fbc5f1100a1a026fac5cf077d0c3e0b4816b061d37be3458dee9be737cc84d8fa9043641aa6f9cdf3042e08747cf4df39f1e08648334def9bb22c7e24d8b1e9507338454140f581ea10aa6f6c1fd05f1080e8e1924d0432080a6f5c8f112aa23744668c3f83fa30fa6f4c36700492dfe05880f295d7008c0b384138826009a53fca7f09ce2baa577cde914892bb65bf83271651049e251812719312bae5758aed09c62bba6cac66f1bb2192263bcd9518ed01de5948cd1189e328420c8076950b2d040fe8bec921f243c5424de999a207f45bf4de587be0fe478d4b7b8ce22dea6f1c3bf0c8a0a926f0c3bf0c8a156c2ae82ab1bbb03240124ddb85020a0c0124dd9850e3762515c043250d13865028a2b09c228526ecc2890049243648684e3122131de59f833315cd145e28b8c769bab037c1564d559aaa24226e5c671093e0a243244dc5a262009406583629b8712741e54c9f82d6327c2984dbf81a20ab25c4c90b12ba0b5c46f4ac386560cbc5614a7d94fa2bea53dca7b171e2ec42708bd494f729ec27284e3171124d61a28347208924ae19388f2923b24ac49a851d1259219e433891c9b6b24ec6d5c5131265001e02980069b37011c1d280e904fa1b1a6cac32f06562b3a05cc0b90176192232fc6530cbd364629684d29b1319546434d659252245426b89329aab23e426c88fa9a9b2e4426f8bc09a772c444c14d359a6a1ad4355895a9a6b241c353890a997732ec4934d2588f205ec2a74a89951219d41698a4a9a3301940834cef9706137c5d14ce18cda168266fc9330d5623ea65dc91309ae24c265bc3c108192c262aa8b0897d31ab45f4412381de05ec07781230a9132ae31c82be9947344c1b1471d8e3a44d264cc42b067d32463558aba98fb05fc2a74c7b86ca0f32639c5550b8d31a60f9899103d9318e2d78cc698b744c41b14c5384ea2ff2628c065021d312e55282a493f71ac435689fa976b122c2448bb497ef0e045fb4c43870235f261ec9fd0d56291261ccc2306231aac5c742e785ce2752091c31b02460c4232fc65d0cbe2c02619c5d108f230b63b9844c95ef2bdc0b28acc97ef0dfc5fb4c158cca30544cc4c1b97621ad46354b2d965a44d2607c4dd18a526de4db82969817068c6d5897a9813171c59684fa9807125c50e4bcf8cda19245e6c55f19dd017e2e8838f00bd159e32c8566976f15840e885a4961719b46794ae38d061d4414e8297017e189460182b8954b06a40db8024946719bc0e9855f07861692516c67105ca0b22077c0ef1a91280e2e884508acf09d416984231596159c3fd82970ad21a02133c2eb04cd1ee626c892c8f431f2c3d28a53181e12aa38ecbcf12f51a16571874c8a0b121c41341979a76337a077ca33179a052c3d0871d032e14144c58b3301de106458880ef0f721a14355848d176d26de52f897a8d0b155443f80ef0f721aac5db8add0a3a1a123dcca2d17ad1e863d086ab232e065c4a347a1832e465c47f41978d521adc3d0871d0a0a2f2c5d0898b13fe10646058a7703461ee40cb82cf18111ee635486b713fe29dc0d1898b0aaa2c2c6b287b9136e2c4457447a18d6e1aa438e8bd10f422a945e58ba114ee262c4ff8381083215540d1856f0296280c3e446cf8d9e1f22552c6b70d52302a3d0c5050e3b0c6c34687a1112d1a16342871c945b32445168555161e31fc55281a304ea123433282411345305613a824080fb01f40af49b784ea1a1424389b68d0b09d43328684981f02fc0cf82aa9817465c4854c098e461f541bc80bf031d300e1bc856e9257145428b892a8f43174437445058f42191c28247a182520c6c18887a08a0b04a418d8504980317bc3e94bfd83462b7a5a5cb4b08612fee2568d3b0c4120ce2d788328873106421c4bf9834623625e7d1870f912e6e1c08ce5172f34ec2b84b51870225ca599cb970d5630e2586c1e7077d2bf633084891595) (ReplayFast.packedGroup 6 0x3a643528e89040a3a6427184e5128e245472f895a9d33192c74ac95d1d171aac4844e89840a193c494864b0c9e1a944934d91a38e15aa652c6ad175d13be22383a289d713ac35784ee955719343258651155603044dc420598da39941028a4b82fa1f72102ce65112a08120cec19d14962bec1688bb0912b05f445945738d6233ba102c5730d4a192c32782048ae7192c3278c8b0ae6315a411c17d1b211386328864b0c9e208c32684e10346318444a8ca49cff0b940854e7d9cd222ca73cc64d0c9e3aec6818ecd1ceb00f43644e718c9a193c3644e6f8a5a151a635c64d0c96193c6308c6b0b722ffa735c9450d522572734c62b0c6205942664e658c963522731c6ab1915397e23d87df0fb936d626084bf1da5247648e8db5128d302620c8c088a03193c89f437386e614042184e5d82d20cea72bcf1507ca41d2375c01b0dd5394e01f80889c9f06d42eb83be882b10540124a8b8046006c18d8a8a9bc337841604e4b8926391e33884ce9c8b193c721c68b0d31390601b80849c7b104c1b380269c73124c3d546cf891615541c0856b08321b3a71ac7d51c63011c15f4e2d866609e417c44f7891a13da194c5d506512c162218b049c570b7c3834e2788f2112a711c2b11c35388634a81589c3f43042c2907e9c3b1a944854e1b84ae072a6d4c66d176e32a40124b3997ce2ce41998ae08137026c02c4d1f83a607b268dc37d0ad504d609a8da90276346a09ac139026a347a706ce0d027204d47be4e0d9ee604ec80c4e019eca3f4c09b8fd89bff3f4409b8fd49bfb007c071495b8d5a256a6f5c0b501e5378693882629b7f184c2404d9182d61522360c5850d8135962008c849ab701cc4664d278032349a17dc27905f50c0612883009a4f00841d345258a4a03c2692c24904d522ce296854881d300e4074477786da0f422dfc5830e161cbc28585be802b1ddc1dc800f002a1b0a36ac8fb02e222ca180c6d506012b5634b861c9493349456a82d71491349616a82d314c933f60608a5c99c301240e0436b85d60daa65dcddb004a03141534ca98abe0f1c2d24c8f88f6103a1b5c5cf037227ac8a783bf05520dac02380c5004930fe06f886a9823191c31d84cc9637231c27188c2955f44c415f435da31613e201acb1b17ca0b44557401786ba00d400b4bc7809a2f1a5bfc4bf16fd301e2218083003a10a2210c09b182106860d084208007000c0794bc384ee108a5c6c27308452cae04182468eaf01fc3ab4b0d863e36fa585c5d71a4d1f1e2ea87c680f3027c03c41af8bae06ba08ec24b02392b4e2608cfc9513013c903441780d6105a543c479085529fe13781b103e929f6023917901c929e601c806694b30c740d882a494870cc44f583869467030438f4a0b863a1a624f4c5fd0c2906fe14482870ab228cc1c38a791bb101de2e78077063e06e41df8645037e378203bc0771a4a352249ac6bb17851fe61e584ce8b3319bc89b44159bb22dea1cfc41515d20b4c53b40bd8c7218ec05e414d8b9e0e7c54740778b9e27ac3268077064206d41378329077e091c31e86450c6e156c0218dc50e4901de2e789eb00ee054407a8dc4824b19bc0e98a1c82372ca45f982d1157503d62ad838d066101de08d82cf0b9e27ac32687d9024a27645bc85590dda45e40dd87f91a9220d4108828f11a20d0c0138cf316161a6407a82cf0686282c30b8599126a05341028076926b23440bf834312ae24d44f44a0b859e2964468495794fa351a092c1251a92290c2e791a10b9e02144ab9179141524d649a90b7069e413253dc6711b21291e3528b889487173c53d91a093d31bcc6fe888e829b0674272814d05ae0b54523414d970e2cac5c08b8d15a6290c4f440f58b9e03d40bf87d9067e05340844a7d8d4a1ac41698ae894f7173c6a4811b11a2049441682cf14b3079c61f4075813e01d2527ca23149d27464118a7b05a229f2416c329077e156c1d2441585aa0b5c52c419d9512292a092c5cf151e010c0238deb1a91046e2e789eb0236054409289d9071a3712092c1250b9e46820a8c5cf07422a3a092c11b0b9e04944ec8b790ab20e340ec819d1a92105450e863906c605442a78611150510563ea8ce102a21052107c167058506762e7812516f2079c0f282071059049653f820f024a27442ae81ab039e0a1c0ce49d18b9e04944ab811b07420e346ad85cf024a255c6a489d11bd5267e5f3855717d9255e194833103b207946474149858607641df81278c8a18dc16341258236173c09283310c860afa092c1250376046c0d5838d1ab604946a481bb010a37aa092c11b0b9e0ca41df83a113a215740eb81251c0a3522092c2f300ce07c208dc5cf024a27648d085cf024a0cc431b8645065207640f282c9161a173c09283310ab6276408d83cb16ea2a6a08dc5cf024a0cc431e864d14fe2a1c54789d90652067c2ad8699161a02140f281d903ce084408d80e9024e267c1e58e1a82370d0c09989570292432478f90d7213e3eb48628fe7204a026c01483f300b20bdc059811b23ba1b4a586c5cf024a0ca40f281e7187e3522092c5cf161a185c09286ed0bf92a6e65d86a51ac915ce27284d9180d04962e78b0d0c3a185c53f80f522f21f64326812506ae0d0c179802703e607d40c58573051e17f41b4c5990c9104966a485cf161a1874515861714fe)) (q (ReplayFast.packedGroup 6 0x3c2c7ad825b01323d3c0b081651e9a3d9c2328459005a3d440ec867f014a3d5a22cc1651ece11940b088a304b6013c74780a51eae077c7b48f590e92458c36b805d02db0fec7b24099800e3da2047c16702d63d347b3806b011e11940f081e31ed23d5c7ac824f0c0602a41a788c9240609aa047c16b1ece11940b38f4d1e16028c0478416800f05b47ad845f1e16028c0038f51005a0b2c02b8f4d0da205a48fb8f67076e03e2003c0991ed63c2c0518f5b08b23d7c1f3800714323d9c368816923ee0cde20f8f4c82db02647b58f0b01463d6c7ab824d069205b4157921924060cdc13542c182d23d9a0b6cf0b1eb60d2412680a30d7e3d446f080c3842a085c5a18f5481333c2c0518f5b011e05b47a681691ece1a8404c8f570c06030c18582af0e8a1afc51282c11ea1026678580a302da3d340b4808f1eb6026422fc2b308bd02667ad8f670d42028c90c8099067a0d1c22fc1df1eb1030e051834901860cf222cc6bf055e3c2c051816f1eb6166c0ec81db1eae3d6408292190692240c90184b505ba16c43a5400781460f9c2618461000e09340ec8f5682db023c785806b02da3d7c2c0846312d105b60b7811102da01ac0478f0b1a2e345422c8023031613147a883d10b3a46b40ca845f06e63d8222cc0b51eb6023c785867f08b2117c7b18f610d8a3d4401682cb00ae0acc36c8f592406077c7ab83490dcb180c13546c586da3c2c68b8d150d7e0abc4e98f5d0092452c2008de91bb216545bd83c88d7f05bc7ad81d903b63d5c7ac810506920acc471467f816a01ac544894f056600b43cd408f9e16023c12d824f1eb63d5c0b3816b1e96228c7b381d91ea200b402b86d123ee11ce1db8d2e882f105c1dbc4bf1ec90ed61da859b08e63d7a1dac4bb00460f441db8f5e84cb166c1e8420b85663d2a0c1c8691e96060c37f84b501ee058c7ad8f6903c607847ac8f5705660d140e6c6c51ec9060e07b81631eb6058445186bf0566078c7ac40f79eca03dc7a9820b1eaa09440c4816502c605847a58f671eb63d3425f82bb15fe1e7a07bcf531ed2345c68a8f6b0b06073401e8f6504ca040c0328f4b1eb20ad40c186e507ea0f8c3958f631ebe458c8a58c8506ca19b454184bb0c86191407b80af19e5060e7b481cd1eca09940818f590cfe3d4c7a582b500ca00f47b5858303063d440c2870b0e5e142c56985c11ebe15941b283a90faa0f22132cf65007a3da4033835708063d8c1da8f5e83073d947b48f531ed6160c12c81e703d23d5c7ac8603030507367b48f531ed6160c12c8f5d0e763d941f7826503ce07a47ab8f59030719fc2e187db23b6388c08a81cd03063d6a39dcf5d1ed23d4c2c186031eae07ac0f38f591ea23b24385872f0a163d942dfc3ef0cfe1702132cf511d9216fa105c1631eb6095c0b281611e963d9c15d88a30d7e1bfc04c92031436326c7a881e9031a3d640f38f57068a072c19c857f05ea17ec10585ff042a099235fc73b1ec907360548f4f011e072c08a81851ea207a47ac82b1001b058c7ad400b809e0aec00592370d7e28dc00881cc8017002c0068b5c8f3f07348e28b4c8f373d640ed8f508de31cac8b180f901e60aec45181671eb51b9612c870b03963d4415a81e91eb114d612685f487730f9c1dc86f1143111ce0b5879a877b00440e243b789823d921dacb3908aa014c1db800f08e60ef41da816502c63d9c7ad853519d23d5c0f586e51eb21c0433f850709e10ef659c84550f060ef21dbcb3908aa11cc1db878389823d2a239cb3908aa1e0c91891630f3e1b947ab88ad08e51b960f5816502c63d647b38f5b02c23d2c45182b30dc911ce056860b08e522b629a886982ca3d9a394c58502291b0e2fb842b0046084c3c6820c861305847a7422d888235da0c1c6030b0600340b58f6708ca092c02886c3115a46c40c181891ea208547aa822d10d2082c1848a068003160c76d8001001a1ca2117c22f1e952ce61ee8f6494d71f1412f490d82d6151a473c8e7121a29ac273891e966b018c2074b1d854a466c02280e495932ce45bb83271639131e59c832f06562b22262c4c5098e0652495c8e11256242a470c8e111d12bb663b8aec95bb2b741998b3486270c641894b1b9762269c0608a7491ef2c6c46644f7974a2e4c27b8ba291af246446b82d711ed3bd626080f89de311542a083dd08e53bbe02483aa9dd700fc0754ee9808e03aa13dc64d0c9e006c13d4edb84b2016a71fc4c1097a367a714ce290b06161476d4e299c7e16047144e71808639c2600cc0107be0fe467d4ee786ce0ea2009c013076d3b8e0be854c9dbf05f42a448e191c2238a45fc8bf11bd2b1e195832f158d2d7e49a88b096072d7c581832717813b7608b918c922b245435588f4954b2a941544ed98bba119c4d54e0182fe1f72255c48909b212aa4edc9db1c013b560dc8ac09d9f18ec322859e9d9712345784d0f8c76343a764cf510ad23d72119c5d504653b0e0118021051d3af62ea833088df074c13781ed03de0b94384823d08de084a75dc5d30dd13ad6063810a993b0e6c64e87c69d63059c8b64eaf8d5a2ef2750c3810c4130066868ea11de508961128c010add044e94581129d5b05fc6d34ea98d5a29ca752c5290a8d3a8e349861c9d430f8476b4e9b82c61f0a74cc6a517813a2605880f692b7189414b4205840a) (q (ReplayFast.packedGroup 6 0x3d2c7b280011ec611540038f53098200147a780f702c2058c7858f4d1eb6029c0ff400580023d8c055854100221c0490d84b90e3602847784001802a3d5c0008f0b03d60012008c0071ea63bd41608010800b3d2c7b280011e16060c7ac8005002a3d5c7b480071ea60ad408481e71ea206140e48ad3012e3d7c00e924a800b00547ab80011e16060c7a780071ea6345c68a872b0e5e458c25992bb0f0e023c7a581eb1eb2001437b82b51ece3d3407880f902ce02bc25d84c31eb60b0c7af8257068e0ce41e79141067a0b6417a802306de1a84148828f0b223daa048c1eb1eb1023e7b480011e16001c7a983d3080a101c7b28f5f1eba16143c18770802b3da40008f0b03063d3c0038f53049602a404883d3080a101c7b28f5f1eba16141ad8015011e1cbc3c38783077502460008f0b03063d3c0548f69000e3d4c04c84850a66024406180fb1eb60d240bb871b0c0a04547ac81e91ea23d2c15d8cf8822b0ac471185b105b903ee0b581830a91030e0c18f4f0152001c7a9872b08e205dc7b283491eb605ac7a58f67097e1bc204bc57f0b0a025a04cc5ff0121025e8a38f5e8123001c7a980011e163da40488f51030a060c7a780a9049601447b28f4b012e1d141858f5b02ce05ac7a68f6700d612fc91b86f1011e117408a8f5f1ec215fc4044097800e3d4c125921b146e071408a82bb0afe16147ad8f5f02ce0f3c45184bb01e502460c18f4f0152001c7a9824b03d23d641a7826b0e8a1d1c90d847102ee00140c98f66800b05ac12e8f5a80033da40038f530002028c7a7816102c63d2c7a68f5b05760c2407d86ff22c6001450d86d7066e15fc70d400f8c221212000c00f000e3d4c0008f5f0b0a0f9c00a82571eb60b04019c963143100060008f6100de003c7b280071ea601747b383fb14321b4451291f70e723d6c0b38f4b097e228c0794001800e3d4c007809107a610047ae8a19005e1b4436986d9006611b425b80011ed6025c128824b1eaa3d5c04c8718812f001c7a980511d1e01ac7a68167012d000612c800081330f142bf84011eba3d941e98d67188e10cc23a8a110132063476485c11b9e0e0a04cc4f304260bd40968f4d024202d47a5409186da001c7a9805d1a2e3454404825322d215fc0488f5d005e0fcc02c86d123b6305c7aa8c47137a126c096887a812311046b3400f812201747b3846108ba3d7c7b0836d001e0f4c1f98f5d088211fc5438480801f024402e8f6708c23d7c00786d1143101760038f5302d6017204bc22f1eb5023e04b80071ea6161423081cb1ece05ac7a5801185763d6a007d1db23ee025c0038f53001e15fc08a81cb00223d2c15d8f5b02d611cc7b3400fa3ee02440038f53001e01767ad8b731e95003e0b3816b1e96228c7b38d2f08ba12ec3bb8f60800f093c8fb80071eae07840ef8f691e16030c7ac825b00ba3d6c7b386d708e2003c7a780a3068e064c0bb400f84160c22003c00701520294006cf4f03063c2a003cf4b001a3d640f180c31eb60934785805d0db2480c7b4825b1ece2894026809903b63d44127803323ee023c0038f6b1e9e058400788a304c6337410b8f5f22663d52061c24f23ee02640b382c11e96228c7af808f01e63dac1da88e4801f05840b183091e963d344518f5b065a0c9c079806b0242146c91b400d801e0d3c1a2800d1e9d003e12791f7001e1d143a38a2508e20174785818303ba3d3c7a88177039a3d7c061816c839b0b047ad825d039a3d9a12ec1691e96228c3a441cd83063d3c0c9c5371ec905b60c1825d0132345c68a81cd03ba075c8978023047a0f2c1e8914700ca100c26287e1094e230a007c2cf04ba02640c9800f1ebe07d40c588e51ed205b47b5400f83263c2c02e8a25009a093c8fb809905823d6c126826d19da3da42bf825b1ece118491b800f077109b6167825d03e9064e12791f70132060c0ee8f4f1ed23d440b68f6b04da3d540c991331ebe0b047ad8119042a0832160c16702d63d2c4518cdd1ecd093e04c86d10e2e1d043ed805d1e16060c0f181e103ba3d3c7ac8f571ea20d3c05481770a66093c8978f5504db092410b8710849f3da40f08f5703c63d640c18f4f069e02a40ee857f03a2093c1368d25042a08347aa424f8bfe182c7b18485080e3d947ae8ec90b7d05b612786e480bb3da40b68f5703b23d44016833700ba0f9c7af81cd9e96166c0478f6a82db02940b68a188133074c1608f0b039a07647ab8f69014a0264368876f14323d741fc83e705963d8a04cc2c11ed20abc8fb8459061202620e6c2c11e16074c1578f51005a3da419b86d123ee11640e6433780ae017405383f307ce3d8c7ae82cba2963d7a0e6cf5b05823d441658f571ed2077c7ac8f0b005a0abc8fb83091e9e0d1c66186d709660732184c161066d0b2e1608f0b005a0abc05280570da247dc22c8f691e960b2c00383091e9911660b38337866e3d2a160c2af0306078c0f08f4b02123d640c18f4f1eae0d3c7b4845909760b0407c44599eb2060c7a78f57069e11647a681691ece0edc47d445983063d3c1a7841f05831bfc25a81cc84b705ac0b280999e96001c7a7408f8132058c0478f4e81333d6c12d8099030607840f18f4f1ed23d5c7ac83490c0602a4159826b0e8a1d0490d876d083e0cf47a686a10581026622c806b1e9a058404c8f4e88b3) (ReplayFast.packedGroup 6 0x392a302c14b1106005c29685490a8e179c190831d06321a543488665112a039c6a7816309a230448af88eb0296181432d811711aa19fc3388af9059a074c1e5467f91a20bcc7e746658a8e052c5e484e50c0a2e1a32dc9a709ca26521aec35d05f5005e44a80168bf745643528b4088c71aac23142f795d21a94573423992de0b5c4c34231957a296c169915882ef45e47744017802e02c64598e6f02ca199200bc52d063a0c84073865b0cfe179c25d83190d2a1a446a785470a92058c35f806b016240244f1804f016a37ac6038231047210748b190e9214a41bc86d8187002d02c634886950632196c6a78547064215240b1831d0bce19fc35f915f18221344073808f055e19c41668af90bf602c48918ff702723f246038231222e42bc2e281768163179c25d83210d423fe480b813901623a247e686f9180e08c48ee911b21620bdc5a746bfa2be3044268902f20521a8404790330ce20b3457c85fb8b360f2c23d85fa8cb719fc2f38321063a0c6434886bf0a5a353c2a481631822457c49d88f3022e40a449587c30d720b3c32d89288d8b0f4c02c46bf863a237a33fc3210296369a332c493229a0afa32dc8bf11da464230dc927117a030446e45e781da179a302c47b1305179e0a58d4885ff1d9417f45e1864e0bea2edc6a911fd175e29488a08b8f078c16645c194922a345cf82d115e9132e26589408b7f250c4838171117516568a58b7481db03b42948d4e8b2718ec31986410c8e21ea2c8c337067d163e32f86651651162e28b8ca081af031c06b802488af196c22b4541814a2862131c62f04c503ce2ec80f283f747640fd409b8ba2389a014c029013514fe3368ca88a4b19d4292414f829e09b229dc4931c6910d68bc8d9a813f027c21a45278d162c7a292c6531b11011602291988a47040453c43bda43628dc1de8742888b010c1b38445074d146e28184308a1318e468542638c6e191431e82628a0f03740658bcc89e3175423a83910895132e45c8904898b174c28044b981de176441a44b5881e1b84206447188e2275a087c0d3021d12ce1db82be894f1bb44ec44738c9e1a62238c9e50f5111b61bc89d888d3154c2d7858888cb0e8c1d480430899118e65081171389117e22f8a73156e0b5452a445f88be2b9416b8b2488bf0b441698bee873f0e7c66385eb19990e7e2f085e71989046e1cf811a88b3332c66985df19a1115e2ab85eb0b1511565d980c11351105e123823d0632084a1ddc86715ae247a1dcc4950a521cfc1b384ca876f45342a3430184ee0a6a0c4c18906010ed656882a48707106459685c686d3124c3ea82bf008e0e9c1b284ce86b709e43f9434783461f2c3a7833d92b615b219cc64505120a1c1c38b6886530e4419443379cba04c2197c73107910cb600d801f01c908ce00f8023152e08cc1d4430981822242170c15b007e056216ec04d04963a3a16cc38117f50b2e05d8d3e84bb0b9412e42c185d60ad606c82b186c6191c24b849915490a3e2e489f105f106561e086710926193c1cb84031bb2071c75a8c19032a0092136c03f0105098e39883cc84bb19b40e982c90586191c0b584cc84b72b0c56c4257949e095a128c517195d00ce0198c2104a216ec2da8cb084a330841288cbc84af288c55142518aca3084631424f85d62c32117c5d10d31086624984970249085e52189eb0f2e0e1c547420b850a34820ffc3810ad507361ce82b8839709f417080d50551072613e82e10f85071619081588077011401d810a83270efc34b8706831b09f41708c1883070c740d88e2a82ef248c46d405d80ba3eac7c982171f4505b60b68945124e1354498416d82da1ee448f416d89c6212a090c6390c8e0b1a08ac64d16c903ee1d9858e81f3174c2ec848081ef124c29f40f38d1603c63288a0a81870bac53f40af8c721e72053c31f0f1502860fe8e2c813313646b4409782221d72049c26f0c2d02462eb81b516f1023e470892b065e0ccc475405d80ba427410d906c80bb087410c906880b7184413840339312186c6068c1e802b00cc079401186c210c2006c2130e6e0832005c5950b3a1922003c59306d1001639b8b43056d00060038f5300023d8c006801100b63c2c0c18f4f000a3d9c0b581691e963d6c7a688a304ae0aec0358a8908d20052002cf4b00023d8c22b801107a600340028f5f000e3d4c02e81671eb6095c15d800b0afe0f3c40484bb1ec201bc437405d80b63c2c0038f5300ba092c7ab8091000e3d4c00883d300b63c2c02e824b1eae079c7a881851e9a00047b181831e9e14ec22b80051ebe0ad437b86ff0e02286c28481c90afe0f3c40484bb1ec213d4291405d9e9a00047b18457001a105a02dc01100023d8c1fb8f64802300047b1800d0022115c7b3805b00ba3c2a02dcf65000e3d4c0008f630022115c7b3816b1eb63d2c15d81651e9e05a4451800d0a82005602d8524802300047b180151e9e00447ad816702d63d2c4518f670a763d9425f80f30e0212e428385db0d5a13c2008c01100163d2a02dc349068e02447ab400b800e3d4c0008f63001a002c12b8526801700047b1800d000e3d4c03580931e9a059c0b48f4b1eb63d9c1db800a802b00047b1800d0022001c7a980f702c2058c7858f4d1eb601ac12b805a801b029c055800c802315fc0038f531ed2160c2fe8f6a800b)))) (q (q (ReplayFast.packedGroup 6 0x3af2457c559115e0d9450e47f9893e1fe210bc697042d15462a88d3093771bdc19d45f98bf228a24bec1b91c550ce635683388f6b1cfc6b387b486730ce44be496f837606ac01248d5a262248a253c55b0aba158219cc8d50b9e352c25388c5067225bc4cac47b0b9e27a24b7c66f1582074c0f282c88df71ac44e7875a894f23546a584a70b9e03d44b78559024a124c18044a78cea235403b85cf076e352c46a867500ee25bc33789d90ab2074c253838b0df6287248ec17d02091bee56085cf123a187459089d90092156432686fb1bde1dcc302491d8ab2173c23c87d90df60f1c53d4421923a10824c4c4e309b230ba210cfc91e8a404c210902e927f0e5450047f98ce21fe245bc8b702e224fa37dc5cf16d21bec1df496f8d4a1ac44b746a18ab61a824b7cbe70b6a2e42490c91f0ba22484302496984de174c8d047db8d1a1f6a46ac8d511031ac444047f588f61fd437087bc91ab1ac42d688d50d4a2f9a4b1c5fd123d24862ee892092c3460c6e5495b870a37124a7c9db16bd250e24984d28d7f1afc6464941892a24ae2c880b7067d249e6078c58924b1a5c30b48b98ba218122b0c0e11171157e2b0855e8a0f190c28383628abf190c2af892381ae0d8a48fc5d1138124467188362920b22840b2887a91eb14ec1d3872291e7012454a48ed8a5a14bc64f48d591aa237635886a511b91c5e137871691d724cc26c892891c305ec3ee48d58d62387417288d500ca058c08648dd972216ec5ef47a7892a1e9a46dc06103e1235617281d3058523263588be2821f05fc08748c385ca22fe03288bb82fa04323dac5290f691a16342871e91730334012428985120b223d3c64f0d161e9c36f48b3955a0b5c5ef41cb836e072a456c49d179d228e05b80e4912321ac61c42bd8ba20af2259c493096519fe294867e90f711e42a7487382fe057c5e2822f1a3921ae352886a90df174c1908da490d71ac45c8476782fe04222e5c9cb042100161428169000a0b3221bc5550ece1da434181730af215bc41884370b951d2608b848d0e9121a626280ee8e1b1c3427e4749965a28f2342c1170d0906f618e82b90e92126424b81bd22a50576667815c90cf037c2fd476d81be1db4186836300922c5a425cd570ecd2026761832e8433190c10c41579c0a034c0bf830d0a9e1524021844702d2055a3ffc7e30fad1f860b781428fb72f1409147b992c212b23d8c27f05d62962078c5d901e11e7e24486610aa62b2a04ccb8101322e123cec19f0f9d1e6e47a86b712211e4e27c8081003a10c23c5cbff17ee304a3c3c0d90fe11e0e1c482be8ee3036c6ee47498e920aaa3b6c0df0e96029a3aec74b055511c61bf855308e11d2e3238362885313cc21447498c8e0ae23a3d0f721161614873415782b2270c0ab47078e0e402a3a1c32100fe1cee2ec82468e73174c07847378986405a398c70720111cbe2468edc817319343468a3b1959011632780b909620112300c6010c1642fa09bca0d197230746664075826e01d2395c07300010e9601e8066815b0ea41d285d516f102ae05680ab20811c6e8238fab026e408238cc671099e2dd431f864708291c5e2e988c48e231ab45ed470b88f6352220acaf908291c1e38384c3097e4382383d0e3098243c2380c5d30c2d1bfe2468ba48df31a2c32486f789461bda0e2c17f03891bde25080248de31a9458d43bd8fbe153a15dcd051dd20c5208cc2bb023209341de87448ddb136449246e5897e37aa36bcbf518520dfc61d46d3814a2d8c3b746bf9376329a028c0950f25013e02780511ffd19fe24d84cc8ccb125425180e48c07447c30190ba8c33332c66985ab198100ae0158cc288b3243c489439f873e1162302c47909f117ee16f886a8bcf0e043e081fe89f712f425f900489f31134649844a8707123408b838281271a5c04944918b5e154c68d448f86423612234c5af0766198434b87c90fa214342be84690c320ff20d7c26f035d118e5b088f8835f0c8434b81b5035d005e0a580171a910bee4c991930bc1097e249825e853337dc38f425f857e4524725407980f2485c92141a189261f5472580d706ca0afa00bc321063a005c0a581a10d6202fc3ea8d470d5631bc06089c48343097c00b81a1064e09e40a585e706420c742478c9105a20a643a68eb908c60bea247c6b1002d0ede0da826f035f2a9c0d787ff083a105a12fc01704be052c35586b116510c0629687aa84bf097c29685490ce2058c60881d30599097e11886710a5a13442a384cd08f6370a118c14b130506860a5831918ba005e18e83190d220854302853b0e46052c332825f002e1afc11840178cca19fc34883190642179c00b860502961f5405f87230a76124c2528533097613e44d38bc910ea21cc5f981170d7e0edc5738c771c9e1444944835d17ba13b43b3876b0922123c3d887510af60c040a08031034113e612f867d002d097e34883190c0a19fc33286d30642179c0a587d5017e1c8c29d821505321d3475c85fb09f2269c12f8bc889f30a643aa857b0e9a3ae48c386a513522f2c8ce811702de1d742a4854f0a2213ec27c862317da1714604898308f22e82369c27304ea09dc35c8abc84bf2fcc08b825f18ee1afe35c865b8cb63762332c6650c091a861e58b748ccb18dc24986648cff0c740a587ba8ccb14b4266465b86ca) (ReplayFast.packedGroup 6 0x15542b58505084512ae32c87d30a3e17c440084aa8ac319643a687fb0957297434084df14d1026610180911a961ab432c80070cea158404c8363061a121c1bc814304831c44440414384ea351a04cc0bf048226845ed89f501321f74255875502de0e3c2bd814300e62e62120c0bf0aaa19e412087d10fa60e3c2bd85f114ba25c44e38a7314ca1f7403987e08ac31ab432c856106c60c3424383790d421c4438b8bda8e2315546c846a18c9e09d4505878d14e5158635686590cea02fc2b088810cf315543108379048115863e985f10aa329746a34241817e0afc24384ab14e609d41208a5c89571f7407e8c8e86d70dac0dc86451be9030e03280c287571d3c46c42ff99fa266a068c5550f961fcc310848715b5026652e8a6c8123080c6a5817f01220b3c04c80d10211026604c80908143137c4ba40998cea255a048c203013202446a582030132001c050867912fd06b63d2848922f615443f940a1814205fc32c87dd154a09e405f87fd0e9e1e9452e84ab14d102860ab80a10cf23292091c19f0d420de455340a182fe1f7449f8ca48133352c101817f0cb2001c09184a5035a028418f815905fe33bc34087fd0f961e9404c83ab130a26cc38843ab82d22c8a17fc1231a96080c0bf80a1035a0eaa050c2031a96048c0d684a502fe19640038aa519de1a043fe87cb0f4a026442a80a1130a26cc4fd40a18246001c1018d4b02fe06b45528659094a33bc34087fd0f961e9404c88550eca0bfc18d886b136602845ef42ff8406352c0bf8007024606b45528659094a33bc34087fd0f961e9404c8b2302d2056204cc4a5153a289c04c41ad894a196400380bf01a206b47008cef0d021ff43e5874f14ba29b45138a62835b19640038279035a1ff213cc68109b23aba0d6c74f14ba3aa2091cd4b040605fc32c8007100a24f418f8159022206b44fc82c119de048c3408b2f14b61ff413c82fe835b05fc18f815f0fba041c0d68acd1c8106b618f8ca5061a15840d6875c927b001c1018d4b100a2a9449e815719dd24f632c8805154a27e434087fd0e9e055c49e49fb93f629b24fcc17f10aa2aa467789f915292aa60bf832102be01ec42a8261162e0c3254aca9517512a960bf8d18900b196405f80d301a22ea4533827515be297446e85f10d5a20145d786810e2e33ba54ecba917722e2c5628b98952b2e4c5848b82951f12ac5ca4a8d892a3262544c6a50cea351c4408c5313fd27be53489ef18a62ee2505c2751415200e1d988028e731a2c39c4a5b965e07f44f64a0b84f2296a503c6a5174126f631d8a070782376a49ecba913da2fe4533432983720ca245ac00d056d1f1e2e7914e8d430ecc1fe8ed90b11129e3e384a71939195e45a893d12010dbe1e6836f057d15662ac86a0800b0d04002458f8cae163a347c4791405156e2968ee2848b156c4de411f8d221a3c08f824486d319a41b442dd814a0b72360c27d163904760c2811c8a6b0f9c3604233803608ca054c0a90a6900d6505803493f71ac43568bdb068e27ea543c6a50df52a163fe87fb0f4315542448b8d0f412a0e2e9847294ff10ac4a0491786fe0df448b498f931e29ee33a81b91582260a4c7c20312fe352c1608e5f120a21ac00383a30cea220c44084e5131d29e62b082be94ab24845d046ff863e3752301c6ff17450e1e1758ddb070d15861cb83850ac2316a300c6010c0529465dc84ab17510eae1758c50870f32ec00f8c4a864b03643ea428380ca1ef465b83aa842f06e414182eb05520a940628216850719141408283070e0c92497c3171679159e26c84890acd1bb6376892e949f044409f44e389c6136454e48c9919216b465f44af84ea12ba524c3951615290e24b82be947b18e45db9130947719d4514c6b11aa9001e33a8007130521a63468868941f0e54553470184de1c0235fca0f0d7d103638b8d488787103420783c30755289638b8d4a944704b419f4a1ba3ea07ba50cc01b034e2caa263c4c7159113de27b8bac924f373c4934a0d88f627a2204c7770811282e50582d305aa29ba505cae105ae2942268c49b0676359c268466d91c2352a1e2c66d078a124c2674a01950a27fa3b8ca01036e06a43b84a078c8e133a500c31f0e5a0ab406d8dda8ee30c7c3b88ddb054d27c613f89e5862e06444f2816722ed279613f8317032245d414a43098612220a003c00713a719d44c6ce5f1a9100ee01d81c091bb27b40d18ba890e71ac43528ae8896714a425943b78ba60eda257c0c1095d1b5e1bd86d68f07021c395400790d6001c2da898c8cf319d403b461592821fc2003c00710d5093e2ec8472800f001c4bf40918372093a003c0070122274a095c70903dd02e66f28f1d07ce4332022c4930f06035c3ea40078cf2274c5608d4b22ea06e42e780f513b20e8419c867500ee2b04022861501720a2c346864f13d625bc8988923000e0bcc0958c69056e016c48640b986860c8c2098472808b27641d085cf01ea2b042ac866d09261f5402280b9068638f2050c9f517b2028459b46798cf225fa33dc0e7000119e633a888311ba3b5433c867511ba01dc560819f13b20de433d83099a8e0c246d346158c2e076430a8d650b45099e3288267063e0344127864110e5278e3558bda939f0b4c4e749d38b7622024e7c2d514d9270e5898aa8938339040af49bd8716)) (q (ReplayFast.packedGroup 6 0x1ab62c1858121090c9e5b68bd7064e2c3a1bbc3770ee1096e581825b06662b0c59846698cd2352233cc7551f710ed65f286ab19950e1e2da85bb18bd09ae33f83870f6227c2027d119009e418c8879093217a435c7e5806f08b6092c1a7826a86231a941884387870e06c41da838714b21904078838703621ab44c1439f80660e7c2f991068a0b1b3c3888c60870f1d2c3448387037214121c3c74b0c460d0c3288387045e11e42e8868b004e02443b98aed248207e21c3c67f0e92188c33c874b070e0a0c44883a301120d0c048879315da1b3c7d787bd0dea1d923dec6cf1d3e194415286470c76172c3b2428388f60a0c3fa47a1910220e21c3c74b0cfe188c33c8749070e0f0e032847b07850e1e33f86790f260e8c1c388908f27024441c438781222bb433f8749011219e41a186cf1f5e0e1c01182110ecb42843aecaef0eab369c35589fd00e62e7a3a9c6a713c51d2e34489828cf3036433c4749836e2672243d0db090e429226dc6cf106625ec662448789b61b3c243871186f60dfc62046cf86fa0dfc61546198d1216c61018e9484d316c430c4011802209a235dd13114f11ab613785d31af504de2e281368d4309fc52c89f08cff1a240488e948cf31d2c153465993ee2502311c6891a91181e45b89028c073ca41ed90e08c03255445e8931127223c44a589190e9223322d8c8c90b6216dc65a458ba4ce325228bc6af128d094628b82510b16144c64545779322019c01c82ac8aeb22b43b8456b80421fe22b3c72306ca23d22b0ca310b7229022a8cdbf0a9d0fb627a8f3e87d30fa41f683fb07de0fd479844ab926a1aec64b84aa87d30fb42a883f107d23d0a2a8cf3507ee440227bc02107510fb627b855107d60fb47a345519e820fcc88e44b38f2e37d222cc459121e12ca2a6c1e11a1d14e627a8c708a43075c0f845058b9e378a27bd10521fa0fe479944e39e2e41ec1f0907689bb011c1d4426b813a474202bc0a504d649c402b44db98ce0dec62444d9879e24d2268c021003a0392255c6bb17c102e605c84aa8967251426d8930895f180489290bd0c0e4472255cf2121aa0f84868448796a607f4509446d86fe1f0451343b983fa28521d5c37f172e275a1adc6710cfd0d160698aa8864b12545468367067d0bfe4448bcd1b2904ae2e9826f03a604ac1234091812221ca16cc2d715b1087e1a2821e85831f2c3d2856b0c4612b2048c0911569030e2e880c2812302444bf42ab8dfa0a661dc8722818711e42eb87931859024604882031a9605f443d409192fe1ac40488d4b0406030c13382ff064a001c1b582d8818725fc35880911a960aac17f82990cb2001c33a82c101861a94441811b14ee223c37d8da7174209d467e848b08321d4c3a68575084610f4236899e8187001c101829901860b0633a86a502362a22155cd4b0122080c00386b10cea380403b91950d4a0b0214cc6b10cea260c00382030122352c14c82ab0cea0edc184ce0100ed0aae33a82ab130619d435282c10e720b66352867511062f7c3ad8ba1111e3a841c0848b08321f243e882d9230e16a429c8aa0855719d435282c10d5a0c24539845f175e0aac4d288a50fa50c2633a86a505821c5c435888314ee046c5ef875b09ca0dfc25742ff8a521342160c17f0a92220c5ef8ba10a2214a4367888e85572ebc5ed8ea117390a666a580910cea1c8c4c184b30ba61af4327801708e609e63c682738686009a048c6b10121090617587e683ff309c26e8c24835b02cc0c4412382fe21ea04cc4e315221374549409192fe0264101836b0cea1a9408d80908187173c0ff40918132352c0488203000e0edc12086590cea09cc67786810ffa20043a785210aee09e406187e30f4a173c14c8123035a2b14312827512422992091ca6717560eac2ab812285332e0c5318275035909e64ec8ac106f2067c18442738b9e01943fa88c51582079445d42418132173c10181ff82a227ac07a88d48187030c5d141438b9e0914302843102fa14ac59140c385fe29a204cc8810cea260c35280991a96030c5e0867d0406001c24480a112e621ac1bc80d188f61ef2061c0d10951026644080d10132196400385550d5a030c5d78bbd04f2122426c87fd0ff60d6c49787a08187080c0488d4b0132034406186a50cb2001c25481430ffa1a0426c8bc082871a942aa87cb0fc607fc52a40c38d5a1964003831d01862ebc5de827909b22a12061c659000e12a40a187fd0d02030c67741438e72050c18e8555000e1f2c3f98a53136609cc0cf886b055602fc18e87b70f4a1554003847b0e72050c3f98273054a03fc43d854d0a2213dc16c8a8e82872ed430140d181320b0410140999a96080c00386750132034416989cf033a29a4050848909b225cc5318b5106f2170423a87bc81a30264048814314da26845d480d101821d542f18a508287001c04c86590cea050c677886b0d021ff43f788828287001c6a580990cea050c4f78d470aaa09d456f856711b9050e35686751a8e15540a185670e2e2ef20a1c717175d034653689a119fa2ea204cc67501320b4c6a340998cb2001c33a809910d609044f784df0d021ff43a78299017e050c0688880853319d42a842418d5a19643508299017e0d8c186848706f2090214cc6a10c9e19642b084ab0a0a2ee45368bdb09be1e3414c8b368a0b) (q (ReplayFast.packedGroup 6 0x2b40c1819f06e210d60e487c90a1e10861da86f3111e35f420c838b9b8e2bbc3c04371907235f41be8c3881b30ad4056803903060ca406680e1130612cc06c860086d70a7c1da4329856a02b417182b5015a060c3e781b9233600e44c182b106520cb60648d4886531bd434f83a3060610b416f43038a0a1e2a16fc6f3111e35f420c8fb70eba429a158c2b505610b2e34b879706290a9631c863b0c6e0a9434b831512562a5c6f440db81b632e2108c97d0d2e194421a914e83f738346ff8000839315bc4bd85531989064e1c0871c81771bac3638562807300e40c182a680bb0b2c2664039807229ec01c82a712fa1a5c8a7803900ba0dac4bf405d807201741c581b9054e0b7c3e78047094e0ca413e872d055e19d445180e5017625fc6fa83a50796258c093808111ce0e1c5ba842080bb00e402e87c712fd017601c81b9054e0b7c3e7897d0d2e017406c8217031b011c416405d807206e415382df0f9e011c13e872d1ca625f434b819106720abc33a818d09a229f4451832d01ca084405d81b1032617f402e89e91b72101c2ca816d0841017613881f500ba099c20388f7095e232a0c6c03903720a9c16f87cf008e03343cb86751bea260a01cc98f056a0a9c13e89e512fe00e44b18d4a81431a943588d4c80730a9c15a8039187e0ce44bf86751a92220435286b10de61bec72f8a01133e2e844ff8b911a360df43e983030bde10442da822312821e7201cc2a70072051c101404f8a4e363439f4039854e013c01c82b50d3e080c0d48651039206340ec81dd02c607ec082896106e1013e1538339009e051c2fd80bf147619d444086a50d62220c4cf85e71741013e15383390cea013c43588810d4a1ac444186f301422f02027c04f12fe0a9c19c8039033e352c15a86750192466c36084d109a628a42c944d3817606c2064c6971419013e01c8d4b036e25fc0648573054e0ce401c8d4b12fe06dc06485cb0d3e06a415a84d90822013c37b892a809f14cc0db81a923360f3c2ba84d3021618e40f3833b02ca013a2bac6970bfa15d226cc3390b3a21aa269c28908db1bdc2c84039854e0ce413e897f056a19d432887cf1c5602fc34880390ce2258416481cf06e2274c23688e7064f14b41934039854e38ac34b833912fe00e46a58a0d0b9500e6269857309a60e8c153827d056a1cb43e7833910d61674208892b0c06199401c84d88c070a9c15a87cf04fa1cb419c84d310d61674208892b0c720b240e781cb05d60482269c2a71c561a5c4bf8a0d1a9511b643586751102220c20ac46d0de50dc6338827d0ca2072c0e4816b082a0b2c012837109a5172e435859d0b6b19d435286b1111e1bcc20c8ba08b3b19d435288810d62220c3798a01100d0bae37b8386841f123417540bd8512083c05e45938d4a19d444086b1111e220c2bbcb9b174115d60ec8616884314c421042c984fa0b2226dc3870f85121e0b582c2878711e46a4438782ce05ac1b043279d361522176cd8d12550bae08b84fc856b0b7c153c2b5015a0bac176895d0d560a9a15ac6b1054f02b417582ed01222422151c72311050a861938ac715b90a7e2d78c3885070afc48886ca850308340fc426b87262cd20fcceb1052903b63768958815b02b4150874a81930f0c14140ad8cfe1d2c1b580c9062e1d2c33f86230d12224434b831f063a0ad4076924100c20a041d18377068602b413583cf03f20a9c86c83e321b50a0623c84511dce13e2076c74b0c461a24056826b01920c5c15a837711220d0c1e780ed12c60e8a135c67f112a188a056c0c9062e0c7c18e874b056a188c344837711220d0c34b8091015a490413582810dea1a3c282829e84d7032418b831f06861d2c33f82b50c461a24448831d06ee024444a80ad248209ac34b82a90b260a8c15e860504a61532151c09111220d0c28283a3053f1d947d7426ba2ce21ec2a48505074605a47d790db137e26c406ac4d7135902b6064831706861d2c33f82b50c461a244488377112a247418e831f0d221a5c328829f054603540f8838701da0e8c13580ac870f1674197437781222bb215ac2b50cfd0db6773844c855b0ab479183e721b10ab61f983d91e490a9e28283870b6a1b5a150c68913190a060dc81b707460ea4135c3670c09099e1ab83bc836310ac49540ed836203b430141f9a1ca43741eb90f28363436479183e521b503b61f883d71e49036e5b881fd14610326328874b01921e344f840c98c461d2c482874b0c4603b4311826b0e96036c0dc81b104ce032437a868906860244576876d05010326311874b019203b6470826a819309ac31186510e9602444ea8aed0686099c06485d1045e11e4721802703f21c243b940c98c46275406d81b9112209ac3a5809115da1df40d886f5036e067c1a182670746141485083b905420a9c05f80c9055a03b4282879309b61f442f184ad091624e2156ce9f0ca215d2150c1b703620a84042815c81b709ac31186510e96099c15286ff0c8e190431d8bc50d3208bc51f918f0b96036c048834315da0a0423d817b0a9605a458342818746224454d848681b709ac311874b054a190451f863b0ca208bc32382ad01b6099c1b6842d137a0a9432382810c8a1bfc1d1857706ee0f1c3b845778aee14821b6c73f0a521dc41b684c88d9f319c63285eb18dd0ee663383b916a9) (ReplayFast.packedGroup 6 0xe408d42c1a1ca161c844425982d62c8a0c8c37f032106563758ce08013028444082db1a961a94004809105820bac33b867d0142065416786751306096416387f484b3028416a86b106720abc43582590cde074c2af85a504320a0a12ccbc117ce154c24883b30f921f44286857d0b1a16241fe83ff04b2119c23580550e260f3c2714195859e0ce4391819505b10b0635882eb0d4a00241678091067219d433e831503a60b0443580391106090420a43158072024419c867505db220c5f385530482179a175c6a5001219d401c8b8885c70e0425642d98ace392a004c2db007200220d4c997028100260488009067219d435281a90c9e1e1435889830eb61e344ff82d5186a2dbc05f87d10b521fc46dd888f08321bca16ac67506fa0b7c43541a981220ce435286b103520b52004c6b101221e1417183390cea1a945a08bed04ee2ff44ff89831a92174c38b82d910d611bc12f800906fa2f9c5e085251a9a200a171c3390d621a945a089a917662fb47508a5f14650b7e4c6898285b31a9433a89831a9211cc38b826f002e11bc4358d4d17822f9c1be8469092106a633a8bb3130635240d4871709ca21aa16aca7713fe2ecc120838118690b4e16a82d305b10b5653482d514990b6e3528966859731745a042c980721e12163c1d3058301940f842b580ca1202158c1a300e63e4a154c36312220afc69380e2854f12ec2c740af815e46120cac1951c950a9601c86de8503068c21b427d83be0b32138ca5f16dd083e1c08570839711ec75241b9958209c468f40a1837202820dbcde91375028633a8d490cea260c05086750b9e283403b40a192fe00e405085cf076e0c8c0db40a18142072c55382810c9a1e341c6842b010e19f42da8a871f81028633a8983041e072c507809104be0282107c6a504fa072c00382a5154e149434087fd0f6e19d415385b50d62223c3ad8bc1041e2d02153c38d14fe1fc2152c6a5154e259c326878d000e09f429286810ffa18a41bc82a50b6a2a1c21e42a583960a061d084b3025e0c9213ec1cb141e097c048426782ee041a120c45514ed072e0e58202842f19d452341a98cea351c44181a90eb508462ac8df4839719d46a481cb0cea26544c141cb8cea260c553803902ee02442e782e5105a00f408541c98c2a1fc4405836714fd06e656085f9012106de3268e11077d06c62e7864d0d3218f46fa41a98182187c69586808227044c381419189ca33920c6c333022e0d720c1c7970df1051e399864881cb173c46240e180e610642a140d981b230da06dcd6d18c1036626a8c3080730ad401c82a704fa1662066c0431c1100e61538b11130600e4064c9631a9102b66fc8c2281130e940f74039856a00e413f8a59032202240d4831f050100e615a80ad101e00e2027c16713bd00e615a80ad0306022418f8e2b0dea06a40cf85fb017e25f4433814704fa00e4328804f019235240cf87b51306033423d8379081e077460c40c99a92194401c82b5015a060c13e8089063e25f40a388670bf602fc715819f03521bd4027898308f612d40ee890d0585013e18180c9019a013c6a440cd886a20e2064c3a315360c0c85483b901b61f040e440c59622352205ec80f1305022615a86a1056a02b406480c5017a0222062cb110159022606680c9056a02b413e8651011203640d481b9036e0312044c0cd0112032431c81b101c213446a487f51305038604480cd019218e40d8801d00461aea06cc089056a02b41338e2a819b0ad4056919b0f9e260c2ba82c3056a02b43e780c9036e06a417540c58dee0bb437c4089856a02b458880c9056a022405680bd84fa126c26d40898072032415a80ad030603340e58089031a084418180bd018a03640cf81a90dea090423640d9819a02f401c818d056a02b406482110306072c13e82911c560a940e782eb058e2d0c0e1830307460e7c05f8089055e18e449584110eee03942fe873501b2078449240d988ce0c0c1d182170d9e03641da86f30bd6038206cc2c10fae0ed43798d7d08ae0362152c2b5015a03241648639070e0b0a05ec039056a02b40c180c9019a06341088303039602248cd87cf033e06a44c186f50aea090437b80bd0b210906208877701ca07243e4850f076a0e2c379421183961a2c13e8651037225f412080c505960a94392418d8f0e0322066c039056a02b40c180cd153606341d1830312ba084472986788423033415a80ad030600e40c6895d06060e8c54d87cf0d3e19e20c6c0cd01921a2c15a80ad04fa06e44be82a90d2e29f418a86370421033606482b1019a1962072cc41137228c46408cb301b6304c03983b31f31038666085af1845036639e8c22819b038406680c9056a02b40dc897d14fe0e3416540c9856a02b458882b5015a032413e83271a91032615a80ad05c60ca405f82b5015a060c01c80d9019206e40db86f51072063407282db1886220a16dc0bf031a260c7298d4905be1fd4268842e81cb260c1008d490fea0392064c03901b20ad40568183065202fc71580c9031a099e1968982842f432c79b8fbd05b62784381418d90720dc444184210f221ee2064c2b5015a38ac34b80390306063410b914f04ce0324735426797a609c413381f4831b0ad40568e2b0d2e03641948983031a1f1a06cc32901c203640d486bb007203640dc8839056a))))) (q (q (q (ReplayFast.packedGroup 6 0x2e448941278c6e191413e812683730a2c15b41b18362173c59d8b69077e1af402481b90a06227a0dcc52b06c206ac37b41b18b9e03a206cc0d91855049684684bf1ff503a6215822d06e903360af815b016e03a2027c007012219bc027405f80920332027c04f057e024433a898d0431013e048804f00be19b410c405f8aca193c048850703a638544888365074e365420181c6809f0244283864f00be0e3c1ce8389024a08648ca8d950d22071c71e8709009d017e32782bf0c7e191c24a82191696017a06bc0d70d7e320a0d7c03b11a100d601d80348343068c382414390120f2207dc1a304ee07f44bd89b70f921f4c75c85ef043e0be2009d1f70f1e130c230801319b9035e35f858a817b13ec383407b8daa24b200cc01909ed00ee01c803a808b392c1e080d6807700ec69d826f017a01140da83b70e860282022c0bd008a2c44352807a817b34ec01d80bd036a06bc0d840bd96220114043cbdd0d5601ee4598cc0807703ec03d80c5017a19d402282cf05ae06e4461856b00760c240fd403b83aa2414004803b0ab2173c0d0407b81f6031416788bf018a06e407d80bd0cea07cc0ff8309079e050c04383390d4a01ec358886b0df62f041d98fbe83e702f40228880837f2354898838d057d06e64bf80bc81f7085c05ec2cf053e03ec05e8263037102f614f80c5017a173c506829f017a173c4f580fb018a2c4403b825f12c60ac42ac856b0343068432682bb1cfe0184012871906ca0cc207dc29f059e02f407d81ff037e166207dc29f017a173c06280fb16220b3c0f987f5118a11ec144817b0a9605ac0a4428985260ac20f9c29f017a03ec0628b1100ee0b540a18d47050e173c0f980771106021c61e82d918720d4c6be8da7076a2c6c14442d9987a30e42448d7d1b4e0dec1a642d5920a0ac646b88cd0dc6039c30d878281f70a7c167880f017a173c4f5815101ea235407d40bd859e02f214fc045162220e2149ca1105250a1614288cc852711d427885d5072210242284289876601cc1bd800102ee3ed2142c91901ce186c043872b11790a062e789eb029a091401242638376074c29f8dd90b3109663ff85c883ff19bc4ec81d3115d07ee35288b283e7098c63d833083e337a4226408391061bcc0418d7c80fb174c190815702fe01fc23c807d06da1a3a0d9ca15018225aa0cbc6ab18fd043e16a80dd81ba0e5c15c4045808a19ac4da4083832e0b8a022c083008a00e407dce8b1711020e08788c30366020c4b481fe810706cc041828505d203ec01c8045059e07c41a087c283e3220c0f981f10f322a020f8c88303e607c450285af147107ce6a381f303e3068c0f841f3940a287c2388a388367020c16781d3135d020e08788c301060ba4022836b03fe0a0408782e901f601142b281ed060606ca0f6c26f057906ce0d9810f06b60b3c07d829f05d200e46a3888f0de6122c0f98bfa836701141748c39008a03ec041829f05d200e41bf83b51a8e0a1c0f885530526135c57e40838502043c17480fb007201142b282cf0cde074c14481ff0ba609bc237825903da06cc1d18303042605f418282c3245218cc0b38bc5010603ac12181fb091d0a0617480391a8e0b3c02280fb021e07fc14082e90aca0a7c1da8c3d0aa6068c0f8835b120a223c181848b0ade1f442f184ad03e702fc0608ead021107c61da828703e607c4188429f85d2220a140c2e900720b5c12c8d470aca0c0c14086f3050e30f40d1897b0fa2178c4eb8c3884b3074c0be825905850a1e7318bbe85032ec46378a1516aa0ee4633832b04ee155414786ef0bba0a0448f8c2a83e7308c6458ccb03e316bc1d541c384a632142274121954620a454c40fd989e0e0463740fb821e07fc48282cf021e07fc45f82e9008a055c2b282d901fa174c13781f10386074c411817d1dbe05a445d81210ebe077415f82470c2e0de424785dd076a0a7c1da871b16ce0d443e48bbf171e143468080fa83e309bc0f681f300c20b6c62d40fd821e0b3c0f881cf01fa125c89880d700c2247207ec2cf008a043c0f881d30aca055c04382e900720d8c15f81951176078407e854902d20dac6be8d471b4e1c6c158835113f907c62b28039050e0b6c28482bf032a07c216dc0fd090e1522143c56500720d8c1868497032a236c1d341ff85d2260a056c0ad1995043e1748d4880c726240ff40458072085c01c867d059e0c540878d4b067201141ad828705ae19d44c1890500c50a1e35886a50cea25fc6a3888313fe223c09181a30aed075614381cf1831011616d82ed008a0a1c0ea8c1885b7465417580088417194c6cc410f821e19d46a5818b920a260a087c039021e0c5433e83390d621a9433a88831a8e27fc5d08bc1070245ec0d182da821f00e46a583150aca0b3c105810f0012062c525897e8317065415f830d092e035c0c58508821f05fc06989c1021d082e6a5820b1cbe25fa105c3151a96055c19180090aca0b3c0ca82bf0c72082a18ac039062907b60e781a703d90c5633a8315148d08261048a8a862b0c540e982cf1a96208c161431592d225fa176c6fd04bd0bae71c816b02ca0b0c0ee810c85b719d43d4851f14a61bca16bd139060101ee55882d717cd018e33a86a50d620bb45d0404b80f606cc031839701ba012a16ac95b155d033e31a8c7480fb033c03e42c78cea) (ReplayFast.packedGroup 6 0xb320dec7230373066c3388493099e1eac1b283cb037206ee0b584128373124c32780c505fd06d601c80e2835706ac01941b1833606f435c8a490ab1038e06280e28337066c39141ab8ba609bc0338a1a833714ec32d41998ba6260a0c3c26f1d450316062849f060103be10480ee8307197c1538c8a82ef09c45fc404387460ea4021873a82e31a1c63d83e882a33bbc58c414d80722ae20a4c00d1305050e64386ab177504be1de8180825316dc1da4127915623040b888c6824729c40038a52823709240c388ee819f00e417940418082233c35588c08083174c020811b0642033c8c2411b8aca07b4148810f9a260aa2020c5d3052207b4588826f0e0218740a585650746245448b864b0f1a023c1a190dd021e3a7c020410f844e0ab41e785970285042601d8238800b001421541058076170207ac03b023503ce17281d481d300ec16340e580762742061c1230185032601d89c2817300ec12b40a18926043a040cd0d1dae0f6c7624005800a10c2020c6110c1a11ec17480671322006c20b400d801a1f7402085cf010202e4050852b067502862e78d39014102e624a87d881430204215409591f21aac49440778de635f420c888e808301040068548808300342e780411b7203942fe8ac104aa07640f381e5090e02440868e948083173c04a804100ed0256040842d0b9e05ac013816913d600e4006864d076e083404a80b90bfa028430b855119b20c8c32282b681431a242e789eb01020edc1068039001a19340b4816b0bfa009c30b855102920c8c04882b70c8a028419840b98b9e27ac04083b7041a00e4326815101ea05a40b580b905a902562968081076e173c4f5820d007210b40068ac113b209540ff81bb012205a40b58027012a028407a8473017306e419140a182ee04241424095837600e417981e9037e099a040c00d10f5004615d8a56801b05942e78547114203a40088163001900462e7864d18f21a62006c17d001a06d4008854708f6020401c83228103014403b4011801a1b3445081b1004e01442e7864d106a06643c6917502c20adc4bc8647083602441b18011061101462e7804184aa46043448cd9234100362e787f70019007e2ab82590b1100360be85cf0c9a0104006803905e609bc6fa89eb041a18f43ef847b0d32058403b80b90645003600f81af00822b042e7847901420efc55386450aba452c0b18161001a049c15b81d705d9007e00f89aa8083173c30b801f958217f2008c9191ab622f2007c9e7148a0cac4fe400581e61744002800f0d1604a418d86990c6645da007c05100220dcc00280f30d1617440cc800f0046146c8ba8081003e0a940208049230a025205cc34112f102563478d4880230144079800f000a1a2c2e88199004622e400880b9092a1e9c33482e280a30014079868b0ba206640078023012a014400880b98ba211dc4159251089d003e0078d730501003e079800503560834122800503760a2c140812f001d001607980050c9a37d40a686450c6e15741068183025e003c6b940758d3218cc14a40118ba213e2002c011000a01d40968af3144501d60b5812d06bd0016008868b0ba2066404a8503000a007e04a863b001f05ac15b40058ba200443458199012a140c0408699106a109c079801f02ca14ac0b5852f000a0adc0dc80910c8a0a3403a800f01920e4c1ce8ee9007a28741e481df231e02e408281ae819314ac297800f0122280c92091a904d6191450e83c903be0b5c8c781051225003e23b83c9001e3b3a03ac09115aa17b4221844100ea0bc440588791be6288203ad185035e1164179807481031a54319916c803f461406440118102174400f801083331944504401f8d160c1c28186990ca20252008c5d10102109c008852b01e602042e8842700220dcc10681990d16007c4f4830f0d2a066c4e5401f81e603bc04085d1084e00441b9820d03321a2c23b844308820c3c29786950792272c00f819b8cce352200fc20d0336066400f801b168617f4161861680231a2c00880950c622822161c68b061e0dcc0b2816b0a5e1a5418b864905860afc07542c38fda0b0c3448b6103d60eec4a742c390f219cc4ed82c303d60b9425588b0810303cc2e8868b06161a64183833f092a1284040844d089e11dc43e83a8810303cc2e8830b106a1a2c34c830706be277419f84a10622128c24a831724823bac04084f9008611e423b81650956041c3cd43118ba20f2423b84f8861718c451140f381e60c642e8868b0d320c64319830e81e703cc34583190ba236c419d40f381e60252184c61b0cf506be01c81ae819b1c2406643058076117a0e0c8d30d56237a011c023003a070217ccbf1174d0bb61da8aed1c3e431a175c54508fd03e622480f9010902a618580a90e810ba63af8bc51c81048627991428133026409042e39c3214c216dc00707690b666b88d6f0d31025e0fb809685af153425541bd8c7a393a06fc0df03790b566fd869885a700ec14e42bb930e030457d419d8076067205ec0bd0e610ac601d82d3153e2c041688bbe853f00e46a34293803637f2144c67506720bca132c8e50046099213ec4f30a6106ce0d989cc84c7123428e8720845b12f42619014843f138c72b83f707ba3c4a10bc6ab15c907f63a98cbe80eb42d4862909f1f5a412403a902483e71aac47440b9820a)) (q (ReplayFast.packedGroup 6 0x6e61d98034836b069c0a081750c9a193c3498d3d036a34cc1d181c3089a34dc1b383e1075200f466a41b5834e05041f58d44836308540d881b9036a071a0ddc1410c9a193c3498ecd07d60fe475981bb19f506d60d38141037e06d475983ef1da1071e0dc8ed7037f069c0ba8dad079106e60d38141037206d40decec507ae3bf20ddc3a3003208cc01e81f08373069c0a083e307b23afc0dac1a70c9e08cc10641b180e2069c0a081750c9a18bc315864b0c9e1a4c0d883a30032070c0da81bb07ce08cc0dc81e1007a16946f48033000e11341da86111c5106e6675821b19c506c603881a7028205d434981b1037a070c0dc81b4837b069c326864b0c9e0c0c00381bb9c2e086c72d41b987ae395410d8e12836b381c10d8e4c8363380c10d8e4881b7249c06d40e98d4a03a20d5c651051106a64a686ab1201069e7328e5f18d9066e1598ae68333192c6a5825082f3192c0d741758c9639f46a441738c9619444e68155939227f20a8cce719f6161c688414395da0d0c0678e811d062f120a0c89116c22452054c4e501510366011815080c7018c06c413da232448427a9030808720ac021412b897a1cda07bc0bd028603dc3a3411f8486286410941158d4e2f9a07bc6ad058103ce6028bd101ee03cc4b440f7801a03dc2318bb081ef00e45d480f3175616b433a89ed14ce06741a3813d0ffa002a079c255110902a627382f880171a9435886af17ae25fc19c803b00161ac43528bc1041603dc340400b92fe1ac435280a900162ecc0798202801700345ef83390076002c3ea872313fe02fc1bc8c35007229da054c6b1067200ec35286810caa02a45f340f789be397c43540f389ca21ac33a8d49130611ec2ad40a984ba242a01fc03f015103c601f82dc81c700fc5e340dd807e17d205dc2051d21028610b8b26813b068c55f89a2811709d460540878cea223a037c88f16c224ea036c6f1048101ae2ff857f000e170a015c09d027605d40154069808a0dfc0ce403f807e1ac401f86a510ed00fe01f881716c2038a01fc069007e2114071406981c62d8407980e300d61ad4037806916c20372034c06900da20c40bc899880df2c445b0881280d700e40718b61038100fe04380e3011601ac03780690142224c412803f110e1dec3df85e90f12050440f884f017e0c741778ad110a100fe0718d61014222640458825010e224c05d806b00de01a401f888d091a13f438687bf02de17a40a080bf01ed0286035806f01421fa42f280f10ef613fc35580e3011602ec42f803f10c103c604386ab10c50286071806f00da047c2e6885c810f0454043884f0e721f344534087810e045442d83190522038c04580bb0141021e08a808b104a045409582f5011602ec0aa87f1017e021c42780f10391021e035808705f600ec4294155822a01ac034888702e61dac2bd878902a905ce08a888b02ab00e4427412b811601ac0348821007220fc445876b0af61e240d4885e822b045408fc6ab10d9045608a87cd023e04ac0aa806b00da216417e887082ab01ac036815505fa1ce441f41558e7220f2095c11f022a222c3558856823f01bc03687690af217343bf825501c50456355831901c6022c05d87cd1d7621c207bc54f061a10748a188470a91022e04580e390ea1aac454408b8116038a079c6b71031038e6b088650d562262045c08b0642038c01c80a081c708dc575868d02c2084c11b806d1b020cd40b48e58811701bc034806d011608dc8e18d291ca205848df81690a95022e01c808b01ee038c3748e5f02f615240b4831b04aa04540aa8e41020e03ca08ac77f00d601a40368f71227a17dc7b78f7b0b063de207bcaf701c7038c41f876110821ba418d883d022a210c48280f6822b01ac08a884904aa1dfc24887c91d722c442f0883a822b003407bc6b51099038e0508b610636038a079c0e3107e1aac42740e380d201b440b8811102a222c3b481731062088406ec81b001a207205dc22b046d028604586e8810f1f14445405d80ba005c00580f70e46006c14c86bd00be045202ec05d05561764391801b010e11142208c2c810f002c02e8017049e017e346827280bb1f5400d872313e6260c00580170c9e09e4541404583f6021a01fc017049e006c08a83688037052c00d80171506260a00dc00b0d1a1bf434587230d7a09ca005c4930036002c01f872300920d8c01c81a70142038a01fc25f0c9e00fc173801703321a6201fc03b0036124c21d803f008a008402e820703b600fc29f804480bb07746d440458ce2104c0b58942807f0f1c209816b0926006c21d867106c6069c02e400b8336392c71c804504be0f1c0dd8e4b0926193c0058a2c8037006c391803f008b1f540798044807f00fc00d8e4b0362124c3758365124500fe37e8723073a06e200dc01b007e1c8c1c2849301ba1f540658025039e124c3d5819b11d900fe3ea8493122206d200dc01b05ce005c09589828037005c01f824f0036124c01f81cd03620b9c00b868d0356047a01fc01b09260ae401f85d3003606c4173819b002e1bac05d868d023e017c0d540bb8ce2193c05d86b8807f006c0d882e7033619c4249864f006600fc08fc493038e0e9415c403f8d7202ec15c401b80360b9c0cc401b8362066c33880170926193c0de801b003a00fc704811f058a158c725800b0682) (q (ReplayFast.packedGroup 6 0xbe3158631099a11dc23d864d0c96193c0178efd1e0203646d1402f803a18ac31884cd08ee11ec0b1816706c231340178e771b0639cc6ef8db31cda12fc29b8538805f11dc3188361189a00bc31584cd003a1a4c30b876f0da247dc02c8d9d1df23b846e4845d083e03c415782651c650166327847b08ee193432580db00c60e0441b40578c5618c42668137080231b423b847b02ea1934325864f00ae01646c58e9d01b23a9a02cc62b0c621334636801d0d2604dc30b8401004205d402c8d8f1cce3afc052815116e60b941328e2480b331b409b81750802015c3158631099a11dc23d83d3009a0074326864b0c9e00bc06b8efd1b4639ec25f80db00c60294126838100b2315c17c86d10a32037206bcc6d026e05d420080570c5618c4266847708f60074326864b0c9e035c6c18e7301b312fc06d80630702352c62a40d782ea00bc63681370802015c3158631099a11dc23d83d30bfe19343278651014a09343b786d301c61b6410a845d096e01ac06c87771c160cec2b480d680af18ac31884cd0c9e11ec23b85ff003a19343258e771df23b04755824d01b600bc02b8d4b0d5603f202ac64b0c9e015443c410b9d7e023626b8204804318ac31884cd004101a6326864b0c9e19440344029843a044a010c0291df200a47498175026e31b40468ed31aca0084760408d9c7e06b2014c175026e31b432586510052361c046810b1b2638fc158410b9b0e35946c7802187e2050423b8020811b3674014c17518da00743498029097e130c748803b1ce63b440468e3304ca185a014c175026e31b4325864f0312069c0a88879021a042c1e98477029e06b469680290da247dc37281611b6d06b63258651056106260c481a78c9619441588e9083131934327847b08f20e8c0a0864b0ca20fc41588e8482eb342466d8d07097e08120a8c64b0c9e05b423d8a9a826f31b4094c01d1d4503ae35580f281931934325864f1556318201ac64d0c96194401a8bdc8167142c36d8540815316ac09440818282193c05484e080b705040ea8c8500ab12ec1024035834629d2019c161020d00b6326864f08021b22010c64d0c96193c3288045033a0e04082401d834e05d400e8021028200d40198c8503e233da010c021156607ac0d381e7006605d46428253075e00d400e81410c9a192c32786930ca2112c02a8e791c1e3a342b48303005a032202ac1a702ea00cc642803502820fd41f58ebe8067016c01a8021003a069c326862f0c56192c2d2803304de184402a8cfb1d9a079c0df81ba80ab00840d3864d0c9600d40198611003a05041ef80551a0607ac746405b806a008400e81a7028205d497681e116f900d601a801d03c2343201ac01d034e05d401a83cf1a1a3b5c0f58e9700ab069c0a081750c9619440dc82b0806b00740d3814102ea1934317862b0c96193c32885a5143a34341b281eb1d8a01a474b402d8076016c137809102e50086016801d034e0504327803503b207840ef80211a1a33c40e3803b0466148201ac02d034e05d41e7802d00b6069c0a0864d0c9600d40198e2904de0ed42dd8a2e806b01540f5802d0c96194476b8f071c763a5c2c3803480ab015400e80071a190156016801d034e05d432583b5079e0542016c62f0c5616841cc80218d2605d40d3801d0c9a192c32781e103b234446868ce3000e00840e183a3060633da010c007003a05d40d3825319fe19343258e71168a33dc67585690b8a32e200ec1a702ea18bc3158081079e007401081df0b4100860d3814101660fc404081750d2606d40e18e7104a606f4225826f090a015445d81b0803b069c0a080b307e602040ba869304a606d40e18e710792008431881bd0eae18cc1148313066e08d4016864f003a19440758359079e15fc34a859b1c760b646e881ad1cb502ce04081a702ea1a4c12981b5038639c41e480210c6206f43ab863304520c4c19b8235005a193c00e865101d60d641e7857f026e39246af8dbd0b3602cc0c48e24837b02040d381750d26094c0da81c31ce2112c03881e4826f02040d381750d2606d40e18e7104a63adc22580710c9a192c76381bd168a3b140f28e4904de04da0dec081034e05d41e7862f0c5616820dac64d0c9e069c1d181da8363192c0d78e908103069c0a080811dae0f9477e4081834e05041fd83e71da1016e0d3814102ea1934317862b0c9e194410a805b0046079c41581d9143a0f34040405b842a05d40d881b500b606f46b281e519ee069c0a081fb9a1a07c61f78d06819316f406441e5834e05d40de8d6503b705040e6c1cd03ab0fec1f88ec4839b3afc0e4c3f31df900b6017802d1c0506f602d81a7028206f451580818102071e0e38cd719f5071e1ec83e719ed06f66a28d3707ce335202dc1e100b618ac31785a5034e193432581bd0066184471482da837b069c0a08d451dae28ac0de405b83c2069c0ba862f0c560f3c02d85a0836b06c410a81a702ea1a4c0da81cd039207840f58e411d1a071c7178ef30c5e18ac32586511d9a16942c28034839307340d881b5034e05040e48d031d9a0f9477641cd836206d410a81a7028206fc60081c9834e050473883e8837f069c0ba86931c8206fc0e3c2531ce2112a0dfc1eb03c2069c0a0864d0c5e18ac32586510b4a06fc76b8e87006a16bc02241bf834e05041ef83dd1df9) (ReplayFast.packedGroup 6 0x11626b8140805706bc0bf802b0fba260a015c02b035e00ec4c18133008a018403e842d00bd00ae14881af02fe00ec41c802b0636055c0ce8aed00c6068c0338b3f04ee260c3ee814106fe2fac4258dec80cf0a44032c6ab01e9018e01d815480570b3c01d81af02fe153c2a481690ece04340ad82e1160a019407c805f00550186247805b8ba6015202cc1a30539015e47d8b611d322efa000c001028d01560008e42809b00043ed404580022f12021c001065d00de000822e806b0004361403380021e32017c00119e500b600086128057000434c40218042344c8cf4029868603dc12d82a1098e144c5ad4023800212e2010caf71a910076434847c803316cc0a0401586fa397c0a04011802200540438b611791005600888fc80270dfc0a040118d5601ba000c64b00463a54016801100261a543498141002a04040008d6b05b20f8c1f78d630056357a000c0230c96193c4c080150022004c00c801d0002078c10a8101005e0504011864b0c9e19440468df11ce6367471981191d4e059c7108355163500660f4801280030504011801d0c9a192c3278001004228c450a837f011a3bf475f856100323a8a010c02f0026004400a81010d2a00049208159006e02140a080230c96193c010803500520204046887b183500a60b380328043050470980211c2e081443d84d718d500060098011002a0404017814100461a54325864f02be00a400080431bae348c709813b01aa0812021c6950026004400a8101005e057c01180c900520504325864f0ca2068c54c897714ea04d40b3808d0065000600e8d511ab2087400040298282004c326862b0c96193c3288631146228540d9837f1ad6357c26b803d0d92133c50f4015805e008c0088013003a1a54325864f0ca207a438480cd0c3600540f18089005100be011801100261a54325864f0ca2040c0f4916700ce1c2401e80290c36058491d40298d26007434a82470c9a192c16c8d511ab2357c0008569043a28c2011c0110026007434a86930046040c0f486a5035600a438482471a8a39ec70b821d119d00a600980110046040c3528029005e151c28b402f8c9e004c3158631080a3bf426488ea8047008c014c029005a00ba019c01d1d4e39cc1a48df0805f001c0a08efd09be0812014c011002618ac319816b0b8e1b72011c5491a950056009864f0ca204040734011802a03a400a81790d2a008c014814100d200440bf854f0a9205ac017801902d2056a00cc64d0c9e13ba008c0290c96194400a864f02f206740098061028200ec326862b0c6200cc00c86c91dd2133c15884d71ad63b446ce801109860acc77c816b1d4d00ce014864b0ca20054327819d028201a40858140805f00ec00e864b1cce379c6c78e9d069e066a011c029002a192c327865101ca352c00a8179002600a4030803b0c9a192c328802f008a00cc01181731c26068c417403382821934325864f0ca201a405c8ebf0d660e8c1828447030d00be00e801502f2004c014806102821934317862b0d2a192c32786930ca23504017824703ba3bf403480451d7e16bc36485a5076900be00e8e73002a00ec0118e13043a05ca011c02902820054326864f0ca2008c1d480691d7d00a600a802d02f1005600a802900260194748864b0c9e05b425d80ba805b019400940299d2e05040178141005600a4742402b802619343278e74802b0ef4009802b1d2e3a4423a8015003a3984325864f1cfa0ad430480ec8057004c0a08e9700563a1401e802d005f3a1c1f18e9080573a5c0a0802987de3a4200ac64d0c96193c094847b08f2050474b83a31d0a001c2824013826e004c636847b1cc9004e01780290026050400a83e507ee31b401584791d9900be009805b002900a602a8012802b050400a81fb19ed005609b801318da193432783a308f20152009cd07003a19343278013002a39cc75f83a31ce20d942198d41105600a4709401583920502009c1410c9a193c009801480570504326864f002b0e8c622401382823114768814107c2004c636862b0c623bb423c8441099e0b8a009cc6d0c9a18ac3278631026e05d40098141002a00ac2648c450746110423c833b033100ae009814102ea04dc636864d0c9e00ac23c83a3039900ae009814102ea073400a801302ea04dc00e864d0d2a193c1d1844706ca359426e882b008600840408d411ad600ac7348df08043015470940159df2004c0a0817507f63c02009cc6d026e18c43158015099200bc0a8847b0c96004c23b83d3004205d400e86950c5a1a4c20582e51a9600cc35e82511cee3b4c7808eab1dca02941268aed08b614d405980751c6e01ac897403398da04dc318862b002a13240178151081611dc13d864d0c9e08041b081b7008e00ca017c013002a0f4c0ba804d003a3be47398ea71da20294126846101ba1b442a04013802a004c1bc840a802700541e9817502c6059c0178d9d1df237c47688013168d00be00a840b18da04dc23b863106c21af4326864f040218ac264847b07a60084167817508ce1a54325865102a202640318107017e3ba4099815b00e210fc3ca87510e3e00bc6cf8d971af235d46c9853709ea38fc638402f803a36d43078db31b9a37042a0801380261b4200ac3d302ea04dc636801d0802015c0178d8f1d82399c75f84bf014a00540b380b51b79)))) (q (q (ReplayFast.packedGroup 6 0x4c2099c337002101861688060826310ac008412d8066260a094c017130502e618b827f03f1005e00b80b91a9101de0a580770faa052c2d88723071a031c4b782310252084205bc0b708560cda094c14b05bd04560a48d48821326dc3794107809e0b4408440cf85ca16c2026c04d1305031624484ac817300343d040b180261e82043c04500261e7a024c05b0182012a023cf4907da3c4201ec6a30b8a088a017c02f04aa021a017c9830162011c01e80c5005e05f4083402f810e02c405c8d65026200bc01e8049019e077c30c40cf819e07d2062c0b1073a031205cc53b01631c2c1e180b9016211fa05cc12d001a1e84043870b07861bac6938de90de6155401c8d65147a00bc094846706f20d8c05f8115066e02e40084115801a1e8401980b3014a369c07081150ef103862aa80b3019a02940708da6817302e46a38055014e029424684390b521092096c3c3018b1c2c23f402f810e1c2c10c812d0786074c33780c51aca22bc2d18d0f1a4e49fc01740c583a614fc1d38ac1018a25ba096c1d304320e741d08283026104a63858087025a086409441318b461844479412d8e1604b41ce803d010e14ec6b28049025218e4321859f0c2207d4067815708fd04b6043812d03a244c4094412d8e16021c09486390c86124c601412984c216c208ac1110021021e08a80871a91045604381150d521aac5b088fe822b021c08a8b61128d045635b8b61121502a605f80a1800e0d8a043c129072a028404380a9022a1ad401c8a6c822b16ac35a803914dd02a623d80a9007229ca054c47b0d560532043c47b010e052c05481fd0d4e2d844a640a981521ad42d58114815302a45b089068153328c3558c891992154c05f89930e9a3b2c09680d90a91021e3d080a9010e1aac13440a1825211ec1ca8d3b08f6254c0508753162902862d580a0825304a45b08131001a06a40058132826304c4099c9030d562542098c019001612041cd81fc825b1514095c16100d104a6094800d07361202094c0b500161e8204cc3d3013104961e984ea82470ec40a0411987aa0502089c3df028104361ee814082170f6c0a040fd87c2050207cc3e5028103c61f8814081db0f640a040e987ae0502073c3f7028103961d9814081c716e40a040df89e604c2008c33f00210376096801081b7109c00840d98a56004206ac68b0021032632e82628187055c0d7409ba1e6130480640638136030c031893681871604116409b825624dc25f911080c7049425f8583221d009e031802681130df40a04077802e1e8202fc1710281017684a909109ea407202ac27704ea018201bc87f14d6227200dc0b5001a1e840a0873d08ce357200bc98300aa352400d81410aca0224379897b0fa216a406a8011002e029403b843908ce00dc441872300ba1f542b3854f0166459c6dd821f1b4e1df40ca4037811201544bd87d10b5210e423385550a86178c3e491871a921c546a180c90a2204e44af40178de60354008808900aa25ec3e491871a92006c2b285d108f2151c43d8c330a22036444187150822026c23285b1093a0d9472380c300be005c01b40d980ba47ec3ea40d59a92175c6a4873f082214a404480550de625ec3e885a91afe0292044c01b02820de41bf82a28107317404640718ade1eb43128dae80ab260c379819f1a92006c0a080cd0166174c00b8055002209bc11f824703ee01c404482bd0149006e6a480391306072c008847b01aa351c06d89050106006c39183c501660de405a81a10fa617c414e829b01ea189c35580d88107220c245808281b702fc3ea8883018216c463e8da681b3154c0d087c90fa62bc42f882d305ed035e70085b081ab260c20680b3019b068c14f40c98916064a044c555083228d41be83ac8057019c35480888003000401540638002018a05dc001028501de0008076817300040c1400f8002003a05ac001076902b600080ac8167000461e40838002020a053c001050d02960008d7c813300042744091800213b2046c001167d02260008bd4810f00045f7408580022e7a040c00114c101f60008a5680eb00044fe406f80022912033c00117e501860008ace80b7000455d404f8002269a025c0011389009e00089cc801716bc0a040019a9625fc0068000801340ac87a84f521d9001e24a80108003220407480910672002c3fe87cb00ea0004004819f0ada18943a78039052e048a000c09100161ff43e5833900b6019c190804f000215c41bc80df0246169c05f802704760572000c19f00c2024400587fd0fc61f2c02d8007092a004432386430c7e18e403780670aaa2c2451a814103ee012c89881cf00010186033804f0ba62fa2027c067000e18fc280805a804f001c323805b014e024400587fd0f960ce42b8812306f2169c05f830c800f024402d8075000e002403383210672002c3fe87cb00c2174c027826f098a39142168763004d018602d8be9104e1882003c19f0072001c048800b0ffa1f2c3a7806080b702444bf867511060ce400587fd0f96016c0cf820f00df1ac403a8a0680b7002c3fe87a500de050402d807d0021016e033807500120c8402d40758cea01d44c1407d832212a203ac06704de0af46a5406f944a019a035c33b002101a667a801080cf019c16481a31ba5019e01c809100161ff43a787cb067200ec030c33d0245) (ReplayFast.packedGroup 6 0x260078385004210a400d800f00420e1403280ff169200bc0b2816100b60164031847b030221a40b1800880c7008402d80590c76059403b84830072006c02185f301fe05840bd829302c6075c45a8062801f003c000839b22ce01dc021848100bd003e03b804322ce017c007916709621104017816502c2011c008400f8036459c01c84b101fe27cc15481450022003c175802f008f04f402380f900e1003e03b9167001d01ce167801a80e3442488984f5205901be354890a80c70d0c031406d80de01b4073810d1e4901be79390df01f243ba036cf2901fa4382031c0f7098e096c0318b5a80a301dc1e886e114850006028800080d71a74000404180820002033cca300010196057800080c3344c000405ba30a000202cc66b00010156333800080a700040a584b4809f00c410e8727146e114c3a281a501c6490a026c6c512920492025c001000e0afc1c2869c809301dc017800e808b01dc63d836e801b0034000404384aa000201fcb11000100f65ab80238296000200ec023003900ae0158dab128d00ae28e802a807700ec01e8f2501e2438201ec0e902163ca201dd0db1e4603e486c402b8a2a24b2013cb6100010026047800880371a240004015800202bc028847c801f00048c2866700bd0036028810e8003045416f8d49002a011400087a1001a01dc4c1802700360ddc02d803b001e09bc015832b04ee054c044834b007e0f3c06790b2801f009c00d800f002a1bcc35580270036016c00a80450f42054c165808901f5006e01c8d470056005402287a1014a1aac0448043130600f43d08045014a02240158277001a055c0d780270ba6131405d86f301aa00fc20c85fd003500ae013802a807b009c01c80151a8e317401c801500ca005402287a1014a1aac044803d008701bc07d86f2807b260c013803d0f42011405280891b4e003403b80a704ee1bcc2aa89b7033e010c2ee8092808709bc147838303ee001c11e826d0eea0ae201ec26f0ba6011408f402b98ba0052013c0391a8e00540328027025a013402280490149009e09680b2802b00e401e87bb0b62009c0278067002a04b4022808d04ee003403b80570056010c1b182bf017e27cc0638133091a147434240438056009c0278015025a0234033800d00ee015c00086390c7e191c00384990086147408b80df0e5e408c1728376807b0054013812d007200f2015c9831a921c5c00a4027801a005401580550b6100566a48015009a011404287a1001a030c01c87bb00960224013404b9cbe260a00ac039008a1e840428d4900ea1eec4c18015009200ec17b86f3008a1e8400680e10152022a024c00d0f42260c00a81a3008a1bcc07080a9031d01160c58d48807b01140254027811a01d40d1803c8003352414f805304ee009c024804d000200343d0807700aa260c05384c501761bcc06a855500b2029400a841901921c5c01f80ac80b30a7c013804913060004006804d00aa02ec03b80a700a609dc3d0802100fe1a3c0728379007e02d202ac0d302fe34641a24053804e01340414049804e013404182df053e09dc3d080b30346000437989b701da2b7a01ec27702110006013800d035e000401c8157105d000601380011a91009e3d0800d007a00ec01c80f5008a012c09680271a8e012400386ab06c60bdc15f80bf04ea0de460586f28093260c6a48905007a00e4022804b025a260c0248104809700ec040806101190116006807700720ac407a803b05ea0ddc022806b0a3a041c02a872e808b0bd46a4800d000e06bc15f8363018e04cc1b3803901ea01143538905060900f601e89830ba601b43d08d49014a005413786170c3a177423386f30262036476f85b0807f11bc0cf8108807b260c0598da700da02943d0803d002a352201ec03d009605bc03985ff00a61e8400680771a92029c06687dd02461bcc2aa803f0449012e039804b00da1e8400680cd0092001c02c84110022044409f870f0d0625ec379404b80da012a01ec06d130600f4025c04b00de054c039800d00ce1e846a480cd002a012400386f30aaa25ec2a182250fa210441aa857b149e0042024c7a11a920054024403d930601b43d0800d00ee02cc6a480a71b4e03340528015007a012607086f2807b01cc32e8d49002a012402c86f312f61f243e9880d0bde00f202cc00d1a9200543558dbb0f2a016401c87ba8093003400385110d3601a4024811108221fac63986f280db01c403687a11306352405980cd0de6155452987c90a1e248202dc03900b61eec195808080e301b4006802101da260c3d08d49123e22e42ee84110de631cc2aa87e501661a0c066856e80db35240f6898280d7123402d808112da01f428e818c80b3001c5714049800e01aa022c007016d005e244865d084500364c18017016200e46a38d4911061aac022800d01ea1e8c3d687a11d7217c40368c5d025a0134059804900b101b66a4800d0f4228cc38f87590b62369c05f819f034602cc43780970389005e058803901e6019c3dd806d011a005c0538d490912197400687a1008a1e8c5e185550de501166a48017014e03048bd80451b4d01b6079812d0252015c244807500721eec0588d49001a1e8402681a300da368403884ac8163352444185b106f2003406880b0808b035c02240c181820312098c41908721ecc63940b7816e)) (q (ReplayFast.packedGroup 5 0x6403d86070cc2004407290791f7e42e410e8127047a00cc26581f70b7e177c00f4019800a001c031870900ee0f3c004801d004240dc821905b1f0601fc00c4021800a001c031870900ee0f3c004800305ea044c7bf9035208202ac018821d0c1601fc81c811d0496061408d8079013e1b9c81e843320b200d482f401d800a001c03b83cf0012418482e8119074a415a00cd03b0496061402787288023006400585bf0002195a003c005000e225c2fe8080801f000c4348896800b0044013807700720014030800312220d8c02f827d001e00746a9400f80220114008800500c201dc15f805f0092003c023401180ee12d4008800500c201dc02d82bf005e005400180330242359431d868d0bfa00840fc9177005a00a2010c00310d201dc13e8009124a0194013805d00562d643039064802b009c69a40118042120c030891106c6000c43480110172009c6a94011800600cc3468307168645d401681ee801f110400a89f2800b018403b800f00221ddc00280251aee102a012c07708fe017a002c00301b6001444b400f81ba000a004c04300c201dc15f8363004a31ec0074003807e000c013806f0d6e000a003c40700b1000e0018027011d000e1a18007000600dc0048043094a01143ef854500760284186812102c20144025804c80a343a487884f52051013604887af23ee013407c90e3200a2dfc7f5404d9e563c3c5bf8f0c8077010c022800f007500de0018343009a019c01b803b003600bc79690f301f24392026c54f001301dc003819700ad000e03b800700ae000c004854f032d002601280588007001c1a184a500b618e41b182bf001200bc20390f3201a3cb4827809901461ebc02691f70005001e1a1800700a6016c31c82bf08020142029c0070686016c31c8055057e0114028c02f0136439201dc01b007500de03b8d65148601aa003c0370fbe00dc1a18043000e0094022806d009701d41d24007808601dc15f800704fa014405e4037868601dc2a780370086014c0108b33017a012c3bb898b0832009c01590ea80a7010c02280bc806f225c1a1807704fa001c02180a1057e014405f8039006e0444008836716d6014c036807d0749014e021861d00e2014a020c0010d561aa4480804111fd0166655805a805300fc4b2402580ce00261c2807700860f441c2807700b20e5c0218009080e01fc01f816100d204bc06581650a8e00940b180ef0bfa00a2034c16500d100de0398036810b01cc0bb401b8a46006a041c07317f1020629e801a80ff078c00d407d8202006a03ac103003501c60f5801a80cb077c00d406383d2006a02cc0ff0035002600481650255) (q (ReplayFast.packedGroup 3 0x5c355874d11fe020c38b88c08033005401380071216251c38b8c15119d004600180270129003e00180010012009c0038095002a00342a98275004e003c48585db002e1c5c3a680831181003e00685530cc61aac2448275004e305456588cf0702226c48d400d8046009c66f40018002009c0d44009804e00fc0f988e2800f009c0e0400180020052002c0eb0007010c0048003000a016c2a4863b000e0c6c1874007804e34d40028027000e00e4004887b0019001e0048005004e1f7469a400580c20014003807d06c5001e0038005002201c4007401180c2006c1ab82b8801f001400380630e1201dc1e7800f0006) (ReplayFast.packedGroup 2 0xe402180030d56009c000895080070004021802712050006003800904ea0004006800b001e021c0018553002a15fc0798005013a25a450b400f801e000c01e400f801e0004006800b000e00240098085002a009c020400f804e008c499400d801a003c0008553000e002413a8015004e004424484d50032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36327 : (runProg 6 (evenMask 217) (s36327,get4 s36327 0) p36327).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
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
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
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
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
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
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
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
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h64 h75 h79 h84 h96 h108 h110 h116 h117 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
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
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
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
  have good : Claims4 f s36327 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3862,(R Z7232 u75 75),(R u1 Z4 1)⟩,⟨Z1044,Z5247,Z1044,Z1044⟩,⟨Z1845,(R Z5671 u127 127),Z1845,Z1845⟩,⟨Z2884,Z6368,Z2884,Z2884⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z4551 u127 127),Z7591,(R (R Z294 u69 69) u72 72)⟩,⟨(R u121 Z1270 121),Z5361,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2079 u72 72) u103 103),Z5805,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R Z3095 u58 58),Z6534,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z586,(R (R Z4832 u12 12) u96 96),(R Z7810 u116 116),Z586⟩,⟨Z1475,Z5479,Z1475,Z1475⟩,⟨Z2332,Z6008,Z2332,Z2332⟩,⟨Z3430,(R Z6702 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R (R Z810 u72 72) u96 96),Z4958,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1729,(R Z5587 u96 96),Z1729,Z1729⟩,⟨Z2619,(R Z6188 u75 75),Z2619,Z2619⟩,⟨Z3645,Z6940,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4071 u96 96),(R Z7351 u116 116),(R u65 Z32 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5284 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1894,(R Z5706 u127 127),Z1894,Z1894⟩,⟨(R u57 Z2941 57),Z6412,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4699,Z7652,(R u7 Z338 7)⟩,⟨Z1322,Z5397,Z1322,Z1322⟩,⟨(R u121 Z2126 121),(R Z5837 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3231,Z6576,Z3231,Z3231⟩⟩,⟨⟨(R Z625 u15 15),(R Z4862 u12 12),(R (R Z7849 u108 108) u116 116),(R Z625 u15 15)⟩,⟨(R u126 Z1546 126),(R Z5504 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2418,Z6044,Z2418,Z2418⟩,⟨Z3489,(R Z6846 u116 116),Z3489,Z3489⟩⟩,⟨⟨Z873,(R Z4985 u96 96),Z873,Z873⟩,⟨Z1758,(R (R Z5607 u96 96) u127 127),Z1758,Z1758⟩,⟨(R Z2661 u116 116),(R Z6224 u75 75),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3696,Z6979,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4267,Z7437,(R u65 Z67 65)⟩,⟨Z1125,Z5310,Z1125,Z1125⟩,⟨Z1951,Z5741,Z1951,Z1951⟩,⟨(R u121 Z2960 121),Z6448,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z459,(R (R Z4771 u12 12) u96 96),Z7734,Z459⟩,⟨Z1372,Z5420,Z1372,Z1372⟩,⟨Z2198,(R Z5862 u127 127),Z2198,Z2198⟩,⟨Z3321,Z6618,Z3321,Z3321⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4885 u12 12) u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u79 Z1591 79),(R (R Z5520 u96 96) u127 127),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2472,(R Z6086 u108 108),Z2472,Z2472⟩,⟨Z3545,(R Z6874 u108 108),Z3545,Z3545⟩⟩,⟨⟨Z915,(R (R Z5053 u117 117) u127 127),Z915,Z915⟩,⟨Z1793,(R (R Z5624 u96 96) u127 127),Z1793,Z1793⟩,⟨(R Z2690 u20 20),Z6266,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3754,(R Z7023 u108 108),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4435 u96 96),(R Z7481 u116 116),(R u84 Z181 84)⟩,⟨Z1197,Z5338,Z1197,Z1197⟩,⟨(R u7 Z1995 7),Z5777,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3032 57),Z6494,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z486,(R Z4799 u12 12),(R Z7778 u108 108),Z486⟩,⟨Z1423,(R Z5438 u96 96),Z1423,Z1423⟩,⟨Z2253,Z5972,Z2253,Z2253⟩,⟨Z3375,(R Z6658 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z4925,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u1 Z1677 1),Z5559,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2548 121),Z6140,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3586,Z6895,Z3586,Z3586⟩⟩,⟨⟨(R u84 Z1002 84),Z5224,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1825,(R (R Z5643 u96 96) u117 117),Z1825,Z1825⟩,⟨Z2827,Z6308,Z2827,Z2827⟩,⟨Z3801,Z7090,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3868,(R (R Z7261 u75 75) u108 108),(R u1 Z10 1)⟩,⟨Z1054,Z5260,Z1054,Z1054⟩,⟨(R Z1867 u116 116),Z5691,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u64 Z2896 64),Z6376,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R Z298 u69 69),Z4595,(R Z7603 u116 116),(R Z298 u69 69)⟩,⟨(R u121 Z1277 121),Z5367,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2086 57),(R Z5815 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),Z6544,(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R (R Z595 u75 75) u108 108),(R (R Z4836 u12 12) u96 96),(R Z7821 u116 116),(R (R Z595 u75 75) u108 108)⟩,⟨Z1484,Z5486,Z1484,Z1484⟩,⟨(R Z2344 u110 110),Z6018,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3446,(R Z6712 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z823 1),(R Z4965 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1743,(R Z5591 u96 96),Z1743,Z1743⟩,⟨Z2634,(R Z6196 u75 75),Z2634,Z2634⟩,⟨Z3656,Z6950,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4197,(R Z7366 u108 108),(R u1 Z36 1)⟩,⟨Z1105,Z5292,Z1105,Z1105⟩,⟨(R (R Z1919 u69 69) u103 103),Z5712,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6422,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4731 u127 127),(R Z7663 u108 108),(R u7 Z342 7)⟩,⟨Z1338,Z5405,Z1338,Z1338⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5849 u117 117) u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z6588 u108 108),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z635,(R (R Z4867 u12 12) u127 127),Z635,Z635⟩,⟨Z1555,(R Z5508 u127 127),Z1555,Z1555⟩,⟨Z2428,Z6056,Z2428,Z2428⟩,⟨Z3501,(R Z6852 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u84 Z892 84),(R (R Z4990 u96 96) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1762,(R Z5611 u96 96),Z1762,Z1762⟩,⟨Z2665,Z6234,Z2665,Z2665⟩,⟨Z3712,(R Z6988 u108 108),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4291,(R Z7449 u108 108),(R u65 Z71 65)⟩,⟨(R u7 Z1132 7),Z5316,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1966,(R Z5748 u117 117),Z1966,Z1966⟩,⟨(R u121 Z2964 121),Z6462,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z472,(R (R Z4780 u12 12) u117 117),(R Z7744 u108 108),Z472⟩,⟨(R Z1391 u75 75),Z5426,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R Z2236 u108 108),(R Z5867 u127 127),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3325,Z6628,Z3325,Z3325⟩⟩,⟨⟨Z681,(R (R Z4890 u12 12) u117 117),Z681,Z681⟩,⟨Z1614,Z5534,Z1614,Z1614⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z6100,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,⟨Z3550,(R Z6881 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R Z941 u20 20),Z5198,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1813 u67 67) u103 103),(R Z5630 u96 96),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6278 u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3775,(R Z7031 u108 108),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4451 u96 96),(R Z7510 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1206,(R Z5343 u96 96),Z1206,Z1206⟩,⟨Z2035,(R (R Z5785 u117 117) u127 127),Z2035,Z2035⟩,⟨(R u121 Z3047 121),Z6504,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z490,(R (R Z4812 u12 12) u127 127),(R Z7783 u108 108),Z490⟩,⟨Z1430,(R (R Z5442 u96 96) u127 127),Z1430,Z1430⟩,⟨Z2263,Z5980,Z2263,Z2263⟩,⟨Z3384,(R Z6668 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z4934,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u65 Z1694 65),(R Z5565 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2576,Z6152,Z2576,Z2576⟩,⟨Z3594,(R Z6899 u116 116),Z3594,Z3594⟩⟩,⟨⟨(R u84 Z1010 84),(R Z5235 u96 96),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1829,(R (R Z5647 u96 96) u117 117),Z1829,Z1829⟩,⟨Z2833,Z6320,Z2833,Z2833⟩,⟨Z3808,Z7137,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3983 u12 12),(R Z7277 u75 75),(R u1 Z15 1)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5267 u127 127),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1871,Z5695,Z1871,Z1871⟩,⟨Z2914,Z6384,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z306 7),Z4639,(R Z7621 u116 116),(R u7 Z306 7)⟩,⟨Z1288,Z5373,Z1288,Z1288⟩,⟨(R u57 Z2102 57),(R Z5822 u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3199 126),(R Z6554 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z599,(R Z4842 u12 12),(R Z7829 u108 108),Z599⟩,⟨Z1497,(R Z5495 u117 117),Z1497,Z1497⟩,⟨Z2401,Z6026,Z2401,Z2401⟩,⟨Z3455,(R Z6777 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u65 Z847 65),(R Z4975 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1750,(R (R Z5597 u96 96) u127 127),Z1750,Z1750⟩,⟨Z2651,(R Z6204 u75 75),Z2651,Z2651⟩,⟨Z3671,Z6956,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4211,(R (R Z7393 u108 108) u116 116),(R u1 Z41 1)⟩,⟨Z1110,Z5301,Z1110,Z1110⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z5723,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z2952 121),Z6432,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4739 u12 12),(R Z7684 u108 108),(R u1 Z389 1)⟩,⟨Z1346,(R Z5411 u127 127),Z1346,Z1346⟩,⟨Z2171,Z5854,Z2171,Z2171⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6600,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R Z650 u69 69),(R Z4874 u12 12),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1564,(R Z5512 u96 96),Z1564,Z1564⟩,⟨(R (R Z2448 u103 103) u127 127),Z6068,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3517,Z6858,Z3517,Z3517⟩⟩,⟨⟨(R u84 Z901 84),Z5027,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1770,(R Z5615 u96 96),Z1770,Z1770⟩,⟨Z2671,Z6248,Z2671,Z2671⟩,⟨Z3726,Z7003,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4319 u96 96),Z7463,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1141 7),Z5322,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1976 u110 110),Z5754,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6472,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z478,(R Z4784 u12 12),(R Z7752 u116 116),Z478⟩,⟨Z1395,(R Z5430 u127 127),Z1395,Z1395⟩,⟨(R (R Z2240 u75 75) u108 108),(R (R Z5871 u117 117) u127 127),(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨Z3351,(R Z6638 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z690,(R (R Z4897 u12 12) u127 127),Z690,Z690⟩,⟨(R u64 Z1624 64),Z5543,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2507,Z6114,Z2507,Z2507⟩,⟨Z3566,Z6887,Z3566,Z3566⟩⟩,⟨⟨(R u84 Z947 84),Z5208,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R Z5634 u96 96) u117 117),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u126 Z2812 126),(R Z6286 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3782,Z7060,Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z247,(R Z4459 u96 96),Z7539,Z247⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R Z5348 u96 96) u117 117),(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨Z2054,Z5789,Z2054,Z2054⟩,⟨(R u121 Z3060 121),Z6516,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R Z4824 u12 12),(R Z7791 u108 108),(R (R Z514 u12 12) u15 15)⟩,⟨(R u84 Z1440 84),Z5456,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2267 u12 12),Z5990,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3390,Z6680,Z3390,Z3390⟩⟩,⟨⟨Z774,(R Z4939 u96 96),Z774,Z774⟩,⟨(R u65 Z1701 65),Z5575,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6164 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3610,Z6920,Z3610,Z3610⟩⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R Z5239 u96 96),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1833,(R (R Z5651 u96 96) u127 127),Z1833,Z1833⟩,⟨Z2840,(R Z6334 u108 108),Z2840,Z2840⟩,⟨Z3833,Z7149,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4023 u12 12),Z7299,(R u65 Z21 65)⟩,⟨Z1079,Z5277,Z1079,Z1079⟩,⟨Z1879,Z5700,Z1879,Z1879⟩,⟨(R Z2928 u128 128),(R Z6396 u116 116),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z4671 u127 127),Z7637,(R (R u7 Z317 7) u15 15)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5380,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2119 121),(R Z5831 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),(R Z6564 u116 116),(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩⟩,⟨⟨Z618,(R Z4857 u12 12),(R (R Z7838 u108 108) u116 116),Z618⟩,⟨(R u126 Z1535 126),Z5500,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2409,(R Z6036 u75 75),Z2409,Z2409⟩,⟨Z3470,Z6823,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z854 65),(R Z4981 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1754,(R Z5602 u96 96),Z1754,Z1754⟩,⟨Z2657,(R Z6212 u75 75),Z2657,Z2657⟩,⟨Z3677,Z6975,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4251 u127 127),Z7416,(R u65 Z63 65)⟩,⟨Z1119,Z5305,Z1119,Z1119⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5737 u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2956 121),Z6440,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4747 u12 12) u117 117),(R Z7716 u116 116),(R u65 Z421 65)⟩,⟨Z1355,(R Z5416 u127 127),Z1355,Z1355⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z5858 u117 117),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3317,Z6608,Z3317,Z3317⟩⟩,⟨⟨Z657,(R Z4881 u12 12),Z657,Z657⟩,⟨(R Z1574 u15 15),(R Z5516 u96 96),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R u64 Z2462 64),Z6076,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3527,Z6864,Z3527,Z3527⟩⟩,⟨⟨(R u84 Z905 84),Z5045,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1788,(R Z5619 u96 96),Z1788,Z1788⟩,⟨Z2678,Z6256,Z2678,Z2678⟩,⟨Z3737,(R Z7012 u108 108),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4411,Z7468,(R Z163 u12 12)⟩,⟨(R u7 Z1148 7),(R Z5326 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1987 7),Z5768,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3022 57),Z6484,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z482,(R Z4793 u12 12),Z7769,Z482⟩,⟨(R (R Z1415 u12 12) u20 20),(R Z5434 u96 96),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2245,Z5960,Z2245,Z2245⟩,⟨Z3357,(R Z6648 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R Z701 u110 110),(R Z4901 u12 12),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1659,Z5551,Z1659,Z1659⟩,⟨(R u121 Z2535 121),Z6126,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3575,Z6891,Z3575,Z3575⟩⟩,⟨⟨(R u84 Z997 84),Z5220,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1821,(R (R Z5639 u96 96) u117 117),Z1821,Z1821⟩,⟨(R u126 Z2818 126),Z6296,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3789,(R Z7078 u108 108),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z270,Z4491,(R Z7550 u116 116),Z270⟩,⟨(R u57 Z1248 57),Z5352,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2070,(R Z5795 u127 127),Z2070,Z2070⟩,⟨(R u64 Z3088 64),Z6524,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R (R Z518 u12 12) u15 15),(R (R Z4828 u12 12) u96 96),(R Z7799 u108 108),(R (R Z518 u12 12) u15 15)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5466,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6000,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3424,(R Z6690 u108 108),Z3424,Z3424⟩⟩,⟨⟨(R u79 Z785 79),(R Z4951 u127 127),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1712,(R Z5581 u117 117),Z1712,Z1712⟩,⟨(R Z2610 u116 116),(R Z6174 u75 75),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3620,(R Z6930 u116 116),Z3620,Z3620⟩⟩,⟨⟨Z1025,(R (R Z5243 u96 96) u117 117),Z1025,Z1025⟩,⟨Z1837,(R Z5662 u127 127),Z1837,Z1837⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),Z6352,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩,⟨Z3854,(R Z7169 u108 108),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,(R Z7251 u75 75),(R u1 Z5 1)⟩,⟨Z1046,Z5252,Z1046,Z1046⟩,⟨Z1848,Z5673,Z1848,Z1848⟩,⟨Z2885,Z6370,Z2885,Z2885⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z4575 u117 117),(R Z7593 u108 108),(R (R Z295 u69 69) u72 72)⟩,⟨(R u121 Z1271 121),(R Z5362 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5806 u127 127),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),Z6536,(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z589,(R (R Z4833 u12 12) u96 96),(R Z7812 u108 108),Z589⟩,⟨Z1476,(R Z5480 u127 127),Z1476,Z1476⟩,⟨Z2336,Z6010,Z2336,Z2336⟩,⟨Z3441,(R Z6704 u116 116),Z3441,Z3441⟩⟩,⟨⟨Z811,Z4961,Z811,Z811⟩,⟨Z1738,(R Z5588 u96 96),Z1738,Z1738⟩,⟨Z2620,(R Z6190 u75 75),Z2620,Z2620⟩,⟨Z3647,Z6941,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4111,Z7355,(R u65 Z33 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5286,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1895,(R Z5707 u127 127),Z1895,Z1895⟩,⟨(R u57 Z2945 57),Z6416,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4707 u127 127),Z7654,(R u7 Z339 7)⟩,⟨Z1331,Z5401,Z1331,Z1331⟩,⟨(R u121 Z2128 121),(R Z5839 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3237 u61 61),Z6580,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u79 Z628 79),(R (R Z4864 u12 12) u117 117),(R Z7850 u108 108),(R u79 Z628 79)⟩,⟨(R Z1547 u96 96),(R (R Z5505 u117 117) u127 127),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R Z2423 u15 15),Z6046,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3491,Z6848,Z3491,Z3491⟩⟩,⟨⟨Z882,(R (R Z4987 u96 96) u117 117),Z882,Z882⟩,⟨Z1759,(R Z5608 u96 96),Z1759,Z1759⟩,⟨(R Z2662 u116 116),(R (R Z6226 u75 75) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3707,(R Z6980 u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4271,Z7439,(R u65 Z68 65)⟩,⟨Z1126,(R Z5311 u127 127),Z1126,Z1126⟩,⟨Z1954,(R Z5742 u127 127),Z1954,Z1954⟩,⟨(R u121 Z2961 121),Z6452,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4774 u12 12),Z7735,(R Z461 u12 12)⟩,⟨(R Z1388 u75 75),Z5422,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2207,(R Z5863 u117 117),Z2207,Z2207⟩,⟨Z3322,Z6620,Z3322,Z3322⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4886 u12 12),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),Z5523,(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,⟨(R u64 Z2474 64),Z6092,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3546,(R Z6876 u116 116),Z3546,Z3546⟩⟩,⟨⟨Z917,(R Z5055 u127 127),Z917,Z917⟩,⟨Z1794,(R Z5625 u96 96),Z1794,Z1794⟩,⟨(R Z2691 u20 20),Z6268,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3756,Z7024,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4439 u96 96),(R (R Z7484 u108 108) u116 116),(R u84 Z183 84)⟩,⟨(R Z1203 u20 20),(R Z5340 u96 96),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1996 7),(R Z5778 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3033 57),Z6496,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z487,(R (R Z4800 u12 12) u96 96),Z7779,Z487⟩,⟨Z1424,(R (R Z5439 u96 96) u117 117),Z1424,Z1424⟩,⟨Z2254,Z5974,Z2254,Z2254⟩,⟨Z3376,(R Z6660 u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z4928,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u1 Z1678 1),Z5561,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2556 u117 117),Z6142,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3589,Z6896,Z3589,Z3589⟩⟩,⟨⟨(R u84 Z1004 84),Z5227,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1826,(R Z5644 u96 96),Z1826,Z1826⟩,⟨Z2828,Z6312,Z2828,Z2828⟩,⟨Z3803,(R Z7091 u108 108),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3875,(R Z7262 u75 75),(R u1 Z12 1)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5261,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5692 u127 127),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2897,Z6378,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z302 7),(R Z4607 u117 117),Z7604,(R u7 Z302 7)⟩,⟨(R u121 Z1279 121),Z5368,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2089 57),(R Z5816 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6548,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),(R (R (R Z4837 u12 12) u96 96) u127 127),(R Z7823 u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨Z1487,(R Z5487 u127 127),Z1487,Z1487⟩,⟨(R Z2345 u110 110),Z6020,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3447,Z6713,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z840 65),Z4967,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1744,(R Z5592 u96 96),Z1744,Z1744⟩,⟨Z2635,(R Z6198 u75 75),Z2635,Z2635⟩,⟨Z3658,Z6952,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4201 u96 96),(R Z7368 u116 116),(R u1 Z37 1)⟩,⟨Z1106,Z5296,Z1106,Z1106⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z5715,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z2949 121),Z6424,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4734 u12 12),(R Z7674 u108 108),(R u7 Z343 7)⟩,⟨Z1339,Z5406,Z1339,Z1339⟩,⟨(R (R Z2159 u46 46) u58 58),Z5850,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6590,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4868 u12 12),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1557,(R Z5509 u96 96),Z1557,Z1557⟩,⟨(R u79 Z2431 79),Z6060,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3503,Z6853,Z3503,Z3503⟩⟩,⟨⟨(R u84 Z894 84),(R Z5011 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1763,(R Z5612 u96 96),Z1763,Z1763⟩,⟨Z2667,Z6236,Z2667,Z2667⟩,⟨Z3713,(R Z6990 u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z87,(R Z4299 u117 117),Z7453,Z87⟩,⟨(R u7 Z1135 7),Z5317,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1971 u110 110),(R (R Z5749 u117 117) u127 127),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6464,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z473,(R Z4781 u12 12),Z7747,Z473⟩,⟨(R Z1392 u75 75),(R Z5427 u117 117),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R (R Z2237 u75 75) u108 108),(R Z5868 u127 127),(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨Z3326,Z6632,Z3326,Z3326⟩⟩,⟨⟨Z683,(R Z4892 u12 12),Z683,Z683⟩,⟨(R u64 Z1615 64),Z5537,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z6104 u75 75),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3551,(R Z6884 u75 75),Z3551,Z3551⟩⟩,⟨⟨(R Z942 u20 20),Z5200,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1814 u67 67) u103 103),(R (R Z5631 u96 96) u127 127),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6280 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3776,(R (R Z7032 u108 108) u116 116),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4453 u96 96) u117 117),(R Z7518 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1207 u20 20),(R Z5345 u96 96),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2043,Z5786,Z2043,Z2043⟩,⟨(R u121 Z3048 121),Z6508,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z491,(R (R Z4813 u12 12) u96 96),Z7784,Z491⟩,⟨(R u84 Z1434 84),Z5444,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2264 u12 12),Z5982,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3385,Z6672,Z3385,Z3385⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z4935,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u65 Z1695 65),(R Z5568 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6154 u108 108),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3595,Z6900,Z3595,Z3595⟩⟩,⟨⟨(R u84 Z1013 84),(R Z5236 u96 96),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1830,(R (R Z5648 u96 96) u117 117),Z1830,Z1830⟩,⟨Z2836,Z6324,Z2836,Z2836⟩,⟨Z3809,Z7138,Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3991 u12 12),(R (R Z7287 u75 75) u108 108),(R u1 Z16 1)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z5271,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨Z1873,Z5696,Z1873,Z1873⟩,⟨Z2920,(R Z6386 u108 108),Z2920,Z2920⟩⟩,⟨⟨(R u7 Z309 7),(R Z4647 u127 127),(R (R Z7628 u108 108) u116 116),(R u7 Z309 7)⟩,⟨Z1290,Z5375,Z1290,Z1290⟩,⟨(R u121 Z2112 121),(R Z5824 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3204 126),Z6558,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z605,(R Z4847 u12 12),(R Z7830 u116 116),Z605⟩,⟨Z1498,Z5496,Z1498,Z1498⟩,⟨Z2402,Z6028,Z2402,Z2402⟩,⟨Z3456,Z6799,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z849 65),(R Z4978 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1751,(R Z5598 u96 96),Z1751,Z1751⟩,⟨Z2652,(R Z6206 u75 75),Z2652,Z2652⟩,⟨Z3672,(R Z6957 u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4221,(R Z7394 u108 108),(R u1 Z43 1)⟩,⟨Z1112,(R Z5302 u127 127),Z1112,Z1112⟩,⟨Z1924,(R Z5724 u127 127),Z1924,Z1924⟩,⟨(R u121 Z2953 121),(R Z6434 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4742 u12 12),Z7690,(R u1 Z392 1)⟩,⟨Z1347,(R Z5413 u117 117),Z1347,Z1347⟩,⟨(R (R Z2183 u108 108) u110 110),Z5855,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6602,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z652,(R (R Z4875 u12 12) u127 127),Z652,Z652⟩,⟨Z1566,(R Z5513 u96 96),Z1566,Z1566⟩,⟨Z2454,Z6070,Z2454,Z2454⟩,⟨Z3519,(R Z6859 u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u84 Z902 84),(R Z5028 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1773,(R (R Z5616 u96 96) u127 127),Z1773,Z1773⟩,⟨Z2672,Z6250,Z2672,Z2672⟩,⟨Z3732,(R Z7005 u108 108),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4367 u127 127),(R Z7464 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5323 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1981 7),Z5755,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3019 57),Z6476,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z479,(R (R Z4786 u12 12) u96 96),(R Z7755 u108 108),Z479⟩,⟨Z1398,(R Z5431 u96 96),Z1398,Z1398⟩,⟨(R Z2241 u75 75),(R Z5872 u127 127),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3352,Z6642,Z3352,Z3352⟩⟩,⟨⟨Z692,(R (R Z4898 u12 12) u117 117),Z692,Z692⟩,⟨(R u64 Z1625 64),Z5545,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u57 Z2509 57),Z6116,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3568,Z6888,Z3568,Z3568⟩⟩,⟨⟨(R u84 Z952 84),(R Z5209 u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1818,(R Z5635 u96 96),Z1818,Z1818⟩,⟨(R u126 Z2813 126),(R Z6288 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3783,(R Z7064 u108 108),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z267,(R Z4461 u96 96),Z7543,Z267⟩,⟨Z1235,(R Z5349 u96 96),Z1235,Z1235⟩,⟨Z2055,Z5790,Z2055,Z2055⟩,⟨(R Z3069 u127 127),(R Z6518 u108 108),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R (R Z4825 u12 12) u127 127),(R (R Z7792 u108 108) u116 116),(R (R Z515 u12 12) u15 15)⟩,⟨(R Z1443 u96 96),Z5459,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2295,Z5992,Z2295,Z2295⟩,⟨Z3412,(R Z6682 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R (R Z779 u12 12) u15 15),Z4942,(R (R Z779 u12 12) u15 15),(R (R Z779 u12 12) u15 15)⟩,⟨(R u65 Z1703 65),(R Z5577 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2596,Z6168,Z2596,Z2596⟩,⟨Z3611,Z6924,Z3611,Z3611⟩⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R Z5240 u96 96),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1834,(R (R Z5652 u96 96) u127 127),Z1834,Z1834⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6340,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,⟨Z3835,(R Z7163 u108 108),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4027 u12 12),(R Z7303 u108 108),(R u65 Z22 65)⟩,⟨Z1082,Z5278,Z1082,Z1082⟩,⟨Z1885,(R Z5702 u117 117),Z1885,Z1885⟩,⟨(R (R Z2929 u116 116) u128 128),Z6400,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4679 u117 117),(R Z7639 u108 108),(R u7 Z335 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5381 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2121 121),(R Z5832 u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 Z3219 64),Z6568,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z4858 u12 12) u127 127),(R Z7839 u108 108),(R Z620 u15 15)⟩,⟨(R u126 Z1536 126),Z5501,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2412,Z6038,Z2412,Z2412⟩,⟨Z3471,Z6841,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z856 65),(R Z4982 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1755,(R (R Z5604 u96 96) u117 117),Z1755,Z1755⟩,⟨Z2658,(R Z6216 u75 75),Z2658,Z2658⟩,⟨Z3679,Z6976,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4255,Z7418,(R u65 Z64 65)⟩,⟨Z1121,(R Z5306 u127 127),Z1121,Z1121⟩,⟨(R (R Z1948 u46 46) u54 54),Z5738,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2957 121),(R Z6442 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4748 u12 12),(R Z7723 u108 108),(R u65 Z422 65)⟩,⟨Z1358,(R Z5417 u127 127),Z1358,Z1358⟩,⟨Z2189,(R (R Z5859 u117 117) u127 127),Z2189,Z2189⟩,⟨Z3318,Z6610,Z3318,Z3318⟩⟩,⟨⟨Z663,(R (R Z4882 u12 12) u127 127),Z663,Z663⟩,⟨(R Z1577 u15 15),(R (R Z5517 u96 96) u117 117),(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨Z2463,Z6080,Z2463,Z2463⟩,⟨Z3531,(R Z6865 u108 108),Z3531,Z3531⟩⟩,⟨⟨(R u84 Z906 84),(R Z5046 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1789,(R Z5620 u96 96),Z1789,Z1789⟩,⟨Z2680,Z6260,Z2680,Z2680⟩,⟨Z3738,Z7013,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4419 u127 127),Z7469,(R Z164 u20 20)⟩,⟨(R u7 Z1149 7),(R Z5327 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1990 7),Z5772,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3029 57),(R Z6486 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z483,(R (R Z4795 u12 12) u117 117),(R Z7772 u108 108),Z483⟩,⟨(R (R Z1418 u12 12) u20 20),(R Z5435 u96 96),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2247,(R Z5962 u75 75),Z2247,Z2247⟩,⟨Z3359,Z6650,Z3359,Z3359⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4902 u12 12) u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u1 Z1663 1),Z5552,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2541 121),Z6128,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3581,Z6892,Z3581,Z3581⟩⟩,⟨⟨(R u84 Z998 84),(R Z5221 u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1822,(R Z5640 u96 96),Z1822,Z1822⟩,⟨(R Z2821 u117 117),Z6300,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z3793,Z7079,Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z290,Z4531,(R Z7557 u108 108),Z290⟩,⟨(R u57 Z1254 57),Z5353,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2073,Z5796,Z2073,Z2073⟩,⟨(R u64 Z3089 64),(R Z6526 u116 116),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R Z519 u15 15),(R (R Z4829 u12 12) u96 96),(R Z7801 u116 116),(R Z519 u15 15)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5471,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6002,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3425,(R Z6692 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u79 Z788 79),Z4952,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1723,(R Z5582 u117 117),Z1723,Z1723⟩,⟨Z2611,(R Z6176 u75 75),Z2611,Z2611⟩,⟨Z3633,Z6931,Z3633,Z3633⟩⟩,⟨⟨Z1027,(R Z5244 u96 96),Z1027,Z1027⟩,⟨Z1838,Z5663,Z1838,Z1838⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z6356,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,⟨Z3858,(R Z7220 u75 75),Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3864,(R Z7258 u75 75),(R u1 Z6 1)⟩,⟨Z1047,Z5256,Z1047,Z1047⟩,⟨Z1851,Z5678,Z1851,Z1851⟩,⟨(R u64 Z2887 64),Z6372,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4579,Z7598,(R (R Z296 u69 69) u72 72)⟩,⟨(R u121 Z1274 121),Z5363,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5807 u117 117),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6538,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R Z593 u75 75),(R (R (R Z4834 u12 12) u96 96) u117 117),(R (R Z7813 u108 108) u116 116),(R Z593 u75 75)⟩,⟨Z1479,Z5483,Z1479,Z1479⟩,⟨Z2339,Z6012,Z2339,Z2339⟩,⟨Z3443,Z6708,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z814 1),(R Z4962 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1740,(R Z5589 u96 96),Z1740,Z1740⟩,⟨Z2623,(R Z6192 u75 75),Z2623,Z2623⟩,⟨Z3649,(R Z6942 u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4119 u127 127),(R Z7358 u108 108),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5288 u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1897,Z5708,Z1897,Z1897⟩,⟨(R u57 Z2946 57),Z6418,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4711 u117 117),(R Z7656 u108 108),(R u7 Z340 7)⟩,⟨Z1336,(R Z5402 u127 127),Z1336,Z1336⟩,⟨Z2136,Z5841,Z2136,Z2136⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6584,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u79 Z629 79),(R Z4865 u12 12),(R (R Z7851 u108 108) u116 116),(R u79 Z629 79)⟩,⟨Z1553,Z5506,Z1553,Z1553⟩,⟨(R Z2425 u15 15),Z6048,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3498,Z6849,Z3498,Z3498⟩⟩,⟨⟨(R Z887 u20 20),(R Z4988 u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1760,(R Z5609 u96 96),Z1760,Z1760⟩,⟨(R Z2663 u116 116),(R (R Z6228 u75 75) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3708,Z6981,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4275,(R Z7440 u108 108),(R u65 Z69 65)⟩,⟨Z1127,(R Z5312 u127 127),Z1127,Z1127⟩,⟨Z1957,Z5744,Z1957,Z1957⟩,⟨(R u121 Z2962 121),Z6456,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z469,(R Z4775 u12 12),(R Z7737 u108 108),Z469⟩,⟨Z1389,Z5423,Z1389,Z1389⟩,⟨Z2226,(R Z5864 u117 117),Z2226,Z2226⟩,⟨Z3323,(R Z6622 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z679,(R Z4887 u12 12),Z679,Z679⟩,⟨Z1611,Z5526,Z1611,Z1611⟩,⟨Z2489,(R Z6094 u116 116),Z2489,Z2489⟩,⟨Z3547,(R Z6878 u108 108),Z3547,Z3547⟩⟩,⟨⟨(R Z938 u20 20),(R Z5056 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1799,(R (R Z5628 u96 96) u117 117),Z1799,Z1799⟩,⟨Z2735,Z6272,Z2735,Z2735⟩,⟨Z3757,(R Z7025 u116 116),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4443 u96 96),(R Z7486 u116 116),(R u84 Z187 84)⟩,⟨(R Z1204 u20 20),(R Z5341 u96 96),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u7 Z1997 7),Z5781,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3034 57),Z6500,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z488,(R (R Z4809 u12 12) u117 117),(R Z7780 u116 116),Z488⟩,⟨(R u84 Z1428 84),(R Z5440 u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2256,Z5976,Z2256,Z2256⟩,⟨Z3378,Z6662,Z3378,Z3378⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z4929,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u65 Z1689 65),(R Z5562 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,Z6144,Z2560,Z2560⟩,⟨Z3591,(R Z6897 u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u84 Z1007 84),(R Z5231 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1827,(R Z5645 u96 96),Z1827,Z1827⟩,⟨Z2829,Z6316,Z2829,Z2829⟩,⟨Z3805,Z7092,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3880,(R (R Z7263 u75 75) u116 116),(R u1 Z13 1)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5262,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R (R Z1869 u108 108) u116 116),Z5693,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2907,Z6380,Z2907,Z2907⟩⟩,⟨⟨(R u7 Z303 7),(R Z4619 u127 127),(R Z7614 u108 108),(R u7 Z303 7)⟩,⟨(R u121 Z1280 121),Z5371,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2095 57),Z5817,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6550,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z597 u75 75) u108 108),(R Z4839 u12 12),(R Z7825 u116 116),(R (R Z597 u75 75) u108 108)⟩,⟨Z1495,Z5492,Z1495,Z1495⟩,⟨(R Z2346 u110 110),(R Z6022 u116 116),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3451,Z6739,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z843 65),Z4968,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1746,(R (R Z5594 u96 96) u117 117),Z1746,Z1746⟩,⟨Z2637,(R Z6200 u75 75),Z2637,Z2637⟩,⟨Z3663,Z6953,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4203 u96 96),(R Z7381 u116 116),(R u1 Z38 1)⟩,⟨Z1107,(R Z5297 u127 127),Z1107,Z1107⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R Z5716 u127 127),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z2950 121),Z6428,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4735 u12 12),Z7675,(R u7 Z344 7)⟩,⟨Z1340,(R Z5407 u127 127),Z1340,Z1340⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5851 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6592,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4869 u12 12),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1558,(R Z5510 u96 96),Z1558,Z1558⟩,⟨(R u79 Z2434 79),Z6062,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3505,(R Z6854 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z895,Z5019,Z895,Z895⟩,⟨Z1764,(R (R Z5613 u96 96) u117 117),Z1764,Z1764⟩,⟨Z2668,Z6240,Z2668,Z2668⟩,⟨Z3715,(R Z6997 u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4303,(R Z7457 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1137 7),Z5318,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1974 u110 110),Z5750,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6466,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z476,(R Z4782 u12 12),Z7749,Z476⟩,⟨(R Z1393 u75 75),Z5428,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R (R Z2238 u75 75) u108 108),(R Z5869 u117 117),(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨Z3328,Z6634,Z3328,Z3328⟩⟩,⟨⟨Z684,(R (R Z4893 u12 12) u127 127),Z684,Z684⟩,⟨(R u64 Z1616 64),(R Z5538 u117 117),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R (R Z2505 u108 108) u128 128),Z6108,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3563,Z6885,Z3563,Z3563⟩⟩,⟨⟨Z943,Z5206,Z943,Z943⟩,⟨(R Z1815 u67 67),(R Z5632 u96 96),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R Z2745 u61 61),Z6282,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3778,(R Z7033 u108 108),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4455 u96 96) u117 117),(R Z7520 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1208 u20 20),(R Z5346 u96 96),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2052,(R Z5787 u127 127),Z2052,Z2052⟩,⟨(R u121 Z3058 121),Z6510,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z492,(R Z4817 u12 12),(R Z7785 u116 116),Z492⟩,⟨(R u84 Z1435 84),Z5447,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2265 u12 12),Z5984,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3386,(R Z6674 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u79 (R Z754 u75 75) 79),(R Z4936 u127 127),(R u79 (R Z754 u75 75) 79),(R u79 (R Z754 u75 75) 79)⟩,⟨(R u65 Z1698 65),(R Z5571 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6160,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3606,(R Z6911 u75 75),Z3606,Z3606⟩⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R Z5237 u96 96),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1831,(R (R (R Z5649 u96 96) u117 117) u127 127),Z1831,Z1831⟩,⟨Z2837,Z6328,Z2837,Z2837⟩,⟨Z3823,(R Z7141 u108 108),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3995 u12 12),(R (R (R Z7288 u75 75) u108 108) u116 116),(R u1 Z17 1)⟩,⟨Z1076,Z5275,Z1076,Z1076⟩,⟨Z1874,(R Z5697 u127 127),Z1874,Z1874⟩,⟨(R (R Z2925 u116 116) u128 128),Z6392,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4659 u117 117),(R Z7630 u116 116),(R u7 Z310 7)⟩,⟨Z1302,Z5376,Z1302,Z1302⟩,⟨(R u121 Z2115 121),(R Z5827 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3206 126),Z6560,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z606,(R (R Z4848 u12 12) u127 127),Z7831,Z606⟩,⟨Z1499,(R Z5498 u127 127),Z1499,Z1499⟩,⟨Z2404,Z6030,Z2404,Z2404⟩,⟨Z3458,Z6801,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z851 65),(R Z4979 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1752,(R Z5599 u96 96),Z1752,Z1752⟩,⟨Z2655,(R Z6208 u75 75),Z2655,Z2655⟩,⟨Z3674,Z6965,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4239 u117 117),Z7404,(R u1 Z45 1)⟩,⟨Z1114,(R Z5303 u117 117),Z1114,Z1114⟩,⟨Z1928,(R Z5731 u127 127),Z1928,Z1928⟩,⟨(R u121 Z2954 121),(R Z6436 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4745 u12 12),(R Z7693 u108 108),(R u1 Z398 1)⟩,⟨Z1349,(R (R Z5414 u117 117) u127 127),Z1349,Z1349⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z5856 u127 127),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6604,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z653,(R Z4876 u12 12),Z653,Z653⟩,⟨Z1568,(R Z5514 u96 96),Z1568,Z1568⟩,⟨Z2459,Z6072,Z2459,Z2459⟩,⟨Z3521,(R Z6861 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u84 Z903 84),(R Z5035 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1779,(R Z5617 u96 96),Z1779,Z1779⟩,⟨Z2674,Z6252,Z2674,Z2674⟩,⟨Z3733,Z7009,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z141,(R Z4369 u96 96),Z7465,Z141⟩,⟨(R u7 Z1145 7),Z5324,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1984 7),Z5759,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3020 57),(R Z6478 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z480,(R Z4787 u12 12),(R Z7761 u116 116),Z480⟩,⟨Z1401,(R Z5432 u96 96),Z1401,Z1401⟩,⟨Z2243,Z5954,Z2243,Z2243⟩,⟨Z3353,Z6644,Z3353,Z3353⟩⟩,⟨⟨Z695,(R (R Z4899 u12 12) u117 117),Z695,Z695⟩,⟨(R u64 Z1626 64),Z5549,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u57 Z2512 57),Z6120,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3569,Z6889,Z3569,Z3569⟩⟩,⟨⟨Z958,Z5214,Z958,Z958⟩,⟨Z1819,(R Z5636 u96 96),Z1819,Z1819⟩,⟨(R u126 Z2815 126),Z6292,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3784,Z7074,Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z268,(R Z4463 u96 96),Z7547,Z268⟩,⟨(R u57 Z1239 57),(R Z5350 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2067,(R Z5792 u117 117),Z2067,Z2067⟩,⟨Z3071,(R Z6520 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R (R Z516 u12 12) u15 15),(R (R Z4826 u12 12) u96 96),(R Z7794 u116 116),(R (R Z516 u12 12) u15 15)⟩,⟨Z1447,Z5462,Z1447,Z1447⟩,⟨Z2310,Z5996,Z2310,Z2310⟩,⟨Z3413,(R Z6684 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R (R Z780 u12 12) u15 15),Z4946,(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨(R u65 Z1704 65),Z5578,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2607 u116 116),(R Z6170 u75 75),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3613,Z6926,Z3613,Z3613⟩⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R Z5241 u96 96),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1835,Z5658,Z1835,Z1835⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z6344 u116 116),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨Z3837,Z7164,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4039 u12 12),(R Z7330 u116 116),(R u65 Z23 65)⟩,⟨Z1088,Z5279,Z1088,Z1088⟩,⟨Z1888,(R Z5703 u117 117),Z1888,Z1888⟩,⟨(R (R Z2930 u116 116) u128 128),Z6404,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),Z4683,(R Z7641 u116 116),(R u7 Z336 7)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5383,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u121 Z2123 121),(R (R Z5834 u117 117) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 Z3220 64),Z6570,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z621 u15 15),(R Z4859 u12 12),(R (R Z7844 u108 108) u116 116),(R Z621 u15 15)⟩,⟨(R u126 Z1544 126),(R Z5502 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2413,Z6040,Z2413,Z2413⟩,⟨Z3472,Z6843,Z3472,Z3472⟩⟩,⟨⟨Z859,(R Z4983 u96 96),Z859,Z859⟩,⟨Z1756,(R Z5605 u96 96),Z1756,Z1756⟩,⟨Z2659,(R (R Z6218 u75 75) u108 108),Z2659,Z2659⟩,⟨Z3689,Z6977,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4259,Z7427,(R u65 Z65 65)⟩,⟨Z1123,(R Z5307 u117 117),Z1123,Z1123⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5739 u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2958 121),(R Z6444 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z436 u75 75),(R Z4749 u12 12),(R (R Z7728 u108 108) u116 116),(R Z436 u75 75)⟩,⟨Z1361,(R Z5418 u96 96),Z1361,Z1361⟩,⟨Z2194,Z5860,Z2194,Z2194⟩,⟨Z3319,Z6612,Z3319,Z3319⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4883 u12 12),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1578 u15 15),(R Z5518 u96 96),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R u64 Z2464 64),Z6082,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3533,(R Z6867 u116 116),Z3533,Z3533⟩⟩,⟨⟨Z907,Z5048,Z907,Z907⟩,⟨Z1790,(R Z5622 u96 96),Z1790,Z1790⟩,⟨Z2683,Z6262,Z2683,Z2683⟩,⟨Z3739,Z7015,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4427 u96 96),(R Z7472 u116 116),(R (R Z165 u12 12) u20 20)⟩,⟨Z1182,Z5332,Z1182,Z1182⟩,⟨(R u7 Z1992 7),(R Z5773 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3030 57),(R Z6488 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z484,(R Z4797 u12 12),(R Z7774 u116 116),Z484⟩,⟨(R (R Z1419 u12 12) u20 20),(R Z5436 u96 96),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨Z2248,(R Z5964 u75 75),Z2248,Z2248⟩,⟨Z3372,Z6652,Z3372,Z3372⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4903 u12 12) u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u1 Z1666 1),(R Z5555 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),Z6136,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3583,Z6893,Z3583,Z3583⟩⟩,⟨⟨(R u84 Z999 84),(R Z5222 u96 96),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1823,(R Z5641 u96 96),Z1823,Z1823⟩,⟨Z2825,Z6304,Z2825,Z2825⟩,⟨Z3799,Z7086,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z291,(R Z4539 u117 117),Z7572,Z291⟩,⟨(R u121 Z1265 121),Z5356,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2077 u103 103),Z5800,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u64 Z3090 64),(R Z6528 u116 116),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z583,(R (R Z4830 u12 12) u96 96),(R Z7808 u108 108),Z583⟩,⟨(R (R Z1471 u30 30) u61 61),Z5473,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6004,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3427,(R (R Z6694 u108 108) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u79 Z791 79),(R Z4953 u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1724,(R (R Z5583 u117 117) u127 127),Z1724,Z1724⟩,⟨(R Z2612 u116 116),(R Z6180 u75 75),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3642,Z6938,Z3642,Z3642⟩⟩,⟨⟨Z1032,(R Z5245 u96 96),Z1032,Z1032⟩,⟨Z1839,Z5665,Z1839,Z1839⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),Z6360,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩,⟨Z3859,(R Z7221 u75 75),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3866,(R Z7259 u75 75),(R u1 Z7 1)⟩,⟨Z1049,(R Z5257 u127 127),Z1049,Z1049⟩,⟨Z1857,(R Z5679 u127 127),Z1857,Z1857⟩,⟨Z2888,Z6374,Z2888,Z2888⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z4587 u127 127),Z7599,(R (R Z297 u69 69) u72 72)⟩,⟨(R u121 Z1276 121),Z5366,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2083,(R Z5810 u127 127),Z2083,Z2083⟩,⟨(R (R Z3120 u108 108) u128 128),Z6542,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R (R Z594 u75 75) u108 108),(R (R Z4835 u12 12) u96 96),(R Z7817 u116 116),(R (R Z594 u75 75) u108 108)⟩,⟨Z1481,(R Z5484 u117 117),Z1481,Z1481⟩,⟨(R Z2342 u110 110),(R Z6014 u108 108),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3445,(R Z6710 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z817 1),Z4964,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1741,(R Z5590 u96 96),Z1741,Z1741⟩,⟨Z2632,(R Z6194 u75 75),Z2632,Z2632⟩,⟨Z3651,Z6947,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z35,Z4191,Z7362,Z35⟩,⟨Z1103,Z5290,Z1103,Z1103⟩,⟨Z1902,Z5710,Z1902,Z1902⟩,⟨(R u57 Z2947 57),Z6420,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4727 u127 127),Z7661,(R u7 Z341 7)⟩,⟨Z1337,Z5403,Z1337,Z1337⟩,⟨Z2151,(R Z5842 u127 127),Z2151,Z2151⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z6586 u108 108),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z632,(R Z4866 u12 12),(R Z7852 u116 116),Z632⟩,⟨Z1554,(R Z5507 u127 127),Z1554,Z1554⟩,⟨(R Z2427 u15 15),Z6052,(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3500,Z6851,Z3500,Z3500⟩⟩,⟨⟨(R u84 Z891 84),(R Z4989 u96 96),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1761,(R Z5610 u96 96),Z1761,Z1761⟩,⟨(R Z2664 u116 116),(R Z6232 u75 75),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3710,Z6986,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4283,(R Z7442 u116 116),(R u65 Z70 65)⟩,⟨Z1128,Z5315,Z1128,Z1128⟩,⟨Z1963,Z5745,Z1963,Z1963⟩,⟨(R u121 Z2963 121),Z6460,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z470,(R Z4777 u12 12),(R Z7739 u116 116),Z470⟩,⟨(R Z1390 u75 75),Z5424,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2232,Z5866,Z2232,Z2232⟩,⟨Z3324,Z6626,Z3324,Z3324⟩⟩,⟨⟨Z680,(R (R Z4888 u12 12) u127 127),Z680,Z680⟩,⟨Z1612,(R Z5531 u127 127),Z1612,Z1612⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z6096 u116 116),(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,⟨Z3548,(R (R Z6879 u108 108) u116 116),Z3548,Z3548⟩⟩,⟨⟨(R Z940 u20 20),(R Z5195 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1805,(R Z5629 u96 96),Z1805,Z1805⟩,⟨(R (R Z2740 u54 54) u61 61),Z6276,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3763,Z7026,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R Z4447 u96 96),(R Z7508 u108 108),(R (R Z189 u67 67) u72 72)⟩,⟨(R Z1205 u20 20),(R Z5342 u96 96),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2030,(R Z5784 u117 117),Z2030,Z2030⟩,⟨(R u121 Z3046 121),Z6502,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z489,(R Z4811 u12 12),Z7781,Z489⟩,⟨(R u84 Z1429 84),(R Z5441 u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2259,Z5978,Z2259,Z2259⟩,⟨Z3382,Z6664,Z3382,Z3382⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z4931,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u65 Z1692 65),Z5564,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2563,Z6148,Z2563,Z2563⟩,⟨Z3593,Z6898,Z3593,Z3593⟩⟩,⟨⟨(R u84 Z1008 84),Z5233,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1828,(R (R Z5646 u96 96) u127 127),Z1828,Z1828⟩,⟨Z2830,Z6318,Z2830,Z2830⟩,⟨Z3806,(R Z7133 u108 108),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3881,(R (R Z7276 u75 75) u116 116),(R u1 Z14 1)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z5263,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5694 u117 117),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2908,Z6382,Z2908,Z2908⟩⟩,⟨⟨(R u7 Z305 7),(R Z4635 u117 117),Z7615,(R u7 Z305 7)⟩,⟨Z1282,(R Z5372 u127 127),Z1282,Z1282⟩,⟨(R u57 Z2100 57),Z5821,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3197 126),Z6552,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z598 u108 108),(R Z4840 u12 12),(R (R Z7828 u108 108) u116 116),(R Z598 u108 108)⟩,⟨Z1496,(R Z5493 u127 127),Z1496,Z1496⟩,⟨Z2347,(R Z6024 u116 116),Z2347,Z2347⟩,⟨Z3454,(R Z6755 u75 75),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z845 65),Z4971,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1749,(R Z5596 u96 96),Z1749,Z1749⟩,⟨Z2638,(R Z6202 u75 75),Z2638,Z2638⟩,⟨Z3666,(R Z6955 u108 108),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4207,(R Z7392 u108 108),(R u1 Z39 1)⟩,⟨Z1108,Z5298,Z1108,Z1108⟩,⟨(R (R Z1922 u69 69) u117 117),Z5718,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u121 Z2951 121),Z6430,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z387,(R (R Z4738 u12 12) u96 96),(R Z7682 u108 108),Z387⟩,⟨Z1341,Z5410,Z1341,Z1341⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5852 u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z6596 u116 116),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z644,(R Z4873 u12 12),Z644,Z644⟩,⟨Z1560,(R Z5511 u96 96),Z1560,Z1560⟩,⟨(R u79 Z2440 79),Z6064,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3506,Z6856,Z3506,Z3506⟩⟩,⟨⟨Z897,(R Z5020 u127 127),Z897,Z897⟩,⟨Z1765,(R Z5614 u96 96),Z1765,Z1765⟩,⟨Z2669,Z6244,Z2669,Z2669⟩,⟨Z3725,Z7001,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4311 u127 127),(R Z7459 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1139 7),Z5320,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1975 u110 110),(R Z5752 u127 127),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6468,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z477,(R (R Z4783 u12 12) u127 127),(R Z7750 u108 108),Z477⟩,⟨Z1394,Z5429,Z1394,Z1394⟩,⟨(R (R Z2239 u75 75) u108 108),(R (R Z5870 u117 117) u127 127),(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨Z3341,Z6636,Z3341,Z3341⟩⟩,⟨⟨Z689,(R Z4895 u12 12),Z689,Z689⟩,⟨Z1623,(R Z5541 u127 127),Z1623,Z1623⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z6112,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,⟨Z3564,Z6886,Z3564,Z3564⟩⟩,⟨⟨(R u84 Z945 84),(R Z5207 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1816 u67 67) u103 103),(R Z5633 u96 96),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R u126 Z2809 126),Z6284,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3780,Z7058,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4457 u96 96),(R Z7535 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1221 84),(R Z5347 u96 96),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2053,(R Z5788 u127 127),Z2053,Z2053⟩,⟨(R u121 Z3059 121),Z6512,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z509,(R (R Z4822 u12 12) u117 117),(R Z7787 u108 108),Z509⟩,⟨Z1436,Z5452,Z1436,Z1436⟩,⟨(R Z2266 u12 12),Z5988,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3388,(R Z6676 u108 108),Z3388,Z3388⟩⟩,⟨⟨Z758,Z4937,Z758,Z758⟩,⟨(R u65 Z1700 65),(R Z5573 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6162 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3609,Z6919,Z3609,Z3609⟩⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z5238 u96 96),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1832,(R Z5650 u96 96),Z1832,Z1832⟩,⟨Z2839,Z6332,Z2839,Z2839⟩,⟨Z3830,Z7145,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3999 u12 12) u96 96),(R (R Z7289 u75 75) u108 108),(R u1 Z18 1)⟩,⟨Z1077,(R Z5276 u127 127),Z1077,Z1077⟩,⟨Z1876,Z5699,Z1876,Z1876⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6394 u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),Z4663,Z7631,(R u7 Z316 7)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5378 u117 117),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2117 121),Z5829,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3208 126),(R Z6562 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z609,(R Z4849 u12 12),(R Z7837 u108 108),Z609⟩,⟨(R u126 Z1533 126),(R Z5499 u117 117),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2407,Z6032,Z2407,Z2407⟩,⟨Z3469,(R Z6802 u108 108),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z853 65),(R Z4980 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1753,(R Z5601 u96 96),Z1753,Z1753⟩,⟨Z2656,(R Z6210 u75 75),Z2656,Z2656⟩,⟨Z3675,Z6974,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4243,Z7406,(R u65 Z62 65)⟩,⟨Z1118,Z5304,Z1118,Z1118⟩,⟨Z1931,Z5736,Z1931,Z1931⟩,⟨(R u121 Z2955 121),Z6438,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4746 u12 12),(R Z7701 u108 108),(R u65 Z418 65)⟩,⟨Z1351,Z5415,Z1351,Z1351⟩,⟨(R Z2187 u110 110),(R Z5857 u117 117),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6606,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z654,(R (R Z4879 u12 12) u117 117),Z654,Z654⟩,⟨Z1571,(R Z5515 u96 96),Z1571,Z1571⟩,⟨Z2461,Z6074,Z2461,Z2461⟩,⟨Z3524,Z6862,Z3524,Z3524⟩⟩,⟨⟨(R u84 Z904 84),(R Z5041 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1787,(R Z5618 u96 96),Z1787,Z1787⟩,⟨Z2677,Z6254,Z2677,Z2677⟩,⟨Z3735,Z7010,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4371 u96 96),(R Z7466 u116 116),(R (R Z162 u12 12) u20 20)⟩,⟨(R u7 Z1146 7),Z5325,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1986 7),(R Z5760 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3021 57),(R Z6480 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z481,(R Z4788 u12 12),(R (R Z7764 u108 108) u116 116),Z481⟩,⟨Z1407,(R Z5433 u96 96),Z1407,Z1407⟩,⟨Z2244,Z5956,Z2244,Z2244⟩,⟨Z3355,(R Z6646 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R Z700 u110 110),(R (R (R Z4900 u12 12) u117 117) u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1627 u30 30),(R Z5550 u127 127),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u57 Z2518 57),Z6124,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3570,Z6890,Z3570,Z3570⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5218 u117 117),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1820,(R (R Z5637 u96 96) u127 127),Z1820,Z1820⟩,⟨(R u126 Z2816 126),Z6294,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3786,Z7077,Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z269,(R (R Z4467 u96 96) u127 127),(R Z7548 u108 108),Z269⟩,⟨(R u57 Z1242 57),(R (R Z5351 u96 96) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2068,Z5794,Z2068,Z2068⟩,⟨(R u64 Z3078 64),Z6522,(R u64 Z3078 64),(R u64 Z3078 64)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4827 u12 12) u96 96),(R Z7796 u116 116),(R Z517 u12 12)⟩,⟨Z1461,(R Z5463 u127 127),Z1461,Z1461⟩,⟨(R (R Z2316 u46 46) u61 61),Z5998,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3422,Z6688,Z3422,Z3422⟩⟩,⟨⟨(R (R Z783 u12 12) u15 15),Z4950,(R (R Z783 u12 12) u15 15),(R (R Z783 u12 12) u15 15)⟩,⟨Z1706,(R Z5580 u127 127),Z1706,Z1706⟩,⟨(R Z2608 u116 116),(R Z6172 u75 75),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3615,(R Z6928 u108 108),Z3615,Z3615⟩⟩,⟨⟨Z1023,(R Z5242 u96 96),Z1023,Z1023⟩,⟨Z1836,Z5661,Z1836,Z1836⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),Z6348,(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩,⟨Z3840,(R Z7167 u108 108),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4047 u12 12) u127 127),Z7337,(R u65 Z31 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5283,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1893,Z5705,Z1893,Z1893⟩,⟨(R u57 Z2940 57),Z6408,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4691 u127 127),(R Z7648 u108 108),(R u7 Z337 7)⟩,⟨Z1320,Z5388,Z1320,Z1320⟩,⟨(R u121 Z2125 121),(R Z5836 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 Z3221 64),Z6572,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R Z623 u15 15),(R Z4861 u12 12),(R Z7845 u108 108),(R Z623 u15 15)⟩,⟨(R u126 Z1545 126),(R Z5503 u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2415,Z6042,Z2415,Z2415⟩,⟨Z3473,(R Z6844 u108 108),Z3473,Z3473⟩⟩,⟨⟨Z864,(R Z4984 u96 96),Z864,Z864⟩,⟨Z1757,(R Z5606 u96 96),Z1757,Z1757⟩,⟨(R Z2660 u116 116),(R Z6222 u75 75),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3691,(R Z6978 u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4263 u96 96),Z7428,(R u65 Z66 65)⟩,⟨Z1124,(R (R Z5309 u117 117) u127 127),Z1124,Z1124⟩,⟨(R (R Z1950 u46 46) u54 54),Z5740,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2959 121),Z6446,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z440,(R (R Z4750 u12 12) u127 127),(R Z7729 u108 108),Z440⟩,⟨Z1363,Z5419,Z1363,Z1363⟩,⟨Z2196,(R Z5861 u127 127),Z2196,Z2196⟩,⟨Z3320,(R Z6614 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4884 u12 12),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1579 u15 15),(R Z5519 u96 96),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R u64 Z2471 64),Z6084,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3534,(R Z6872 u116 116),Z3534,Z3534⟩⟩,⟨⟨Z910,(R Z5050 u127 127),Z910,Z910⟩,⟨Z1791,(R Z5623 u96 96),Z1791,Z1791⟩,⟨(R Z2689 u20 20),Z6264,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3741,(R Z7020 u116 116),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4431 u96 96),Z7473,(R (R Z166 u12 12) u20 20)⟩,⟨Z1196,(R Z5336 u117 117),Z1196,Z1196⟩,⟨(R u7 Z1993 7),Z5774,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3031 57),Z6492,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z485,(R (R Z4798 u12 12) u127 127),Z7777,Z485⟩,⟨(R u84 Z1422 84),(R Z5437 u96 96),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2250,Z5968,Z2250,Z2250⟩,⟨Z3373,Z6656,Z3373,Z3373⟩⟩,⟨⟨(R Z704 u110 110),(R Z4924 u96 96),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u1 Z1672 1),(R Z5558 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),Z6138,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3585,Z6894,Z3585,Z3585⟩⟩,⟨⟨(R u84 Z1001 84),Z5223,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1824,(R (R Z5642 u96 96) u127 127),Z1824,Z1824⟩,⟨Z2826,Z6306,Z2826,Z2826⟩,⟨Z3800,Z7088,Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z293,Z4543,Z7588,Z293⟩,⟨(R u121 Z1268 121),Z5357,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5801 u127 127),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z3091,Z6532,Z3091,Z3091⟩⟩,⟨⟨Z584,(R (R Z4831 u12 12) u96 96),Z7809,Z584⟩,⟨(R (R Z1472 u30 30) u61 61),Z5474,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2321 u61 61),Z6006,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3428,(R Z6700 u108 108),Z3428,Z3428⟩⟩,⟨⟨Z797,Z4955,Z797,Z797⟩,⟨Z1726,(R Z5586 u127 127),Z1726,Z1726⟩,⟨Z2613,(R Z6184 u75 75),Z2613,Z2613⟩,⟨Z3644,Z6939,Z3644,Z3644⟩⟩,⟨⟨Z1038,(R (R Z5246 u96 96) u127 127),Z1038,Z1038⟩,⟨Z1842,Z5670,Z1842,Z1842⟩,⟨Z2878,Z6364,Z2878,Z2878⟩,⟨Z3861,(R (R Z7225 u75 75) u116 116),Z3861,Z3861⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36327 ok36327)
