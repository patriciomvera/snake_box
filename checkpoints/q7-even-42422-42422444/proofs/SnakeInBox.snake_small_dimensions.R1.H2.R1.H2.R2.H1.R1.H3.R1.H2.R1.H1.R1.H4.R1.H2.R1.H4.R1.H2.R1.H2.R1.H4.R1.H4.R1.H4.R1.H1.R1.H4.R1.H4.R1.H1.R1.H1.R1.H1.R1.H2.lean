import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s30585 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6711672843) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 1116991671688314932) (lf 1351717) (lf 1351717)) (node (lf 14027399305) (lf 7453205256490795139080) (lf 14027399305) (lf 14027399305)) (node (lf 3318163) (lf 909815090625691680) (lf 3318163) (lf 3318163))) (node (node (lf 106507) (lf 136347495432216) (lf 106507) (lf 106507)) (node (lf 11879702699) (lf 963872581281824826) (lf 11879702699) (lf 11879702699)) (node (lf 186922681647124) (lf 7453160222693544607756) (lf 186922681647124) (lf 186922681647124)) (node (lf 3424565) (lf 909820590197129258) (lf 3424565) (lf 3424565))) (node (node (lf 12013707411) (lf 981870486714155036) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 109957605851208) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332689952801) (lf 675621314945531924) (lf 53332689952801) (lf 53332689952801)) (lf 3244383)) (node (node (lf 102265051635858) (lf 1035947767908483116) (lf 102265051635858) (lf 102265051635858)) (node (lf 139650796044462) (lf 1144034160576069722) (lf 139650796044462) (lf 139650796044462)) (node (lf 1712305) (lf 882787995034877974) (lf 1712305) (lf 1712305)) (lf 4295327755))) (node (node (node (lf 1204359) (lf 900805692213133336) (lf 1204359) (lf 1204359)) (node (lf 12282355879) (lf 100062001102902) (lf 12282355879) (lf 12282355879)) (node (lf 1495239061920104516) (lf 828737102924939272) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3326221) (lf 792723699068698660) (lf 3326221) (lf 3326221))) (node (node (lf 253969) (lf 1117010363385823256) (lf 253969) (lf 253969)) (node (lf 1369129474381430800) (lf 1035937872303685696) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14430134423) (lf 7010483400919983849484) (lf 14430134423) (lf 14430134423)) (node (lf 3244351) (lf 882806689014251576) (lf 3244351) (lf 3244351))) (node (node (lf 117108525670547) (lf 1144000075715575836) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772813337) (lf 1144024264971419720) (lf 31339772813337) (lf 31339772813337)) (node (lf 1603338648727093284) (lf 720657311219318804) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3228009)) (node (node (lf 88521223348365) (lf 819754094670823476) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624713411) (lf 1144040757645852772) (lf 13624713411) (lf 13624713411)) (node (lf 2023543) (lf 720660609754202138) (lf 2023543) (lf 2023543)) (lf 1116991672695062580))) (node (node (node (lf 4630683653) (lf 7113900056) (lf 4630683653) (lf 4630683653)) (node (lf 101166882275464) (lf 9150548930943806783542) (lf 101166882275464) (lf 101166882275464)) (node (lf 14966989007) (lf 909801896486158344) (lf 14966989007) (lf 14966989007)) (node (lf 3195163) (lf 936838889426518052) (lf 3195163) (lf 3195163))) (node (node (lf 113261375783046) (lf 85766202294300) (lf 113261375783046) (lf 113261375783046)) (node (lf 6863008549520194945170) (lf 1035944469373550656) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 50033349713947) (lf 7231889365801174908940) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162443) (lf 909831585313407038) (lf 3162443) (lf 3162443))) (node (node (lf 47832446984211) (lf 1035927976698888236) (lf 47832446984211) (lf 47832446984211)) (node (lf 1531963) (lf 139646433230924) (lf 1531963) (lf 1531963)) (node (lf 135255434215590) (lf 7674755343157132083220) (lf 135255434215590) (lf 135255434215590)) (lf 3473779)) (node (node (lf 1318945) (lf 900818887963639860) (lf 1318945) (lf 1318945)) (node (lf 117111478853827) (lf 5682263782215928414216) (lf 117111478853827) (lf 117111478853827)) (node (lf 17114783927) (lf 738678304516898848) (lf 17114783927) (lf 17114783927)) (lf 116557292929088))) (node (node (node (lf 319495) (lf 100062001020952) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 900822184887844922) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 6272559594774731063308) (lf 5839167571) (lf 5839167571)) (node (lf 3326247) (lf 909818389160575014) (lf 3326247) (lf 3326247))) (node (node (lf 10805715081) (lf 819740900531290140) (lf 10805715081) (lf 10805715081)) (node (lf 1499191) (lf 1144034160575987776) (lf 1499191) (lf 1499191)) (node (lf 69825498701911) (lf 7674728317161321299980) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391829) (lf 1071971067906097222) (lf 3391829) (lf 3391829))) (node (node (lf 18143619751945) (lf 136347495432236) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738356244535) (lf 1117009263874359380) (lf 35738356244535) (lf 35738356244535)) (node (lf 69826438324327) (lf 6272631657866327261206) (lf 69826438324327) (lf 69826438324327)) (lf 100064618266648)) (node (node (lf 10805805200) (lf 963869282746941492) (lf 10805805200) (lf 10805805200)) (node (lf 1646665) (lf 7674521149379438624776) (lf 1646665) (lf 1646665)) (node (lf 140203773386943) (lf 7674638256163890004000) (lf 140203773386943) (lf 140203773386943)) (lf 1144024265575612488)))) (node (node (node (node (lf 548869) (lf 7114326027) (lf 548869) (lf 548869)) (node (lf 12148056197) (lf 7822257256844736544822) (lf 12148056197) (lf 12148056197)) (node (lf 99739700883462732043010058) (lf 8781370829800298774536) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 3547567) (lf 1071944679626948640) (lf 3547567) (lf 3547567))) (node (node (lf 1155085) (lf 109957605818392) (lf 1155085) (lf 1155085)) (node (lf 11745452199) (lf 1116994970223116346) (lf 11745452199) (lf 11745452199)) (node (lf 14295916741) (lf 6051225687487578062860) (lf 14295916741) (lf 14295916741)) (node (lf 3359031) (lf 8781505959779352690736) (lf 3359031) (lf 3359031))) (node (node (lf 14161207443) (lf 8486457122796149047324) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 8043744296414825070664) (lf 105015642742935) (lf 105015642742935)) (node (lf 1859683) (lf 693635711173345300) (lf 1859683) (lf 1859683)) (lf 3375457)) (node (node (lf 119859250946194) (lf 126450683084844) (lf 119859250946194) (lf 119859250946194)) (node (lf 35738356228129) (lf 1117012562409242714) (lf 35738356228129) (lf 35738356228129)) (node (lf 974899) (lf 936831191234428950) (lf 974899) (lf 974899)) (lf 6442811403))) (node (node (node (lf 1597587) (lf 85768618082328) (lf 1597587) (lf 1597587)) (node (lf 12416508069) (lf 1116992771199598646) (lf 12416508069) (lf 12416508069)) (node (lf 1695823) (lf 8781478916191355863048) (lf 1695823) (lf 1695823)) (node (lf 3260687) (lf 8191183121224739258404) (lf 3260687) (lf 3260687))) (node (node (lf 385035) (lf 1117012562409111576) (lf 385035) (lf 385035)) (node (lf 3691421747) (lf 116553870311488) (lf 3691421747) (lf 3691421747)) (node (lf 122609976631447) (lf 7674566187574735667212) (lf 122609976631447) (lf 122609976631447)) (node (lf 3408193) (lf 8191291218610912624696) (lf 3408193) (lf 3408193))) (node (node (lf 117110136348821) (lf 1144000075715657756) (lf 117110136348821) (lf 117110136348821)) (node (lf 66524279136281) (lf 1117009263874179148) (lf 66524279136281) (lf 66524279136281)) (node (lf 57731273252903) (lf 6789149498030877360148) (lf 57731273252903) (lf 57731273252903)) (lf 3457387)) (node (node (lf 86321998758028) (lf 9150422829054728552500) (lf 86321998758028) (lf 86321998758028)) (node (lf 15235375299) (lf 1144050653250650218) (lf 15235375299) (lf 15235375299)) (node (lf 8523800679) (lf 6494019610548032061466) (lf 8523800679) (lf 8523800679)) (lf 954863185621057590))) (node (node (node (lf 11074084997) (lf 837768490630152216) (lf 11074084997) (lf 11074084997)) (node (lf 58827831877675) (lf 9371927874227233570870) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040845519) (lf 1071931485487415304) (lf 16040845519) (lf 16040845519)) (node (lf 3440925) (lf 7010591501604692099110) (lf 3440925) (lf 3440925))) (node (node (lf 3288473613) (lf 6715425576528734748700) (lf 3288473613) (lf 3288473613)) (node (lf 1387139475112869908) (lf 981902372551442496) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1558295504352788506) (lf 8191120057635816423436) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3342667) (lf 999903577860980798) (lf 3342667) (lf 3342667))) (node (node (lf 84023517546408279781031942) (lf 102261024309292) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414164371814629402) (lf 136347495776332) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 57731273498697) (lf 6125039690877872898070) (lf 57731273498697) (lf 57731273498697)) (lf 3375481)) (node (node (lf 53328528777241) (lf 981883680853688372) (lf 53328528777241) (lf 53328528777241)) (node (lf 109964384813188) (lf 7010429355525432049672) (lf 109964384813188) (lf 109964384813188)) (node (lf 2039929) (lf 6789149504627947126816) (lf 2039929) (lf 2039929)) (lf 6442975243))) (node (node (node (lf 1368199) (lf 102261024309272) (lf 1368199) (lf 1368199)) (node (lf 1351106279510409228) (lf 102261024358458) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14430150867) (lf 7231790286609372577804) (lf 14430150867) (lf 14430150867)) (node (lf 3440941) (lf 936839988938145830) (lf 3440941) (lf 3440941))) (node (node (lf 14027071633) (lf 9371783744745506291740) (lf 14027071633) (lf 14027071633)) (node (lf 34638307680295) (lf 136347495694400) (lf 34638307680295) (lf 34638307680295)) (node (lf 105785658228184424664121374) (lf 936825693676290060) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3539285) (lf 1071967769371410506) (lf 3539285) (lf 3539285))) (node (node (lf 10330428900450345598996) (lf 1144024264971190316) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 34638576148527) (lf 1035945568885276758) (lf 34638576148527) (lf 34638576148527)) (node (lf 13503584176538450182222) (lf 6789149499130388987926) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 116557292929048)) (node (node (lf 2885984291) (lf 8486484157588052852788) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874311) (lf 6272586614173472079880) (lf 57729796874311) (lf 57729796874311)) (node (lf 140203706269886) (lf 7231952427191074488352) (lf 140203706269886) (lf 140203706269886)) (lf 116557293027412)))) (node (node (node (node (lf 286739) (lf 139646433263627) (lf 286739) (lf 286739)) (node (lf 10846928735012479320070) (lf 8486340043499488362550) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13826089154) (lf 6789149491433807593480) (lf 13826089154) (lf 13826089154)) (node (lf 3260681) (lf 1071944679627227168) (lf 3260681) (lf 3260681))) (node (node (lf 81000834017446539126980612) (lf 136347495530520) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452263) (lf 9371981919621785370682) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 693631313126834188) (lf 1761367) (lf 1761367)) (node (lf 3309881) (lf 936845484885590064) (lf 3309881) (lf 3309881))) (node (node (lf 1220629) (lf 9150548916650155622428) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 9150566955237920948296) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6913024035) (lf 6125039689778361270292) (lf 6913024035) (lf 6913024035)) (lf 3375461)) (node (node (lf 15944730714125) (lf 126450683117612) (lf 15944730714125) (lf 15944730714125)) (node (lf 35737953509409) (lf 139646433263712) (lf 35737953509409) (lf 35737953509409)) (node (lf 1666396739890462770) (lf 909809595080851478) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 837768495797583924))) (node (node (node (lf 872488965) (lf 1144000075715018776) (lf 872488965) (lf 872488965)) (node (lf 12416508041) (lf 981884780365316150) (lf 12416508041) (lf 12416508041)) (node (lf 7449747535) (lf 8191210127429340741640) (lf 7449747535) (lf 7449747535)) (node (lf 3162391) (lf 7674728330355460833316) (lf 3162391) (lf 3162391))) (node (node (lf 647215) (lf 7114326040) (lf 647215) (lf 647215)) (node (lf 12550840499) (lf 6711509056) (lf 12550840499) (lf 12550840499)) (node (lf 16711868617) (lf 738667309400621068) (lf 16711868617) (lf 16711868617)) (node (lf 3342661) (lf 882809985267433534) (lf 3342661) (lf 3342661))) (node (node (lf 954862087519248530) (lf 98963160465452) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 66524816023577) (lf 119853210615884) (lf 66524816023577) (lf 66524816023577)) (node (lf 65427854647335) (lf 828743699994705940) (lf 65427854647335) (lf 65427854647335)) (lf 3244399)) (node (node (lf 4228128799) (lf 963869282075672628) (lf 4228128799) (lf 4228128799)) (node (lf 46734412161093) (lf 6051162634893771505672) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798647) (lf 7674611231267590848538) (lf 7986798647) (lf 7986798647)) (lf 1116992772206690358))) (node (node (node (lf 13221601413) (lf 98962489376792) (lf 13221601413) (lf 13221601413)) (node (lf 102816082649251) (lf 1116992771199860790) (lf 102816082649251) (lf 102816082649251)) (node (lf 53331750395977) (lf 936823496263729160) (lf 53331750395977) (lf 53331750395977)) (node (lf 3244321) (lf 7674674288259443916838) (lf 3244321) (lf 3244321))) (node (node (lf 5435957257) (lf 8043591149838238384156) (lf 5435957257) (lf 5435957257)) (node (lf 101716973740181) (lf 117654858416192) (lf 101716973740181) (lf 101716973740181)) (node (lf 122060489244874) (lf 792710507210866700) (lf 122060489244874) (lf 122060489244874)) (node (lf 3490125) (lf 8191291225207982391364) (lf 3490125) (lf 3490125))) (node (node (lf 963870385950048390) (lf 5100797996) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015911211163) (lf 981901273442500692) (lf 105015911211163) (lf 105015911211163)) (node (lf 1621353597059760200) (lf 7010483406417541988374) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3187075)) (node (node (lf 53330676293657) (lf 1144013269854945332) (lf 53330676293657) (lf 53330676293657)) (node (lf 56630151028807) (lf 666607518621007880) (lf 56630151028807) (lf 56630151028807)) (node (lf 16712122552) (lf 7010528447911373914144) (lf 16712122552) (lf 16712122552)) (lf 126450682822667))) (node (node (node (lf 79791760533807327459983364) (lf 5100797976) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228259887) (lf 1144016568389730362) (lf 4228259887) (lf 4228259887)) (node (lf 14698602707) (lf 8191020978444014092300) (lf 14698602707) (lf 14698602707)) (node (lf 3178801) (lf 7453313361573549899818) (lf 3178801) (lf 3178801))) (node (node (lf 1543675923) (lf 963856087936139292) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855654) (lf 136347495727168) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 140202699612367) (lf 909804097522712588) (lf 140202699612367) (lf 140202699612367)) (lf 3490135)) (node (node (lf 50031738740763) (lf 116554675683372) (lf 50031738740763) (lf 50031738740763)) (node (lf 96114251527134608856825886) (lf 1117010363385938006) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 16040911023) (lf 7231952421693516349462) (lf 16040911023) (lf 16040911023)) (lf 9060483096)) (node (node (lf 12013838499) (lf 98963160825908) (lf 12013838499) (lf 12013838499)) (node (lf 44535120437257) (lf 6051252706886319079432) (lf 44535120437257) (lf 44535120437257)) (node (lf 1040449) (lf 828750299346173984) (lf 1040449) (lf 1040449)) (lf 116555346771979)))) (node (node (node (node (lf 1106053) (lf 85764859985944) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 100060658925622) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921925) (lf 6494019600652427411464) (lf 44535388921925) (lf 44535388921925)) (node (lf 3195149) (lf 7453250307880231714852) (lf 3195149) (lf 3195149))) (node (node (lf 9664831620) (lf 1117009263874179096) (lf 9664831620) (lf 9664831620)) (node (lf 35737416622125) (lf 963880277192015936) (lf 35737416622125) (lf 35737416622125)) (node (lf 12618104422856248672278) (lf 6051252709085342334988) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3473723) (lf 8191210153817619808312) (lf 3473723) (lf 3473723))) (node (node (lf 46732801187861) (lf 85768618639388) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 109958277103688) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 57731139018789) (lf 720657308937617428) (lf 57731139018789) (lf 57731139018789)) (lf 3506533)) (node (node (lf 1279039888305586188) (lf 136347495776300) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 4765294659) (lf 136347495776352) (lf 4765294659) (lf 4765294659)) (node (lf 1859795) (lf 6272613645666841002010) (lf 1859795) (lf 1859795)) (lf 954862086109429812))) (node (node (node (lf 1409392645) (lf 119852807585816) (lf 1409392645) (lf 1409392645)) (node (lf 12416589961) (lf 9150539923744552026166) (lf 12416589961) (lf 12416589961)) (node (lf 6375989319) (lf 7453367386077380771848) (lf 6375989319) (lf 6375989319)) (node (lf 3293463) (lf 936838887815823396) (lf 3293463) (lf 3293463))) (node (node (lf 1695889) (lf 1117019159478976536) (lf 1695889) (lf 1695889)) (node (lf 12282388643) (lf 963886874261880896) (lf 12282388643) (lf 12282388643)) (node (lf 16644751560) (lf 7453232280287582666764) (lf 16644751560) (lf 16644751560)) (node (lf 3260743) (lf 8781532989073698357310) (lf 3260743) (lf 3260743))) (node (node (lf 1237015) (lf 100060658843692) (lf 1237015) (lf 1237015)) (node (lf 136901614297269) (lf 6711672908) (lf 136901614297269) (lf 136901614297269)) (node (lf 135805726941351) (lf 7453367392674450538516) (lf 135805726941351) (lf 135805726941351)) (lf 3482023)) (node (node (lf 6375596059) (lf 1035926877187342388) (lf 6375596059) (lf 6375596059)) (node (lf 55530505150469) (lf 630578719320277000) (lf 55530505150469) (lf 55530505150469)) (node (lf 16712130775) (lf 855768598575562778) (lf 16712130775) (lf 16712130775)) (lf 102261292744715))) (node (node (node (lf 7231862348606289805445) (lf 837769590141796376) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12483649698) (lf 9150620988537844842550) (lf 12483649698) (lf 12483649698)) (node (lf 14027448521) (lf 5682263784414951669772) (lf 14027448521) (lf 14027448521)) (node (lf 3211559) (lf 8191210143922015158310) (lf 3211559) (lf 3211559))) (node (node (lf 9731940489) (lf 810733701947621404) (lf 9731940489) (lf 9731940489)) (node (lf 101167217918100) (lf 119853479051328) (lf 101167217918100) (lf 101167217918100)) (node (lf 999919527894007962) (lf 855760901994168332) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244369) (lf 111057654333510) (lf 3244369) (lf 3244369))) (node (node (lf 31337759301653) (lf 6442975276) (lf 31337759301653) (lf 31337759301653)) (node (lf 104466155389082) (lf 1117009263874277460) (lf 104466155389082) (lf 104466155389082)) (node (lf 1630363545429098570) (lf 7674566193072293806102) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 9059893259)) (node (node (lf 87046201075363972919787536) (lf 8486457135990288580660) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 98531217785703672605851654) (lf 7010438362724686807048) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523604031) (lf 8191120068630932701216) (lf 8523604031) (lf 8523604031)) (lf 963880280480464968))) (node (node (node (lf 9731907717) (lf 6442975256) (lf 9731907717) (lf 9731907717)) (node (lf 7449468971) (lf 102261024456762) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 6051207673089068548108) (lf 14698569875) (lf 14698569875)) (node (lf 3309873) (lf 7453367404769078444074) (lf 3309873) (lf 3309873))) (node (node (lf 1812127763) (lf 85769021030428) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957911) (lf 1144040757645852736) (lf 101717107957911) (lf 101717107957911)) (node (lf 139652943790286) (lf 6124994653782087483412) (lf 139652943790286) (lf 139652943790286)) (lf 3473755)) (node (node (lf 102814874558611) (lf 117654455762988) (lf 102814874558611) (lf 102814874558611)) (node (lf 140200551866543) (lf 119853881753690) (lf 140200551866543) (lf 140200551866543)) (node (lf 1144045712428351662) (lf 828744801788035094) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 139647037456408)) (node (node (lf 15235080355) (lf 1144013269855141940) (lf 15235080355) (lf 15235080355)) (node (lf 12101532530700077006856) (lf 6789122469836043321352) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 3162371) (lf 7453367399271520305184) (lf 3162371) (lf 3162371)) (lf 1117010364392734806))))) (node (node (node (node (node (lf 90117) (lf 126452897726560) (lf 90117) (lf 90117)) (node (lf 55528357404707) (lf 1144013269855191092) (lf 55528357404707) (lf 55528357404707)) (node (lf 114362699776136) (lf 7674566185375712411656) (lf 114362699776136) (lf 114362699776136)) (node (lf 3416479) (lf 936836688792567840) (lf 3416479) (lf 3416479))) (node (node (lf 221195) (lf 139646432968728) (lf 221195) (lf 221195)) (node (lf 11879702695) (lf 9371909862027747311674) (lf 11879702695) (lf 11879702695)) (node (lf 1531270608053633044) (lf 7674521151578461880332) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3473717) (lf 7674674293757002055728) (lf 3473717) (lf 3473717))) (node (node (lf 14161191059) (lf 1116978477548535836) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841255) (lf 1117002666804346952) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510338081) (lf 6051225691885624573972) (lf 6510338081) (lf 6510338081)) (lf 3277151)) (node (node (lf 119857237680274) (lf 119853881704492) (lf 119857237680274) (lf 119857237680274)) (node (lf 139650796011694) (lf 1035947768177016922) (lf 139650796011694) (lf 139650796011694)) (node (lf 15973613744) (lf 7453367393773962166294) (lf 15973613744) (lf 15973613744)) (lf 109955994976267))) (node (node (node (lf 1335431) (lf 954848888546885656) (lf 1335431) (lf 1335431)) (node (lf 15503646887) (lf 100062269538358) (lf 15503646887) (lf 15503646887)) (node (lf 1495239061920104460) (lf 7674674271766769500168) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 3162383) (lf 792723701350400036) (lf 3162383) (lf 3162383))) (node (node (lf 385041) (lf 1144031961552699416) (lf 385041) (lf 385041)) (node (lf 1450159) (lf 109958276907072) (lf 1450159) (lf 1450159)) (node (lf 16577716439) (lf 7231844329804901122060) (lf 16577716439) (lf 16577716439)) (node (lf 3277119) (lf 936849882932101176) (lf 3277119) (lf 3277119))) (node (node (lf 117110136283283) (lf 1116978477548732444) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524279136309) (lf 9371981927318366765128) (lf 66524279136309) (lf 66524279136309)) (node (lf 1892455) (lf 8781370836397368541204) (lf 1892455) (lf 1892455)) (lf 3309929)) (node (node (lf 720662262378037388) (lf 9150404814656219037748) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161584323) (lf 136347495776356) (lf 14161584323) (lf 14161584323)) (node (lf 8121147495) (lf 6272631660065350516762) (lf 8121147495) (lf 8121147495)) (lf 1144013270459334708))) (node (node (node (lf 4630814725) (lf 136347495268376) (lf 4630814725) (lf 4630814725)) (node (lf 101166882259080) (lf 9371909859828724056118) (lf 101166882259080) (lf 101166882259080)) (node (lf 16040730831) (lf 936823494653034504) (lf 16040730831) (lf 16040730831)) (node (lf 3244315) (lf 6789167522324991524902) (lf 3244315) (lf 3244315))) (node (node (lf 1187857) (lf 954848888547016732) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 116555346772032) (lf 1482805) (lf 1482805)) (node (lf 1558297154224275530) (lf 765688907164893196) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195211) (lf 8781560010671462629438) (lf 3195211) (lf 3195211))) (node (node (lf 84022336846697872777953286) (lf 1116992771199516716) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638576050203) (lf 136347495727180) (lf 34638576050203) (lf 34638576050203)) (node (lf 135255904018598) (lf 909808495569223700) (lf 135255904018598) (lf 135255904018598)) (lf 3506547)) (node (node (lf 18144022470681) (lf 900818888634728500) (lf 18144022470681) (lf 18144022470681)) (node (lf 117111478853765) (lf 5903624711100845686792) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577781975) (lf 7674584212968361459744) (lf 16577781975) (lf 16577781975)) (lf 117656804573248))) (node (node (node (lf 581639) (lf 1116992771199516696) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 102259682181178) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 6493920523659648335884) (lf 6107603027) (lf 6107603027)) (node (lf 3162411) (lf 936839987327451174) (lf 3162411) (lf 3162411))) (node (node (lf 11879456905) (lf 9150404801462079504412) (lf 11879456905) (lf 11879456905)) (node (lf 34638441930791) (lf 6711672896) (lf 34638441930791) (lf 34638441930791)) (node (lf 69825364451415) (lf 882782499758440460) (lf 69825364451415) (lf 69825364451415)) (node (lf 3424597) (lf 122052770775110) (lf 3424597) (lf 3424597))) (node (node (lf 31338296188949) (lf 139646432968748) (lf 31338296188949) (lf 31338296188949)) (node (lf 69823350956091) (lf 9372062998708729348180) (lf 69823350956091) (lf 69823350956091)) (node (lf 61030076833871) (lf 6493992586751244533782) (lf 61030076833871) (lf 61030076833871)) (lf 102263641554968)) (node (node (lf 1319056) (lf 963869283418030132) (lf 1319056) (lf 1319056)) (node (lf 44535120453701) (lf 8191029983444245594120) (lf 44535120453701) (lf 44535120453701)) (node (lf 140204243271902) (lf 8191147090228696973344) (lf 140204243271902) (lf 140204243271902)) (lf 6711509003)))) (node (node (node (node (lf 155659) (lf 136348502524000) (lf 155659) (lf 155659)) (node (lf 98967120789636) (lf 7896044233139708969014) (lf 98967120789636) (lf 98967120789636)) (node (lf 99740291233317385788735498) (lf 6272631650169745866760) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 3178761) (lf 909815092638990368) (lf 3178761) (lf 3178761))) (node (node (lf 42334217805837) (lf 1117002666804314136) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226795) (lf 1144016568389992506) (lf 12819226795) (lf 12819226795)) (node (lf 14295916693) (lf 6125012663782550487052) (lf 14295916693) (lf 14295916693)) (node (lf 3408183) (lf 882802288686039088) (lf 3408183) (lf 3408183))) (node (node (lf 12013756563) (lf 9150539909450900865052) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322663) (lf 963880277863219272) (lf 135802505322663) (lf 135802505322663)) (node (lf 6913040483) (lf 693635713455046676) (lf 6913040483) (lf 6913040483)) (lf 3440993)) (node (node (lf 1286173) (lf 7114326060) (lf 1286173) (lf 1286173)) (node (lf 35738356162593) (lf 126450683117664) (lf 35738356162593) (lf 35738356162593)) (node (lf 811091) (lf 999881586957139990) (lf 811091) (lf 811091)) (lf 7113900043))) (node (node (node (lf 1597603) (lf 1035913683047514136) (lf 1597603) (lf 1597603)) (node (lf 11208532105) (lf 1144014369366474806) (lf 11208532105) (lf 11208532105)) (node (lf 5436465227) (lf 7231979435594699227144) (lf 5436465227) (lf 5436465227)) (node (lf 3293455) (lf 828752498369429540) (lf 3293455) (lf 3293455))) (node (node (lf 647179) (lf 1144034160575987736) (lf 647179) (lf 647179)) (node (lf 3959857203) (lf 117653516156992) (lf 3959857203) (lf 3959857203)) (node (lf 1108007568553951382) (lf 8191075021639542636556) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3547567) (lf 936849884542795832) (lf 3547567) (lf 3547567))) (node (node (lf 117110136283269) (lf 9372062967922403770396) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953542169) (lf 117654187327564) (lf 35737953542169) (lf 35737953542169)) (node (lf 61029808365639) (lf 6494019607249497178132) (lf 61029808365639) (lf 61029808365639)) (lf 3506539)) (node (node (lf 87971467526284) (lf 900818886352961588) (lf 87971467526284) (lf 87971467526284)) (node (lf 1017928978064244931) (lf 5460866824533992112136) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 8523800663) (lf 7231889373497756303386) (lf 8523800663) (lf 8523800663)) (lf 963870384875814966))) (node (node (node (lf 13221568645) (lf 98960341893144) (lf 13221568645) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 100062269800502) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1071978771065200842) (lf 7674755336560062316552) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 3490077) (lf 7231952430489609371686) (lf 3490077) (lf 3490077))) (node (node (lf 5435957261) (lf 810733699129049116) (lf 5435957261) (lf 5435957261)) (node (lf 1387137825643986964) (lf 117654187327552) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245066907) (lf 765688909446594572) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375437) (lf 936856480001867844) (lf 3375437) (lf 3375437))) (node (node (lf 118209782145171) (lf 1116994970222805036) (lf 118209782145171) (lf 118209782145171)) (node (lf 1414162721943142426) (lf 139646433312844) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66527500755017) (lf 6272613643467817746454) (lf 66527500755017) (lf 66527500755017)) (lf 3408249)) (node (node (lf 53328528777233) (lf 98962489573428) (lf 53328528777233) (lf 53328528777233)) (node (lf 954873085387358340) (lf 666607516339306504) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 8121032761) (lf 747685503771656224) (lf 8121032761) (lf 8121032761)) (lf 9060515904))) (node (node (node (lf 1122313) (lf 1116994970222805016) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 102261292793914) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 666609715362562060) (lf 14698586323) (lf 14698586323)) (node (lf 3457325) (lf 8781587019075087368230) (lf 3457325) (lf 3457325))) (node (node (lf 14027202705) (lf 900805692213428252) (lf 14027202705) (lf 14027202705)) (node (lf 34638307581975) (lf 139646433230912) (lf 34638307581975) (lf 34638307581975)) (node (lf 105785658228184424395685918) (lf 76972793839628) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3359063) (lf 999913473465630800) (lf 3359063) (lf 3359063))) (node (node (lf 10330428896601853558792) (lf 6443073580) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 69823216705591) (lf 117654858498134) (lf 69823216705591) (lf 69823216705591)) (node (lf 13503584176538181550126) (lf 8191102048734865047574) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 117656804573208)) (node (node (lf 2886000675) (lf 9150566944242804670516) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453641) (lf 693629114103578632) (lf 44535120453641) (lf 44535120453641)) (node (lf 1148553160883421374) (lf 828750297064472608) (lf 1148553160883421374) (lf 1148553160883421374)) (lf 116554675683339)))) (node (node (node (node (lf 548883) (lf 1144040758250029158) (lf 548883) (lf 548883)) (node (lf 10847144907794593103878) (lf 9150422830154240180278) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14631420107) (lf 747672309632122888) (lf 14631420107) (lf 14631420107)) (node (lf 3293449) (lf 6789149506826970382372) (lf 3293449) (lf 3293449))) (node (node (lf 81000834017453136398098442) (lf 116554675683352) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040583343) (lf 9372062984415078187066) (lf 16040583343) (lf 16040583343)) (node (lf 52232641470535) (lf 7453178237092054122508) (lf 52232641470535) (lf 52232641470535)) (node (lf 3359035) (lf 96764003139632) (lf 3359035) (lf 3359035))) (node (node (lf 29139004497941) (lf 981870487116922908) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651925158) (lf 9371927884122838220872) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15504007363) (lf 6789122476433113088020) (lf 15504007363) (lf 15504007363)) (lf 3391845)) (node (node (lf 18143888187405) (lf 136347495727148) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362477601) (lf 126450951569504) (lf 4362477601) (lf 4362477601)) (node (lf 2023651) (lf 936831192845123606) (lf 2023651) (lf 2023651)) (lf 98965106720820))) (node (node (node (lf 1409359877) (lf 98959536521240) (lf 1409359877) (lf 1409359877)) (node (lf 12416589989) (lf 100062001201206) (lf 12416589989) (lf 12416589989)) (node (lf 5302214727) (lf 855758702970912776) (lf 5302214727) (lf 5302214727)) (node (lf 3211543) (lf 8191237164420267802660) (lf 3211543) (lf 3211543))) (node (node (lf 81605370723245044590002182) (lf 136347495694360) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12148170915) (lf 126450682921024) (lf 12148170915) (lf 12148170915)) (node (lf 16711852233) (lf 7453223273088327909388) (lf 16711852233) (lf 16711852233)) (node (lf 3162439) (lf 7674728344649111994430) (lf 3162439) (lf 3162439))) (node (node (lf 954862087049461892) (lf 1144013269854748716) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11511056563710617616408) (lf 1035947767908483148) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 108203214782563847118798918) (lf 7674674278363839266836) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3285391)) (node (node (lf 6375612447) (lf 981883680853590068) (lf 6375612447) (lf 6375612447)) (node (lf 55530505183301) (lf 6272523563778688778248) (lf 55530505183301) (lf 55530505183301)) (node (lf 7986667575) (lf 765696606027989018) (lf 7986667575) (lf 7986667575)) (lf 1144014369970962486))) (node (node (node (lf 11074183301) (lf 98962757812248) (lf 11074183301) (lf 11074183301)) (node (lf 102266259726498) (lf 1144014369366736950) (lf 102266259726498) (lf 102266259726498)) (node (lf 101553310987325458780586000) (lf 999873891047030792) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3277089) (lf 8191183122324250886182) (lf 3277089) (lf 3277089))) (node (node (lf 3288604689) (lf 810733701276532764) (lf 3288604689) (lf 3288604689)) (node (lf 99517816152213) (lf 1117010363385823296) (lf 99517816152213) (lf 99517816152213)) (node (lf 122060489244826) (lf 7674674273965792755724) (lf 122060489244826) (lf 122060489244826)) (node (lf 3539277) (lf 936856481612562500) (lf 3539277) (lf 3539277))) (node (node (lf 117659959222406) (lf 116553870213164) (lf 117659959222406) (lf 117659959222406)) (node (lf 102816351084699) (lf 9150566961834990714964) (lf 102816351084699) (lf 102816351084699)) (node (lf 13282196222757368004680) (lf 7231844335302459260950) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3219847)) (node (node (lf 87045020344130017658339344) (lf 8043735278220454035508) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 56630687899719) (lf 5903633718300100444168) (lf 56630687899719) (lf 56630687899719)) (node (lf 2089087) (lf 765699902281170976) (lf 2089087) (lf 2089087)) (lf 136347495432199))) (node (node (node (lf 9740205138888510980100) (lf 116553870213144) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449485359) (lf 900822186498523194) (lf 7449485359) (lf 7449485359)) (node (lf 14430134467) (lf 666609717644263436) (lf 14430134467) (lf 14430134467)) (node (lf 3211569) (lf 7453340383171314171946) (lf 3211569) (lf 3211569))) (node (node (lf 1812111379) (lf 85768349941788) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407855638) (lf 139646433263680) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 140202699579599) (lf 8781559983183671934988) (lf 140202699579599) (lf 140202699579599)) (lf 3359067)) (node (node (lf 85231410240267290920763402) (lf 1117009263874179116) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 96114251527134608588390430) (lf 1144031961552814166) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 17114718415) (lf 828744799506333718) (lf 17114718415) (lf 17114718415)) (lf 9060515864)) (node (node (lf 15235063971) (lf 1116991671688233012) (lf 15235063971) (lf 15235063971)) (node (lf 57729259970569) (lf 6125039683181291503624) (lf 57729259970569) (lf 57729259970569)) (node (lf 991329) (lf 8191210140623480274976) (lf 991329) (lf 991329)) (lf 1144030862645379156)))) (node (node (node (node (lf 1204357) (lf 810733698323546136) (lf 1204357) (lf 1204357)) (node (lf 11745419427) (lf 954863182198341686) (lf 11745419427) (lf 11745419427)) (node (lf 44535388921869) (lf 7453250292487068925960) (lf 44535388921869) (lf 44535388921869)) (node (lf 3244301) (lf 7674611236765148987428) (lf 3244301) (lf 3244301))) (node (node (lf 10470162573) (lf 1144030862041055256) (lf 10470162573) (lf 10470162573)) (node (lf 11215908654132681342992) (lf 981894675969933376) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12618104419007622332438) (lf 6125039685380314759180) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3506491) (lf 8781505964177399201848) (lf 3506491) (lf 3506491))) (node (node (lf 83417800140907063963435012) (lf 1035913683048071196) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653868811560468630) (lf 1117002666804510792) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1603338648727339076) (lf 7453205263087864905748) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3539301)) (node (node (lf 88521223397525) (lf 139646433312812) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033730115) (lf 139646433312864) (lf 5033730115) (lf 5033730115)) (node (lf 1859763) (lf 7231844337501482516506) (lf 1859763) (lf 1859763)) (lf 963869285364187188))) (node (node (node (lf 2483134469) (lf 6442811416) (lf 2483134469) (lf 2483134469)) (node (lf 101166882275492) (lf 9371900852629469298742) (lf 101166882275492) (lf 101166882275492)) (node (lf 7449731143) (lf 7674728314962298044424) (lf 7449731143) (lf 7449731143)) (node (lf 3326231) (lf 999889283538534436) (lf 3326231) (lf 3326231))) (node (node (lf 1433735) (lf 136347495776280) (lf 1433735) (lf 1433735)) (node (lf 12282388627) (lf 981901273039798336) (lf 12282388627) (lf 12282388627)) (node (lf 16644735176) (lf 747674510937079820) (lf 16644735176) (lf 16644735176)) (node (lf 3293511) (lf 936853181466984510) (lf 3293511) (lf 3293511))) (node (node (lf 30238650343447) (lf 963870381587218476) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622839) (lf 126450683084876) (lf 16711622839) (lf 16711622839)) (node (lf 135255904018658) (lf 7674728321559367811092) (lf 135255904018658) (lf 135255904018658)) (lf 3359091)) (node (node (lf 4228112407) (lf 98963160563764) (lf 4228112407) (lf 4228112407)) (node (lf 97926090784102505085681668) (lf 7453115184498247565320) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16712130743) (lf 84669375234074) (lf 16712130743) (lf 16712130743)) (lf 109960223064128))) (node (node (node (lf 1105927) (lf 100059853537304) (lf 1105927) (lf 1105927)) (node (lf 102266259726498) (lf 9371981917422762115126) (lf 102266259726498) (lf 102266259726498)) (node (lf 14027399313) (lf 5903624713299868942348) (lf 14027399313) (lf 14027399313)) (node (lf 3227943) (lf 855775195645329446) (lf 3227943) (lf 3227943))) (node (node (lf 10805715085) (lf 6863008536317934354460) (lf 10805715085) (lf 10805715085)) (node (lf 828761849185206420) (lf 1035947767908483136) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1826911) (lf 8781505939988143390732) (lf 1826911) (lf 1826911)) (node (lf 3260753) (lf 1071967769371164742) (lf 3260753) (lf 3260753))) (node (node (lf 18143619768329) (lf 6711410732) (lf 18143619768329) (lf 18143619768329)) (node (lf 102816283967642) (lf 1144030862041153620) (lf 102816283967642) (lf 102816283967642)) (node (lf 1630363545429098538) (lf 8191075027137100775446) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 9060483083)) (node (node (lf 10805805200) (lf 954862084163272756) (lf 10805805200) (lf 10805805200)) (node (lf 98531217821732469624815622) (lf 7231799291609604079624) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 69826438225983) (lf 765699904562872352) (lf 69826438225983) (lf 69826438225983)) (lf 109960223260744))) (node (node (node (lf 13490004101) (lf 6711410712) (lf 13490004101) (lf 13490004101)) (node (lf 4228243495) (lf 1116994970222952506) (lf 4228243495) (lf 4228243495)) (node (lf 8043744303020015894674) (lf 6272568601973985820684) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3326257) (lf 8781532978078582079530) (lf 3326257) (lf 3326257))) (node (node (lf 5570224147) (lf 1116978477548437532) (lf 5570224147) (lf 5570224147)) (node (lf 105015777091751) (lf 136347495776320) (lf 105015777091751) (lf 105015777091751)) (node (lf 139652943757518) (lf 6789077440436839301140) (lf 139652943757518) (lf 139652943757518)) (lf 3490139)) (node (node (lf 120407060603027) (lf 1117010363385823276) (lf 120407060603027) (lf 120407060603027)) (node (lf 140200551833775) (lf 1117012562409160794) (lf 140200551833775) (lf 140200551833775)) (node (lf 1958097) (lf 8191210135125922136086) (lf 1958097) (lf 1958097)) (lf 810733703893778460)) (node (node (lf 12013887651) (lf 1035926877456089140) (lf 12013887651) (lf 12013887651)) (node (lf 14027399365) (lf 7010483398720960593928) (lf 14027399365) (lf 14027399365)) (node (lf 3187075) (lf 7674728328156437577760) (lf 3187075) (lf 3187075)) (lf 1144031962157006934))))) (node (node (node (node (node (lf 155653) (lf 126450683084811) (lf 155653) (lf 155653)) (node (lf 55528894341157) (lf 7379535399074901999670) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663051) (lf 8191075019440519381000) (lf 1663051) (lf 1663051)) (node (lf 3449251) (lf 999887084515278880) (lf 3449251) (lf 3449251))) (node (node (lf 352267) (lf 109956263641112) (lf 352267) (lf 352267)) (node (lf 12819243183) (lf 102261293056058) (lf 12819243183) (lf 12819243183)) (node (lf 1531270608053633044) (lf 675616916899020812) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3506485) (lf 8191210149419573297200) (lf 3506485) (lf 3506485))) (node (node (lf 10403111059) (lf 954848889352650780) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841239) (lf 954873078608461896) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510223393) (lf 6125012668180596998164) (lf 6510223393) (lf 6510223393)) (lf 3318163)) (node (node (lf 119859250954395) (lf 1117012562409111596) (lf 119859250954395) (lf 119859250954395)) (node (lf 1144019321196298414) (lf 9150621008329054142554) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 974947) (lf 7674728322658879438870) (lf 974947) (lf 974947)) (lf 5100634123))) (node (node (node (lf 1597575) (lf 963856087935844376) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 1035927976698970166) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1495237412451287052) (lf 8191183105831576469512) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3211535) (lf 828752496087728164) (lf 3211535) (lf 3211535))) (node (node (lf 647185) (lf 119853210615832) (lf 647185) (lf 647185)) (node (lf 1450129) (lf 1117002666804314176) (lf 1450129) (lf 1450129)) (node (lf 14967038103) (lf 720652910891106316) (lf 14967038103) (lf 14967038103)) (node (lf 3309887) (lf 101162049650744) (lf 3309887) (lf 3309887))) (node (node (lf 99516339626117) (lf 9150620974244193681436) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953558553) (lf 1117002666804592712) (lf 35737953558553) (lf 35737953558553)) (node (lf 61029942616135) (lf 6272631656766815633428) (lf 61029942616135) (lf 61029942616135)) (lf 3359083)) (node (node (lf 87971467575444) (lf 837768491032854580) (lf 87971467575444) (lf 87971467575444)) (node (lf 15235326147) (lf 139646433312868) (lf 15235326147) (lf 15235326147)) (node (lf 8121147479) (lf 6789140494130157486106) (lf 8121147479) (lf 8121147479)) (lf 100064618348598))) (node (node (node (lf 9463472261) (lf 139646432804888) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 981884780768084022) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 999873890375745544) (lf 14966972619) (lf 14966972619)) (node (lf 3277083) (lf 6789194543922755797030) (lf 3277083) (lf 3277083))) (node (node (lf 1140957193) (lf 85768349777948) (lf 1140957193) (lf 1140957193)) (node (lf 31339638464533) (lf 1117009263874179136) (lf 31339638464533) (lf 31339638464533)) (node (lf 1558297154224275482) (lf 7453250294686092181516) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244363) (lf 936853183077679166) (lf 3244363) (lf 3244363))) (node (node (lf 84023517438318590189256710) (lf 1144014369366392876) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 32439015923739) (lf 1117019159478976588) (lf 32439015923739) (lf 32439015923739)) (node (lf 1108016365720846502) (lf 936830093333495828) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3539315)) (node (node (lf 18143888220177) (lf 9150485879449511854132) (lf 18143888220177) (lf 18143888220177)) (node (lf 116561655931074) (lf 6124985639985762959368) (lf 116561655931074) (lf 116561655931074)) (node (lf 16577781943) (lf 738678306798600224) (lf 16577781943) (lf 16577781943)) (lf 6442975239))) (node (node (node (lf 1122439) (lf 1144014369366392856) (lf 1122439) (lf 1122439)) (node (lf 1351106279510458404) (lf 954865381221597242) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6107619411) (lf 6789068428839538032652) (lf 6107619411) (lf 6107619411)) (node (lf 3195179) (lf 909818391173873702) (lf 3195179) (lf 3195179))) (node (node (lf 14026940553) (lf 9371765730346996776988) (lf 14026940553) (lf 14026940553)) (node (lf 34638441930775) (lf 126450683084864) (lf 34638441930775) (lf 34638441930775)) (node (lf 69825364418591) (lf 8781532961585907662860) (lf 69825364418591) (lf 69825364418591)) (node (lf 3473749) (lf 1071978764487606342) (lf 3473749) (lf 3473749))) (node (node (lf 31337759285257) (lf 109957605818412) (lf 31337759285257) (lf 31337759285257)) (node (lf 69823350956087) (lf 981902372954128470) (lf 69823350956087) (lf 69823350956087)) (node (lf 61030076833839) (lf 6789140491931134230550) (lf 61030076833839) (lf 61030076833839)) (lf 9060220952)) (node (node (lf 1335331) (lf 9150548929844295155764) (lf 1335331) (lf 1335331)) (node (lf 57729259987013) (lf 675614717875765256) (lf 57729259987013) (lf 57729259987013)) (node (lf 140204243271870) (lf 792721502327144480) (lf 140204243271870) (lf 140204243271870)) (lf 7114162187)))) (node (node (node (node (lf 286731) (lf 139647037456480) (lf 286731) (lf 286731)) (node (lf 1368103) (lf 837769592691966006) (lf 1368103) (lf 1368103)) (node (lf 120410416439491) (lf 6493992579054663139336) (lf 120410416439491) (lf 120410416439491)) (node (lf 3211529) (lf 936836690403262496) (lf 3211529) (lf 3211529))) (node (node (lf 80999653353768227677749252) (lf 1144024264971190296) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452267) (lf 1144016568390025274) (lf 16040452267) (lf 16040452267)) (node (lf 14295802005) (lf 6272586616372495335436) (lf 14295802005) (lf 14295802005)) (node (lf 3522871) (lf 7674728336952530599984) (lf 3522871) (lf 3522871))) (node (node (lf 14161240211) (lf 8043744272225569259548) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322647) (lf 9371909869724328706120) (lf 135802505322647) (lf 135802505322647)) (node (lf 7181475939) (lf 8781343814799604269076) (lf 7181475939) (lf 7181475939)) (lf 3490145)) (node (node (lf 18143888236565) (lf 136347495694380) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362592305) (lf 7114358880) (lf 4362592305) (lf 4362592305)) (node (lf 811059) (lf 82470351978518) (lf 811059) (lf 811059)) (lf 139646432804875))) (node (node (node (lf 873787397950718084) (lf 85769020735512) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12416589991) (lf 900819987475267638) (lf 12416589991) (lf 12416589991)) (node (lf 5436465223) (lf 855758700689211400) (lf 5436465223) (lf 5436465223)) (node (lf 3326223) (lf 855774096133701668) (lf 3326223) (lf 3326223))) (node (node (lf 385055) (lf 6711672856) (lf 385055) (lf 385055)) (node (lf 3959873587) (lf 119852807848000) (lf 3959873587) (lf 3959873587)) (node (lf 14430150857) (lf 720652913172807692) (lf 14430150857) (lf 14430150857)) (node (lf 3195205) (lf 8781587028970692018232) (lf 3195205) (lf 3195205))) (node (node (lf 810733704834072708) (lf 954862082686615596) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524816023605) (lf 1117010363385823308) (lf 66524816023605) (lf 66524816023605)) (node (lf 56631493189671) (lf 7453250299084138692628) (lf 56631493189671) (lf 56631493189671)) (lf 3539307)) (node (node (lf 2214846491) (lf 98961147297844) (lf 2214846491) (lf 2214846491)) (node (lf 1613893) (lf 5682227753418909384712) (lf 1613893) (lf 1613893)) (node (lf 8523800631) (lf 765696603746287642) (lf 8523800631) (lf 8523800631)) (lf 100064618610742))) (node (node (node (lf 10000375941) (lf 900818886352863256) (lf 10000375941) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 1035927976699232310) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712209) (lf 909801898499457032) (lf 1712209) (lf 1712209)) (node (lf 3522845) (lf 828753595599355942) (lf 3522845) (lf 3522845))) (node (node (lf 2214731785) (lf 7379508363183486566428) (lf 2214731785) (lf 2214731785)) (node (lf 1387139475112755220) (lf 117654455763008) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 122610245001371) (lf 8781415867995595816972) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440973) (lf 107759119417412) (lf 3440973) (lf 3440973))) (node (node (lf 100065692762246) (lf 1144016568389681196) (lf 100065692762246) (lf 100065692762246)) (node (lf 105015911276715) (lf 963886874932985940) (lf 105015911276715) (lf 105015911276715)) (node (lf 66527500738633) (lf 6493974572352735019030) (lf 66527500738633) (lf 66527500738633)) (lf 3449251)) (node (node (lf 53330676293661) (lf 98963160662068) (lf 53330676293661) (lf 53330676293661)) (node (lf 116561454579844) (lf 7674512142180183867400) (lf 116561454579844) (lf 116561454579844)) (node (lf 1693419988264484920) (lf 7674593220167616217120) (lf 1693419988264484920) (lf 1693419988264484920)) (lf 6711410699))) (node (node (node (lf 40133852209157) (lf 1144016568389681176) (lf 40133852209157) (lf 40133852209157)) (node (lf 3288719403) (lf 1035930175722225722) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 7453151215494289850380) (lf 14295916739) (lf 14295916739)) (node (lf 3506477) (lf 7453277332776530870314) (lf 3506477) (lf 3506477))) (node (node (lf 7674638256168252833928) (lf 85767007764508) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 65425170161703) (lf 126450683117632) (lf 65425170161703) (lf 65425170161703)) (node (lf 105785658223678075989245982) (lf 7674755338759085572108) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3408215) (lf 1071971067906293840) (lf 3408215) (lf 3408215))) (node (node (lf 1269787) (lf 136347495530540) (lf 1269787) (lf 1269787)) (node (lf 96111964126363120197550110) (lf 1117010363385905238) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 17114718439) (lf 6494019608349008805910) (lf 17114718439) (lf 17114718439)) (lf 119855827861528)) (node (node (lf 11208532131) (lf 98962758172724) (lf 11208532131) (lf 11208532131)) (node (lf 57729259986953) (lf 7674539163777948139528) (lf 57729259986953) (lf 57729259986953)) (node (lf 1040505) (lf 7674674284960909033504) (lf 1040505) (lf 1040505)) (lf 116554944118795)))) (node (node (node (node (lf 548899) (lf 136347495776267) (lf 548899) (lf 548899)) (node (lf 10847144912192639614982) (lf 9371783759039157452854) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14631395522) (lf 747672311913824264) (lf 14631395522) (lf 14631395522)) (node (lf 3326217) (lf 747687705076613156) (lf 3326217) (lf 3326217))) (node (node (lf 85771571798148) (lf 116554944118808) (lf 85771571798148) (lf 85771571798148)) (node (lf 8781505959783715651750) (lf 109956263641152) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232641372183) (lf 693631315408535564) (lf 52232641372183) (lf 52232641372183)) (node (lf 3391803) (lf 936845486496284720) (lf 3391803) (lf 3391803))) (node (node (lf 46731190542357) (lf 8486484144393913319452) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925142) (lf 109957874450504) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15504007331) (lf 7010483405318030360596) (lf 15504007331) (lf 15504007331)) (lf 3424613)) (node (node (lf 1279039888305635348) (lf 1117019159478976556) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 11806208975238511067168) (lf 1117019159478976608) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 2023635) (lf 6051252716781923729434) (lf 2023635) (lf 2023635)) (lf 98960341893131))) (node (node (node (lf 2483101701) (lf 4295327768) (lf 2483101701) (lf 2483101701)) (node (lf 11879620745) (lf 1116992771199696950) (lf 11879620745) (lf 11879620745)) (node (lf 6375989323) (lf 8781505937789120135176) (lf 6375989323) (lf 6375989323)) (node (lf 3227927) (lf 882795693897973796) (lf 3227927) (lf 3227927))) (node (node (lf 1187975) (lf 139646433230872) (lf 1187975) (lf 1187975)) (node (lf 12148170899) (lf 136347495530560) (lf 12148170899) (lf 12148170899)) (node (lf 14363033800) (lf 738667311682322444) (lf 14363033800) (lf 14363033800)) (node (lf 3211591) (lf 8191237178713918963774) (lf 3211591) (lf 3211591))) (node (node (lf 7822230220957683957892) (lf 837769590141796396) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11511308769138242404376) (lf 1117012562409111628) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 108203214782563847118798886) (lf 828743702276407316) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3309935)) (node (node (lf 2080595991) (lf 98962489475124) (lf 2080595991) (lf 2080595991)) (node (lf 55531042054213) (lf 6493884492663606050824) (lf 55531042054213) (lf 55531042054213)) (node (lf 17114800375) (lf 7674674281662374150170) (lf 17114800375) (lf 17114800375)) (lf 102263641604154))) (node (node (node (lf 13221666949) (lf 1035926877187244056) (lf 13221666949) (lf 13221666949)) (node (lf 11678343330) (lf 1116992771199893558) (lf 11678343330) (lf 11678343330)) (node (lf 12396576851988690042896) (lf 1071931485487693832) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3326241) (lf 828753597881057318) (lf 3326241) (lf 3326241))) (node (node (lf 5436088337) (lf 810733701544968220) (lf 5436088337) (lf 5436088337)) (node (lf 101716973625493) (lf 1144031961552699456) (lf 101716973625493) (lf 101716973625493)) (node (lf 122060489179290) (lf 8191183108030599725068) (lf 122060489179290) (lf 122060489179290)) (node (lf 3178833) (lf 999906876395864132) (lf 3178833) (lf 3178833))) (node (node (lf 18143619768341) (lf 117653516058668) (lf 18143619768341) (lf 18143619768341)) (node (lf 104466155454634) (lf 116554944217172) (lf 104466155454634) (lf 104466155454634)) (node (lf 1621361843598311496) (lf 720658408449245206) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 3416479)) (node (node (lf 87046200935750735069642768) (lf 954862083492184116) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 56630687948871) (lf 6124994647185017716744) (lf 56630687948871) (lf 56630687948871)) (node (lf 8523735135) (lf 7453250305681208459296) (lf 8523735135) (lf 8523735135)) (lf 136348502523968))) (node (node (node (lf 9740205143286557491204) (lf 117653516058648) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3154468903) (lf 9150485882748046737466) (lf 3154468903) (lf 3154468903)) (node (lf 14430134419) (lf 8781316788803793485836) (lf 14430134419) (lf 14430134419)) (node (lf 3244337) (lf 8191210146121038413866) (lf 3244337) (lf 3244337))) (node (node (lf 3422724115) (lf 85768618377244) (lf 3422724115) (lf 3422724115)) (node (lf 93696104703966975552176150) (lf 126450951569472) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122610177982670) (lf 936825695286984716) (lf 122610177982670) (lf 122610177982670)) (lf 3391835)) (node (node (lf 85232590831888008332066826) (lf 981902372551442476) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 96114251522628260181950494) (lf 119853479100506) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 17114718383) (lf 7674674279463350894614) (lf 17114718383) (lf 17114718383)) (lf 126452897726488)) (node (node (lf 11476983971) (lf 1144013269855109172) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874249) (lf 6272613635771236352008) (lf 57729796874249) (lf 57729796874249)) (node (lf 991297) (lf 855771897110446112) (lf 991297) (lf 991297)) (lf 117656804655190)))) (node (node (node (node (lf 1335429) (lf 819740897712504856) (lf 1335429) (lf 1335429)) (node (lf 12282290339) (lf 963870381587300406) (lf 12282290339) (lf 12282290339)) (node (lf 42336231399437) (lf 7010591485112017682440) (lf 42336231399437) (lf 42336231399437)) (node (lf 3260685) (lf 8191120070829955956772) (lf 3260685) (lf 3260685))) (node (node (lf 10470137988) (lf 981902372551442456) (lf 10470137988) (lf 10470137988)) (node (lf 1369121227842879504) (lf 109957605818432) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12618104422856248573974) (lf 6272613637970259607564) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3522875) (lf 882806686732550200) (lf 3522875) (lf 3522875))) (node (node (lf 83418980732527781374738436) (lf 85769021292572) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1515577) (lf 1144024264971386952) (lf 1515577) (lf 1515577)) (node (lf 1603338648727339044) (lf 7674566191972782178324) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3424615)) (node (node (lf 88521223397517) (lf 819754092523339828) (lf 88521223397517) (lf 88521223397517)) (node (lf 5570601027) (lf 1144050653250650208) (lf 5570601027) (lf 5570601027)) (node (lf 1728691) (lf 720660607472500762) (lf 1728691) (lf 1728691)) (lf 98965106982964))) (node (node (node (lf 4630618117) (lf 6711246872) (lf 4630618117) (lf 4630618117)) (node (lf 96768164659336) (lf 963870382258569270) (lf 96768164659336) (lf 96768164659336)) (node (lf 7449862223) (lf 8191237149027105013768) (lf 7449862223) (lf 7449862223)) (node (lf 3408153) (lf 90166933372964) (lf 3408153) (lf 3408153))) (node (node (lf 1695879) (lf 139646433312792) (lf 1695879) (lf 1695879)) (node (lf 12550824099) (lf 116554675683392) (lf 12550824099) (lf 12550824099)) (node (lf 1794139) (lf 6789167508031340363788) (lf 1794139) (lf 1794139)) (node (lf 3342663) (lf 999903577189695550) (lf 3342663) (lf 3342663))) (node (node (lf 47830836387863) (lf 981884780365135916) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711622837) (lf 7114326092) (lf 16711622837) (lf 16711622837)) (node (lf 1108016365720846502) (lf 936830091722801172) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3391859)) (node (node (lf 6375596055) (lf 1116991671687970868) (lf 6375596055) (lf 6375596055)) (node (lf 97926681079912863791333380) (lf 7674476113383164837896) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114783975) (lf 6125057710773940551712) (lf 17114783975) (lf 17114783975)) (lf 109955995140107))) (node (node (node (lf 73735) (lf 100060658843672) (lf 73735) (lf 73735)) (node (lf 26941055131685) (lf 1116992771199942710) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912791167120) (lf 6051198665889813790732) (lf 114912791167120) (lf 114912791167120)) (node (lf 3260711) (lf 8781505954281794551846) (lf 3260711) (lf 3260711))) (node (node (lf 11879456909) (lf 819740898383806492) (lf 11879456909) (lf 11879456909)) (node (lf 99517749035156) (lf 119853881704512) (lf 99517749035156) (lf 99517749035156)) (node (lf 53332690034775) (lf 882782497476739084) (lf 53332690034775) (lf 53332690034775)) (node (lf 3342673) (lf 999913472794427462) (lf 3342673) (lf 3342673))) (node (node (lf 31338296188951) (lf 126450682822700) (lf 31338296188951) (lf 31338296188951)) (node (lf 855786745484361882) (lf 1117009263874310228) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1630361895557480490) (lf 720658410730946582) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 85770966892568)) (node (node (lf 10805805200) (lf 9150539922645040398388) (lf 10805805200) (lf 10805805200)) (node (lf 98531217821735768226848774) (lf 675614715594063880) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 140204310388959) (lf 7010555469509138186272) (lf 140204310388959) (lf 140204310388959)) (lf 109957874253835))) (node (node (node (lf 13490069641) (lf 126450682822680) (lf 13490069641) (lf 13490069641)) (node (lf 7449468967) (lf 954865382027067450) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 6493929530858903093260) (lf 1744981) (lf 1744981)) (node (lf 3375413) (lf 7674755355251759988778) (lf 3375413) (lf 3375413))) (node (node (lf 10134659219) (lf 1144000075715313692) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091735) (lf 139646433312832) (lf 105015777091735) (lf 105015777091735)) (node (lf 1144036915530088654) (lf 675621312663830548) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3539291)) (node (node (lf 120409073885339) (lf 1144031961552699436) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015844192430) (lf 1144034160576036954) (lf 105015844192430) (lf 105015844192430)) (node (lf 1958065) (lf 855766399552307222) (lf 1958065) (lf 1958065)) (lf 954848891969896476)) (node (node (lf 15235113123) (lf 9150620987438333214772) (lf 15235113123) (lf 15235113123)) (node (lf 114912455598217) (lf 7231844327605877866504) (lf 114912455598217) (lf 114912455598217)) (node (lf 3195139) (lf 8191237162221244547104) (lf 3195139) (lf 3195139)) (lf 1144031961552699403))))) (node (node (node (node (node (lf 286725) (lf 9060565088) (lf 286725) (lf 286725)) (node (lf 12148056227) (lf 837769591349788726) (lf 12148056227) (lf 12148056227)) (node (lf 58829979623499) (lf 720650714149552136) (lf 58829979623499) (lf 58829979623499)) (node (lf 3514795) (lf 87967910117408) (lf 3514795) (lf 3514795))) (node (node (lf 614411) (lf 981894675969933336) (lf 614411) (lf 614411)) (node (lf 16040468655) (lf 1035930175722487866) (lf 16040468655) (lf 16040468655)) (node (lf 186922681532436) (lf 5903651734897633214476) (lf 186922681532436) (lf 186922681532436)) (node (lf 3522869) (lf 855780693203468336) (lf 3522869) (lf 3522869))) (node (node (lf 12013723795) (lf 954848889621086236) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 9150539933640156676168) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585320401457250336) (lf 7231817312605183361044) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3342687)) (node (node (lf 981886983818403986) (lf 6711672876) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 35738356228145) (lf 9371981937213971415130) (lf 35738356228145) (lf 35738356228145)) (node (lf 974931) (lf 882787997316579350) (lf 974931) (lf 974931)) (lf 116553870049291))) (node (node (node (lf 1335443) (lf 85768349646872) (lf 1335443) (lf 1335443)) (node (lf 11879637157) (lf 100062672191542) (lf 11879637157) (lf 11879637157)) (node (lf 1495239061920055308) (lf 828737105206640648) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 3244303) (lf 7453313358275015016484) (lf 3244303) (lf 3244303))) (node (node (lf 253963) (lf 1035947767908483096) (lf 253963) (lf 253963)) (node (lf 1466419) (lf 1144024264971190336) (lf 1466419) (lf 1466419)) (node (lf 16577650839) (lf 7453205258689818394636) (lf 16577650839) (lf 16577650839)) (node (lf 3350935) (lf 1071957873766481976) (lf 3350935) (lf 3350935))) (node (node (lf 117108525670533) (lf 1116978477548781596) (lf 117108525670533) (lf 117108525670533)) (node (lf 66524816023607) (lf 116554675683404) (lf 66524816023607) (lf 66524816023607)) (node (lf 61029942616103) (lf 6493992585651732906004) (lf 61029942616103) (lf 61029942616103)) (lf 3441003)) (node (node (lf 87971467575436) (lf 837768493180338228) (lf 87971467575436) (lf 87971467575436)) (node (lf 14161633475) (lf 1117019159479009382) (lf 14161633475) (lf 14161633475)) (node (lf 8121147447) (lf 6789149501329412243482) (lf 8121147447) (lf 8121147447)) (lf 900819990092513334))) (node (node (node (lf 10000343173) (lf 819754091852234776) (lf 10000343173) (lf 10000343173)) (node (lf 58826892337187) (lf 8486484158687564480566) (lf 58826892337187) (lf 58826892337187)) (node (lf 16040714443) (lf 74773770584072) (lf 16040714443) (lf 16040714443)) (node (lf 3375389) (lf 792724800862027814) (lf 3375389) (lf 3375389))) (node (node (lf 2214731789) (lf 1116978477548273692) (lf 2214731789) (lf 2214731789)) (node (lf 1387139475112869924) (lf 1144030862041055296) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1558297154224209946) (lf 7674611223571009454092) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260747) (lf 8781587032269226901566) (lf 3260747) (lf 3260747))) (node (node (lf 84023517546408279848181766) (lf 102258876825644) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1414164371814629418) (lf 1144040757645852748) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66527500755045) (lf 999880488116797460) (lf 66527500755045) (lf 66527500755045)) (lf 3252619)) (node (node (lf 35736342732825) (lf 9371846808334429126708) (lf 35736342732825) (lf 35736342732825)) (node (lf 954873085387358340) (lf 6789068426640514777096) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16577650871) (lf 6272640670563140157472) (lf 16577650871) (lf 16577650871)) (lf 9060483136))) (node (node (node (lf 1237127) (lf 102258876825624) (lf 1237127) (lf 1237127)) (node (lf 1351104630041640972) (lf 963872580610555962) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5839151123) (lf 7010429357724455305228) (lf 5839151123) (lf 5839151123)) (node (lf 3375405) (lf 8781559997477323096102) (lf 3375405) (lf 3375405))) (node (node (lf 11879587985) (lf 837755296893321244) (lf 11879587985) (lf 11879587985)) (node (lf 31339772698647) (lf 7114326080) (lf 31339772698647) (lf 31339772698647)) (node (lf 105784551419033653416149022) (lf 909804095509413900) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3490133) (lf 130849266532422) (lf 3490133) (lf 3490133))) (node (node (lf 31338296188937) (lf 1117002666804314156) (lf 31338296188937) (lf 31338296188937)) (node (lf 69823350956063) (lf 117654455844950) (lf 69823350956063) (lf 69823350956063)) (node (lf 69826438291503) (lf 8191093041535610290198) (lf 69826438291503) (lf 69826438291503)) (lf 109960223064088)) (node (node (lf 2617548835) (lf 981883681256456244) (lf 2617548835) (lf 2617548835)) (node (lf 40136939708425) (lf 5903651732698609958920) (lf 40136939708425) (lf 40136939708425)) (node (lf 140204243140798) (lf 7010591498306157215776) (lf 140204243140798) (lf 140204243140798)) (lf 981901276059746388)))) (node (node (node (node (lf 548875) (lf 7114358795) (lf 548875) (lf 548875)) (node (lf 56628540203047) (lf 837769592960401462) (lf 56628540203047) (lf 56628540203047)) (node (lf 119860593516738) (lf 8191093033839028895752) (lf 119860593516738) (lf 119860593516738)) (node (lf 3227913) (lf 999887085186564128) (lf 3227913) (lf 3227913))) (node (node (lf 81000833945388945089052676) (lf 6443073560) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819226791) (lf 9150620990736868098106) (lf 12819226791) (lf 12819226791)) (node (lf 117112082825364) (lf 7231817308207136849932) (lf 117112082825364) (lf 117112082825364)) (node (lf 3277113) (lf 882802290967740464) (lf 3277113) (lf 3277113))) (node (node (lf 7748434236364146507923) (lf 963856088607408156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 981894676372734024) (lf 135801968320663) (lf 135801968320663)) (node (lf 7181492323) (lf 6051252713483388846100) (lf 7181492323) (lf 7181492323)) (lf 3514795)) (node (node (lf 18143888236557) (lf 139646433230892) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362592289) (lf 136347495727200) (lf 4362592289) (lf 4362592289)) (node (lf 679987) (lf 7674755344256643710998) (lf 679987) (lf 679987)) (lf 819754097288069172))) (node (node (node (lf 1089541) (lf 1116978477548142616) (lf 1089541) (lf 1089541)) (node (lf 11879637129) (lf 9371846809433940754486) (lf 11879637129) (lf 11879637129)) (node (lf 6376005711) (lf 7674701293364533772296) (lf 6376005711) (lf 6376005711)) (node (lf 3195157) (lf 882795691616272420) (lf 3195157) (lf 3195157))) (node (node (lf 647199) (lf 126450683084824) (lf 647199) (lf 647199)) (node (lf 12282405043) (lf 6443073600) (lf 12282405043) (lf 12282405043)) (node (lf 16711868629) (lf 6272631652368769122316) (lf 16711868629) (lf 16711868629)) (node (lf 3227973) (lf 1071957873766760504) (lf 3227973) (lf 3227973))) (node (node (lf 954848892909928580) (lf 98962489376812) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524279119897) (lf 1144031961552699468) (lf 66524279119897) (lf 66524279119897)) (node (lf 61029808136231) (lf 7231952420594004721684) (lf 61029808136231) (lf 61029808136231)) (lf 3162479)) (node (node (lf 2214846487) (lf 954862082686713908) (lf 2214846487) (lf 2214846487)) (node (lf 55530505150531) (lf 5903588682303826657288) (lf 55530505150531) (lf 55530505150531)) (node (lf 7986798679) (lf 7453250302382673575962) (lf 7986798679) (lf 7986798679)) (lf 1035927978913873974))) (node (node (node (lf 11074117765) (lf 98961147199512) (lf 11074117765) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 100062672453686) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535523156041) (lf 8191291192222633558024) (lf 44535523156041) (lf 44535523156041)) (node (lf 3178785) (lf 7453313359374526644262) (lf 3178785) (lf 3178785))) (node (node (lf 3288473609) (lf 7822230220953321111580) (lf 3288473609) (lf 3288473609)) (node (lf 101716973740197) (lf 1035945568885194816) (lf 101716973740197) (lf 101716973740197)) (node (lf 120410684874907) (lf 7453277316283856453644) (lf 120410684874907) (lf 120410684874907)) (node (lf 3457357) (lf 909834883848290372) (lf 3457357) (lf 3457357))) (node (node (lf 117657878806662) (lf 109955995140140) (lf 117657878806662) (lf 117657878806662)) (node (lf 105015911276699) (lf 9150548947436481200212) (lf 105015911276699) (lf 105015911276699)) (node (lf 1621361843598311524) (lf 6789122477532624715798) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3473785)) (node (node (lf 35736342700049) (lf 1116991671688069172) (lf 35736342700049) (lf 35736342700049)) (node (lf 116561655931012) (lf 8191020976244990836744) (lf 116561655931012) (lf 116561655931012)) (node (lf 16712130745) (lf 747685506053357600) (lf 16712130745) (lf 16712130745)) (lf 126452897726528))) (node (node (node (lf 9739988966106397196292) (lf 109955995140120) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288719399) (lf 1116994970222854202) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 7674512144379207122956) (lf 14295916691) (lf 14295916691)) (node (lf 3522861) (lf 792726999885283370) (lf 3522861) (lf 3522861))) (node (node (lf 1204243) (lf 954848888547180572) (lf 1204243) (lf 1204243)) (node (lf 65424633159703) (lf 7114358848) (lf 65424633159703) (lf 65424633159703)) (node (lf 140202699612375) (lf 8191264172823892541452) (lf 140202699612375) (lf 140202699612375)) (lf 3424599)) (node (node (lf 50031738724379) (lf 139646433067052) (lf 50031738724379) (lf 50031738724379)) (node (lf 96114251527134608856891422) (lf 1144031961552781398) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 16040911055) (lf 7010591492808599076886) (lf 16040911055) (lf 16040911055)) (lf 6442647559)) (node (node (lf 11476967587) (lf 1035926877187604532) (lf 11476967587) (lf 11476967587)) (node (lf 57729796874309) (lf 693629116385280008) (lf 57729796874309) (lf 57729796874309)) (node (lf 1040481) (lf 8191183119025716002848) (lf 1040481) (lf 1040481)) (lf 1035944471588290644)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144050653854679160) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912193109417990) (lf 900819985864589366) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 119860593516738) (lf 8781397851398063046664) (lf 119860593516738) (lf 119860593516738)) (node (lf 3178765) (lf 765702101304426532) (lf 3178765) (lf 3178765))) (node (node (lf 85771571798148) (lf 1035944469373550616) (lf 85771571798148) (lf 85771571798148)) (node (lf 1450033) (lf 954873077803057216) (lf 1450033) (lf 1450033)) (node (lf 12618104422856248672326) (lf 8781343810401557757964) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3440955) (lf 7674701319752812838968) (lf 3440955) (lf 3440955))) (node (node (lf 46732801155093) (lf 9150566931048665137180) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076626847213796245654) (lf 1035937872303882312) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 126459072495778) (lf 7231844334202947633172) (lf 126459072495778) (lf 126459072495778)) (lf 3457381)) (node (node (lf 1279038238836817932) (lf 1144040757645852716) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1597507) (lf 1144040757645852768) (lf 1597507) (lf 1597507)) (node (lf 2023603) (lf 6125039693076896153626) (lf 2023603) (lf 2023603)) (lf 900818890580885556))) (node (node (node (lf 4630585349) (lf 116553870049304) (lf 4630585349) (lf 4630585349)) (node (lf 12416491657) (lf 954863183003811894) (lf 12416491657) (lf 12416491657)) (node (lf 7449731147) (lf 882780298453483528) (lf 7449731147) (lf 7449731147)) (node (lf 3277079) (lf 8781532974780047196196) (lf 3277079) (lf 3277079))) (node (node (lf 1433745) (lf 136347495727128) (lf 1433745) (lf 1433745)) (node (lf 12550856883) (lf 139646433067072) (lf 12550856883) (lf 12550856883)) (node (lf 16644751572) (lf 6789149493632830849036) (lf 16644751572) (lf 16644751572)) (node (lf 3227975) (lf 882809987549134910) (lf 3227975) (lf 3227975))) (node (node (lf 954862087519248516) (lf 100059853537324) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12416639157) (lf 1144034160575987788) (lf 12416639157) (lf 12416639157)) (node (lf 131407143526567) (lf 855765300040679444) (lf 131407143526567) (lf 131407143526567)) (lf 3342703)) (node (node (lf 4228112411) (lf 98962757910580) (lf 4228112411) (lf 4228112411)) (node (lf 55531042086981) (lf 7231754255613330292744) (lf 55531042086981) (lf 55531042086981)) (node (lf 16712130791) (lf 8191183115727181119514) (lf 16712130791) (lf 16712130791)) (lf 954865384644313146))) (node (node (node (lf 13221798021) (lf 1116991671687872536) (lf 13221798021) (lf 13221798021)) (node (lf 12483674283) (lf 1144014369366769718) (lf 12483674283) (lf 12483674283)) (node (lf 12396644407632502259728) (lf 5534689831825006821388) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3162407) (lf 8781478932684030279718) (lf 3162407) (lf 3162407))) (node (node (lf 5436219409) (lf 8486313007608072929308) (lf 5436219409) (lf 5436219409)) (node (lf 101167217918116) (lf 119853210615872) (lf 101167217918116) (lf 101167217918116)) (node (lf 120410617757850) (lf 7453340366678639755276) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211601) (lf 1071964470836527172) (lf 3211601) (lf 3211601))) (node (node (lf 13745439023113) (lf 119852807749676) (lf 13745439023113) (lf 13745439023113)) (node (lf 104466155454618) (lf 116555346870356) (lf 104466155454618) (lf 104466155454618)) (node (lf 61030076604459) (lf 7453205264187376533526) (lf 61030076604459) (lf 61030076604459)) (lf 3383707)) (node (node (lf 87046201075363972919820304) (lf 954862083760619572) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 98530627489893313900199942) (lf 6789077433839769534472) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8523735103) (lf 7674611234566125731872) (lf 8523735103) (lf 8523735103)) (lf 139647037456448))) (node (node (node (lf 9740205143287027277830) (lf 119852807749656) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 4228243499) (lf 9371846811632964010042) (lf 4228243499) (lf 4228243499)) (node (lf 14698569923) (lf 5903633720499123699724) (lf 14698569923) (lf 14698569923)) (node (lf 3260721) (lf 8781505956480817807402) (lf 3260721) (lf 3260721))) (node (node (lf 5570207763) (lf 1035913683047809052) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957927) (lf 1117019159478976576) (lf 101717107957927) (lf 101717107957927)) (node (lf 139652943790294) (lf 5903633724897170210836) (lf 139652943790294) (lf 139652943790294)) (lf 3440987)) (node (node (lf 85232590957989897410068490) (lf 117654187327532) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200551866551) (lf 1035947767908532314) (lf 140200551866551) (lf 140200551866551)) (node (lf 140203773452495) (lf 8191183113528157863958) (lf 140203773452495) (lf 140203773452495)) (lf 136348502523928)) (node (node (lf 12013854883) (lf 98963160858676) (lf 12013854883) (lf 12013854883)) (node (lf 12101532530700077023300) (lf 6493974564656153624584) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 794689) (lf 882793492593016864) (lf 794689) (lf 794689)) (lf 1035945571099918422)))) (node (node (node (node (lf 1597573) (lf 85766202163224) (lf 1597573) (lf 1597573)) (node (lf 15503515811) (lf 981884780365217846) (lf 15503515811) (lf 15503515811)) (node (lf 44535388872717) (lf 7231952413996934955016) (lf 44535388872717) (lf 44535388872717)) (node (lf 3293453) (lf 765702103586127908) (lf 3293453) (lf 3293453))) (node (node (lf 139275) (lf 117654187327512) (lf 139275) (lf 139275)) (node (lf 11215908654132681342992) (lf 109957874253888) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14967038163) (lf 6789122472035066576908) (lf 14967038163) (lf 14967038163)) (node (lf 3162431) (lf 7674728341350577111096) (lf 3162431) (lf 3162431))) (node (node (lf 99516339626131) (lf 1116978477548699676) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953558581) (lf 1117002666804543560) (lf 35737953558581) (lf 35737953558581)) (node (lf 1603336999258325028) (lf 8191075026037589147668) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457383)) (node (node (lf 86322065875085) (lf 7822239241346715402292) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033746499) (lf 1117019159478976612) (lf 5033746499) (lf 5033746499)) (node (lf 135255098540210) (lf 7453205266386399789082) (lf 135255098540210) (lf 135255098540210)) (lf 98962489376779))) (node (node (node (lf 2483200005) (lf 126450682658840) (lf 2483200005) (lf 2483200005)) (node (lf 101166211170440) (lf 8486466144289054965814) (lf 101166211170440) (lf 101166211170440)) (node (lf 14027448523) (lf 882780300735184904) (lf 14027448523) (lf 14027448523)) (node (lf 3162395) (lf 7674755351953225105444) (lf 3162395) (lf 3162395))) (node (node (lf 1695919) (lf 810733698323677212) (lf 1695919) (lf 1695919)) (node (lf 12550824083) (lf 116554944118848) (lf 12550824083) (lf 12550824083)) (node (lf 52232909840411) (lf 7010528436916257636364) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490121) (lf 104460584534078) (lf 3490121) (lf 3490121))) (node (node (lf 47832447000599) (lf 100062001020972) (lf 47832447000599) (lf 47832447000599)) (node (lf 136351858475188) (lf 136347495694412) (lf 136351858475188) (lf 136351858475188)) (node (lf 130857387704486) (lf 81370840350740) (lf 130857387704486) (lf 130857387704486)) (lf 3424627)) (node (node (lf 6375858207) (lf 1144013269854847028) (lf 6375858207) (lf 6375858207)) (node (lf 97926681115941660810297348) (lf 5534689829625983565832) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17114783959) (lf 6272631663363885400096) (lf 17114783959) (lf 17114783959)) (lf 116553870213127))) (node (node (node (lf 188423) (lf 954863182198259736) (lf 188423) (lf 188423)) (node (lf 26941055131661) (lf 9372062982216054931510) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 6124985642184786214924) (lf 1728595) (lf 1728595)) (node (lf 3309863) (lf 882796793409601574) (lf 3309863) (lf 3309863))) (node (node (lf 14026940557) (lf 7822239228152575868956) (lf 14026940557) (lf 14026940557)) (node (lf 101167217803412) (lf 1117012562409111616) (lf 101167217803412) (lf 101167217803412)) (node (lf 69825498701915) (lf 7453367388276404027404) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375445) (lf 114356189265990) (lf 3375445) (lf 3375445))) (node (node (lf 31337759301641) (lf 7114063916) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564735) (lf 9150621005030519259220) (lf 1564735) (lf 1564735)) (node (lf 1957999) (lf 8781370837496880168982) (lf 1957999) (lf 1957999)) (lf 98965106622488)) (node (node (lf 1319068) (lf 8043744285419708792884) (lf 1319068) (lf 1319068)) (node (lf 98531217821735768159698950) (lf 7453160220494521352200) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140204310257855) (lf 792721500045443104) (lf 140204310257855) (lf 140204310257855)) (lf 109958276907019))) (node (node (node (lf 900799099506311300) (lf 7114063896) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449600047) (lf 9371900854828492554298) (lf 7449600047) (lf 7449600047)) (node (lf 186922681647172) (lf 7231799293808627335180) (lf 186922681647172) (lf 186922681647172)) (node (lf 3391797) (lf 8191264189316566958122) (lf 3391797) (lf 3391797))) (node (node (lf 10403094675) (lf 900805693824106524) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 1144050653250650176) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510338129) (lf 7674521155976508391444) (lf 6510338129) (lf 6510338129)) (lf 3162463)) (node (node (lf 120409073868947) (lf 119853210615852) (lf 120409073868947) (lf 120409073868947)) (node (lf 139650796044470) (lf 1117012562409193562) (lf 139650796044470) (lf 139650796044470)) (node (lf 16040730801) (lf 8781505945485701529622) (lf 16040730801) (lf 16040730801)) (lf 102258474057739)) (node (node (lf 8338730055520019054755) (lf 9371981916323250487348) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490495625) (lf 720650711867850760) (lf 13490495625) (lf 13490495625)) (node (lf 3252619) (lf 882793494874718240) (lf 3252619) (lf 3252619)) (lf 9060515936))))))
set_option maxRecDepth 524288 in
private def p30585 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbac7f5429f87160a7a801c271053d1a9638286a49fb709ec03081b71fb6400a32dc65b0e8e1a82364c6a70d9118fe3a8863ea0bb09244bb505b80520f3278ac0651e294166224902aa0af2df42f88ad6a0ab03840f14f0180963c027d2c25d1f49084e03082128c5317bc47e40b38c5202ca829c0eb20a3110406048db91b60d944734fdb9fb61a82827c0e703c5413607180c0a09701747c650498716074a823c0851f8d4116152902aa02b3e14305462381664054311504385460302820c6410d6940fe1c382a0a07b13fc22b5009873e40227cbcf9701653db613a8f6ca07703ac81b50398d6a1b0e3a986c2a06f0a04060503581ce0302819c05d0166188c3a8860b00e6001c3aa503181ce0772817c4ff09d13e6602880969e5302e40f146b781663e640a246278166188c31387510e8e182c35b807100120f5a359cf290d65409605986230c4e1d443a3860b0d6e40941eb502d86120e12815c06905060302814c3f108a5409e02e9025801201ca811c38b11d54086175865ea03f0bac7e3501d8062024280dc0cf08664012307c42b00ba0e7c307501980ba183e1f583d8871b183c3a386750719405e06784390a52401280ac7510daa11521c6c38d054119e638286790541404e146825aa02317dc570462d8c5a02ca807c0b30c461d443058072a01b123425d500b80ba056c0a250098aae102a782c5011e09401e7e586d8a00b0fb42ffc05d0bfd3dc631180b28eab3dc4109473d8eaa1cf42c84f1980a63c627fec05d1ff9400e1a1836c9ecf3f2c33a40779ece01da800c0cd1fff017403b4ffd806a01ba7fdc15b019a09bc32f4ff980ba00dc1f980709fef0e2c1504f7d8a02115a32fc05d1f461c1432f82110022001c7be4fa380ba184c31c8fa29f2f3e5c10b46a38e661a8a7facf9b0c853e0600b80b31f0217f27f9c067094a053a357c7470d5d1af635386bc8c4b18940594f83868602cc7c181729e0b02cc22b8f050c45046e019805d019a0634038862f02353fc67e681d29fdf0174062808d00e23fb67e5861a9fd703e40a14fe988ca1374262424b810a092a7f3c5f113751a563aa86949fcb1b743538620924f23e42fa89269fc707d4144825a8deb1d5437a4fe18bee2e6a315c62b01651b863aa86e09fbf0aac1644fdd85560d227edc7470cb63db27ecc2ab058d195e0f782588bf717ec32b4fd781b6078a5d4c5f5175118be31787530c193f5622180c09f2303647c84fd380ce0bf40a64fc185563f02331c7510cc53f460f5852f04313f3e3a3865a9f9b19447e5c7470c1d3f260ad81d29f8f017c0598f99029117ee2fd8fc58ce20a827e1c27305413f0616381f906911a4e3ab86929f7b2bec2f68afc8c333ef430c424d849a3efe3328fbd9f3e0a72792c0471e49266e4cd85f112bd3eee3a986189f7314747bac5911eea1c427dbc7530cc93e5e7cb865a9f5701847d54fb58166023c31187510c2d3ece02880989f23011404a46018cae197c2fd86010c161aec7c84fb18c4e02ca2ffc0b30c46189c2fd85ff0c161adc7c8cf9100e53ebe3a386b69f5b197c38286ba9f5707ac1094fa9873e12541ef4fa781d2078a7d2c0b30c4617ec338829c8c6b017c067815f0166188c31385fb0bfe182c31a8fa380de00140a14fa1811a0a6c30c8f9f8ea619ca7cec43f01813e567ca80b29f371d1c31a4f998c6a3e5e3a386269f2b18a479081429f27180433c4f9180120f62318c7510c613e3e02f8035019a056c7c6c06f1ecf02cc7b3860a8c8b1ccc3224f8b85160e027bccf790cad3e260da81429f0f1d4432b46418ea619027c2c7510d653e0e3208f818ea618927bfc285070118de31b87330cb93df60a1806f1ef718c47bcc7510c153dde3a9862e9eeb1d5c39d4f738c02197a7b8c65f016618043154f6f8516095a7b6c1eb04213dae08281889ed30a6c05986711ecf1d443114f59816e0e02346c56d0bc91826304868c83f33d6434941f783ee07e42cf4f6582de065233fc7550cfd3d8e07481e0892f16bc1e984969ec30abc16c4f5f87023d7605f84fa9eb707c401646898eae1a227acc7570cf93d5e09f82f28e7f1cfc2c84f558c921b8e3a686e29ea716d42f24f51898a180e37a86030dda12627a7c5b50ae6179237dc5b50ba11a6e37d870f0d353d3636f86f38eae1bca302c6ef0986181437b4f4b8b221bdc3a6873e9e931b7c375c7570dd53d1e1ab8359057a09527a2c2c90c0f1a1430386e709013d0e7a0859e8d031d343404f41804e00a428b4f3f83fa3cf614682549e7716cc79cc13f09313cde14582529e6b0a2412a4f3388c211fa1e3c01b00520f1a798c35706b607bc797c28b04a93cb6169810102593cae14e86571e531d44338469f8ea21a7a793c0b903b93c9603280e100fd3c8e35c8f218e6618da78fc2b105ad07ce05e802c83e307c40f9859e9e3b111420b4f1b8b6a16e427b4f1985aa04b278bc06501d23c56200807e9e2711240604f11820611ea787c44109e93c365ce85bf16d93c2e07081dc9e13038403283ff00fd1bfe3a886fe9e0f03f40974f058ea21b5277fc3a11dfd3c0e22084f89e03019407283fd00fd3bfe21f840e9dfb0a3412b47138eaa1c4a77dc40709913be608681829def11b4237802c9deb0ab41b083469de707d414482249de31374777c46509850fde22883d307ed) (ReplayFast.packedGroup 6 0x461616491839fde0bca8c0c1fb03fa167a8bfc59f03fa0d6a81cc433073e0f7c81c840aa2fb10dc1cf852f07bd45ee29783dca2f303e435b5177810e10d4387517584f606fc7d8517386a206028b8c28103de094a8b7c04900fd45b6238911ea2d7143428f51698836106463450e7a1ce0f5a8b3c0e901b631ba8b0c42d07d643dc1ee504f85c2413c0f1515f84ba092a8acc5570499413e8ac82b1067e0afc0a6904f057a0d3c82a80b701b645848af51658062106c0475163897e10228b0c5970b3a0894255859b0b2e41ac29d515f895e077c11e81a922bb014c099515b880e324a8acc37d22af02dc0f151558c8a18740475153836a03e40b95151a0d6160a8a7c4af0265186601d8618a29b401c22a514b851603028a4c0f101f231628a3c10b03111ade02f86b6a28b015c01651438a2617142cf466584da0a6c332824aa28310ec29283d88c33106c1318619012144fe0828150a27b0d44145837c9e6f0d4479b513b81ba026289cc50b0a3944de23084809f73142c7dc51358b761742899c47109a504de07f8180826304dc00d8130879f0a2c1c143c5878a007c1e7513181be0262897c2a9225b1a1c163512b8dc21c4c28d858b08fd44a6235848ea24f171c25551258b8e0c52891c6e3090d448615782da8ccf1c94333511f82fa134a88ec6f70dc6120288dc46b09a1446609482dca22f04640cb51158cde099a889c6930c8d444636786f8a21f0aac1a5510d83de0952885c087010a2016286855c8fa320142fb87d0a213118c264510785160d441c2510580c21aec7d78f731f6200341095103810e10dc387510181b6030287fc34306e943f67dd86b4a1f70e7c1f690f987b243de80a8072a1eb03a482850f380be12543a18f23029143c63188616a1df09c41c5836ca1db00dc06783f300e543ae138838b0c561a941b650e9806e0f9c1ec90e7a02a01c2872ccf30a5e339a871c1050299438623884d0a1bf04140c050dd89963be286dc4f50b7e179286cc2e50285435e08582b1030143561c581b11fe1434e0dd82eb028543462528150a19f032c01e841f012143360c08185021a1342865c5270ea9432628b859ea18f1af41eb4f83810a09dc7c150c59ef2084a7f5c2eb1fd618dc10850c38e5e430637b84c2a17f15cc2f150bd87123fc285dc6d10d0942e67bc8210a16f0abc16b50b5885e1c3a859c28506f942c601883f1083e01c4857cfed011d42b62f084faa15712b40a750a980ce03027edc2e31fb5429e05f845ca14b0d0c0db8172a1470a1482950a1825e04dc08082d6a13f0e641eb509d8922053a84dc0fd02a141860339060a133402c1e54f8985ce3e2284bc213002a0f6284ac30d060a167a789c2931e25424e7e681d4a1230aac1a3508f883e023a846c46120e5422e2ba80c0a11300ac1e4508780120f5a78ac04501b23c52842c26f0a4e3cac1095083892a0522840c11f040e00b283fc2e106f941c6838837ca0fb12940a9507b8bc213f283cc34102e541de0f8820aa0eb3f2c03950738bfa19f2838c2930bc541be1cc83d8a0db16fc2f1506b8bc20a4c1c15069804e041c16c820aa0cf0a4c06050658de21d02814c6311f1140761a0837ca0373f2c7ff501987263fc280bc5e10705402e1d283a30b3d40260dc870e9ff701bc7bd8f889fdf1a2433e424d84da09740f4824c9f43032401d82631f413f46074845c86330c640a74fad82b63e2218cc5c706250c46188859706313ea67d683d89f4302047d0475580c21d527cbc0611f2d3e3e0238f149efb021c80d4f7184de405a300c0630c011d5e0d78f8e8ea703448144751885e3df23a6c2711fed1d1e04390088e8b018c7e84743886a3ea208dc0f302351cfe0408fee8e7306bc8054737835e3fea39ac42d20311cce040901c80e70174039406f80ba01ba03ac05d00e901c602e807082e7020c0b9421180c20842048c081012105d6041817482ef020c0bb43db80c60f6a1ecc06307b10236040808c87af018c1eb43df80c60f7a1eec06307b9085603082148433018410c421780c2085a0a4c05f0291051602f8144828f017c0a3414380be050a204c0870811023e040808e81270204049424f810a093a205c08708151cbe3a6873e8e3b1d3438e46ef8e9a1bba38ac74d0e291c863a387208e1f1d447b845f98ea217e2360c7510e5d1aae3a886c08d3b1aac34e46878d561a1a337c6ab0cdd1936355864c8e1b1c3c38646f18e1e1bc2373c70f0dcd1b4638786d08d7f1c3c35f464b8e1e192a394c7390e511c7e39c871e8d9f1ce436747178e721c5a2fec7570bf91c963ab87248d4f1a9c39b47078d4e1c1a36ec6a70db91ac635386b08e0b1c1439a47238e0a1c8a348c7050d211c0e39987028d1f1ccc34746538e66194a00bc753002d1ab63a986ac8b231d142c847418e86164239dc7410b2117f639d8590802f17f400b45f98bf2005a7f8c0cd00ba3fc2831c343036e09dc1b64f6d80c23db27c4c0f900be3e2282fc1ad20bd3cb60298f2c844b01a4112415380ce054a03fc06500fd05460338150829f019c0a74f0980963c22779c0691de541861498fd4849b02141264ff19fe201ba82fc08301e606340b94f9f81fa0532335c7390cd5346e68d818f031a31b268dcca70322346a14fc271053d0536033814c853f034c14f46659f3e19927f5c1b700c2)) (q (ReplayFast.packedGroup 6 0x482c2e884b308061da41d68461244a019c0328be517ba01a45ea8529017a2f8c27d82e10b661fbc24c85410a861bc428485e10e820ba45ec42efa40a02d490d81e30282113403480650f4e0b8409f87d90f861fd490584b3080633ec6038bf317fe0eb45e7852905d60bbc3f78d1317f51e9e90280b52436078c05e806900ca008400c9229180a301c5f98bff179e13ec29485d1067a0cec3c787a70f5e12cc2a187a90266045c68a5229a40a02d490d870b83c6008400c92190e1612cc913d1ef02660cec5e25205816a486c0f18141240a2f3c2e89221243e482c911813f244b0cec385522380ce01945f283e917b9488603383f507d636340ad8e06a43f019460383e917fd4876356860ca413142c28d4f4987d60fc474e4bc580ce01945e247f78c163e141eb47ef8f5e1fbc3fb8461027e3d22902c065240a3b8c1fa8c44a40b0fac1f48c52a3ff3ff4305820f0e1d47be2dd8339241143a61cc90e8a29f41cc1634d4fa25a44e2689d06b0a852f3e05e85b9179d33ee05a806503a2078c6024bcf8b6a13ea5e2c80d178a2f3c5e38bd782ba2efa5e7c06700ca058c5e4c15517ad2f16033880d00ca2f4c5e1815917f12036406816702b6058467d480d901a344c0af8cf6901b055c0b28d4e8ff7086431b81488f9f2f840aa8bcc8f6f056c6f7479b817a02d422e4797816a078a0a0c1410f2e20342fb87d68f2f17bc2f887c68f231fec2f787f48283050490d470982fa06920a0c70902821bec19d85b5067a01a4032802100321c2c3c881d10f3a1e6c3db81330ed22f243cb811723fe2f3c2f085428f6f16d40338065095e12cc3fa87db027e2f741e9862f10051e6e034806700ca008400c8bd502aa04fc5e2914f0fe91e4637d833b0e121c2c0a0833d00d2019401080190f261e6c3e787b702661da45e487908f6f019c03284af09661f0c3dd813f0f6d2f260328021003204cc3b48117179614a45e8479b8b6a18ba3cbc06700ca008400c81330ed2045c5df82eb17911c2e3d681d10f491c260a080b50b6a1bec0f1833b00d201945f98c0717fe14a4384862f0f5d1c262da80b503c605040328c0517fe301c0348bf30a52019c5e982eb17f617842a191fe8283486c37d831d067a16d419d8141243a1e6c8f7870909621f6c3d387970a0e0aa408b870a9a3f19fc164479b8fd217dc3e047098042006409980b503c601a438481171a323484688852923fe34542a147098f361e743c784610a0e1c2479d4d1580d2019c68f8cf71a22178468a82eb2409487601080190df60cf40a081330b6a487431791fea43b486c034806702b6058467c8cfd0a52340290cc7db0ece07443dd51ef8042006437d833d028204cc05a85b503c6019c31791ff23de486490dd20d0ee148660ad81611a020fb467e51ef87c202f405a845d00d247bc70185291c19485e0ad816119fd1c2e16486810e15050605a85b50df60cec05e84af096611740a0520b8fea07443e1462f80d215b42a14141816a078c033862f02821f6c3b387bb0f4e1f640e8813f1ab118be03480671dd639a476f8d931c1a056c3b0920b05d6150c2f08ec4828311f405a81e300ce0fb41f98d891c063b2c066815b091a1dc43b287610ed634f40e6814100660474317806e8f6f0f4c5ee4791822e2f12304c60905e51df63bd877c8ec71edc3c881170ec548563e187650f261ed4909c11723fa48468c58fdea41f01a40338377056e0c6a3b4c7690fd207443e0520d8bee1d927a4c4991e9211fa905c7750ece0f4c3b5520980d2019c1578316a40f1fd42fb87c2a40b1eb42fb87a4a4071f6c900c5f70f7547fe40185f70f9d125e2d79065092d1c263758708a3fb045c89b51fb8c221ae41f583d7001201c2877c1b121dd47e61378754a3ef180410941ff8b3216740ff51f583ce47ce13e8212a0eb114c83a86d8a3e3011406c807ea3df372c1f58dcca05b0a3c81651ed817202dc2f08578a3d70e8420751e98b8217928f3c4cb0311479625f8176a3c706d407c8148a3c3017c0de862aa3bf036c0ce8094a3bb11cc8edc3a90b3d476613a821893af015424683cc920f111c1d4841091ab1ca437c48958e4a19f2429c14f06351e663cc88531052045c48348538226046444a479990a6235408a89d68efb1d743b481190ebd1dee3cc877b022e1df23ccc11502261e628ebc56d23ab16f42f151d38b8e167a8e8c3b51e8b143428d45878b0e16247a251cf88e212aa8e6c3b30a9a146a8e5c1a7034a47260268098a38f1524285851b084247163688718a3870ad409182dca383137c26151bf8a1a1c443928558a0b7006c82d51bd80a202728ddcc111c9646e61f38e4ca36f143428e912da25a1c6a8dac6df0dd61262346c5bd0d1946ce1af85e4990716e42e84c7fa366320c20c8c7ea367106c20e8d849d3316dc2e84e599d3235ec1738e58a3630edc8d7c741235b1b9c23f51ab8dce1d028d4c51d234f1c5c34151a58552044c164510385520b227e2d1031f89468e687818f18b94686286851ca33f101c2ac519d8a1a09242ad519b880e130a8ccc5b31ead465e34286e7226d46562d9813f022a12647a48480a327143412484070ab94646231918f822e3d128c6c2c923171a1c37446998e521a626d9c24902de36ca87dc43321f5462623884ef09b11a5634a868aa30f00c40388fed0e65) (ReplayFast.packedGroup 6 0x15c1468bbb19be33cc8768527218914fe04080871e6a1e5c2be828119e233cc12a852703fa14fc3e852418102021c3cb8cf1047a01946d68cf30a4e36c62a187d09b5b11246d4c28d0181329e043808119ae333c6538781871649043c04d999e6a026400e8045009e0954140823c97d3027c00180a90106020404284450822104c015801f07420ea42669243191a36ac6d68099226244ec06d80d91b6236a46cc8be907c60e4e03986131f260e4c15052438106020479a825904aa02dc145828d01320d5c64b8c911916165c2a2c52f0a8a1f423c3c3b70f0d1f3604080850f021f943e65241840a1f3291fc59706a9445604080850f1a1f94408477f810202143dc877f0fcb081413347e382fa488a333c6670fc51e168858205222a1cb2333c081010a1e1410287e504ce199c885479f856e0c4a3cac79f0bee1e5291ec35f23d1189e3138003001e439a91dc70f001e0f5a3d3c7a7042948e62cd8540a46f033c8fb523585620d5a919c0df01350a7e12e829ea3ef1e9c8fb52318892178427c51d983d64762917c4ef22652126198832d109148b61db916aa4570fac05e5229a45226ac197886ea4530cb4198884c96472c8c1d98b46a3cf04348f3522780ca03647895225930e0edc4b8522388d6134a905c515005947ce1cd841908113cd60fa8f34877b010c1f78519077946d622284cd09f142f60828fd29feb06c485e4ed383da08925eacff502ed1e6e29791f280b7016c3cd83e707d60fb45ea91b51da51e6e5ea805b07c201943cd920aa443118c23f52198b8612e27bbc6590425397e25e84f4997313340c14bb9835e034c35b4bad85c244f23cbc081010e32e22a5c3e71da504760de84950289016e3cb805a817b152c1f883f31dbd016e5dc805b1c0e0f8405e80b507ea1174701405b823a2eb45dc83f52432016c06680331cbe019c6c6411da43246d45dc805b00ce36240788161019a00cc1f0806f0c1618343188f770e720474248847d096948668da805b016a00640c5819324320254674521980b6062c5dc83f5032648846754e5f835e397a5f9d2190f8d2ee6032806717ba016c5f9879717fe06bc0788155028a3e6c32883e10f36310c06a8bad03aa062c0c9922117712eb62808baca44302d400c8094a2f3064c8bc4017810a07ac00b5179818e023a5f9c05b092201940338bdd07c202d425c81410f36310c5f981550a021dc202dc3e1017a02d422e8bd500b645e290fcbfd18060f8c5ff517980ca482c8bc8c36a4173b5c61f83e318a145e662183ef188d424e1f18be09daf0fa48bc4ecd85d61cda72fc15b212601ba3acc60b00dd016e3ac83f307e2016c1f0879b1dbd2ef613180908eb3016c5ea91b50a973b2c1fa8ecc80b7016c1f683e717aa019c905815b1b0d016e2a58bd507ce0fac1f6921f092a06f421c8ed30eb201a402d8e5f201a3a3c2bf8543177a3b5a90fc0671b0d48561708f969deb092477a520f80ce16642c984aa97ab0f845ea52058dd21a1c166500d819e09bc38786b70c1600140374fab83d61d526afc2751f552ef629787749017312c20e8bbc8c5f17049074601a1263ff22a5c601175a050490a862f100648141f3880b0a960f843b8900d00ce357c0ad920b8f2e37fa902cbad242a18bc40181411016152c30083e100ca482c90f462f8c022eb490a862f0282202c1f080652416481490fcc3f07c61e6c6285215975a05044058601242a487c2a5862f1005487e90a8bad0ee2019c6c6815b0f2e381a90cc5f5101548565d6814100ca202c9028c46a4170f848064601975a180469f8141240a202a300c3e1017a02d430083eb07da11746a252058a9a1ffa300c065236a1802901c5cd0bfa1d22300c601179947be35c8faf1e423ec40058144a36b0f843cd517987ca30ea89ac5d321f3124427d50218d8619626cec27b20411dce2f788168c5f1dcc1f0814100ce403487c83e71abe18bc3cb8d9d1bfd43e60a080671b1a18bc3cb8e071b3b056c3bb85ed0ef11dce1f0814100ce0fcc1f68d9d201a36040ad87729b3b050480687971bed357e8068d868ee71ddc2a687728a87150c2c9853e9aab35c40ad8de89a930f9c74f4d15801e0f7a689cd131b3a06446524d13832606346484cfb8c62050a5f9c1e317fd2f9e0f391f897ab009400c83c88c5f16f43174bcf817a00942084bc5873e10225e0c1b522f12eb60a087ef8be617dc3ea47a98f522f0c5d5818f17811ea63d48baf03222f9a3d4c193031a2eb23b4c2050a411c2e05a81e317890bbe7a48c208283050490d82ef096212bc90180b503c6008400c9221243e488c0ae81550c0204cc19e806518420fa4613460180ca1802378c33b226918065e883e917950bbe90282ef0966480a177c6012436481c09f82ef02be02d40f1802100321bc438592270f511c2e2fb87a50bde16ec8f787d7241e4852378c0210032489c3d6460185de481405a921b03c6050422680650de2180490c81610966100c3b483ad241616cc23091b50905180606880bd00d2019c6ad8d5d1aaa352427d842d0a5218043d3870b04251e9e00a800721f11bc60a082ef01a2481405a921b03c602f403480670de2356c6ae8d551a9213ec21685290c02085c385c27d04f6357c2f08d508de302d438542efa40a02d490d81e302821134033806505de2f8c5e98bcf2432))) (q (q (ReplayFast.packedGroup 6 0x2b542f78aca9b333304696c9f50be226d2676cced19e717c47f04ced99da2b9a501cfe7140533c64dd85f713e133be18f910299db17bc57e4ce78646440a66fcb590bea2af266bcb1b0bea2a72666c5f515cd209e08b8119104d33260e4887a998f48142434cc58bee17cc5624cc38bda2b12660c5f70bde26fa40dc1d1103532fe2da85e6826b03fc09a4cbd81a241d2659c209210132be0db8f82994f03f48344c97888e1042649c1671fe9324606891fa991b09c481f4c1b8766471a5f4c0d705412ef60309174902b03448b04811837a43ca407c27721fd202613d8fea900303947c747f1889a48aa3f5c03b1779005e03080168f730fb476b4799837247923cbc43b22f51e56065908e8f1b0a1481a478988c246523c1c1bb21b11e0606590b08ea303543a8474d81a61d323a3c4330e8d1d1613c87448e87018c3a1411b82c2046a39fc0310e7d1cce21591f28cdb00e48bc4667818a1cca1c9c2b106a90b1604b80510f01099e05582670172026c04c877f003e1052133c0ab082610443bf801f013902ae30087df0131027e33680830102021c1628c93010a33141c98cef0f2a3cd43cb809f017e095412b81ef06a232cc66b826719e617a40554267810e02042b78cf10fa214a467340ab8bb62044102878c813f19b41628081010a021c6628f350f2e0e4c677879504ce199c055809f089a15ec2118cf319e21b2c29387250fa2442c2ea91d7102102ae040866d010a021c1628cc51e6a020c6498795016e095412b81ef06a232cc1528ca6813f02040438ced013e339a054c255051a0a042c1409f810202140438cc51e6a1e5c0438081013e2eec03280a921ca36c2054c081010e02146d48cc4813f027c05580a9010e02041f591f70a5233c2267c413082211ac1d0848e858b1e543368081010a0b1405c8601082200ac00f83a1041633046618caf099e331c1f187830a8b01f420144cf8102021422d878307ca332a162c795072619b404f800f0006020404284cf0a8a1e6421f8447198e333466182c5195e1fac3dc8bb2858b02040428ccd198e020c6468cc90fe22ecc3ee8cbd058a31840cd8c9d0a021e2410288008fe3027c0078003010202143dcc3eb00e6182c7c2914119951e66336808501021e543338393099e15146648bcf010e104c208877f0056007c1d080c1041633046578799089a108c66586cb0a321a4c5f487b88f330a8c04080851996160c28c82930aea20442ec8cbe8a8b020c0408f350cde02fc223825504ae00ac0fe841502fa134c6458c97192216542a2466f8826104401583a7223e0962267c66d0f2a0e4c1338667010e0204042866f1992133c226857b0846333466586cb0e4a330c88585d50a4a20448ea87d0899f1e543368393010202146648cc7099e007c208844719861e645d98049008e32bc63082c50fba32f2267c66d0102021466387950726020c6468cc9099e111c661879917661fac65787dd197a0b1463087ed81fe04b23f5c2350b051f7611c85828f33027c00183eb0fd601ca267c081010a020c64684130822133c01580290742082c6608caf199604b428c8c61091e1e623c1c7dd040a1e0a3f5c09f0102021430a86dd0ea23c9c64e47df803a007c3c5c255017e1042337c79507263cd4133878b05160a342f4866e8f173cd412a82570056105420884470f9a19be04380850a861f44337878a8f9b178c2f4859506a2134a337c72d0cde44542f887cc8f17143c2ae47858a5e47da336c795072619b43c580df01b603741338087010202143ef8e7f1cfa375428087890f0a20023efc0b71e6a095412b81ef19bd1e2e04c804d008a026c0c5809f0006029c0418087010a366473f8daf183634b40ce8dd502c201bc30886530f0f140c0ea466d8f2a0e4c3c380b901be036420984110056007c1d083a709a6180404e819f091e1e5404e820b0cd91e1e7d9809b0132007400f8045009e1e0420a8411017e10fc12a866c8eff05f4269859d06b519b63338083010a19b43bf8da31c3a386c0ce8dbf0a0220041db87ea8eff100c3bf87dd07621fb23bfc2050f0d19b60418087010202142128dab0d961b4c0be86930cde2fa43bf42678cce021c04080850f16203c10282670cda1b4421283b707661fc43ef8809096617cc40a4ccf8f02026404e80b90fc6104a5f4c083010a443a3c0c01f009a44a420a4601816e02e429fc255005610421c9c7950006029c0418087010202145f4853f1b5e33141c9804f013244ec04e91df01b239b40c5819f199d0e4e04380850102331470c83930b02037489d8e811cfa3ecc0228e7918360fc428c84030fb90e4e04280871c320204662809f000602a473686012032037c06d80d91cfa375460d87811ce246f473c83f1072539c60438085010636bc0408cc5033e34b41628e7105f645423c0c085010e375473687811ce540660408085010e33140418daf0006029c04d8099031606740cf8045199f37546968c1b02c24062300c087010a02046628ccf010a021c70c8081198a020c6d7809f0006029c04d8099031606740cf80451baa34b460d81610c0217dc7f8453f97d21e5479a853f016e095412b81ef054a337e04180870102333c6498cb306a2329e65380e10479333e06c823c8a7f3cd45f4800d0152021c0408d990f2e14fc667924103de082c12a8cf10092) (ReplayFast.packedGroup 6 0x265e15b835c8f171e2c133c2670da6265c73e8412939b0aa48a74997932e41d24e3cf45235a1c624e1cb8f133317dc578499784ce45448eb86d3080a104c20a80bf217e39f401585970b4216fc81f825506b605b44cb89991f0647042fb83b71ce62dea4ccc5f30bea2b5c3bf8aae932f24cc5c785f71f0524ce2f985f515c51dfe1db8e7289ff1b3c394922d24b61092133cced0da610541d48413088e423c7a680bf0056095400f820b0742099c20284ff0efe17c42f78e1b15ca25645578561040a0edc71b477f8efe1c442f792431266491489683b7245a39ec1308ce489ff10541d48413088e3d34015801f04160e8421f8d991c3649c410284ff16822e5c1db8e2f1c6e149471a44ff8bee2adc1db84fe92fb40445be44ff9c6613fc71849739eea45aa4b7c111059525a65be8b37162645d45c34931931e25a44cb917512dd249e553917515f11dfe37987250efd242e4fa89f913a227fc8ba89c691db0edc89548d98bde25fc49f898708c60aa42d6850d0e761cbc39486f721021562467c94512fa04fc422477f8fbe27a474089ee8da71014369877f23ae45444cd866f124e23b446788d91215249e4ed88d916c123b68eb878b11b22d7c51c8b2912e62d74562850f040a022c55984230d0523662fa8953157e2b0450d87cd840a151c15483231a9d1e2e4ee85f5135d1dfe3698dae884719ac367872904d2108c2ac8297089a157c2c146d3880a1e2c8eb899b0cde1dfc3e68927199a2d245d186d313311f3649888d88eff1e2c337899b22a2270c4e68ba50efe248c48188e311f6081491691a715651dfe2fa88ed11e919be3bf866f088e1f325d2d15104ce1014501896d118e1dfc0be81a9048a04448914a038bea17cc4ac49cd933640fa4e1c78b14060d7c4cd915123ae45e4202903f174a270c4e686d3238127369158af0938704642fa89c30a1a1b4c4e64ba582322e944c9896d128626544b0850d076e0aa467785b1063e1a0c33e87170e521a247a2917b0ab12e962fa8ce708e216fc5a5c14d0955280e5e785e921e6111c2ba86010181266e2da8cbf1cfa178c2088907074e134c1a7859e92530914402478b880a1e2c76b89291406266c5d286d316952e965d285ef17193b5e3c58d9924e649f470d8205076e48b493b87190e361b9c34391f3022e3b5c2f8881ea5031c8c35d527f8bea2bca93ed24f0be249ee2f78aaea4f317dc55b5277823247ec8b55275822e4792939d2710bde17c44ac527192c617dc4c751e5a3ca1c623c5c78b0efd4236111854299cf04644b0895d126e255467385a70a1e0aa4846526f95de17dc5c6526d855216c42fe526b85520b1a934d1a70599499e2e28316a4a3494431488f2a4a317c4928526594a228044c65263822e2082930c5ef1441497e1da8486a4bb1bc4847518da31a47f2821c2a52085496e1308804a4b307340e38850a25b27d42b089eea22f16d42f14ab385520c7c1634a0185520c7c10282c691db23b489688dc93f710948e2851e8da70edc04586d293ef0a9463149e3863a1bea4e6cab3143225442a38ce7040a46a24e1c1191446256c5588aed0552169c673808b0a1e19f434285fd0c96445a498c9cd126227dc4fd83b70116142c21286cd0e2a1b8c28d85470a9228044e184b11e66278a92bc5e30abe156292ac42524a747147a25249809e0272494d249125149462fb8920a25b08141548323225a48b28edc3a723b5493e55b85f71681493618e85d0a497492c16446d38232109436686d30dc619342429117a22e117c0b684d2a497479434247df8a1e15842ac478b8f161f7c055817d026606a2924c5ef12392d2e59e85ef1695491e15482ca926724cc2f7892ea48b27442f789caa48727e42f789ec8f17009c014878aa483471c91fc5f30bea23ca915c1190ba617dc5ca8a510a1e16c4154831f22061a0c33e87290bfa1564230855f1e1a178a495c92b1ce317d473851fb8e321c6c34386e723e70b2c2c78484a3cb1b9c24351df8752145a83ad075199b17cc66651c7923e17dc47d5123a2462ba45288b8f05520c7c40288950591448e2fb9122a3832ad48cac5f7167d448e8918af0925724ac2f7891ea24720141db91230e4d45ee29382f09a1b3434691818f18e945e623c817f09a545d62288c1aa2c310fc208515186ee17042f35127876e3cca88ac5c30a75442e15b9142a1ff0d342cf50f3a47e179a872cae11de22b5286cc5bf0b3d43160e681c711593b962b08ee49993332447a482d839a20b2661c01f07421fb4247469b8d360d2a5b1cb630be2330a5b1cac70bea2d8a7deccc519bd2ea67de85f11751423e84790b18be617d42f68aeaa11f423c2f885f71739423e57f85ef15d142062ea84c29f072b7c57b8ae915a628a42318f82a0eb2bec2fb8b98a07f40fc834c5f30bea26d281fc9f30bee26f280cc0291feb007c0994feb82220b227f3c47300593f861bb85c10bd53e3e37387189f073bc4154850f1e953b962718ee49e9b16dc29d4ee587a63b9276bc119022e20c2740c463238139fe23a859e9cfb16d485f4e7388c644247a6847e9ce317b447e4e6d88ea052c8934e1d8232045c40f4e1b9c3617c42fb8b909c372bcc70cc5ef15c529c653885ef14d137568878dbf83f23f626d7cdaf0be217dc5ad4daf957a36ae2f78ac69b532d5c2fb8ac29b47)) (q (ReplayFast.packedGroup 6 0x1bbc79d8a2aa55f2adc5708afd12522b1a4b7c35b03520a9c4b752ad875a147a44ec4df09c22272955c50d0ab53e0e88f859d08d63e0a8bfd17f1471447e0be911f17032e0426b4f8382fa3cc47c18f1f06720f3a954cab3234e46828dbc205236d3cf615e834d1e793fa633f863c9f073e0c51c460388ca13743018fe8a54f4424952c8d50ab14a8e19e82d8a3230aa41909190a543101c8c686cb08414a7e2a49138a53b21c44a88a19064249ae102926aa5372ac454f86cf15dd4a6654a887112a228641da9293822e0c849495295957e4a5456c483d83a220f294bcab108a22a7a1fcc7190d7e0fe294ac12902fa2dca7fac33d0df524a620383b7244239cc372816d0e5224a41ad472b82fa1cac7c1911f09ae28e427882bf08223fd45b95293840a331a162c46505894a3e51c835b004e4a3a055c2b102fa48d451c835b06f20074011802b01560f3427885e124d2452c2c180e308050b1626e82c51fd14a463798710a51f00ac23d9180a31b1bcc392918c9e7b3cf47a9528d955e17c45a0528ba38217d45575289834a069c0268132a50f045c66350bb884242ec163528590e2286415491909fd7287c4d988771fd60aa4941c117249549f64d586cf135949ce2d78461235d49a689890f5034d2e2e05c84fa815713540558601171519be0be866f09a949962af84db222d496e0848150a4af11cc86c524588e60eaa921c445082548ae37984c48e5705f4395522989b60d7c65f50f3a1e6480e02881a8a31b101c77d84c70b16136c2ac855f222d0f3e1ad83cf06ad3e0e00e80271f053cfe08b918c8e57167423c8a39003a3e0a254c2b706ee25a424b91511ea61cac79f84a921b147ce1c18f46a35b1114208517b89b6495a8bcc55f0bc545b6673912d8be617d456b512b85520bca891c74b0b991b3e23183b108a2101c23f84210d9e1b92879c1a50352036c04c5081a11e25a424b85c106ee0adc8a891e90ae63cfc27a84a90b3d4046025823c9fd72a6c1d88aac9fc313bc8b6465b8cb60db27ebc2a90b4e0bc27c1c13316e527165bd846316b1222e2428b5890af48a44e2888b06562a92193cb23108e212c19388569703111427d472d8e5a2932591cb2117022c8a7bac3d31b113c362098ee5888a111c88b4ed79ace0d5a740c44909e939ee23490d89c6f05e451c4e298baa05e40a789689b5302e427a4d67857a0afc0164cc3944e0c8443f4ba19e8e0d6405b80ab1717078c0d34b81865a0c7c195886296472c8c5144b73834a3f5c0d44b2386422202590c323065e0cb442d49db93b621841958a20949b294418f8ae8947b0a0412a49db863e0c8443c499b8b4a169c51e4969856e0ddc2e08b37063524c627a84490bc9249e05f84f492170adc7f083770b82214e1aa8f3f0b3d1f7e1d084108f9b117c2c78feb091d1cb6191832d14411cae2dd82b706aa0d5c79a817910a5175615b837706ad16ae1228497856e0ddc1aa42c58dee1bbc79d4267858a099c2098ced1cfa41d2162c2c51336099c67642c5a0ea099e16282670e5610540148413074e12bc1d489db02a2111c7a6843f0742007c0158e7d080a12cc10584970b56143424781110f9a17bc396890b0dee1c9c2ac87df0baa2ddc7778b6892170aa434086d105920814190883a8f9b25a449882050f9a17dc493890b168e2c8c2288e30924f28bc586888d09ba04fc6b3490b954e45d455b47cd96822e5c5b78b1d116a294c1e983b3027e360224bd243092e17bc58a8b6717163b945ba449797022dcc5d08b2114ae2e4426e84650a1e0aa424b42c58e56266c13387e30e5611ac2698cc3082210fc22382c50b6e150c2c1822d0ba116ae48585ef0b55193609f8c768b5727044f785ab13c10b16133846b09a61f8c3958cc3082202e425981dd058a12bc0b684051c36249c2f885ef0f9a2564479864d155d249e9388a4d0bee249c55b4a4d96822e5c5b78b1d15d6248445a83d30116071c65247cd8be21f7c572472d949a28f42d58a2c8e5740fc3e684150052104c8479151217e16fc0a885d30e5a007c015833f0416270c673872b0bee22045148ad312c20c8426e82051c511cae574898d14a222cc786831f0e55353e9328ae8973f143c5cf4ce796f617dc56f4ce58052007c0964ccf8a2a167a396c72d207d2cde79a835494730d6c79783568e5b1f342098415005600a400f908f22a242fc2df8151067e082c2fa85f31266288443c8acb12b20c8c395c13f040a359238ec2b714551b463408715059628e428f464d8e5a1cac32686d1166d16ae2d5850d0ac21f7c1e985490e4e1c742994ba58bee247a5d1cab70116258a3e6c2670fc61f348e3826708d61f8c8bc8ba30a1a1f3481f840519ca2ad45748961011608144fd83ad199e123c0ef8881025a07245d24ce584ce11ac3f19179174614343e6903f080a17dc4c68b3f040a022c4fd83ad199e123c0ef88b3025a071c5d2c9ff19312e8e3e689c296c349a48b547cda07e17d4499908f0be6475c8a8895915ca1f345104b37811610940cb8a39875a044424749ff88d61e2e02b86d380a6123a133c2671b521b4c209878b1cfa099c6d749db856e16ec2cf478b84ce1e2c4ed89ff158a099c8a88a1b0552475c560850f06461b4c55f85470b4e2aec20990bf0b7e2ae4232920293ff099c2fa89f98bee2d624edc26716c5) (ReplayFast.packedGroup 6 0x166c1bc906b1e9a007c09f8aed24d23dd21cac5f7067202ac4db8e1b0952288c55f839515b2464443d4395867202ac3958e1a81570ce42fb80ab06b347cc25784b115b24a6c55f40ab867217dc43d8e1b0952288c56685b3027e02ac23e92bb252a05b430140ab8672386c25485f7144621ec566813f0b660ac42da8abf08c212d40558ad9251e13740b68f5086731bc419c8421251a33b41ac91f320ae101c38e8d99095e36bc1ca820511b249c2210c35923e61c7419c84a91e1a12bc210898b15ce2b845ab4421895e14342108423089e24bc4bf922512e224fc231831f055220ec08b8587235d113e25784230842113c10284b10c121aa438d8687072a3cf2354d22d259918265988a44889f12bc21189e713aa268420383b709620f144e086fb1d9e15244948e7313de0afc0b6868d209e4a22211c96b21822c9c4e584b1040a1a0c4f1871722d510864ac8aaf136a2af456b8205072b0edc91689bb0e310d6638e833906b23e0c676928d20ae101c3789057169a2d6c2f8846515950d661ac871d067212a4259839513162b9c59e8b6b13e2293c58c85b3063e081415483b315661a0c33e87170d121da42a48b931eae1a321cac359096612a438e809f067214345be897314660e54497897f12ee24fc4b2831f0552101c5a885b308ca0ecc397873d06be17f436686f70e4e1a2c388842508423bec261855d0ab20bc48b58f450196113c0dc827503d2432a1cac3390e3a12a42868b7d14660d642598395148a26845168407040a0ecc8b589fb0e221c6c0448725231a1a1c2ae816d048a25ba1cac3390e3a12a42868b7d14660d6425989730df60c745a8835f1662101c304820515661a0c33e867f0e52108c8c686a90aba02240b6825f034e07041ca460986721c74254850d16fa28cc203835916a20d7c9598f0d0b6a12cc4f089c110a218241d9813f054e360c6c892bd20160f240b6804b25420fd45ef4b3193ce4b1c1028ab31657469c8b54a3392d643045958a3316624b144e549738a1a256455789b51596288454e9285040a16cc23282a9076625ca5becbcf06b31c7419c83591f0633b46d7928d20ae118c2038b5b056e24a25adc50d1b32415c5a685f1159628842718b7c969b3d3c57543598e3a0ce4254835913162b9c5ab92cf15c32cf44f88a4f16f20edc1028ab30d0a26ee373922086b30ce457089bb12fe0d644b549bb86721c74254850d15c22d345ad8359137629121accae10e3a0ce4254850d16a20d645a649bb96ca26ec4f34b5b965628cc4dd89ca95c31c7439549e3876e2b824ddc20513751c76158871d13c62d6c7fa8cf296b7278c2f882b106724b4c7fa8b5a95c30ed458049e385621c7419c8ae705624b4c96549bb8552143423085b30b221a1c4f1495f9f1e45aa38ec12925450ce62f785f70e3a257c7c18ae1156e33b42038339095e17bc2fb8963137e0814676850d1b46439437b92b70de228aa19ccae1095e0ce24afc5f70e3a12a42598ff5095e49f49428f0d25662d441af8feb12be289c43f89bb15a2330c10282a9027e16cc8c182c69fd717dc2869073080e3fac37d831d2176285c50e845107663bc4888d111084142ee2fb82a92526255454c820508a20ecc85d52938b663cee2328f3a9fd7212c4ce89b113563fac09f845123ae3c3c6c7507394322aac4d685b308ca0aa4839929ca50b2ab450f895715ba26cc54d82050a1a0aa41d9851f0e361a1c163832110ed49f638e8bcf895205f423587e309ae13c45d08411179e0de4835801f018249a495c4feb935645d44dc471da5ae4b5496885f70bde3fac57089bf11064abc8c8871c9fd74b5c96a92d10bee12a47f58a2710fe26ec8c88adc9fd712a496b92d525a217dc94284b11fd649f494c86cf10de464450b4feb943e21dc4d983211fd54a1696892d525ae12a49498b510bee1bec18e928506b324a41a78358a50b4a144d652938bee2ab450f895710ee26cc1db9292a5af4b542fb85ef05623fd495752d59f061cac969cff51f0502ae0558f82a5a317dc6d78ac31552254c2548a1b25a226bc10282a925a62aec96a89e393c60b1a96ac4070d0619f438b86f322d63bc41d98ab909622a5a969d2d10e5636ba968cff51b5d46161af8111027e46127abc8b106be3d5a967cae7131627c41028f830952293c55986850dce2cf48f98b6b224e2d5a7c1d1f31f054a9e20392a6a59b45ac1d98b04a183272c5578a0114653cf679e89d4966f0adc59b879e96fb4ad48604b5b96fa2d044948b5a9e9f2df47a7898e9c6f009c71b4f4f8a1a294c5b78f4f13e94b2e95f8abca59304440b68b72a58f2cc41d98b0e9e9f081415484650b6641cc5594b51997e3d3c27a4b4d96a227545a68a371e7a4b1623292c38b664b061549072a57f2b5c4948aae8c13279c4da89a113c2214423285b3027e0c943048590a57b16d48bf848b16e54aee0948b729e7b25c455e8a01146d0d662da928f1e7a0d641bc82bf057a0ac42548b7325124aec8ae80e701c202e427a91170ada089411e51f388e205f42dc917f057e0adc1588fe123e602dc25792bb83c64a2295cc2a50b054ade15492b508be1b4295ac2a90b661cba35fc6bf0e314ace89f8151004e4ac615f8a389e773d2c77846ef82520b6219cc2b1156e2b5457e8883255e101c23284dd0252439416c86f70672)))) (q (q (q (ReplayFast.packedGroup 6 0x2bb61b2831f22552b861b0886c913b227445284e3113d22ae45588a389ba228a558cab1070e0e446f94ab19d0a0e246f1462780c6189a526ca6506d6286a522c36506c6284a519c5bb139927c608081030b3d273615d8312937706240d149a385560aa4506499b88f2134a37bcd8517b60fac6c046058b66119420384e30c0a1bda4b9c50d23990c9e2e4832706620ca44ce496f816e0e0a46acb2311a9257e2868558921709048b7823a91ab0c9c4de832513451bde27186f68f770aa48db472d91160b5a239c47323ba0eaa395c46308c22b2237bc4651e711aa64af9220898b118c88e84c48cdf08042c344fd817213f22efc3790aea1792122c5b325822802055c05b0f75008e0118245015624cc5c744c791aa3bea122c5f3048a008e05590750156008c847435996560b1a011c72b0bea177c35480230a1a0d6426382b7054e02ac3968959040a4a2c163866f0d061c5c8e684ad19ad1aa6395802306b2131c15b8fe11336177c37b86a88e5702ac84783590156242c5bd84c7056227cc4c6820500460adc15f82bd0b2e16745268d4f0e561a0c38b8b3f11b20cfc8b584071c4e0eb4369820a921702ac1ac84c7056227cc4c682b714a2008c7f08b6d0b661bda1acc359015641d246cd24316950d662f9802306b2131c15b82a70156177c5918973058e1a0c38b916b095a17dc552887b876647021acc0230a1a131c15b82a70156177c2fb8ad312c228a42d991c10dee0d6467346f7898e1674153850d040a1b4439382b705620afc15e80ab068205f426b840502a21564591850d03160b1c341867d0e2e17f48d0916b073a0eb4247812709720cfc10583e11b4a35948a986431f5e450471245df898e0ac44b744c7815641d401186f711b2177c055850d137617d4847895915ae081494584070cde11a42df890b22fe1cb4263466f8bea2b5c3378acb08ca21ea4ddc50d00461bdc46c85df015626341028b7b211e2cfc203872b08d216fc485917f149a131e0b684c68e572dec2868b6d0cde119439549698a26482a37bc7e312d213bc37b49298a2a087c2a046f788d605f44b4917f0b8e1bda46cc023015640fc2ef8e37015604a484782dd17e623622efc5f30bbd1c7636e86548def05f41e745df8bbe12f4055908100461c7423485df015624a481f8b2320ea423c2fb850d0b7e25848bf91c1040a05b420384c792ee1bdc393917b098d262e26d917892ef1c5434082cd058e04442c692ad091d1c762ef84bd01561c74337c66f211d1c7605589290bbe1c7483a4973840a1f2a38ec96f015614342fb871d15a525be055903e8bbf008c055908f19ce05f491785de92d305f42efc35708d61f8c88f85df22fd24a601180ab02520b7471b908f0fde2362485c9691c5211a4252890a91b30824103888b1dee123c80583c1115b16fc25c488b840e082401646f585260a3c2a140238156008c8474587876e479491644ff88e6450a011c0231266008c122c0ab1385008e12285870d52161c01184ff048a1bd47f080ab20ea17d481f850d15ae0814231887b12d212948a8487b94421cb42d389cc8d5317d44ac45ab9fca114a27fc5870156337a122c6f51fc2161c2df80ab16b22dec4e2824501562e6428684ff13e617942f3855f0aea136c7a3816d098a1bdc37c86810e52353c2d5855a89ff48d40b685e50abe4a9c94542458b0e02ac5cc8b59131a0ddc12289f3040a353c3418717245a2cfa122c58701562e642868b590dea3f845bd898d2516101c1db824502da442437b86f90e2a13fa122c2b1138a2e641ad8f31048a0b742ae81110e4e1b8c44545878be6161c37a86a90bee02ac7f085bf15f617942ba8f4702da21ea2c3c0ab0dea3f84354858719ce17dc1bb89bd1452464444045878be6161a43dc50d15be179455a855f254d1f2e2fb89608b0f0ac47f080ab0b0d1d061548323229d1bd605580230dea41d466f903f0a1a38a439687410bea266c4ac8acb1442081423089cc8e832db4230872b94a24b0c6a746f5804602ac35490750be617dc81f850d15a61bd456f866f0e3b28a41549293080e470237ac46102fa175455a8a29076e0aa42d991ae8d9b0a9422d85828d5302ac662466f86ee1704304c93122a1180e2b984f4804702ac15880230c0641d49458cdf0c1217d44948b7a8c134afc573460380460ac40558cc50be6161e2fb8adf15f624a455a402382fa17541588f311e3e28e4011801d06b63cd491a83790cde13c4934906b22961f74152823c8953462c242444fa52245aa211d22b0cf90e562d982a90e810d66203929286730aa41908f3e85933e3c91640ab859212bc19c80ab15c60b248f98b751c3612a45258b5508c60d644f6831f0552463c45642c9867202ac59c8e1b0952292c5b3835913da0e545ba8b5106be11941548ae3063e16cc5c688ad027e0bcc345867f0dea0b249648efa872b0ce470d84a90156292c1ac89ed05522b8c18f839516ce16cc0be846b09ae2e84456918516e50e5619c80ab16ce2b8c70d84a914962d541ac89ed063e0aa479f88ac86b30ce47fa8e1a81570ce42fb83590672386c25485f7144602ac4db82a915622bbc2da8acd072a2b6420392930a12143c57684218ada14ea1cac5f70672386c2da8acd072a12cc54f92970952288c3e5817d08d61f8c26b917f09e22e84208887b2566) (ReplayFast.packedGroup 6 0xe2c1388fa085370a6c7fe4e27a22e428c7a94b23808a2c8a027c04f2261378e232919a9b37098c0648f2a9aef0cdc85b4d6b851a3bea645c193031a322a6a6c5290fad289657c8a6d06d628923c2c43b0f09347e06280729a130ecc28d458f8b1e126a682cd051cca3b642978ee89a0b341473085251ccd341629485271db5323e6478191031a328a647cc8f0326366a67cccf918d533de67b8c5e99fb341c0c78d1699f334640c78d0899ef34140c78d10984b3484639818f1a152f5e0c981911b412efe01a807095db00c4046496b81f205124a8c0f902e920c68c08252904b111426691ea902f11148f54813897a060a14dcf670535201e1cf843307b1200e01880708fff10fc3ef47f580361fd21a4c2ad0691058e0b181c1101a2f5c5e4466583d2097433247f984ea005a3fac02907911fce01580290582402a3f7c15502ba31923f4c08504da09747b446b18d6218823f3c91b1056074447b47db820a053a3ecc04702651f5e88283d90f87003c3e0c0150ea91ed627087b38f6607440e688248f6721d40e488f08f631ec45758883039223f23d8c7b11242071c45a47b183a2073441847ad874246b200bc0171eed1eae08b8d1e8f4b046488147a3885611523d0c05704151e4e4b585f712a11e460948f608f1f16fc2f184ef1e391df634983488ef7015c66f477789de43822d6c5ad15d91dce13792368edb03a47ce476781ae11523b1c05d201d1d86072806520a11d7e14480c08ebb10cc1cf83d68dc303cc0d681748c5f06f484145fd880214b60728b668283378c6ef84951a990066296801902821d7c2fe878f0fd21bc43d045fd8a5a00640a0875f063a0ca437d87a082830c740a087610bfa0c8437d87768bfb1bec3d84141839e4834197832b0de21f5200cd2070c5e14b43f780190bfa073a00cc75d027e1f0c0a084db0bce0d7c0e784dd0b66016c15482f30d1619fc37091fd24020b8400c84b30fce440c3e1814109b6179c05a877b0ece1d8c0f187088ecf02ec80e475d8f86050426d85e705c2016c3b3801909661d723b2d19722051d760e784dd0eda02ec05a806703c61d941be87090eba1df40e68d19092a33da3b5c0cf00e518be0e7852d243617f438580ab0f4a18bc3da87ef0966484c3e0470b8bee073a2fec5f70f2514b60e785f30a5900660108019096604ca296c791039e14b43d087a309c20502296c7b30ed61f0c0e7806900ce1c2c2d982a9027e016c3d6814109c21f6425987f308c2045c8fe8cfd19f21b7c2fe85090a5a1504409470b8f661dac0e78773039e05043d5833b0e151ece0e78021003204cc3d987db0966016c3ec476b839e1ddc3b581408f87073c3ce85f70a6b073c3ea81410b6a16e43eb84e10f85119e07884670931083e10785348f6f35dc3db8c248fd30cbc19887928fc310ec0f38f548ec30c8c19787608ef303340e98fcd00e11dae3bc84e10ed51f663ec84e10fc11f6e40b84e10ff11ece0e781410ee51eae3d584e10f651f1e17282e31ad51eb63b981ce8f3b17cc0e7477188e213bc255475b82ae05546034493855617f2161c2a70bf9073e3f7806900ce008400c81cf0eb60b0c25987710fd2124c19e879d0266045c67c4493858601a403381cf0ee21bc43d684931ad10b0e3ad86f105861eb23adc05b0fb5073e0e786f10f59073e0e7805b0fb60b0e25887f5027e1dc20e7c7710de21eb40e7879d067a0b0c249c3250f8d0b0e0338d791ae614a474c8802839f0b0c0e7805b09661f6a0e7c79d004200643f48133022e050426d875b016a01a403380651a022efc67e83ed0a5210e440185b70a823f9c3ff8509241e157c3e381e30e16201c3fa8cf70676124c0d981cf0f5a40cc95a82750e4e4aaa18dc06900ce1714713859b06353f9e03485429ea30a348c08254992310b46484be984e62fa2407c1b7101d2fce0aa8f508fdf1fbc5f947eb81921faa7dfc0fd029d3ea603091fe9f2b09bc7df4f8380be3e527bac1b121d53d6602f91ee9eaf09c43158f9319193d562978fa90f353d460d7840e9e9f0fc401b80709e8f056c64883eb1e421ce4009800521cd3cf602a83c7025d3ce6023807e9df703a47ea4ecf8ae6422a240c463022a12047aa8f649d0b0a1c81a4e7f80a201540d14e73862a08a418d4e378b2a165c0874b2381b2026246ac8d516460c9a57ecaf90a1e2bf2714c5390b3d21661b188589c4f17142a04e2580aa04ca52fca5f15fd369601681791dad2fe64ea922113cd09961248264979320345fc8bc9178d225644a855a9b473d640f1493586ca0d8c49a4d91888213ea4cdc17b1335353e12483468f2b00f43ca4cf385620b6266fc3a10059103e0788144874f0e9c2074cd780ce04247f38150998b053c18b4cc388c646ba5e0c2930af12a4e24a8bc094bf2a4c1b08a5e86330abc18c4bdf855e474a18cc319062107ce23c817b03e62d368d684d683e71344269841102f607ca576cab31fde2bb2522ca45169928161b18a04979f00cc0384ba1862e2e66084859e9727127c25181f0971b171c73f411f823e00b25bdc2b3056a00b215cc2b916f50be617c859e96fb02dc05c857896f70aec0164b67888211725adc5790b052d46030900c969b29bc1b58a289673470c16e82b300592cc6513856114492cae09482de95df171c23a82bb0b3d282e1b183651415)) (q (ReplayFast.packedGroup 6 0x6c48ffcc570612319a14ec26d05392e660838b989ef33de40394bbf81d631bc8f98c6b01ce316c0718bab02b606bc042805d01d631bc06180b907d63d1c24a8bbf092231c43058fcb0e1e463c13c8c67215a31d28f9c42d18d547be8358c74a3db056c813c14d18ad092e136825d203a092a736c491092a409a535c1bd037229aa5c6c28f004e042c736859f171a170c1124e6d804e0a3c0348537044a39b48e9d1ed1e25473662d90551755471614781f506a2096a8e1cf850c62470c170830905f6315c632815f028d470e7798c6b0a462cdc1ee4f05885e3c128dbcc6504523172826c065209946ce2e982e106820ddc633838906dd468e1a0919f831606028c8c1b104e21c3a8c7c08504ee3ec28c6cf6d18c140ee137827518c640ec630518b888642b28c3c43b230b1e5c1498c74a28b402c8a2518380d23ff40378c5d005e07b401b802d201631a28bdcc6505fe315a8bccfb1036606bc0d68c7118ae31648b4c1051fe5454e1f48c7294d729ac62b514f8a5231ca89ac0e122ce2eac6aa80351f55432e01a90faa04f054462b479788721e5c6384fc9802208427d5c0d100e53d561388c669e5f035c22b4f178a52084a6aac3eb07c62eac7848c688a7f0a34223853e853b097414e4c798a4a31a486583e522824a042a846c5873e1d1c3628faf22820f941f68c691e022eaa398c0851f551a9e630913d18b10d9e042808718c231b421f914a80930124072836709cb0f8403f436780920d9c0698d5486cf31cc13e843b0a5e3c5c398856b0cea039403282970fae0a841b38c6709ca31e46388f5508820e7c8a586a718d93c5e297843b1f5e3f3c1ec8e85802a1e6a6b1c0d704fa0fac3c246a798c6318413a86a71756033c3c283e7191b1ffc63446a7887e318c630855f041a0194072804918e61a9c14a80c08d4f10ec3538c71191a355678b8c5a991b034c0d98d548d4f10fc3538f1718b606b462c84cd08251e5e216876118dd1a9e13681eb0a52084c33086a70d7a0214390843b191a31bc069844118b61e5c1f08fd089cb09bc2938c790426198435e843d1aaa15ac27283dd18d535562938c8d010a020c6308c5906a23dba646c26f0eaa31e60f281eb1e5e31823cbc52f0f2e44d42b54be998e61c8663c8be904e6035c29283e9085a1c8436c873108ae17bc2b547218a4a0fa439085f50aa931e629283e904e6035c21686750ce219ec7d786c10dba45041ee856b08ae0e5c1cf84e118da46b4638470598c609cc21680d707d61e1462f8c7318f208a46328c7d1f260a84646870518cd31f635d8613204e4502382c78518be0a3c63281ed0a4a1c8c38285550ad60cc42e990e9070231a467987a098f3318c639852507d610b406b8c5d006a01cc30986150e461b742aa85f308ad2cde1f68c7295c310ec4838c7495230534082815318b206e4546c4a518e129ae8718c5894b71e6c6354a578a5e0e6421d83de939f17041bb8b36935b0b5c7b08053025d213e42789ad065e0cac55a49ad935a0cc44e74a258be63a12508c93313851f2e3e5898c941f17dc4c6494d944a2a441b08a5a928f295c5798361151925164a28a2306d629aa4a2c36506c6283a49bca2506ca0d8c5084935926a24dc4a3836b12c524d649a894506c2253252fc85915c2220a522ced30485216642c8864925b291452f48c394420dac53448bf819a3f2241bc83704c2097463e483798f2097c6b14833906620dc4618117117d20de0898115125920ce41b8819023220ca6a9c4651b2921c66aa816702be354a427c891109e0cb44384d3ba2d234ea6a0d14f1a821074637514f883e1064636514382b6051a895c02b079944761cc9140a213015c1e64fe5818a461a3d1c4190f452c7e54f85f5163d39667f2845492131adc7ac88d780260f5a3e3c31d0f8e3962415c82b1212045c46b485990b2216a525c9a1127e08145254bd38bee294a5e4c463223a130a56ac36306ca2832541c10b030129fe0728f38940b0d945024a43947629fc1b08ac6901b2a0c521836115a9058e4068bc902c62f0c0ac8bd2a1d722342f78888a1cf439c55385f71639439e2f885ef153930fe1f583e3187d4396287919e8e83169c3a042cb8c0e0b2a6f3c223048110862cc85950841365620392a50985349e130825f1a4d35be19e8e989a27165c2cd853a9a1f379c0ad8d6e817b0fb405e4d03a346340a67ccc991b2a06446874c0d8a5231225dac19119352ece6898cf897632ecc6068bb104ba2ed2606c25f04c23032870c5972471432e62e851918d141060c781d4983312cc1e64c0b8e8641043cc4bb39766302c1318c18a18311c426c50bb805600a4160508b88ca101c95a87270ab1333e2de8ccea0db13bc83650898be62b2a841c5f31441217e45985f71101211e423885f02322072840d03316d941ce26684f4a09f079c10a50338bee2b4a290c427238a14822c6c58d058d405680a875ca01f09bc109500d960a046447f4feba02a01d27a7c0d11e9d3f9e0f7877a9f9b106c65e4fa189e642fa7bbc5f717293da62fb8a2891570a8c1108240913b227445588b48cb709ec175865b042d0d2e124834a9ecf157c8d94f2b803a4222774c04d01393a162fa887895eb112474243a788e20e9a536c95d15ea09245364edb80ba017c0318bdc9ccf14040eb4e6580ba033c13680b29cc3) (ReplayFast.packedGroup 6 0x2eac01a8762a05b06dc13c802720c60db46308341202501de0828c590d1e0b841848c6705fe3194635837318ea018c0db814b010609e40108efb0886316c060838901ca2eac0b3887d10ea0f541e9807686e7018c0db808304f20084013843b0c5602cc35287030bfe31bc1b980c122ce03ac62d8c63071243bc83186c58682094c630437398de10ec0db8279087e11046368c71097e176c1b985f709d117fe21d87e917560fac34885fe8d1f31ac0848107004e08947148c750a46041462c8279205a41ec5d586c5208a06e46388445088231b4637868f0e091b1621d80ef004e4734637843f088231b46388c73073e12fc1f683d90d8a1ad46308641217b1e641a0825aa08b38a483d8bab18ea10ec2918083208941ee63a843b00c6020c82a92850462316c6318c65035a0e44069862b1f263f0a816c109020e009c1128e2918ea0084060902d17561fa40728c6ea05b008406080c30212041c01382251c5231d421d8523020a31640418279205a411659b85fea05b008406081ad18b6459c7aad0350e09051608e8f5502893fc631781491eab43e46384f518fde08c45d549f798de459c0728c5b1756056c1f68ffe8d1f31ac11282270a464a1462e8bab219631ca13ccff10d1e31d413c8f3518c1265e7a881488d1f3fc413580ef004e265c2218449088e31bc6358c7118da27dc11282e122a61a3c62b84950c5e3d46791875c8d1f009c7f8826b13ee0894084830f0612319c7a8868e93ef265c635844718da0e7c2248c71088631bc7f880b101de00a400d80210a4631cc1f483d90d6a19044fb83411ace1e64714810d18b127de4cb85770a46111c636844918e231ac7f8826b01de009c12d8c6104ee319c1c2902d05c2204462b499784d6008401380c1132e096c630826d13ed265e135802101823fc4014801b004e359c4cb8e29044a15e415283771eaa318a714c5371c51265e01480210036359c1a08ff104d603bc013810908f2043423a8c57082e316463689970a4631ac1ae8c0b20f631c21aecf3506b9265e112857906ee09544cb503b84aa31827f8cc5f04ea3184135802704a93e8e13e8c75088640ea782c26b085e42f417e8fd318b2054c077849118d60fac7828c6d097e1d7435a86b90c821c0c3cc84ed0682174c1c24f059fa600a47828c63192e31d413e822d18bd3c161398c9718e92a460df8a9105fa319a649c1b31e091e9e13e84950a5e478a350c5d318b606bc17080c318c601ac0ad80ed1926319417d8c670f4e0e2c1b986a11f9608a490d4c9382b606bc17083911f461a948d98c9302863c843088fff245631ca649c15b035e03bc0029149233e3fc219acc73066a4112347c27718c10dbe62d8c65035e1e0c0a18c6705c20df44b78cf30df62352199c1bb1f96017c8e6918f18c2182c7c2800b0026001407c870f04f609c462f8c63045e2eac94b82271de608b462e8c7318ca0cd4170902b0666039c62d4335884a31aa199c6110d1e182c34f81bb02b60e24649833506de0cca94bc5230e6a31aa94ac0350ad14a4e1a08c59233e074a947c28720994a261438fd4a50b08bc2a1528198e6109462e527d98c23e960428fa49eb33d641eb52719ee64762934c3f518e548e630a92378dba1d428e6c0d101aa4732917c3e3213d48ae1f68c6a819f034c06791cca44b09cc2b551e1887631aa82cc49507b919e621e822f0462318c632827301a60e4433c91e085372eac633838b04e2033482c8c5d0536097463081f504a9486e7fe8c5ca21f0b9487fc22d18c93fde7fb8c62a0b3319c113822918c631941c582e510b540f629283ed1fd60f7266bc0d10ec52efe1368bbf18c520561f680b1014609ac034839f102a148c77982251da631840138c5d04da00d463180730c163e141eb849102a2315c24a8bbf1e2631c240ac0a319ae20546314cd787da0e7c05883d90d7a1854051826d21f63ffc630802f006a07d47798c5d0a7214dc1148c6502be315c7f18cd721fd205611390cb18b91e9e138827f18c631d4075844320551b2e1f685290f4d15a61138c5c8aa3039c8544425885a00d41fa8fab0c2a1b7430987230c161b047c280d1207a31d4292914108ae11542a888150c1e0e646368425088a1b2c638872509c215a42b58279100940f6216803507ea3eac30a86dd01a2112481e8c7098f331a41cc8c788fd308bc5f48c628d231494639464787d23cba1e8c3d118de051e031905518b606bc0ae842d01aa1fa462f82e5071248940a386391f361a943488651231e0cd419981d306de020c059827124350dbe0cb86470d26443c2f6836e828f415462d81af00c6051c0a18495001631c4059827104fe318c63a80e320b1489682a8c5b01aa05740d786530a0a07623f4c2e503ce09ec108865d1f9e3c847d8800b02850f46172905518b60e240ae81af08020f4462f81e704f6084432e8f210d46051c1b98491092a174c6c88c7087a3415462d822f18c631cc172838902ba0f445118a170a9a1d3419a868f0ced0f4606982e5071206bc11183d118c23f8c1a090ef0d4619dc3a643d180c609743f4894f07a2257290dc22f18c5483e9408554a41b14a46354219868605da008c1bb00be0bac3fd8fb11f8e3f3c00882188ff7002c00687faa41709ac141828518be319c0f582eb23c7086431b91e2a40f47b40ec5201835e))) (q (q (ReplayFast.packedGroup 6 0x315c0da808318d6017c13c842d0bfe18b463a86bd18e60fa4407d05920d631c23e0c07706e61cba1bac37518e505ce03b8c57010606d4077827900be18943208f7502e6316c0c581de8f3301dc62b8083036a03bc13c805f0c4a1904852834303163dd40ef8c5a86eb319c0b68c6b00ee315c010872f05220dcc1ba8429085a0304637916713ee03ac0728c5b0c16318c5d586311f5a056c170829a86eb01dc0b6872f05220dcc2918c57036a020c635805f04f203bc31580b30d4a3c843cc862f18e211241ba85d31fe10dd6407837518c20d047f1479980ee315c0da808318d609e41728c65046240145d5472f9c6e344c29d8599021d1b1e142828b18c6318406787308d1f0bac33bd06b18cd199603b8c570042428c0758c6720560bac62f46378c223ffa2bcc35118c1136613c8ef318c202143b144c18ed6001c108443d8c6e4762176c077221e315a127c6431f9e07ac0e5c2eb042101de6358077049e31d41488c5f03960a3463081eb04f2453c10941cb80ee093c63a829118be01840828c590526319c1468c6106860a1c63180cf039602fc041827901de00a432c8fcf0c820e3c7d8424f849e196403b843d18c60a0c62f828118c207ac52d424f820a316403b843d18c60a14633828118c20d0c1418c5f03d6072c05f827901de00a47db8641049e05dc2ab82ec887b31ac21e8c5f09822eac02e810518b201dc1478c670512318406781cb016e020c13c80ef087618ac6578f93031613641c581db18b513660678fc28983041462c8077087a317c1478c67051231841a18c6720aa316c1c580cf0cca08ac62e443d819e1304638843d09b11396067852f17ce31745f4804918dd13660e58061020a316404182791f623ebc3158f7318d614bc3cd8f97002a0b841ef849102a513068f080cf0396041462c808304f231ac29784d8839701dc05f80b7020a316401081b9035a06dc6388c5b18ce3c4c82a878d051e31d45d58c6318be31ac6b181099f4e31ba03bc07718da0424014841080ef072c63a802102120304061807718be01840828c59010609e40778027086e31ac29784c118b606b405984e50e62191463890bd18c11306061905522ce08666aa87851755072e10c81090396319c0148bc10a4631ac260841118d9130601081090182030c0e58c6700ee317c0828c5904f203bc21984c118e213940d68c5b20aa459c6aa91f71755139604184d99f2e0b8483e44c180c2020c0dc8f9701660b84322838506821e6210cc0210212030406181cb18ce01dc62f8061020a3164041827901de00a401385e118e206e42088c6d086a02cc31586451ee61e641a0825b18c241fc7b6410998d61364637807718be042410c8c610852072c6338061020a3164041827901de130463a8449088e31c463681b9097e02cc31586450e063dcc3cc8f6d06820b841c285d3205d13060f58429020a316413c801b0f3614bc33087310d7a06e42608c71073e111463644d98212086463084290172072c633807718be041462c827920c211046358c7518e214bc0dc8730821301dc0828109239a0dcc6378441087e13642728bab019a13a67d38c5a89cb31648e68c6f087e31b42208c71097e31d482a81a30a86415462d8c5f18d614bc48a81c5114d0866214807718be041462c8279043206e40d68c7118b61124220905518ea31ac6378bab0a5e35548fb4219885201dc62f8061020a31640418279003602cc3158fb10c8a3dcc7d7821918ea139421f8c6b18de14bc74284c1885202e41ec8735098113960828c59010609e4214807718be01840598645043231d47d88faf017203bc00d802718da096c1a0879918e211046358c6f0a5e0e7c30783d9098313945d5421981de009c224844718e242f463641cb820a31640778027039619dc32282190892111c3478c70843319dc32281cb06e6041462c807718be009c10c852318d640ec0db827901de00a41a18731071f05dc21982ed897a0ba620b8c6c843319dc322810518b206dc0778029004e1b1c1748c6d04aa3c7463084bd04310ba601481cb0d8e0dcc0828c5904f206dc03b8c5f00c2041c08484e90cee1a8c32280ef004e09542bc8c610ba617741a18caf101e167c0bb837105da0ba428484c10e5e19241c781988d8f041462c80290cee1914077802718e21044347cc6d0f320d0c81d44e98d1e13a4638468f98d646b42198c6c8cef072c1b9810518b206dc03b8c5f00c2020c13c80b323e6072c0828c59036e020c13c807718be01841b980b3004210a406084e918e219dc637916720a63fdc62d44e9887231aa1b9c02101864734060844318dd072e0828c59036e03bc010802718ea0dcc06191cd018231bc220843f18d631c463685db097e072c36387472075072e8e68c6f088231c421f8c6d097e0294322870302ea13a40c581cb1e4e316a1b9cc75020a31640db807718be0184041827923c23ec47d78373092231ac29785eb8f820f7a1b9d1e118d6054c03b8c5f0a5e041462c808304f206dc90a430fa3c21cc203bc68f044631ac347830918ce0c3c0828c590212008403b80c3239a0304637843f0886110463684d918ea31c42f584bf0bb61a445c3407798d6018c0828c590d1e0c2463381b705fe3194170808304f20dcc63a807718de10b431586a5205a0e1c1c48c6318b6089c1178d5518ba) (ReplayFast.packedGroup 6 0x31ac03b8c5704f203bc35b8627010e0f9c6368c69099a3bfa176c02101864734060844118dd0ba60a28c59021a042c635807718ae009c24a82e918be0bb4147837305c208947148c750686033c631822d044e08bc6328c5d18e62eac01a815f20790d0e0a28c5909b60bb41b982e1004e0ba462f828f044a04340858e2909b231840428c750a4601dc62b81bd18d6125402f827901de008435b862d0bfe1af463790590e860d0c63687ef0eda316a26cd1d5220d0dce1748c5f05da0a3c03b8c57037a31ac24a814518b209e407783731f8e021421ed1c518c10dce635837309b10bb61748c5f18d6008463382ed087a030c8e680cf18de318c944828309b331d4348872e887b319c21e8c6b01de01dc62b82ed0c5e18ec35e8f9b05d2317c0de8495028a3164085805f04f2009c7e3918f001e31841ef82890a46093c1128c75062a44942e085db0ff910f61768c6b01de01dc62b862f0c761af41748c5f037a125413c822d0686318c1eb80cf001e3f1a176c2e918be01dc62b81bd18d6125413c82e105da0b946318c65019e08c411483431756317401a80730c2a13643b186bd0a4634521a1c23118e60fb45d542e985d20d0c6318c6b09da31d4297843d00ee315c0de849504f203bc39787fb1f8d0ba61748c5b0686318c63584ed18ea14bc03b8c5704f20b9c63285eb019a13922f5c1bd092a05ca174c34318c631ac2768c750a5e10f403b8c570bd60ba439782e105d60df4633443d98d601dc62b80ef05020a146308c6705d610f431745eb828a31640bc83432062318a276c34318c601dc62b81bd18d612540a28c5904f203bc1438373049e3f1c27682e105d6316c63380e706fa05e40ed424f828a31640148027010a021c630824f18d913b61a18c63050e0dcc03b8c57037a31ac24a827901de1adc0ad87ef09cb08e45d5438f8a5e05ca1a1c0cf05d301dc62b81bd18d6125413c825ba29e05ca127c44704b605fc20b4173a20a1f0c1ef414598d601dc62b805f04f2020c0da814518be0e3c63182e9019e148c0b98c71092a10e431686bd0bd505ce1c782e9028a01dc0b68e3718d605cc2198c6d15c215020b9c4e518ea05cc63385e1071e318c1278021019e0d0c060807718ae06d4041816d00be09e407780290036189432084ed05c20e141a08d6702ee043c25e847509f913b6041814518be01dc62b81b5071e318c06782e90a4609e47cb4173871e318c0a28c5f00ee315c1758172871f139463a814518be01dc62b81b5010631ac13c80ef00420a1c1b983430182413407380eb1756316c637815b085a2a4c7c18c7105c21a3a1a1c4e518ea01dc62b81b5010631ac02f82790852111c22484430c5a31b46388c6f0d7a0d0a174c4e518ea01dc62b81b5010631ac02f827918c6033c1c7862d0d7a0ba42238449088631b46388c6f06870e7c24a915307ad0ba6635807718ae139463a8c63049e0d0c170814518be0bac633906b18e2125401080c1019e06d413c808300be0e3c316870700522df42e984ed097a12fc174438f80ee315c0a28c5f06860bac63382e118c6093c2728c7518d610e480b8c708687318c127814518be31ac03b8c5700420d0c214842d0f2e03048b38bab0e6e316a1a1cc6302e6319c06784e518ea01dc62b81b5010631ac13c80ef00423f1c24a91d318e105ce12780cf028a317c01383430f321b140b9434398d601dc62b8021085210b40608c6f01ca459c5d58ecd18b5093e06784e518ea051462f807718ae06d4635827901de00a405f8293051a319c63082eb0686093c1c7879889cb051462f807718ae06d463582790a5e10ec272862b18c6033c40882eb0d8e319a315c4e5017e31ac0a28c5f0a5e01dc62b81b501de0a041428c6118ce07ac905834305d61e9c248874518e219643208e5f02ed1396635814518be14bc03b8c5701de00843e084e50186473439780c118de0bac220843f18ce31c4636901d18151396635843b028a317c297807718ae06d4041805f04f218ac3168f730d7a20444538c6309ca1e6c5d58015000e0f7c09f8f8c914f01dc62b814518be20441738c6518d610ec0da82790106017c3158f730a5e08cc8fa8c5c902331ac21d807718ae06d413c8083028a317c2978f968f8331ac21d814518be14bc03b8c57036a020c13c82e11f2e1cbe635807718ae03bc01080c3239a03046378441087e31c44088c6c828b31ac03b8c5701de008401381450e5e030c8e680cf18de318c141902b2512414c112843f18ea31c41708c6d18e61494408472f82da0514397807718ae06d40418c6b04f21f0463a88a705120a3c1418c6118ce318c3cc82e518ca08c46398bab0a4a4012453c7c118ea020c03b8c57036a09e402f816d028a1cbc0598f2118d603bc013822505c20aec2ff8fc70c5e043c637849118e211e478747c1810601dc62b81b504f2017c0b681450e5e02cc7908c6b01de009c148822505c20aec7e3862f021e124463884791d011cbe635807718ae00840138429087610e42168c7518e231bc1488efb20a6089406082bb01ca043c5d5847908ea1a8427e43758bc213f20a2c16d00ee1cbc4538c6f02da0dd414787c100ee315c0da808318d6017c13c80ef0042110c77d8c730182316c4fb80e50c162eac318870f02b610e40a285e118e1229e111816d06ea0a3c3e0852300ee)) (q (ReplayFast.packedGroup 6 0x319c17281390622216a1b9cc6520aa316c0d7814718de0394067829718e601941b3837318be08ec7d1852905ce01248c28f9686e70194072836720aa316c1478761018231c4221867918e9051e635838718be08c482a8c5b06e6315c3f781af18ca0e441158c5d019e31cc03283e90e42051c63a8c67099a14046388f1300fa21ba266c3e9085a076420bc71d1e5d0dce82a8c5b070e317c639801106e605341848c670e9a19ec63586dd085a191a1c3cc73070e315c1b9841718d50a86067905518b60044150874d0722319c7e98c64882f09bc21683e90a523cbc36c8faf1f9e425a1c3c26f019e31cc82a8c5b035e31ac21683e91a990e16223928e86e7415462d80110a023fcc6384335885a0f8c83742f98366316a176cc75089231c403191cd085207b40fa8c5d18c209b47d28a6b05d306f40df91fe8537093c815427982b6059c8bd424f81d631bc113833518b900567c38f850f3600548a04219829e053425084a705f1085e5d581e1819a316c8e6810882e70e1c7e1414987da45020a2c1b322ed0296075928880ef316c5d5815b014a02bc058807700d2317c0a28c6720d60b8432f4145814a02bc034810d9b3a317a03bc077050e414a03bcc5b1756318c03b84290182051462f810d18ce05cc35082e118b60e2c5d58077015e10a427d84f9029212442e384bd08e2452462c91430c6618e432086a502ee418c1a0883118c105ce5d5807702b60a6a086cc5b1756051462f85e1021a05268da8c6d086631aa086c4290bc213ec248807702b60294008914918b204341a08739070a3c84181830b0c22460a0a2c7371d9a0b8433b410d8bc202bc21484fb2462124425e8bd50e7101de148829318be3b346334011805231ac0a28c59002210a421c8433082e31c2008c07718ae09e4077802105d231c40f08011029231d4127844901820434637916720a6039462d8c631756056c5dc410d80220ba463882ed03c2043462f8c6b00ee315c13c817318b606bc12d417398d6043462f8d550042052463a82e918e22bd463190551756453c3b9414980220ba463880210292318c8298c6f18d6043462f852f05da078403b8c5704f205cc0d78c5b20aa08620a4cc6b021a317c29782e918e2004417681e100ee315c13c802102e606bc62d905521ea2eac6b18c6e802307840868c5f18d601dc62b8279042e05241b98c750a5e004463382850516318c6308be91abe31bc33086bd22fa295c6368eff18d1052605f81e1021a317c1748c7118d601dc62b80ef014247340678c6f18c619941438281029231d463086390a5e49c21b9c1e1021a317c03b8c5704f203bc149828d18ce31840dd82eb208d085e0f0810d18be0ba4638814518b201dc62b827901de13346368087042e0dcc63a829318ce06ec80f4373842e051462c82e918e2133463684bd03c2043462f8c6b00ee315c13c852f002240e463385570516318210bc0bf03c20ba4638807718ae03bc05091cd019e31bc6318665050e0a040a48c7518c218cc361837283c3043462f82e918e231ac24881e1239a033c1768c6f18c602fc3328287050213d463a8c610a5e4764810837283c331ac03b8c570922043462f82e918e2051462c82790042085c0d781bb18b6319c82a84ed175631d40f090f518de35543c241e1816e02fc27a817b03c1085e0868c5f042e0b842728c6718d60ba463884fd021a317c0a28c5904f21cc489e8c6089fb0b8429791ee842f31ac086821718bd1396635807718ae043462f82eb042f085c2728c75049e453c13c810d1f2e317a272c10d18be31ac13c852f1f2e0ba4638814518b200a40438c6d068711141a1421785d231c40a28c59005202fc10b8087082f31b41a1c4cd082d085e0868c5f00ee315c02f82791f623f3c10b8c75051a463210bcc6b04f214bc10b410d85d231c4086828918c20a4463a808504f20a0c63180cf00ee315c02f828f18ce06ec31686c906e63ec47cd80bf01de0d0c62d84e50d6e1ce47a844e5892213d21b9c14518b231ac25e84cd0e8e31b21a1d05517560434141828f052231d405f80b705d231c40a28c5918d60774382817b18de436c781410d85d231c40a28c59021a042c03b8c5704f203bc010802705da0dcc1a18c751c52093c224822501820b847e381bb18ce17845c684fd02fe0e021a1c37306860ba463882ed18d601dc62b84e517563d1c62d84e5175631ac0108705044e4a0481a437386860ba463882ed028a3164635807718ae09e42488373027a176c63a84d918da021c2ff45db80ee315c1b9813d027e0d0c22682e918e20bb40a28c59021a042c635805f04f203bc01080271c52093c22482250e1e02cc060860b1e423fc42f085c11ce60c5462e822d046244d4076437386860ba463882ed028a3164086810b00ee315c13c80ef004e0dcc5d5905518b606bc2728c751c52093c11282e11f0513963f48c6a86e731ac03b8c5709220d0c1748c7105da09e4077802709ca0dcc0d781bb18b6319c794849118d613b463a80211ea913b622490ac89cb0ba4638814518b2021c63684d9888a41ca1b9c05f1f0618b482582e10d7a002411285230e690d0e1748c7105da051462c8c6b00ee315c02f8279004231bc87a844118b603040d780e51756056c1a1849109ea133463680870e1e182c4fb8c7286870ba4638814518b2) (ReplayFast.packedGroup 6 0x35548128003017504ee63580491756318c008814d0612319c13880cf09220054061805d1f0a31cc1f68ff318e210e4174923a821310e47c28015018601245d5805d07ba0f7c1f5800f22ce0be43874015802a31aa067c011029d016e01b83f11f5500960d78c5a802b004400a80af004a427402d406985c2004409d902680cf0044248813d028d00560348c5f229e01245d5801504de033c10a8c7280b700940338109086610e4636805b18e1042600a806918be09bc067825a80b7085c63784411f3a016c1f0845c80b700540348c5f04de01245d580cf0f0a31d4639828d0a5231846af86611f0e1af430583db00121daa012c21718de00540348c5f04de01245d580cf18ae0094291805b18ea31cc10a843918e201dc10b810880b700942918049175600540348c5f18ae085c637826f019e1e1421d838f00b61cc4248849518c231c422084fb22961a32012cc57002a01a462f826f00922eac067805d004a31d4297843b071e1f443aa8f970e1e001c09f8758804b315c10b8c6f002a01a462f826f00922eac63984430a520fb43e887731efa3dc46368c7100ee00946308d5f1f0e182c8768c69049b0fec22e40259ad600948d64217802a01a462f826f00922eac06783eb085a453c8fb417380ba1c3c7d88763204a182c7e780071ffe04fc1084069802a0a5c0248bab00d20a4463a817318de07863828c6a82e701a41448c61052231d400a80cf00922eac639817318ba093414e85570cea31b47e587ff21da31a20b9c01500d231cc0248bab051e319c1488c75019e08a46328c6b02e60fb47c98c7c80d301a410b8c6f1f3a31b4635821718de01a40f0905118e107860248bab166e085c637806918e60e7c00a80cf00922eac060844318ea14941398c7d02923df47c987230d7a07847e185550c2a31941988ffe842f01a400a80cf00922eac02e8c7307ea0304214821718d61c8463a82ed0892111c1128c7118da0b8417480870502315c17f830918ca3d5c6334281892a265c3ae80050d7a185405d421798e631ac291804917560fd400a872118ea11242238c7118da183c7d786d90ea2078c62d41e1952206f462b4015802a318a05dc3eb1f55005600a8c72814347b462d401580922eac00a80a118be01a414d822718ba31ac2928c75014a085a050d20d002b01245d580a100ce01a462b81e118be31ac1f680bb05021ebc17582e718ce31941198c5d03ce00d4039860b1f0a3e1c00a821318ea02c44074281814201245d58c6b07da02ec0348c5f00ce078462b82e1050231741198c6502be1dd205dc0491756028463583ed00d2317c03381e121c202ec17085c5062e08cc62e8281a09e00d47bc40bb81420a040348543017641ac8eb8382850301245d5806918be31ac03381e118ae0044633831b04f606ec10a8d9d085a47b42748c6e83af172425c40a180922eac0508c5f0536089c62e81d718d601245d5803521f631b421f8217884a31ba050c0a118ea01245d5827d042e31ac21d821587da47da0ebc049042d02860248bab014a0a1c63780c1239a10a4223844918d631b4638860f010e1aec7d78f7321f600d462e822718be2ef46af8c6718c245c41a8834d1e6101961f787a280c309cc7d840498092318c11a8c5d045e317c639806500c2473463780a518ea149c8fa865d0d460284051823918ca038c82a8c5b250a075c81b904d18c20a1463382e307120db41a08a6c83af31ac0248c63046a31741178c5f18e6019403091cd18de029463a852723ea198435e8011087e11046368c7122fa1d0c2488147829e315a030c04918c608d462e822f18be079c639905518b601940088147209a10a403080ad1f4609f413d827518de31d46338c61070a11249068c6b18da31c41f4839f0a020f6435c86bb0e063dcc10a82e11cda13ac27385d3097e441c62c406198e601246318147209a10a41178c5f20aa316c032806118ea02942248c6f18d631c41f4852903661f5a030cc730092318c0a3904d085208bc62f8061046a317482a8c5b0a4e47d47e7917918e6317c293855f1b61051e0248c63045e317c639905518b609ac1438285050231d46338c610a4e06c41874049828e31bc07280cf20aa316c032801118d60d9c150804918ea110c0608291051a0a4c62f8c6118ce02140f58d5f071606c48fc865d1f9e10cc21c86530cea31b463881d7053e062c62e8cb9046e31647ed8c64809331ac0a38c6f18e601247808c788093051c637822b0092317a150c14718de31ac1b380cf18e6415462d82a103a23c0463483e507320dcc63a8fc30d6645021b9d05518b607441b380e5019e019422180c104d60a441468c5f18c217ec6af436781ca31cc03285290a4a317c63a82911fa90a86635837318ae051c63780e500ca0d9c1508085010e1f446308c6d087e03043af828d0a850d9e21c85fd18e10a8682a8c5b06ce319c1388063019e464433882a086cf018c07280cf18e6415462d806506ce418463a852504e610ec15086730ce21b0c360870f0ad606cc0d685d318e231647818441236a12f48a58c6d0e8e31821b9c14718de03940678c7320aa316c03281af06e608dc1188c5d18be079c7d1852904261974329838718ce0d9c8c391f8870f06bc067801107162024949865a86e7415462d8c6507220dcc633838704560f4462e438798ca))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9bc62f80b1015a002462b8049175631ac002860b2386124424a84ed18e1001600a916700922eac0738c6318d60fac001826f18be002462b80c31ffe44d40af91b68007000c635800918ae0054024842d087610e4637916718ea01dc6384003800e317c036800918ae0054061804917560174001815f02b6319462d822901ce3174631800b000a31c46359135092a182c8e1927c801b0ac416e400580da001c62f8003002a002462b80491756056c62d80e702be319417d800522cd002e0248bab0012315c0af8c6505f600540ad8c5b01ce459c0de8c71000b41ac0f08c748007002462b8005004a00140e586131f26182c7c2800918ae06f463881b518b201b40038c5f0006033c631800b06060c2c635800d18ba10f400a80c30539003600a9167016a01245d58011028e31a41f8839907ae124438284ed18e9002e00a9167000a072c30987230c16198c0048c57036a3164036800718be000c0678c63016e01245d5913d18c2002c62e82291da631942918c7307ea172c2aa400b83d2092a002c06d000e317c00180cf18c6002462b8015018601245d5805d1f1a00bc0028037006a3e0c6348c5d05c207ba001c00918ae005406180b700922eac0428083014e000c0058c6118b201bc1a8860b0c6241fc0a1400780922eac0038c5d03ce005406180b700da016c3058f8704220b840068663021a318c1258c610426002462b813b227a3ea40da8c58801b001c62e81e700b6182c7c3821100da0054061804917560174034800d0e1d016e0038c5d00922eac01a800918ae0054061806f00e6056c62d926922cd001e0048c57002a02d40248bab002205cc0ad8c5b22ce085c305805b18d2001c3308fcf0d7a019c042808718c23f9c636406780922eac00a800918ae056c62d9167018601747d8806718d60fac84380ba800f00540048c5700922eac0b9815b18b6459c10b860b000e0844034813f027a31aa003c0491756001c10a421780da01245d5800918ae05cc00a80c300ba3e1c006870f00d206d41088f6d18b2079479b8c60801b0214041800d18c231645d6821082e70434631806d0012315c00a80b700922eac09d8173036a06f40d78c5918e2316c8b381cb0c163e1c6358d6318ea41ac2f082e107023db42bc41cb802a002462b81af18b6459c061804917563ffc6aa8c6a82e70434631800918ae00540618049175601743878fb11f1a2d443058fcf000e3ffc10983d318d504ee0048c57002a030c0248bab010a020c0538c6118b22eb432f410d80da002462b8015018601245d580e718b606bc32f82e1019e021404186a6819f002462b801501ce316c0d780eb18de030c0248bab00ba1c3c30580a1a4d23ffa036c00918ae005406180491756319c0dd806d18c6039c62d815b021a002462b8049175600540368c6301ce316c0ad8c670186089c62e80350eae01bc005860b0c621e0c87f406d802a030c0248bab00ba002462b8c67037604ec7d88fcf1f361c3c327860b0142317c1758d9d098205cc03682148143033c0048c5718ce06ec0248bab00ba0054061813b0e1e182c0508c69039600bc01a8c5d03df07b400a80b7016a01245d58011044a148c66f8c6d18d63df463941cb819e002462b8c67037601245d5805d002a030c09d870f0c1600447c691ed18b6085c8b340a180922eac01b80a08277033c633800918ae005405a80491756004404280870006002c0068c6118da04ec62e81ef0ef631a4050860b0c623e1c0e58c5f045231940af87828143005406180491756004402d806f22ce028209dc01518ce033c09d8c5b22ce01245d58003018631cc1fa838d00e504ee0248bab010631640438c6d0016000c0048c5703760054061801102b60e2c86a8ffd0316182c308818119721a7c3188653068231c439c920709c20dc2067cc670276033c62f421780922eac10ac015018649a403940cf819e021c636808518c2180400a40cf85c2002462b81bb002a030c0248bab00ba1c3c7d8860b0c9e3e6c0b980cf00b631a20b9c00918ae06ec00a80c300922eac02e801118de459c0758c5b18c63eb41c58f7518b2468c45f40cf8012315c0dd80491756005406182e1016a00440678c630c6a319417b8301028e317401a92690ec5051e0f69144819f033c00a413b8012315c63381bb002a030c0248bab1b3a0b840048c5718ce06ec00a80c300922eac0ad8c5b22ce039c6318c6b07d605cc001800d21721daa084c50109d5033e024824f17550026004813b18bd002663581091f0a005400480eb18de033c248804917560fac216914f07b904ee00a80491756093c0044109802a00240738c5b01d631bc0618049175600443058c6b07d604248f68ffe8213005400480eb18de039c62d80cf094a31c4280810918be193c061804917560c2417f82792402319c632838903b1042630580150012039c62d80eb18de033c24880c300922eac2528c6b18e20fac21681b31ffe04f40b3827b18ca3c14633400998d600243058c630276317c13780cf0922453c252810918e10026008814d18c604ec62f80cf09220b84546826f00922eac00a8439027a06cc62d91671aaa02ec2608009218e198209ec0150186096a09dcc63019e124400a80c300922eac02e8011029a171c184830718ce09c4635813b0c16460c7f9827918e2316c21c82e922ce) (ReplayFast.packedGroup 6 0x1b2e5f281671ab91b260af815d180d17ae13e85ea8c931c5432446c78252123a35fc0f90d7d1b1621683d68d7f12f40ba40198e16006235cc129091e167416c453590e2307a0e7c87117b602ae0ae8bfc80331e743ea80190a6a174200cc1cf015617cc3ea84b1067a006235bc0552405152e2358ef88a43167c1a9883089f30ecc04584510a4113362668c510a963b7a145c28b09f113363f884cd188d1ace15682ab13411276914849c804300a40108647196635da358c41b0ccd1ab62f6927e8d4f340c67c8193031a3222352c0d70d49003e484800f1eb11a9606a8dde8d4737bc66a818f1b6d10ee21d83dc886310c491246a1880e1dfa34fcef7091d0efe35a86ad077d11e62328aba88ef11e423b802c8b9716642e5421398fe084c640841f1b1d1a6621884568d233844703852f1b9d1a3e24681308cf73f8c7b783128cf305fc087c479021d019606b80648cef020c8044675869e2a0a2f5c0c50f0916ee2f585bb11d119ce26f84dd161919c62a389c68ccb099c88d46639a4e000a330c5e515ea179a32fc37f1d2d197679183708cb700cc066816100dd1966042826d1f61191e19b8f6088db1674236846f11164462320c3b723ca01da31ccce5099d18d62a4850b1a1118be2d891ae8c5b17dc459462b8bee2c3a313c5f716e918662fb88a4865f0cbc43c460f8bea2b92300c5f514d117fe5028a768bf72f5c656818d1929176e42485db065621aa2f5c8db0b7716ec47e836b11b901ce1f080728bb721244d445cb821e25a22ddc36306c223922c8ca710be217dc545458d9a421d6c6ae45698ad215e6441856b8bde21e22b4c5f70be222d22aaca831e86060229ec31f0f4914e63fa848e84ef09ec13b8e42868f0d1c573891d038e22c228dd1cf094a437c89944fd928a251a27cc5970b3a20c2275c10702a113a60c084d680931374228804886e706b41b944e588724162266c3e9187d13060428e64887b10c43b341f3804e07ca213c43317891096216922e87f3031440143f78062347a1efc18d0dc10f6e0cd80b487a316fc7d0439181be3e6215dc2bb17410e3e064861883e7006c0f9438d8036329a193cb21064d0e261918fd6870f2c2458984e1161d0e160298f5a86e7031c8204371836a25aa1b7cf9b1f9e3f24869436d84be2bb21b3c3e522390bbe1778ea28693049c090896883c307843464347868e07240e888f8868f20b443f43338d7e0fda181c32506c20c0a18dc35f23310c3e27890be861734241d983f8860f05b426b4303855a4662180c29b1de60d5217fc119090d0be66878c1c85db170466242e98ba2165c16c4211891a08420fac1f5106e31ea172c13f05e90b8e0e482a1827e02c214fc5bb0d1a15b437d82fb0a790a766e48d6902b6304214dc28f044907ae0f587f8852f05bc0e383611eca444c1a4428d885a1152144c03d07761ac40474281840a1c4c33f858d0a3909e611185391c5207dc160427587fe0f1212ec2930bc2069c1c0817d2461096e2168f4684af06bc0ea424f8226045c477424b8de207842a142178a1616bc2c842159876106c61c421398fe360a108c05520320f2a0fac089106e35841318d6c83df0074013812e83c30a3c1be41db816e076a0e5c82b0396045408c88548397225c08989d882e704646634165a0e2179a0accdbd193609846e3414786c20dac55341438a3201d490e83be827b10d48b1413b817610b43fb410d8ab61a641a340cf876615249298426816b03fc0c14097809a025a058c113064205a47f49102815b1bc452940a794162872050c03d018e063c8aa817480ef0edc28d406d822a045c4694069822a045c4684067888a0302004c00919a232d412e8cca80c3018467f8d7502ca2f82030c061179a057c699406182b2055c611405b8f6e016c6ad815f1809016e0b3815d17c5012620391111bc500be9088486804b04ac4ff800c802b10bc0df870e8023034c030400b90b2297c1b2836b10cd00260048e6f04c2388a004c26304be387a003c0d5216900160288cde8007002462b8003000e317c005800518ce09c417290ff18c500160038c5f0012315c0248bab000a316c0ad8003002a030c05b8011044e317401a8bbf00de318430581f50c623cdc116914906dd004600582e1000e317c0048c5700922eac0028c5b02b6000c05880150186318c076827304da31d46308c6b18e63bcc40a852318da43a4646400b800e317c0048c5700922eac0028c5b02b6000c00a80c30016318c136827118c2319c6358c7303ea0fb47ff8f370c1640a462c400b800e317c001800918ae00540058c61177e15a2005c00b18ce001c62f800918ae01245d5800518b6056c00a80c303ea3cdc62c92951ff5002e00a80eb18de001c62f800918ae01245d5800518b6056c00180b1015a030c94a806f0c160ccc67d40078006005405b827b04ea319c630800718b20d4412b40078012315c0038c650006005405a8fa318de01245d5800518b6056c0618f891e4218440504007800609ec633827d18ea005405a8fa318de002462b80491756001462d815b0186001c62e8ffd0c2a1b7463983f5001641ac3a88c708017000c639800918ae01245d5800518b6056c00a80c3000e31747fe860b1f0e02c417086cb18d5001e001826f0466318a002c003002a039c631827118ce09b4630827318ea)) (q (ReplayFast.packedGroup 6 0xd2a1cec4ef073925363e88848803304b401683c10031251e1158542926f24dc4a64945948a090222cc4590ae6160a498c08b02de456a493cbb30a52169667b8c8b176a365a2a3c4ef02c9112e278840d0895005e00b85f50be624cc2a38ae48b47168c2d248ff88c6466a407cb7d0d991d060bf92b08cf30afc33c462b8cea153609b82d8877304a435c821f85b204961e183c10f31047e0928209040e047a0ffc21f03fd0e76238899b1695005e00b860f00460e260f090b0824b0b5c16f81250f31047e08f879905b10c8e2f7888285e71f442a04017802e153430790b105e60c8c2b686cd0b7a177c41b80c10b0608b440743238c1e0782179c56d0d9a16f40f082b10bbe3c7c67980c11e620c3c05a41e18ada07842a1426988c246aa123c383041b0ac478f910d06a903ee159862a802f41a491f820d0a46172447f85a706460aa4858868d06be10842fa85f3126641d45578959040a49ac286808b0e820d64368867d073a0ee433486890fca09a41c482f3048e09b407d801691ff183c47ec5f52105083610687a58b923ef2106d069247e23f419187a50cfa1a2447f856d0d1a0d7c1c4820d0a8524261db8ab691ff23fc08c85f3064617b46638b41076e1ab247fc11905520c8c92585190d5923f630788fd023217d45138a230b0e286247ec5f3149516962d285a7147d23b604588ec8f73046492540bd817a1ee461b83ef188523b608a800291d7172425b48e986f615d48f448db8bea2e8c73848d18fce071c0e688ae917f46b413348b189ba2e5a453cf4113e120468de8b230805183e4998547102217cc30748979e822bba445c7d5047921fe7c7851e90e3488c222885a90df0fec247485b88d613a627480ff09ad216617e831690ab1d7c2cf484d86f620da424c46b0b3d20de22c845b018120c64eb8402905b1f6c91a42fd855e0bf40a780fd05b1200e0958802905735d40ad8c228e8b0adc3cf874506b915362e487210a9a24ca40ac0572021204640590b0862327340a78310901f15bc2a1480b844620262b685428ff711ac3fd480581fe061a211c4231fbd200e091802c821f05ec08747fb93fe41da2bbc57721191d0e07e831685770aec66242cb88c20464165472f9e6233cc396c0ff025d18e66df90908bff0e1c26f84e31615051e2ff8a170bfe051c53045ff8bfe0d845028a2e899318e48d642ff855a092426442a1a302096210bc7210de21cbc17f82170e42008c257872d0bee2c2c516888911fe0a844e040b1838e02c2396ca170ff623aa338c7f50031085e17f87210b6a1bc47fa86fb063a19c4396821708d60c3c3ea88030e2a1d0a401c9ab152a2a8c4a782ab040a09241ac89770cd21c9c3f2841d10091d0e39687430abe3d4c2c1837d016e11723a1c5f712ca2c5c51686b31632142c39cc3610e71085e3788ff5095e1cb437d831d0ffa1d0c54c8a9b13562a8450b894f08ca0aac10b926a8e8712bc2fb8965162e2c3c585850b08ca1d0a3fed1d70fde1a323fdca9913562a74171886e860f1014183469b8e4a464a263c16f08ca131a264c40708ca05bc34d84c8898f131c8c947f98b7e13bc2f347f782de0b12211c16f08451fc612488048fdf249c1be44f389e6030210ac2151016106420f8bba835306240d447e99262179a3acc1290c8d1d1e3f983c88dd308fc11d80e300fd1a7e8718b728d0f1d54931462b83de0b7217fc2ff0c55130e06e809a8543071c15042ff89861a7c54f87210e5e26ac54a83b70e8e23ac17f86e90d0e1bc450b86fb063a1e923a3c75909691a7e3978721098617dc58a89c113c612d434f8fe109de23fc806915105fe28b4374868719dd1a7e58a87471601006600c869e8faf00646d64477803211da2e5c0190b950e1600c838488db00642364661803219821a4c01906911f5600c904280cf006403347d1803225a23e1c0191f39001600c80048f8300648a2477b80321dea052c01901491ede00c90668f5f006471347a780323b3a3cec0191b491e6e00c8cde8f3300645bd479780322ce215cc01905711e3600c888a8f07006476b477f803240d23bac01922951dce00c878c8edb0064880476b803243d23b3c0191e251d8600c90a281830064060402d803200b23afc0191ded1d667f08aa30de62a6a3abd1fd065648123aac119022a21323a3cb190de62c3a3a2c7db06291c0e182814c89871c8426185b5096a11c4277906d0eee32fc3818907212a473a0fcc1f914011d0e3788ff5145a09144e0451b89de16fc28d47398492043239bc2fd02a51cd686684d48e6323b4891472f9fea1c8210bc687042d1cb653085f714e51c8638e872d15491c762fa85f31539130e2618a950bee2c02261c4c30c551c562b6824b0d1918ae54b85f71609130e26186710e2a18ac54d47158de62a8c2fb8b188ce32a7c2fb8b148987130c54a85f51605130e2618b110bea2a6a261c715163e1c74231867123ae136c3908aa3080e130c37c87292326253a390d1d709b6118c39084070bea130c37c87292326259a338c463076e1cbc5528aa30ce22a82397c5f50e5b17dc58d47218bea2c9238ecb070bea2a5a38aca750bea2982379c407076e118c91086e50dbe1ca4379895f24ca130a385c2bf056204b2383c0190e591c161db8a968e0716d40b2411f8032049408f46e19732053a10ac215176d) (ReplayFast.packedGroup 6 0x157c2b4c3af1c3633b46d7895f0b0e1c9c59786e3226d120627e823f014e44dc372872912be33b2053c0a710190e36483805b023e11cc84783a1071911ce2cb805b023e0e8435c84731119029e053836b1416299a239c05b023e0e8435c881b0962423a1c6c5b908e50ba66198ec507d63afa097c12f05d22d7211fca43149a0d8c1b28a088387090c0e1823e85d30ec41da8b42825f0ecc1da8b2881f70e340a8405b80b615a2055c5f7116902562f8856a80b703ec10485a700b60ac4397405b8b46423c05580fb0b4e0ba4103825906fe12c4104820103be0444097878921361cb4081880f012a016c0ae8235075e1ec46ee8d511942374412f88ce875f386c6768daf0be217bc2c38aae80b712c449a84fd126e142c02d8b4d09ed016e26985bb06fe12c40ef848100b61a8c11a822b15621f1c1d78a1f144e28ac50c8b311b2912060ef8ced0b22176412487b1101a120409f8d4a8b4735bc84742838392071c57440fb8b4e02ac16b80fb0b460a0c33946f790d217bc436428380f6166c121823f0506089437b8597111b174425b46f7a22a15fc20146879166073444045a781561606259908e8a8f0f8c75b430187d20f9475942f992ce240a123c043116d02ae40d80ab0562091c78f80b70d0e0a8c10385a706020902055c0ab12d20b62055c48d12d6081c104872b0ebe02ac53f858112e612e42e885b70b2625142a383ab017e223420940ab92d6081c104872b01561bdc11a822b0b062df439889470a8102ae246802903be25dc05582f892ef05444b9c4af211d25ae16b89698b2e1744847496794f628d459a82971569169e2d389478b6e486217cc37f03be051c875815d85f2251c0b3815d17b1251e6a8815f17f5206e25a8c83097502ae1bf881b0156002a499c8d110f922de45d882f114222a443588b71122131c42148fd947a3cd412048e592be2e7c2ac488f87fe0902446cb8109a51b263648c271be2056c6bc4865907617bc42246f7a2de01fc02382de85df361c1f18d8c81570bbc37b80aa890328544728a4910ca120451d4889911e17cc4484887910e223426f888891b32364014841491eb123479e48eb897e313242cce0d07d6381a2c6c58d02c2056c680481b90b2206c1f383f11d7523367bd840e90b33acc61583eb1d6120a65d987a907ce323c0018829031e341a416cd411a7634e2414cd1707ce3462067c08b019d1d6e3ad8be4903730b41f18c2e8f4b1e94608481182ae35ca3fbc843130a250c4a5898d12f61fdc46340aba43e02ac0ae909317b91cae3cc872a8f9b335c3b180c519a51f263e485270a523a9a3e4ce4d0a4a395a365c6cb1826149460b47a59c9a0fac72847378e6e20b2365c52718191b2636486ca8f1300a400f812e8ce7428416f45ff855e171442c43878bfe0e1c3398b1c8eab46fc8d044cd806600c400141d9819a076205ec0bd09991bde0af87550ded02ae05586f68eab0fc41f38d888d0f45bc03f812b05bd0bbe17786871a92308a3a7c1e711ea403a2d3c2b119e61cc42d347498b360eaa398c59b0a261454395c80305b11c7e09f8a548e3b0ed48f291d08e2722cc382c13f14a11a1e7a483e3183d19fe16b82d900a63c1a2d3c48b0b3d168e3c482de865311ac19483a109ad16267f085328a9b0a442f24547a1ae1532299c5bf0a8d11e61d98704875f1cac23c432988d62d3491142c7858e16242e6432783922562127ce1d049e21ca107c15102c5010e02188fc82770e6409d41d79e824362021c043199903be453812e808724cc02180170bea169c077873103ad080e2fa81d78be62aba021c7a50bea03bc02184ad1266005c2d385cd0e961c4c2f9871d12e62aba0e2c7550d0e23320e1c2830449010e47585c920ea17cc2fa8043144203be1948a24808717cc2fa8a21002e0c9c0eb85a30b9a1d3c38f874b0e2617cc2fa85a3126621e456587c90f8a2b948d0850d1e8a04fc299820f00860eb455783af0cfe48fc0ef89590406022c3638cad190a070c0e2815101de3e02363d233102119fe236867f136911b623686c68ac7496440d45338a1e158c1ea8532841f143c2b2820e8cff1d2c33f87490f9a49b234cc829218a332457140d781ae1a621b6c0c506d90426217810890ab035442a425b819a096a48cc321234907ce01481f285170d3414544eb860a13aa47ac26f1b35050e01a814291570abc4d6413b87d604ea438c0d32321001e0d98006821306cc0844785803a44aa13ec27d0f0921560d98e66864f0c5c2e4833f064e005c2f985f5144a2b2c510813f02a635e2414c8f51052074448c481b9036234a3c4c0552141170e1d585950a8104de42d8411026e21c229cd0130a850e26805805507990e062de8854862f0e2415782fd8b8a0cdc1118313062e202c17e822307023dfc2b888ab128e08ea1c4c5390b920e2401185c3211e17248eb84db0be617d491f8fbd144a2b2c3c48a208b87172429c908f0b8617241c4856d0bbe0f4406086cd097514e62e48539211e005c2e4856d02a6078401185f30bea48fc512895915962abc510813f0116321425c86cd013514e62e4908f08d2170c2b6906d03c20ac4011917f095a02d429c818290ab1f4442a49658a26495a17ecf1f05fa0abc2e2833704460c5c0a584ff0f19253e83588528b1f04fc2c7919888f311e455c434b855a))) (q (q (ReplayFast.packedGroup 6 0x120c087833d032e12b428d8a11030a0f4404d821707822bdc2a486488783217c28d8413030a077c2a391c119ce41d42fb8407123e346c6cf4269a0fa0592092cc8f19fa000a087c3c100460f04087812902220cdc19e8197138608fc22c8a2915ee2b4c5628a6f024a0ab42d8850b04d108fe11f886288b346544fc83b7090e1b7c2fb86890b8508fe43582ad08b1049656991371589043e1e08125066e1a7c19e8539059e043c27441258782008c29c8197067a08cc10089c3024a08fc2c3d1c1076e3ef211fcce71f7a1aa483a4125832e0cdc19e89c3078211b409283ad0fea0fec2c1855f0a9a1c443498725047e339c83a840711c9153628f916b0a162e9a29cc33d07820b7415a84e9824a12da22cc863112222e44508899082b16c428584612361049619e812509710a6e90b87ce844b089414d854c87830cf425b83c1032e0cf419b809b10be065c19b833d21360be416a841485f3077c4b088fb14520be455a441583be2e948e0854721361164507808b082a326428c8cac88b3248c4c9867b0b0d091e0ef824712c223ec51482f995a614e4045864c848f2e942a38a0f011632b46518519193105be12382ff0b720be40ef8ba50a8e022c6438ce70bee05bc5444415838e022c2468ca287830cdc04d833d08b212dc162c2b1001a3cc411b8737067a065c1e082c510bd0f0639b833d225219e41e084b8858b05b419e8337032e060c01484150bda077c2a384e90bba1a8c04588e31222247c16289168bbb2cfc51a8b2d058a2cd2274c94312f62614162898c88b30cf422c84b6899f045400185b90116259a22cc197067a217c19b8153032e0cdc19e89c30136120c3538207041208dc11982cf0ebe1ab427484b908b221bc26785830bba446a356c1df05fe151c8ca86ad17491a9e19e86a7225212e41e183c10f2d1a9e0cb8337067a0bfc5d291950a8e077c36681850fee1a9c0458cad0a32328a366c197066e0cf417f8ba5232a151c0ef84b907fe1ab63fb808b0d47000c5d7815718ed0bfe4b088fb14522ad45698a6f15be0bfc57d468792c223ec55a88ed158919ee38f8b708cf3003433c878c8ce73ddc57b409ba492130c7c8809b013a08f405b801d044919264b088fb156a2b7c537816f011632522f6c96111f628a457d8ab515a62b7c045813f080e32022f2ca29027e2b4a2eccefd1ede17922e1ca8914a20c0c5b645b992c2252c4218943118e0a5c4c24593878644a22c3c08b038e31da263c37d0bc902ee01a80ba862f198c6924197862e161c02184c7139e0abc78f8cf31e6205b408882010c1e164c3c885c912561ab42f68ba911b6468432481968b27010c263858719e604444e785c2898f42c42c380430b72131c3c8851b112e06041e884130b92176492485928bb3161c02185b9098e225c3c881810a360f4420985c922423ba42c9c5f30bea48fc83a8aaf14d225644988ad6898f010c2c382af0b4e08742e0867b0b721e4430784c7041213a43af859f1e82061c2fa85f30b9248fc83a8a6912b236cc56b44c78b0e010c15785b922421e4409185930b9217cc91f85f520ea28445578a69159625642638ad68b87183c2e486ad0bda17d45b18afd0c822ada2dcc0430c1e191c08885c90be617d483a8fbd14222abc28686408b4f17041768f410575168e83a8fbd0e3a2842110c5c106f60884189456b83a215aa274c46b1092168c8ef84e88b4721248948f410f81164e2e0851b1092216c176821d23bd1636235812909d1161e19b804282f705ec09284b90b7e1dc2092c46d02520f04092878d05b915ae0e388c48a8f07440e3891e86c30d8456a88c285070a0c29c81d1123d07f62a381fd0ad302d451c4547816a0d6a29cc881050623ea241c05b067a423a10acfe30a71084e416821502ae084a0fac1f502ae2ec2240c687105d0ebe2c6875b17a10eae16d82b30385096612c8546870717bc2f88ae486c7012c03f42e787fe070a161d0e320fa488a12cc25906d60d945314259940e0d8c50c423f858629ea07dc0c10faa01f41214099a276026459183ae80b7016c01180fa844f02fc1c1415f80fa0a944a240fb80b6047c241805b01f60ee4366801f005200ac1bf8259047e423c2e884b10132165c2db815105ae0b6408882e71d3639dc66d8d7f044e057c1d083fb1d86106c76342e7840236bc1738e1b0b0e33b2173c2e719da158492742e7967617bc5a3422784020dfc74d8eb91cee336c6bf815f083a15a20afc79304be3a2411a8227186a39740af82e710b90b0e55a8a3512da3bd45a4423f80b6120c02183b9125a08fc2e884b109fa16542cb85930b6e0b5c16c89370402044416183ad076e33b41d58405090215842a3d27906c1120e02d908f0ba2206c2cb86ee858713f411f8937014e120c285851f08c216bc088871105860b621d7c0b712890e362ce874886030e341808eb107de3aea1c6cebf0a8e3b120aeccd91d8a107c75b40fb86fe016c1c6908f0ba216542cb85930b7216dc16b82d901f6080410381110252206c12c8b7d023e0eac1d683ff090615ac1d781e302b90ebe37b83af10c915ae268844909f50ebe2dc8f1b113a0ebc73a82491179120e27e823f126e029c230850b10fe120a1b0ca8b15d60d8452945138b2a1742239c5130b850e3602d811f07421ae423982d705b204441c68201080a) (ReplayFast.packedGroup 6 0x65a0ffc5b30b1d07f622284c883df003413c41d7801a41da0e1c0d51925065e13d836e82870fcc0a140a1835a02820c2d1a70ed105ee85d91da82f30cb4198885082df146c277866482bf1184249414b93aa272c4e083b117f104de6728136828f029c0a383d3126d04ae05e8403042d04a607687a682472ad457d840715bd047e0f890c8813716f429d405b8116101c4fd40258b36172a010c5f51441003602d802105620bf42418ff500420094011800c804b016c01082b1090600944b284ef0136430464b878e8137120c012847109de016c2de8296801b120c012809b001903be5ac83b7167d026e01082b103f9003602d80210562120c01289650b7a33cc00682290f1a3cc423a90e30956253c2a140258136009409484b6804b016c24185bd013603bc25b80210562016c0128123129903be04d80210562075c02d80210562120c04d812b02460e042458cce8137016c24185bd00420ac4679800d040e08a4798809b02f21e343e091db08e5026e25b8021001a33cc92482c48043026c010805b055e0cdc111926709fe052c383409b8136016a010c05b1ade016c077817b01de0084157805b044616f40b74021896e03bc0af80ef0042016c08f9129065218ac346411f804211ac02d85bd0542065c4e181230256426c2c6811f05660b4c3cd91c11dd2091c42f402181de016c010817b89060abc2e2822302df17fc189402181de016c0bd816f055e088c93382ed004219fa0bdc05b0b7a03bc0b782af04461cc415d416f8ffa016a0afc3b90971047e02d87d10b7a0e042cf820703fd03be02d833701370784241409987a6363202dc05b004603ba02dc09b0132016c378908f01333fd4077809b01320abc2e082210c8e1d641c4811f096e0f4441b85450181047e07780990eb212ea04cc09b02be08240cb817b02de03bc2c4809907a2104c2df865705aa047c01481a905a60e24167417b82de03bc04d812902f61ae20b7c15f0402065c077809b138612e41dc822a82bf03bc04d819705be0b5c59581110b3a165c159815f023e0b44173838d073a23620afc197013603bc59582d7054e0b7c08889c3047e11645148af7156a2b4c20a8ac4825f114428340ef813604bc0af809b01de0ac478f82090e5d057e0b7809b01de3c7c104820705621cac7fa815f0b7e47743bb415f813603bc78f8209139e081c395816f097206141bc815f106e1e9c22580c0830b3c7c1038393030a02a42fe88fc830b08342ba85e882df03bc04d8f1f040e0ac42b48cf281df026c077812fa4ba016a087c6f1097103be08785bf01360f4407784ef08e2179c31590c108220ea45ef816481df043c04d818501de225c45540ef825e061408785bf013603bc0f78209008e070a097c09b1ec2061408781971fea0f44209809b025e085c2df816f040e089410485bf05b2166c3cc9245111e0a8c152857d09e6178a0b7c2db0756166c15982b500f600b41739244825f284409782dd02de15245d38b5f170a2d143678b94830b043c0c282f885ff01f40764185832e3fd40878a1105ba0f440c281df10be104c24685472382339c83a83b3080e37e217cc4ad042d061608781971fea12b410b8a11030a080417c4185830a258447d8af7156a2ba42a484f885f3026c16f42dda382339c83a8af715d211442038c1a85a3085c50885a30a9219ca115c5870a9a1c647de86e71e6642020c2c87b02de15342a48711151e2e9c5c28b450d3626520b7d1c119ce41d42fb840724aa2634045891e821f3fd40b7810f030a0abc2e084b7026e476c42d421f8df612da0c2cff502de077c0cb909b013612e4363885f05f2283c5d291950a8e022c64f8c77064a17dc3898a4082df3fd408784b7013644a410f84b8821f3fd40b7810f0b820abc0c281ef0f123c448644185821e05bc2e0809b055e048c176821d1006402c0c284b9109a100c1158d76830b17040a7831482df026c08782af0b82077c0cb91210b4e08ac37d88b702c60c248f486030bcd043e0878ff5032e20140888ee902dd043e7fa809b03be065c17f8a0f116e2e942a3919501160b7c9248657193e32741928a5d0492284a04dc3370906043c2df809b05620614277847122fe0a5e87184aa830b026c158810f066e120c0c2802303fb07f473d81d783de15a20c2c09b05620cdc241810f001a008c79881d70305026e19b8483021e16fc04d839d066e120c08785bf052e0b440c28389067a065c1e885d908260b3c16acaf114522bdc55a8ac514de2b7c1db850b0b620ab466142cf859e17dc4e242cfa382339c7de9075142217dc2c384070d4214345ca8a51151239e41a2862e852f026c19b8483021e16240c2809b066e120c08785bf067a0a5c1038237059e075c3e081a90976013c20141d788ea075a14bc337067a065c0c282dd054e0a5c5788a2915ee2ad45628adf076e16c42858cc2852f339c7de9075142217dc2c384630a1a2e543178a50830b026c087833709060cf4094846d02f712b4879869f0fea05ec0c4409b866e120c08785bf067a065c04d818507a214cc14b82d503de03bc112804711150a5e1e0862d052e0f063438880852f3ef42fb84cf123d061619b809b067a065c241810f0b7e11a428d82a1030a044416a85b9095a284410b851b07a2217c3ea80090a922a3c57b8925170a0a5c52c4185866e)) (q (ReplayFast.packedGroup 6 0x3ac72880d901b630446e483a7874e39321fbc4711a510dce06c8cb701c237243368d290186023c213818b031e12f4123c0b51b4d024604880eb1ca2030c7268063085a0fdc65b824701c237241b98e4b083e00f42188e491caa0a3436c86d71f5e1b0c7dd8425066a109c24887c9097a0dd2218c0e11b92038c7228081090603ac72880c304e206c43114373848e0ffc048848306e6085c5c5437387fe012c2519099095e1c82123c3f7196e3934608837301d639442168483048d0dce04883f7196e03ac728841b1c9e107c3d68e4a817732dc60880eb1ca210b424180c3038202ec1a886510db21024725843108a60dcc20d8da7104a393a218c0eb0a0a3942213c0c30cda023c2138484881310b420f845487ef024424180d901b630446e48351200203ac72880911c9a036460880db1b920e9c06e8e450172182c30986c11f2639543a68e4909f6174c2f08e570f9210c21d3c491094a096c6b4438587161ef443843519b9211a46084345897632da123c0c3229a0fda048c09103e303ac7288e530a02372407080e70481070e24182470ccd02467298e4d097632dc0488dc901c204f608484871c9d04260708c11006203ac728842f090632f40758e510172107c3ef8e4a8123020403180eb1ca2120c0e1809101d63944217848301ae30440718e4504e209b47248e4309261b6436b8faf0d863eec0848e4f073e106c3ae813d081212546d384bd1ad20d447b5410981d6394405b81090fd644347094109883e325c1d08e4a81af03ac728842f0906030c05d86d908ad02ee03581c1090603ac7288faf1f960fe414e8161089634a407e8fbf0922171c25084250d8a392c1cb848d070a0d12048ce57012239140718c1101ce3724031848301d6394405d87510db21b547e580d70dfe0fe42b38109053a0584248846281af120c7d78fcb087613941fc84911ad2058423140bb9b9202040758e510906070a048c08100c603ac728842f0906030c05c827301ae070c36c86d70daa37247e58fbb0e1e005433b80e1017606f47248da71822121c6b480311c9e0414048841f029a1f6c725830d074e07c43bd44bb81ba036412040bb982202ec7094493890603ac72880c308ad121e608803101d6394421784831f99121669484711c9d120e0758e511c9a0fa472a44759b4e45a46b4447387da3952238c18b031e369c07f8cb881d703ac072824088db06cc0d881af1ca639246b484a5231511a614e8161094a118a048c091011e097c0c591731c85118e7df8d2888b312946b4444b9b92304414e81611f3e34a221cc893039a208a215c5b5098d086e10d8224866f0cdc4994415818e1e1a209c48d1c490bbe209841505de364a20ac3e507d23612209cd8d1b120fbc6c043c185c20ee609f81531b190ec60ef802306f90e0624483ca86631e141984317801a40fa0fac1f502cf059c18b41eb870207ac1f683e9180507ae70183f517fd00fe078803f03d50eae913825c87530ea411782350f9238ac72a87e11d5d0ea66148525184d0e7625e84f687270e4c54c436b86d604321c9c5f716150e3612488951fbd06a60ef846f08d6008c0d44389899a01c21c0c859180d0dbe031808708663ec21a2d0b71c490cf60d581a701fe1f6219bc7e711a2072457242698b6a09a2199c349091d0cc641b8402865f03ec46a432d8046195a195ca53063e2baa16ec2dd07ca0fcc5ff4329801a0cfa18ac0b706f90c4e21584190ea50c2e1a782c0851b0f8c1464309869e451a17ec6311f0a125421c88d702390be601b80711e9e03346e642ed916a21841b2887885cf2dbc2f88aca85bf1ecc44f42dd9bee0fb45fe42db87ea0fa461642d98a92002216bd1db22c10b567948fd085a3060c51c42cf816e429a142c2851ea50b1668e8c0302ae356215dc05d00c6308215cc57f0f5d0ad6672812d05721d0a159c95b107a261a13dc0270036082a13cce4d0872394a07dc6f101f62842115c1c7121d088610587a10da5073e2f58d1882f31a4c2af923d212105be93a920882cf000c33182631a5504be18e81ce824f049c2c940fb8de200340bc831d057603ec159812f056e059c81f908f0bee45441bb822b1102136c277835d022e0b140b684c482cf0c7413d908e825f05e400680fb056609e416782bb063a423c09782b5207e17dc47483d111021f54060811702ce215c03e884f0cde090a0b3c5490b4504be0bc800d05aa03ec1598279059e142c15d82d10b5e118481f85f70926220436f91fc81f7003418e80fb056e423c1bb822b00460d7413d816f044103ee0bc800d04f20b3c07d812f095a215a097c00d057617dc44085490a16213c31a917508a20c2c38c840502ce1c3409784db2236048a16ac5db14dd03ee0bc800d04f20b3c28582bb063a0b4484785af0b8223a425c800d207e17dc53782ab01f6339c0918f3a81f70c3c00687fb01f50b4e1d983330c690b464f288a106562b4a167c8b915ee0cac4fe42c593d622a41958ade85772ba4459832b13e50ad667888bb06562bea159c899158a0cac4ee42a18de23ef2115c5c104550a5e029820a84f717041bb874484f3202c8474179801a05e2115c3770f3d05e62f981790455091e7f683f6847f3cac3d0422b865e26d2111c3b7090908861bb868d112e060a106c13f13c10826137838e840f045c3ab419785d6) (ReplayFast.packedGroup 6 0x1b5c36a86db1f76194c0298855011e000401d8031000e384c60882351c8a0a640494053811a34a402b8dc900a6062c0c78246810b03ac728841f010a392a046c0eb1ca2001472980571b9214042178483018600e40c980bb1c9602142d5808e810b014c0758e510172106c0464057800a394c04880b9016e1db40738cb71c8a015c69480850c86035c12f83091c86369c0dc81fb04a60644079907881af021430d80b701721db465b80e11822014c0758e51219e1ac4725808da3d6393a042c0571a5202dc05c876d196e038460880051ca602442418faf1f960fe40ab8d69020e053c2488e4d03e21d74046405780a6001472983db1b4e06e404880b701721db465b808101c2304401880e71c8a03ac72880051ca610bc24187cd04e209b4724828b1c85014e00280910b3a12f42698053031603ac72880051ca610bc048810b0cea06047248353056e06fc7218057196e036406e80db182239146e484c10a020e2c329844b03b1015e04880530316042c0c083531c86021433a8e4904ee001472981bf00ae30440708dc90326069c694405781d639440028e53085e120c0188cd680a7014c00281f080a7014c6e480e100ae32dc002813d1ca502360848e4e80a7015c65b80eb1ca20014729842f0122120c06185010366023472480531ad202ec72580d709ce1c047cd8bf308a9035e0028e53092a393205dc41f0b561e52046c0051ca603ac728850100ae32dc0468855071639140718c1101ae3932046c0051ca603ac7288483246e195202bc0eb1ca20014729842f0122030c06c80dd01b630447228dc900ba14040d9800f00a639241c5827110aa193c37f867709ce369c24887da80a7041c381400f81d639440028e5301b6372428080d9018635a414e82570ca23f2c15840058122120c0758e51001e014c6e481bb000a392c09a8c1100ae0be401b860b0c1a18fc7dd808d1b4e02ec3ca8779020232da05dc0bb068902360028e4b090603ac029813500ae304417c860b0d5602340488e510216060c65c813a81770014725848301d6014c09a805718220be430586ab011a37240488e51031e02ec6d38e4f0216060c25e8732826b02340298dc90122036465b8135031e064c6d38d291506069e023870a826b001472580eb1ca2036465b841f01c639140468091001e014c6e481bb09061e5430b86210c7e1b7421e8e57026a13ac33a83751ad21afc6d3413581d6394406c8cb7000a392c3ca861d0ca6038c722808d0122003c0298dc90376166c2cb80c31c920e2c47881d30dc20c446b4813f11b90236029808d026a03640d34135811a369c0c580051c96024400780531b9206ec24180eb1ca2304402b82f9006e1e043058779196e18fc080c0dd1c8a0e2c6d48e49097a13ac0ba80f91ad102360c580051c9603ac728808d1822015c3c08344811b062c0028e4b00a6372424180eb1ca2030c07180d91c8a32dc20f87950612187c3108f930dba10f472b83ab1c920e2c80140058122003c0298dc90376120c0758e510186001460880e301b2012c7228cb701020ffc7268063085a04d4080843b1a52068c01c8309011a185c1c2870f1c9209cc12e8e568203014c6e480051822012c06c8cb7026a0ffc071800f0122120c0e184eb1ad2040441041c39c8a37248118e48826b02440c5818f0326369c69490d7091a04d20ddc1b1035e39242758d688177064c1fb400580a637240e18d69035e01ac02b805d012203ac72880c31c9a10b405d80dd1c8a06ec7e586591c8607ec10f80870106393c6d3810b0009087e03580531b92393405d80dd1c8a01740e18d69035e03ac728842d00ae06ec7e5800f043e392400884ed1cad087e03580531b92393405d80dd1c8a03ac728842d00ae0174438860b0561070e048800f020e053a02bc053001e02442cd85970dc20a72029c00f0122166c2cb80b901c230440298e4b00ae1b846b4815709f634a4246821e80af014c72580b9016e1dfc722876d196e038460880eb1ca2015c20d87ad1c9d015e24183f90c1a3eec04885970b3a1fac709805703ad014e05c80b70efe39143b68cb701c2304404885970b3a120c0758e51083e0d346d381c30f023f940c882631a52384c02981d6838702dc05c876d196e0384608877f1c8a003c048859b0b2e1b846b481571a52070c131825f1c26390c1968f2c838703ac728841f03850d3605b80b90eda32dc0758e51083e1dfc72280e11822003c18486670c2e1aac6d484d9027712f409d43098122166c2cb859d016e097c184413b8e66393a007c13b1c9a003c72580d9196e00f40758e51083e124421286b50d863eec1b9413b8922003c72580eb1ca2304472680370275003e0758e51001e10b472643098a42390a158cc110377120c800400f892202440758e51037612947268d690202003c60883a71922372479083711b4e0d3c18484ef1b45003e0808e4d0122120c06180e301c239146e481af001e09cc1368e571c8617841a68f8a8203024408080e108ae3722080c091016e30440ab8d2902020154246813305620abc1be41bb9c9202e405b84311b921dfc7228271084e32dc0708c110062020424180c3094a35a40dd87628863392424880910906030c0d884311822038c7228271094a39346b4800f08af055422acd29087700340808412886303ac1d38e50884f)))) (q (q (q (ReplayFast.packedGroup 6 0x12e203fc0131c96005c69480050fb635a407884d91ca6393413c811d092a18ec35e909f002b0f9472a4013802e34a40028015196e004c72680eb1ca200e40658193032237246d38f0918221e941c4860b0fb635a417e84d91ca5013607880f31ad21f6c6d3403ba02a01c201cce4d1ca2005c6948039085a0134725841f07c600ea026c07f1ca2005c6948039000a30443c08e4b0f4a0fe4026860b0c2a106c31f86dd1c9e004c0408e5309b2205c6d384bd07be02846e440818ea2023a00ac0011f65004e1d08491000a000404080fd07c20ffc1fd8e4d18220aec7288e5501a20fe4216860b1f0a0f5c1ee80130f92040c2238d69094a394c00a90a881fb03f4728843f01ba3f446e440fd81fa040460840fd89220e8472680fd0196001400b8d29007201c4216860b1f0a0f5c00981031ad212947298063010200040848447018200563db826b002a3922084ce4d085a124400280171a5200e406580710c163e141ee81078f923952081c00519223c841b8811d1b4e0d0c729410180020d8a07ec44d000200c43d240a1802e34a40c880f30c16183431f8fbb014205d207cc0171a52369c0c88c11000a392c3c08e511c9a46ec1cc83f91caa182c7c281490af6395a050c0171a52064400081b9036e394c72484450eea1dcc05040e3835e005c6948193000a00045f986331f363eec328866d083a392c1fe8b67082a394a06ec43f000203740718c1081bb393400b8d2901ce182c3088f850ca603740c58193246632da06ec00101d6392c72a83671cae11b406e87c281d710fc000824c81cf005c32d8d2881c7100422e40dd800a0a1c1498e4501b2392206dc4bd1dfd036606990488177124424a87db1ad102d67a790070625029625e80b48143390c1b68e4480ff0004018404d87f2031485740179caa005c0268cb7014a062c03f8e4b01420f840028e4d0732200460883f90e7e182c7c291411cae15fc722826304be384c1968e42809b005c0269130812f1c3c042c26b018101fe00b83fb0141014e06a800520361b62008c001002209c472b87671c9100f660880052035005e72880a107c2005c0028001007a372406a807f1c96025c60880471c9a3954006839902621f64029818b020603f46d38d690176394c06c8491096e172437d808509ee1d9c88f8e491466002a06cc65d084902ee06a850105fa193c12b409780fe372405d8e4b0142000406c8097196d03660028f4f0c2a1b7406a83e10812393206bc6fb09f502ee002807f1c9600040c58781196e067c8e5407f9b92029405d807f1ad102ee0508e4d07fe304406a83e1002e001412d8491092a12dc72986fb0c6e13dc25e81af0316005c002864512a2369c07f817d1ebe389418c800b1c91029600b8006807b394405083e1000200f472583ff03ba394460880d1000a062c0d08cb707f218347dd91651c9e0e844eb403d81420f8400b8e4d001a10b4098818b034232dc01e841f0075028640d8017802e394400280a5096622242468e4b00020282052ce4d091a392c00b8e5107c6001400088850143107c8e48cb6802f0014000848d0142005c22e8b670886394c88d8801237602941c39117097102961e88886802f123472580a11c9e0e6c23e8005100212cc6088e550286384c7278005002e224420e804f196d02868b088011822001423e848d1c96395472683990286384c245802b001a0882049c0170ce5024640d85d10b2a123a002c005011f372400081e280ff0034032c0fd082500ee0658e59011d003e1f78e54800b00040028c11001e35a40aa8d290062011c4008e4d1c9639441cc83e3085a003406a8e5500a6369c07c8091196e063c20f80bb0f2a00ec050807f0a0218845e48e450dba0192048c005011b2c8c608407f801e35a40aa8d29000a304400080311c9620047288e4d07320f8c06a8e55085a08d470983bd0d5e1b64282845280a703fc09681330316067c23e8cb70077107c144400f9caa003c3ed849121c6001460880010c1e00c48b4803b1c9a392c13c8e5107ca427c20086bb22de242c3918e13014a14643e4855280771f6c2488001006245a47268e4b1ca60f94029400f800a30440008da7001e34a40c680f30062392c01d801b00fe0f842008e511caa393406a839900d63934031842d000241f430780850ece1f5c7248caf1c8502167268e570f92483c8a0406b800200ec00d807f1c9a1004728842d01aa0f840188e4b1b4e34a40c68e530a0202ec02bcb23196d00ee00080311c963fcc729803b08023944726814f07c21244029c4251f5e1b643a8403b9a52000401881c122de47c400681a31caa384c7f98e4b0a32053c02084911c9a09e41cc83e5213e07141df403187fe012c37482351215003e0028c110002011c07e800d00fe42ac3ec4007801a04c2002c06b03820d4413c8e4d02c234a414e80fd019a053c248800d0826392c8dd803721ee427a000c0910b2e015c6e48001196e03646088007031600140b0844b1a520abc02682b4800b000465b80d91822001472980571b9203ac728848324724002003c001196e037472280051ca6015c6e480eb1ca214042178483082e000465b800f01ba391406c80051ca6015c6e481b301d639442808091018621540ea838b1c920c142254001800a394c02b8dc901d63944280842f0906030c040808508a6) (ReplayFast.packedGroup 6 0x137423285ef0bee12f404184ad0966044c171803d15fe28a421185c114de0ddc3044083944a12cc42f408197fe01fe0aa8bdc80e332ac652849518ed01ae43985f11135018e1e983c080770dfc1c980a700750176013874080af03ec4ed800d00a6214419289b480a703ec02989db001a2682029c5f7063a00f437d80fb0bde28aa026c1150226267a022cb23067900f6006832e80770ba416d8ebb07da30ba01cc84b0bee2142018c5f70029005e015801f041500564b88015157900462878561002100561508a37002e00c453e8b5516ae3bd434b868124d60052018c00d13aa0a8451b80231126241448c8113038e1a14325819901162c9a00bc31f002b00344ea401386061a5477a401184920ab41b5400f9cd23bb42978ede800b39ac2948ee08003023c0028001002206cc0188e51007203542808cb7001e392c7cc818b03aa194400a8031007232dc726801323e21e92009c0131c9e0e7c7e58faf0062394406a80171a520014362804d179e3042007c0150062004472885010026393c21a81b3002e34a4002839b0832003c006804101aa114c36c86db0d5e194c1dd81d50232270200ace4d07c200ec00a8e4a8077004c727839f002200c4728850101aa10d40028419016a114c60886d9009a3ebc362401587c200c401c8cb70022394428080d50366001400083ff007a194400a81d4806300c472580131c9e005c694803b196e10743368fbb00a6393201dc0311c9a00ec78a91ba807700ec00b8d290062392c02080110366004c7278005008a0dbc7d78fcb00e21d740268c1080a700ec0098e4f002210d40d9808700c61894022c0c7019a32dc78a8c1080770114608803b1c9a013600884db002e02ec24a806a808b00c472591b90062392c0088e4d000a005c6948041014601c430580131c9e10d487482fd1ad20134722857f020d00ee05180171a5200c472580410026393c0028045182239348dd803a808b01146b4804d1c8a00c472580131c9e005c694857f1cae393478a8cb7083a395433690fd06cd0136000827104e639248308e56808b004c72780171a522fcc0268c1101c632dc0228e4504da390c11d832d1f210116022913a809b3c8430880e6806300c47808c111caa0fb47264031806201340098e4f002210d40d980171a520014000805d00660334038860b0c223e1435581450ca609ac0ea80c10886395c726839f0eba201c26e8565081501367808c108063005c694818b03260e4465b401583163e62008c0111c9a00c400a8e4a806300040088e4d006211cc60840119ca601340008b67000a005c6948e5300fe304401980cd00e2182c7e580571c9a00e465b805100a635a40d7801080a7394c02b8039196e01440268053072639340098e4f08660e7c00280171a5201fc6088033019a01c43058f8507b216bc7e58063010e000400881ad037606c46d38e49020a44fc3b3830d1cae402c295802d03ca17e407a80f720ca119a008c0131c9e10cc03180870e1e00440444039802e34a40c9803880ff000401880578026393c726839f0866392c03f83d90106015c06680d31c8a15fc1d44057810611040098e4f1c9a10cc02680531c96015c03180870002020404286248107004c727804d00a6392c02b86d71ca203543d14081835a06bc23a407f80a6013435a80578026393c000805716ce394202bc6c30e6612f410b84f680a739340098e4f002e015c694404d9c9a004c72780171a520f84029804d00af1244252875d010235a2029c3e10026393c726839f0866018c00b8d29000a00041fd83ff1ca2304472a80d5006601c401e860b1f0a0f643e487671c9206c48c787d71c8501360098e4f1c9a10cc0318087000a0004725804d088210046088e55019a43a47fc87c90c1611b404b404d9c96004c7278e51083203547268e55051a1b6436b8faf0d860cd439987c9097a3a02009c013196e01346e480171a52064c06e80388027015c728804d1b92004c72580171a52014c03f8491094a39346b4842d07c6427c040cf2317e501fe726808d00ae394421680131c960e64031807f00a6136c0268dc901aa005c6948041080a00147a790e90c163e1431f84250b5e13646d3808301e606b40c6811b02ea417c2fc8eef08ca0aac2888f4a80a701346e480571ca203540098e4b000a394c0d98501010207540c58f9118220fc4029875081033934327807f000a004c72586511f963d3c6088faf1ca601346e48017084a02ec17e806b80d635a203fc013001e392a02bc04d01ba3722026c0171a52004c7258041009a10fc7e88e4d07c2100472a857b1cae0d9c60880051fd501367288e4d000a004c725805718223d3c7e580d100ba020403f8cb7000201346b4814f0fb6054c00d8da7010602440dc81b71ca63924222806706f613ea048c42d00023ec413580c1088e395c1398089a2763912026c42d0102013400280131c96015c6088f4f0c1618c47e580d100ba000408e8e5309b2019c6d3826b010606d47d8404d802e013469440818026392c00280810c163d3c02b8c10810312440098e4b1f0a1094726405780ae01fe03f80810072062c7854081887e10047e8407f80fe022460880c5182212440098e4b002e34a40028e4d23760e243058f850c62427c0578279081e116203fc017002634a403f8da7032200e407c84010122)) (q (ReplayFast.packedGroup 6 0x299407d8abf0f7e0a7c561850912a6010404b41059b5e286c56180150bee21cc00689af06420aa41708043158a16d45548953157e49ac10286830cfa0d64394869308f202442588a651572008c08288ee81ab289c2fb8a4e816706c413880d50ca602ca017c0150022023408b802e82f3280c3e541758652251203fc113075e07ac1fa83e900fe2f2a04fc5f50be62b8c08a89588083027c020416f813e2ef2059c09f0165055e0b1885e8297004431c808c82932bcc4848ac6811f089c27d406992fa17bc82b406380d2174c04783e100c604bc2da800d0ba208e415281e3057202f40f5821102960f843fa8fb30292008c4dd412f9d3208b440440f384661742031c00d02ae174c047812f0a921bc4079820500d2018a079c5d3011e04bc2a486fb063a1bc40b780f313064aa449e40f38ba6023c09785490df60c74378816f0a16059c51885f701e505be56e89570f76287a097c16f001a27a4097816f0de2291a097c2a9025e05be8eb856d0b063c3c034c4af00d104be37d831d0ba6023c5c18981040a04bc1ac4063907224f4031897482cf08148d48ab28297052c0e481c715ad052e43b81cd114901a62e980688293243448a8913016a2402034c6f100d1050e22e8b671cf904be1d98b3280d304bc04783e112fa00342da84b5028605240a591d70d1a15b474c84a51252092c2a18d130dea0954116822904620ec40118583026201a41689233075e0f1c0b380cb05b9052e5bb85f715b505260068157011e15240a183b502dd051637586890b6604fc24e81fe811f25f489682170296023c5ba85f715b1023e25884b3028a00340a4808f02af00442fb89b2811f08140478956829312cc258800d02ae277c4e981491391055e25984b1011e2b2455d81491559052e5bf800d13d626141028b35171202145a983b7245a47ec08b885e82930b24893408f8bee2dd45b288a5011e08144bf414596f217dc56e41438c3221da0a0c4a124b504f612f82631c2d04ee2538152826f3054623852f18a904d68cb82cc825f00c455d4127826e04c2091c1db0ed504762fb80108237045c00a409f801a027a08ac0430be60034008820501f6183c140874b0c1e03ec2e682c70b0a46a201ec053064200f418e85d10b6a330402b411385360b12084c03d0652077c6f88043020d038e7e080e2820f0a0c240410585c60ce400a4103830a49aa03bc0770b16088a026c847009a237c08b88c882031dcc33040d1850e0a12065c0cb103220d40e6883a819715ac19388c0818b031406880cb175d031660180c5195101c6038814104be374c6ec84951a9503f648e85f711f103e647b85f7123503de21c887281eb04bc29a40f3876602bc527835916c2268c079802311c100860108a5081e7044c43040eb84da07a48af40e9840a00e2073cee50821038e43380dd8bee023206cc6e70729022616e808881ab06c406c40c787460e0205dc10b061502d62a482d2815f03ec4ed40a38406470204cc0e916cd022e0ab8d92802300444f7808b20d227cc38a8d98811727b400889ef1a5a008c83489f30b6e177c346856d06ee02ba008c01113d901b692484c304790046008808d0146008c4d0906913e624bc4e588d3011626d401c81df0ac601b4257808513c2054c4e0813f0a920262036c01502620edc0368003237a345a057c9b520d227cc88b89a10b6a24bc4e588d3011600e40ef856320fa02bc836830f13c2030409f92b9246631da057c9cb19e2279c78686f3080e00546ab84af04190046678850f20d227cc49786f113421acc00889f5136a00e477a873900261a5c2af89e10dc612c483684af0295028e83486f113e502861bb82b710a643742ea4041840a143415582491fb237541ac86830cfa010433587290d261f94132855b0aba42440648191083a09fc21b81b71f69025e12480fb1fbe0e340bc867c812346747b38d4e811b02345068097001a269c4d180910c022a240508868811b180404640918c022a243788601151229e400689a7150a29cc4348091150e028c2858549002a045c32040a390d22a1454384af096629cc2a48a81150e283453983d30771028625984b1002a3cfc5404097801a269c18f8a68812302444348a0d095e003454089a7027e07845348a0d151616b41028948812300541da805710d200344d389a32505023e1038014811b1bc454440899c0e37fc1f38c06810f20dc2c14085896602146738581011212cc00680870966471c0418283007a003481f846b0106044c16686850c9606540b684d703fa488a044c00d08d6049c044808d0b821fec47485c1061e030441b87d500fa08f412181f305ee08742cf802d074a100a046c4b3007a00342358083095a0b0c19f808d1aca35e43fd82210b7a07b43398d690a5235ca046c5e50bee1c145b6408989660034043d03f142208143e54085896641d404184ad0966021459f8b6d080e1194044808714a200344f9908f011a157c2b68d530ab22e5426d87290b5e454439d82ab151102362e091e90bc60d7c1bb84db15123bbc15586fd0d3a353c4c640878c0a2e74006808713e50226259850d171d021e15483210b661194203908b21861cf42af84db0d160c6c2f44085895a12cc2fb8ad30bee12cc042800d137902162fb8085097a12cc09188fb1de2008c37c896115e229bc39487f0810b) (ReplayFast.packedGroup 6 0x2d42c187a703be1b1c17f40b5804215f48598f52810f00840438734813f027c2fb80970322207c47392131195027e008808d028a243a04cc8c50bee2302048c02101223d4c8598583062a050a048c049004216d4048846b0136021c88d85e10aea0c3c26b8555031603043bb8153023200343ea8098813707dc112409981aa08f459180e520aa01e43a381a705de0c040db82b301320bac04d8549107e25740e889888137391c65d8e611c29026649f893b127202d44a040918042021c3bb84b4810f16d4006817b01cd01be00e82248043008483a405b840a3f64341867d0e521a4c15580908043008406e83170092083c0bc800d142201bc103808700b6057c0d740879422143c043806301321a04197926a813301bc1028249055619a434b87270fca09941a58d4f25561fc4064817106d23f12043c205055611ac36886970e4e0d2c18387f080df07e477a402183e20082024c0490d1a15b4043856d0a8615b4024858323ae2d9c06f80c30d1a14b404c82cf013616f417d82291e6a0df4011907d1a260b5c0378bb101962fc45fb8c0117ea4564604406f8b7a15b402485831a260b5c8eb8b6701be030c04c80d5001a01bc065808911ea027c1f683af1c22376c70585571081027e6ef8dc11ba638248ac8e0080df0354291800907e60fb404f810d099a07d403780390c260814391820a821b385c658825f1c41027e10881b51d15026e2b680490b061a348eb800d1d32021c04c852d1bce090c120827b03da0a5c868809e810f1bd4043407780ee49ba024c0490ada1a348eb8761021a026c2cd85150faa15dc94290b30806008c168808520b5043608691d68093475c024810d89e21f52024c7d523ae490c346876101aa136c2de800d07a21084097806320ea028c50883b3080e0434367804908a2080c0fe81e50232081471f410d802207a40ff8205089d016e006903f044607ec1068063021a035483a850d02f2008c05192410766016a0f8c5f703e107ee83a80dd211e003481f8217041e1a341af82330d2e1a040fd4233801a40fc06e82ab1a9e05e210bd08f001a40fc15585bf021a035494f87110d261c940488178841b423c006903f021a035483684ef0ff241d42af856d042e0d7c10780dd253e152438887550d2610147ee816d23110436119908f001a40fc11d820f0a160834031906d09de1fe483a855f06be085c06e82ab021a09240bc4217a0ea003481f80230cca085c920420d810a3ef411d820f0a16423c2df82330146083428f87110e4a41d411a898b21c908ee84782330ada475c83a906d09b6028c0318235010a3ef211ad22d252223fa119c00d207e088e102817883f70cbc7ec415f8a1608147de815f0e22083428f40dd81ba07ea10fc45101a9087620380a2842f083493b8fbc83ff07fc6f1928a82af1f8c031409f813e055a083c09f020d083e04f8672841b027c2c3420b813e153a103c09f0fa5080e04f8b4e83ff027c5b641fd813e27920fdc09f14dd07c604f8a2883d3027c4c641e5813e25ea042c09f010907862a480d483b736e476484bf1d8107664cd806281a711ac03140b381a602ca0ead12900c5074e199859e839b0ebc01c41c789a2018a0e2d22300c5070e0d380cb036d070645387d8837f009c33841bb8e12018a0dcc5830ada25e41e98990834f06e40d383ef07c633ac71e82631d25069e0d381b507d2338c1318e34837306e40dd83e51d1a38c41318ce083773a54720826319e906e66748e9104c638e20dbc1b71c0638341f28dfa836f06dc6ff83e91bed06de1f783e31c0d031e40a823d018e075a0dace2f04c633720d9c0bd01a9069e74783e91d1506460c881a710e906464aa81b3035e2b3455581b715a208140da819106b106de1db83b3012e12cc06a41b58de206ba0d9c00d136106be8448ad2835b16cc17241a7801a00f20adcd7b1be6056c61841a185ee43820cfc01d003e145a08cc78b03ad014e01c831f00a5036623080d923f901a61da80d480c701a4313806322d901a68b68ad900c7018c03440ef97e643c433640938a52024a06ac21721cd01de0cc907500ee003467886fb063a1bc407e80d505521ee41da8519042e0b2c258819f16d501de021907501fa49343789075001a33c408c819f01de1a0c34287170dce01dc59e419f801a33c408c85f7144e440c3b2868515a21b9c258925f042d03be48e8ae70a7a293a021c5c1008616d42e080ef14a216d42e08f6881df16d40d08b8f0b6a06842df8b6d002a067c15485bd0ce6142c0779272834306842da8fbc834306840d385b50b7a19cc285858708c2067c15485a1235d069e2da8998834316d42df9032833f00342da903e8117167454190bb1699003e0458c50800b00140074199802a17dc04b41378d9604da0cac5f716dd064e6228d8b02b638120c8c2a91439063e3d385e2830b104c107415f8b5e057a0a2c01508c2209c3038fde800b001429385251cc5045643e85f7115d041656785f716d1025e55f8097001a26bc1028952812f00541508043158a025c18e86fb1b55025e1508043158a025c5608a1b0b6200540828549152e12c40068ab910e626bc09f82a912a649ac33e868905ea14a42f78145158d04161508a1b012e2b04285851d001a1c6c89789ae812f00344d78daf157e041404b8ac5022a254a04bc68d06ee))) (q (q (ReplayFast.packedGroup 6 0x3e674c801881e7066c0ef40e989be227a033cf5d00cd039e1ce8ea881bf034c0e340d58126204469840c581aa031206ec10509c622c204fc09f010e026c611409f813e309a06ac0d5183e024c74e40d5813a024461040d1979a35140438d3c819f312c25f8c4e819317bc4e840c7895e0062062ce9f1846026475140c38006386a05ecd431a8e12fc68540bb8282017205acd35016a34bc698808701362f1c69980e506c502d603f8d308153314c4758bee810302047018e0d010e300a040c0810126026c603408197fe022470340518112026c04040259aea05546f64017804a0144244801701521f441a4886f037d02a600c80170b6e15ec29d40559862021c75e402587f6006400184af09121ffc0128d91038d009601287f51025009600c80170b6e3a640068051004a0f243a381a12015009600c8017095e16dc0018f0103be1234244839100a201540a980250b3e0afc0544055a2160f22028c019078612240018055095e36443ff81c700a2012c00d82d5015239fc011806c8153204c92880a38f52021c5d940a18b32150200bc3fb0006386c0f080030706005c57c409f81263aaa03ac3e100e902761f180d481370fa406a409987ce0352049c3eb01a902461f880d481130fd406a408787da0352041c3ef01a901fe1f280d480f30fcc06a407787a60352037c4bd08f501b625e818880c712f40c3405d89a6018a02dc4d500c5014e26b8062809f1034031404989e2018a022c17f00c5010e0be8062807f00f4029402d80062d6a015c0fb06550066001908e802f17dc5cb400587660352001c003002e1bc4002400981120352002c003002e170407d907514220c5c06e805b02f1000e0018043010a000c2da88ac8007006401582bd0152012402e859d01360afc2cd82a70046003402285d103be0864004806d005a15f40798f530bc602ec3ea831d03be00342148ee509e2018c09583ad0d1e000c06a81eb00fe1a6406580e9009d000e00683e1096601dc001803f066e341409b8005080e13342828cbc807f03140ac803f1ba638042ab8e08807f00fc0e585290d2100fe5e1827d1a45000e06588330132000c6888d0d039e2f0a016c1290b05002600c80450ba21f742b982370472008c7c8802b057a02a415f859b0432077c024805d0b3a026c3d3807900fa00b438580d5072e021c0db82750fbe12bc004803f194a32a41f48cac807f00fc6e78dc51c1a37941048e0a807f1e4c01f8e030836380201fc3e9037235646e18dcd1a3a375c2a4803e8013002403783e91b8632a41308dd680df329409e8dde808b0064015804900ba167404d85df004601bc2c187a7008a01240ba406fa0ea012410782a50afa1f540c784f1088a018c10e8d048057006401580a900ba012411285df0046003451c8355013e0c3c3ea80c10b06178413384d108ee01e440a812a8057007402e8019004601240158583013a1e9c037807d01c2035479580450ba208dc0e14045808a083a037c1df01d90116508807d008900ae2ef805d0032008c024800d054a063c279802b045e08e42e8832f020e04240ef8001012637aa015c02b004e0074006812b1e560f34037808303ba0ca40c2406f8056007460c8f2a80bb008c2e0837722a202848f440198092006402e85c111d20ddc15b835d0046027c41b87f9021d017600c80491de60174112809b057a008c024857b06b6178c265809e80bb006401180491de6165c1aa83790b6a2844024820f106e011606a8549021100660068045017e15d42ef83790b2a16fc02185e909ea008c167886f05460a54037805d04a2011c00c406f8bbe010c2ca857506f2003414a8251044208f2022c045004648cc41b8f6300de0ae4051809101f9028e0118049012203e400680230a1e08f4886823f001a16d413d85d11e32035424b8089029a032c34c8549075e00e440e8167103d02462da85d1001a008c0488063047a09ec3fd86f1096a05343b840918b6a003425e8090813f060c77c810b1e85024606a823d018e09ec78c8183105101be011883701aa1134024820f20ea28440bc9241019e028a022c8370092003407287a70f862d9c0a185e3041e41d40218d050cca087403140219e72123c25a40178042011400b806e811717dc0c84017804216d400b849f02c9021e34c833705b2032a00bc0210b6a003413484ab0116012404d84b101aa021c2e880170122034411c80bd0afe10aa048c0910bfa08f200bcb93002e047c13d82c0812316d42e880d50092003405e823723e241540e081ab0385022e01084b1010e16d4024800d0fe60f1c1e5801d0582067c86c4087804212bc022802100df16d43f487ef02c9013e06a8699068e0cdc1ac8549039901160068021012212cc043804f20aa0112027c049004216d404886fb0966021c0b281f3061e1f54037804f011608f4112821b0661022e0068017046e44240eb91e708063e9c0d2404f83e6003400e819f00f60894160859f047a205420191e7009e3e9c0d1406f801a45740e0813300de08f2043c087004216d4048800d024e12cc37d831d0962012405a82b9024617f4919845b106e1e9c7a9835f051e022c03b823d0402005c13d811f0302117c04f80c30bee0044046814b028a4172061c0970322030c2d28bb3134a26e44db899d055a249c2988fb88187093c09a40b58122) (ReplayFast.packedGroup 6 0x1fc75d40299d66026c75840279cb63364716874f1d0d007e00f8027010602446194027985e01e4762401f9d6630ac0448eb6803717c443c40198036006400f80c70789007e7d3801920aa06ca00ec09b010e313a00dc00100320b5425a8f29008a000c01184fb00363c243ef87f50912071c01d805300da033c0188eeb010e3b7200dc4b5003606cc79280e10352008200dd1f103650066042801920b6006c82a8fa70255006e00080290036009c0428043008a015c3ce801e80330214021801d00461f4403d8019003f007c6d78001009a0114006802f1b3100660008f2922ae01140198fa7003204040958537102900be2f785f7021a220c79f8190803f00040068085008a017400889a3009a02340088e1b19da4a341db802f249620ec3b78040803b0004022804302a60034042803300be01ec00e83ad0d6e14ec2a08edb02da000c01181ef08be36646d7859108fe007c4d186df06c21df200fc001009a00346cc80450bde007c086924a803f01342f78d991c3633b42c885f70082258a00ec05f00f6010c04280330002013400f801d008a054c0068f290046104416080030b3e13ec037805b02da03cc0ce8fa70072016202fc085006641547d3802300ce100a01cc20100be00e400580e280bf00040268045001a017c109825901923f042c840678002011400687f307990196026928680bf013400883611f82023202ec0850029013618e80018236000201ec19105be1ecc11540258146043a000c00102760092018c0cf0126022476c8ee3097e36ea000c10b000200c407c800d007a01740268191012e17bc0088ae515c6142c06c405d80624984026c5f1006100f604a80308003030c0008085006203e401e81e10be221f201ec03d00020214063803101f217bc457889f00ee3a9201ec0010062003401c85ef015d000604280f9001a00f40268fa70002084479280c4800300040428f2922ae003401e80d5010a00940168595054a123c1d68363013e0172026c00d007a0214026806510023c0402f80671bd201fc6f84067810a0134032880100be3c04006803d00ce35c403f8d7880cf01340328801010a003401e81550169017e006803d1ae6017c6f54065810a003401e800100ce3a94041806480cf003401e8085013602746bc8df11d42055424680b480cb003401e8d731d3a37ac246805f82aa34c2026c00d010a058c10880f5007a1b2403f8079184100c6001806500be003408e805f009a02ac02f804d0086065402f804d17a6021402f833900610196015805f80be042c0c8405f80be000c441405f80be03e4001800d007a04fc57c89bf15e6142c06c8097010a01dc6b9405f800628aa02ece9d06c6308202bc96f03c5014e26e84e3002500662158018809b1bec00c404586760062021c4b1003100fe2e78018806716dc00c40258ba20062003c0190676438c83e80ba80030004003800d0006015c01f8322800300cc82a801900021bc40264001803201140008ea900ca12c437d8025008612cc03e404d80321bec003800b0cbd011600c800100ca12c437d80250a260172000c0191bda000403284b101ad000600c86f100320194019807b09621bec0128eab000e089c74b82ed001601140008db500861ec43da8ea908923a8c7568525066e1f447a640018032019437d8007044e3a5c0058341009a34cc25881531aea03c402f81b1085200cc0128177031a190c05981971d0608bc000404d80320194019807b09621bec0128007001a046c1138e970016011409681330086034c0268156808b00a40228782809b1114029403380321bc400c806509621bec259800d000e00e4019808f1d2e002c03381df026237b469987b1009a0d9412740679716019a019c01900ca100c75184b10df600942598c23000e0034754807d03b2104c0a88d331aea00cc0de8495119a01d203ec019001a001c01c80650df612c40ef81311bda34cc16f80f70f6213844134065903603e4751800700ca01dc08a4065818e001c030c08b113d009600380e901cd001e006803d004a001c07d8c22804b003401e80071846100c0128ded02c220ac0328d32804b003401e8ea31d5601842928ead0a52000414885231e5200b401285511ae9018600c84b300c2003401e80071846077c0988ded02c234ca030c019000e100c006803d0df612c461180251aea019469981611bda3ca48ab84fb02a6053c2a88ea903b2379c06e40258032001c259800d0272018480c8830800f0064006803d20aa02c40128d33017e01f425980070fb203fc8e540bf801a00f482a80b1004a34cc08584b5091a3a7c755807f1d4502c600c8c8300321bc40a940ad817202fc2208106805717dc009c01915d62e4401581e1172e3a64378800d063a2e6c5298011116a0aa405680c716de04fc058892100460234009898e815b0054034810880572e440158005168100ae00c800d002202b40158b910206263a084c0150212004208fc0031b31046e3788018823304945d9807f021f17ec612406780ce0e7402183570b3a014a084c1092495043615582a91429033e054810d0136033a086cc45188212fc5f5410b99060062084c11b0021041e3e180de820b031c84d925b091d033e0678bec81fb03f40448083187903f662780791da103ee04f8ea501123a8a074c0e9114622d2074c4e301d1)) (q (ReplayFast.packedGroup 6 0x522002c00700022b9c0028ae500321f1404b811f12b20814033806f0d52044402088f303760232003c001012e047c2f78963110608140324005800a030c0078009023e001c04a80c3001e078408f800900d2013400188450186003c004811f000f045c1548006801f000406180090006047c007806b000615e4008850b0be211840018245108900460218060801f010c004811f000a003c0c885f1008606440018194801f045c2d882a908c204fc036863d0d161bb401d805f00f201f424c849b019a0f540b78fcb00e600d401b84a9248d0026004800b8006046c5e98a2a801317c401c400780d201ea002c199000300040048007000a00cc04280130022123c3fa800b0b0615bc2b880c101da012c02e82f2801700142be80590a85002600e91bd010a47c401880018002031c0018d91010a003413380df000e00740098011091e3c041c887f5102600949284007803a031c006848d000e1fb40238031001202940018d910036037a004c01d001a001c3f68047091a00c405280ac800f001401980110002001c15f917e800f003400e848d025a011c0188001000a00cc008857b1a2645fa002c009010a0014005805b000d002e072845c800f0014042805723e2031c00e8007000a021402b91f10026003c00b8dc31bc2380c654805d0015005e002808500ae47c400980010682026c6528dc11bbe1a94131805d1b963e5413781e701d60e3c8428dd31c0214fc704400f800a021400480131c1a381c04e8dff06c602dc016400b9b9a09bc0f38d9b1e2d001e01e833700ee001c71e8ceb1d26098c0654009810a001400880b906c63ce42474005810a007c063800500060e7400987db0012002c04080171c1e003c074401f818e0014001839d010a004c004800b0102036c00b8e0f1c1612fc6d0400b818e0014001839d0002008c042803d066e1a64029807703c23b8a004c0010046000c04280050026031c0058009066e001e0f08698800b021400380df003a007c002801b803600346728410803700443ff848e800b000c06380070026020400e87b1038a1f6c018848d005e00143da801a803f003400380df0002013c45f4007803a004c063801f015a01242248085010200f43d8833700ee001c7738ee10112312200fc0c7000613ea009c01d03bd004600080110046077a008c595010a00340698489018e000c1ce8013003a002c0048699007a07840298337019602840228011040a047a00ec0230001004e04291f1091606ac2a580030b3a000408d83ce802338cc60780991c75003e246802f002e0eba000c00302360002005c39d001200f40298ee31daa02646294005800a007476e8089188900167758c5301263b8a000c085000200440638f2909f60014006837f002600fc00584dd004d002e02a8ebd1d923c2403f8eb4800b13f412c8001003224dc00880c7000a3ca40a9800b010a3f442468f0903c2087c00780d0800b00440008019018e02140a3821f000a0b547654001810a0002009c0c701160042000c37f018e007c010800114fe3c040ea8029001603a400940298022031c045801f00023c0453f81d523e2008400884dd005207440e481ab0c5100a67028e0f00fe37f2000c021003e031c008837f0052123400b8051075e000487180db017a076c05480a702c213747074051803e00a400b802100220dfc00580550a0637d2014c021003e00fc1bf80510016015406380e90051015602a8ec880a3031c00f8009004200fc008837f03a207240c880510052041426e815a80a316ec01080c7014e004401f801f00521374082800b001a064c0a3892900a2122c1d7808700fe30f2028c48f03a604841604029801a02b4013c0df02f61042010c0c71b22007e063801f073a2e2c069802706c60082013c0c7003e00441ce907d17160dfc0d98081091a009c0058505011d009e069848f06c600ba00fc0c700220dfc01384890916050423780d3003e029c00584dd00a247c40148063023216ea028c0fd075d00a6013848b23e206aa00fc01f23e200a466c815d1d9237d46be8d3700a603ba013c0c700ea009c0058071036612340a9802f80a200bc089407180ea009c00580c7014e003401f89290022054c02d91f100ba438404881d3042a16ec0e480711269009e291800d007e00441bf808300b647c402b805d004e00a4048c04b0e8d020e048808080eb00441bf80c70106123c03a80810122051c005809f1886058469e409f8a0200bc0b08c448123023c2808ec9003a3af2047cebb1d8a021c617405181020a6c02883ae80eb016c03a83628107031c246803100b6008403ac0b7017200b2008c361018e004417340139d6a3b2403f8ebc8023023470d8085001a004c00886b30be2288443c895900f23fbc03a40078be2001c01cc11b24c1001e00680070ba63662003c5f1000e17bc4ac4007800e0aa42d48075040a1a0c33e87170d1244e429385d70071001e2f88e188003001c000404d809a040a03ec04d03590106026804080f701349254079809a466203ac04d24d501be026817280db01343d54067809a331a02fc04d02d101761188000807f00fc000405b8472000202cc22d0001015e11b8000808b08a4000403b809a05aa01cc04d05e100c620181b2805f00bc04d8089179500be0178bd0803300640ef402f812634fa014c0290106) (q (ReplayFast.packedGroup 1 0x47c0018043001222d40008b6f0672002a004c00d0bee0012003c00d000a000c003400180020052003c5f10055001600080c30006025c00283b724f6) (ReplayFast.packedGroup 0 0x1a00142f88007001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30585 : (runProg 6 (evenMask 217) (s30585,get4 s30585 0) p30585).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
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
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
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
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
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
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h64 h69 h76 h79 h84 h96 h99 h108 h112 h116 h118 h120
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u54 := (R u118 Z2772 118)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u117 := (R u126 (R u120 (R u118 Z2800 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2809 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2812 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2813 118) 120) 126)
  have good : Claims4 f s30585 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4651 u112 112) u114 114),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z864,(R Z5413 u117 117),Z864,Z864⟩,⟨(R u108 Z1862 108),Z6787,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z3326,(R Z7468 u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4836 u76 76) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5552 u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6911,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3566,(R Z7676 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z421 65),(R Z5004 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1376,(R (R Z5656 u102 102) u112 112),Z1376,Z1376⟩,⟨Z2463,(R Z7051 u116 116),Z2463,Z2463⟩,Z3753⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5287 u86 86),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5827 u114 114),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u120 (R u118 Z2920 118) 120),(R Z7265 u99 99),(R u120 (R u118 Z2920 118) 120),(R u120 (R u118 Z2920 118) 120)⟩,(R (R Z4203 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4739 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z948 84),(R (R Z5436 u96 96) u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6841 u99 99),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3380,(R Z7515 u99 99),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z304 7),(R Z4874 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5593 u96 96),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u108 Z2219 108),Z6937,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3609,(R Z7746 u116 116),Z3609,Z3609⟩⟩,⟨⟨Z473,(R Z5041 u112 112),Z473,Z473⟩,⟨Z1397,(R Z5697 u114 114),Z1397,Z1397⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7080 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3795⟩,⟨⟨Z689,(R Z5320 u112 112),Z689,Z689⟩,⟨(R u65 Z1692 65),(R Z5856 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z3018,(R Z7305 u116 116),Z3018,Z3018⟩,Z4306⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4780 u76 76) u86 86) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5479,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u71 Z2012 71),(R Z6863 u99 99),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3443,(R Z7559 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R Z4924 u86 86) u96 96),(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨Z1282,(R Z5612 u96 96),Z1282,Z1282⟩,⟨Z2313,Z6974,Z2313,Z2313⟩,⟨Z3661,(R Z7785 u116 116),Z3661,Z3661⟩⟩,⟨⟨Z509,(R Z5217 u86 86),Z509,Z509⟩,⟨Z1447,(R (R Z5737 u102 102) u112 112),Z1447,Z1447⟩,⟨(R (R Z2663 u99 99) u116 116),Z7158,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z3839⟩,⟨⟨Z758,(R Z5356 u112 112),Z758,Z758⟩,⟨Z1740,Z6732,Z1740,Z1740⟩,⟨(R u121 Z3057 121),(R Z7404 u99 99),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4430 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4806 u76 76) u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,(R Z5509 u96 96),Z1082,Z1082⟩,⟨(R u57 Z2086 57),Z6889,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3506,(R Z7612 u99 99),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z365 71),(R Z4959 u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1341,(R Z5631 u96 96),Z1341,Z1341⟩,⟨Z2407,Z7011,Z2407,Z2407⟩,⟨Z3708,(R Z7826 u99 99),Z3708,Z3708⟩⟩,⟨⟨Z557,(R (R Z5245 u86 86) u96 96),Z557,Z557⟩,⟨Z1554,(R Z5784 u117 117),Z1554,Z1554⟩,⟨Z2836,Z7203,Z2836,Z2836⟩,(R Z3990 u76 76)⟩,⟨⟨(R (R (R Z808 u79 79) u96 96) u112 112),(R Z5383 u112 112),(R (R (R Z808 u79 79) u96 96) u112 112),(R (R (R Z808 u79 79) u96 96) u112 112)⟩,⟨Z1818,Z6759,Z1818,Z1818⟩,⟨Z3257,Z7439,Z3257,Z3257⟩,Z4510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4659 u112 112) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z904 84),Z5421,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1893,Z6792,Z1893,Z1893⟩,⟨Z3339,(R Z7473 u99 99),Z3339,Z3339⟩⟩,⟨⟨Z247,(R (R Z4842 u76 76) u112 112),Z247,Z247⟩,⟨(R u71 Z1167 71),(R Z5570 u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2164 108),Z6918,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3572,Z7704,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z428 65),Z5016,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,Z5672,Z1384,Z1384⟩,⟨Z2507,(R Z7061 u99 99),Z2507,Z2507⟩,Z3758⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z5293 u86 86) u112 112),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1612,(R Z5833 u117 117),Z1612,Z1612⟩,⟨(R u57 Z2941 57),(R Z7273 u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4227 u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4745 u76 76) u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z998 84),(R Z5441 u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1977,Z6847,Z1977,Z1977⟩,⟨Z3386,Z7528,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z309 7),(R Z4881 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1239 57),(R (R Z5598 u96 96) u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2228,Z6941,Z2228,Z2228⟩,⟨Z3615,Z7760,Z3615,Z3615⟩⟩,⟨⟨Z485,(R Z5053 u117 117),Z485,Z485⟩,⟨Z1404,(R Z5715 u102 102),Z1404,Z1404⟩,⟨Z2623,Z7097,Z2623,Z2623⟩,Z3806⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5338,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1704 65),(R Z5871 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z3029 57),Z7332,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4330⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4785 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1032,Z5487,Z1032,Z1032⟩,⟨(R u71 Z2023 71),(R Z6868 u99 99),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3454,Z7588,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z337 7),Z4937,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5617 u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6979,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3670,(R Z7794 u116 116),Z3670,Z3670⟩⟩,⟨⟨Z519,(R (R Z5228 u86 86) u112 112),Z519,Z519⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5748 u102 102) u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2669,Z7189,Z2669,Z2669⟩,Z3858⟩,⟨⟨Z771,(R Z5365 u102 102),Z771,Z771⟩,⟨(R (R Z1761 u102 102) u114 114),Z6739,(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨Z3071,Z7413,Z3071,Z3071⟩,(R (R Z4443 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4819 u76 76) u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5514 u96 96) u112 112),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2112 121),Z6893,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3530,(R Z7625 u116 116),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z369 71),Z4978,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1352,(R (R Z5636 u96 96) u112 112),Z1352,Z1352⟩,⟨Z2425,(R Z7017 u99 99),Z2425,Z2425⟩,⟨Z3715,(R Z7842 u116 116),Z3715,Z3715⟩⟩,⟨⟨(R Z569 u44 44),(R Z5257 u86 86),(R Z569 u44 44),(R Z569 u44 44)⟩,⟨Z1564,(R Z5797 u112 112),Z1564,Z1564⟩,⟨(R Z2846 u56 56),Z7217,(R Z2846 u56 56),(R Z2846 u56 56)⟩,(R Z4010 u76 76)⟩,⟨⟨(R u1 Z817 1),Z5392,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1824,Z6767,Z1824,Z1824⟩,⟨(R (R Z3261 u125 125) u128 128),Z7445,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩,(R Z4562 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4691 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z938 u20 20),Z5426,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R (R Z1920 u69 69) u102 102) u117 117),Z6808,(R (R (R Z1920 u69 69) u102 102) u117 117),(R (R (R Z1920 u69 69) u102 102) u117 117)⟩,⟨Z3355,(R Z7488 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z270,(R (R Z4857 u76 76) u102 102),Z270,Z270⟩,⟨(R u71 Z1174 71),Z5580,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2189,(R Z6925 u99 99),Z2189,Z2189⟩,⟨Z3586,(R Z7713 u99 99),Z3586,Z3586⟩⟩,⟨⟨Z440,Z5027,Z440,Z440⟩,⟨Z1388,Z5685,Z1388,Z1388⟩,⟨(R u57 Z2522 57),Z7069,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3775⟩,⟨⟨Z657,(R (R Z5298 u86 86) u114 114),Z657,Z657⟩,⟨Z1623,(R (R Z5842 u112 112) u114 114),Z1623,Z1623⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7281 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4258⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4750 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1004 84),(R Z5456 u102 102),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1987 7),Z6853,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3422,Z7541,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4885 u76 76) u112 112) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1268 121),(R (R (R Z5602 u96 96) u102 102) u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u108 Z2276 108),(R Z6952 u99 99),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3641,(R Z7769 u99 99),Z3641,Z3641⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z5204 u86 86) u117 117),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1413,(R (R Z5725 u102 102) u112 112),Z1413,Z1413⟩,⟨Z2633,(R Z7130 u99 99),Z2633,Z2633⟩,Z3821⟩,⟨⟨(R u7 Z713 7),(R Z5343 u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1723,Z6717,Z1723,Z1723⟩,⟨(R u57 Z3033 57),Z7338,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4362⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4792 u76 76) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1060,(R Z5492 u112 112),Z1060,Z1060⟩,⟨Z2041,(R Z6876 u116 116),Z2041,Z2041⟩,⟨Z3471,Z7592,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z341 7),Z4944,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1317,(R (R Z5621 u96 96) u117 117),Z1317,Z1317⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6990 u116 116),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3677,Z7809,Z3677,Z3677⟩⟩,⟨⟨(R Z543 u76 76),(R (R (R Z5236 u86 86) u96 96) u102 102),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1487,(R Z5761 u112 112),Z1487,Z1487⟩,⟨(R (R Z2689 u20 20) u56 56),Z7193,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z3866⟩,⟨⟨Z777,(R Z5372 u102 102),Z777,Z777⟩,⟨Z1771,(R Z6746 u116 116),Z1771,Z1771⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7425,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,(R Z4451 u96 96)⟩⟩,⟨⟨⟨Z163,(R (R (R Z4827 u76 76) u96 96) u102 102),Z163,Z163⟩,⟨(R u7 Z1137 7),(R Z5520 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2121 121),Z6898,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3545,Z7646,Z3545,Z3545⟩⟩,⟨⟨(R u1 Z389 1),(R Z4982 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1363,(R (R Z5641 u96 96) u114 114),Z1363,Z1363⟩,⟨Z2441,(R Z7025 u116 116),Z2441,Z2441⟩,Z3722⟩,⟨⟨Z615,(R (R Z5270 u86 86) u112 112),Z615,Z615⟩,⟨Z1577,(R Z5805 u114 114),Z1577,Z1577⟩,⟨(R u120 Z2858 120),Z7249,(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R (R Z4022 u76 76) u112 112)⟩,⟨⟨(R u65 Z845 65),(R (R Z5399 u112 112) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1831,Z6779,Z1831,Z1831⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z7451 u116 116),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩,(R Z4575 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4734 u76 76) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z943,(R (R Z5432 u96 96) u102 102),Z943,Z943⟩,⟨Z1925,Z6818,Z1925,Z1925⟩,⟨Z3373,Z7506,Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z296 u69 69) u86 86) u102 102),(R Z4866 u76 76),(R (R (R Z296 u69 69) u86 86) u102 102),(R (R (R Z296 u69 69) u86 86) u102 102)⟩,⟨Z1184,(R Z5589 u96 96),Z1184,Z1184⟩,⟨(R Z2212 u44 44),Z6932,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3594,Z7738,Z3594,Z3594⟩⟩,⟨⟨Z459,(R (R Z5036 u112 112) u114 114),Z459,Z459⟩,⟨Z1392,(R (R Z5689 u112 112) u117 117),Z1392,Z1392⟩,⟨Z2576,(R Z7075 u99 99),Z2576,Z2576⟩,Z3782⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5308 u86 86) u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),(R (R Z5848 u112 112) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2961 121),Z7295,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4274⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4776 u76 76) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1013 84),Z5471,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1995 7),Z6857,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3428,(R Z7547 u99 99),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z322 71),(R Z4896 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1276 121),(R Z5608 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u112 112),Z6965,(R (R u108 (R Z2293 u76 76) 108) u112 112),(R (R u108 (R Z2293 u76 76) 108) u112 112)⟩,⟨Z3647,Z7775,Z3647,Z3647⟩⟩,⟨⟨Z493,(R (R Z5211 u86 86) u102 102),Z493,Z493⟩,⟨Z1424,(R (R (R Z5732 u102 102) u112 112) u114 114),Z1424,Z1424⟩,⟨Z2657,Z7146,Z2657,Z2657⟩,Z3830⟩,⟨⟨(R u7 Z720 7),(R Z5347 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1731,(R Z6724 u99 99),Z1731,Z1731⟩,⟨(R u121 Z3047 121),(R Z7368 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4399 u114 114)⟩⟩,⟨⟨⟨Z87,(R Z4799 u76 76),Z87,Z87⟩,⟨(R (R (R Z1074 u69 69) u86 86) u117 117),Z5501,(R (R (R Z1074 u69 69) u86 86) u117 117),(R (R (R Z1074 u69 69) u86 86) u117 117)⟩,⟨(R u120 Z2062 120),Z6885,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3500,Z7602,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z361 71),(R Z4948 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z5626 u96 96) u114 114),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R Z2347 u125 125),(R Z7007 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3691,(R (R Z7821 u99 99) u116 116),Z3691,Z3691⟩⟩,⟨⟨Z549,(R (R (R Z5240 u86 86) u96 96) u112 112),Z549,Z549⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5772 u112 112),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7197,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z3895 u76 76)⟩,⟨⟨Z783,Z5377,Z783,Z783⟩,⟨Z1788,Z6755,Z1788,Z1788⟩,⟨(R u64 Z3221 64),Z7431,(R u64 Z3221 64),(R u64 Z3221 64)⟩,Z4478⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R (R Z4831 u76 76) u96 96) u112 112),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u7 Z1145 7),(R (R Z5535 u102 102) u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),Z6903,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3550,Z7661,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4987 u96 96) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1370,(R Z5646 u96 96),Z1370,Z1370⟩,⟨(R (R Z2451 u79 79) u112 112),Z7040,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,Z3738⟩,⟨⟨Z631,(R (R Z5279 u86 86) u114 114),Z631,Z631⟩,⟨Z1594,(R (R Z5819 u112 112) u117 117),Z1594,Z1594⟩,⟨(R Z2877 u117 117),(R Z7255 u116 116),(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R Z4046 u76 76)⟩,⟨⟨(R u65 Z853 65),(R Z5407 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1844 u44 44),Z6783,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z3317,Z7462,Z3317,Z3317⟩,Z4614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4654 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z871,(R Z5414 u117 117),Z871,Z871⟩,⟨(R (R Z1867 u99 99) u116 116),Z6788,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨Z3331,(R Z7469 u99 99),Z3331,Z3331⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4837 u76 76) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1161 71),Z5558,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6912,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3568,Z7692,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z422 65),(R Z5010 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1378,(R Z5661 u102 102),Z1378,Z1378⟩,⟨(R u64 Z2464 64),Z7054,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3754⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z5288 u86 86) u117 117),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5828 u117 117),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z7266,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩,(R Z4207 u86 86)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4741 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z952 84),(R (R Z5437 u96 96) u114 114),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6843,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3382,(R Z7520 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z305 7),(R Z4875 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R (R Z5594 u96 96) u117 117),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u108 Z2221 108),Z6938,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3610,(R Z7749 u99 99),Z3610,Z3610⟩⟩,⟨⟨Z476,(R Z5045 u114 114),Z476,Z476⟩,⟨Z1398,Z5701,Z1398,Z1398⟩,⟨Z2613,Z7081,Z2613,Z2613⟩,Z3799⟩,⟨⟨(R Z700 u110 110),Z5325,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1694 65),(R (R Z5858 u114 114) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z3020 57),Z7308,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4310⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4782 u76 76) u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5480,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u71 Z2013 71),(R Z6864 u99 99),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3445,Z7568,Z3445,Z3445⟩⟩,⟨⟨Z334,(R Z4927 u86 86),Z334,Z334⟩,⟨Z1288,(R (R Z5613 u96 96) u117 117),Z1288,Z1288⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6975 u99 99),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3663,Z7786,Z3663,Z3663⟩⟩,⟨⟨Z514,(R Z5220 u86 86),Z514,Z514⟩,⟨Z1461,(R (R Z5741 u102 102) u114 114),Z1461,Z1461⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z7161 u116 116),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z3840⟩,⟨⟨Z759,(R Z5359 u117 117),Z759,Z759⟩,⟨Z1753,Z6733,Z1753,Z1753⟩,⟨(R u121 Z3058 121),Z7406,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4434 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4811 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,(R (R Z5510 u96 96) u102 102),Z1088,Z1088⟩,⟨(R u57 Z2089 57),Z6890,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3517,(R Z7613 u99 99),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z366 71),Z4964,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1346,(R (R (R Z5632 u96 96) u112 112) u114 114),Z1346,Z1346⟩,⟨Z2413,(R Z7014 u116 116),Z2413,Z2413⟩,⟨Z3710,(R (R Z7830 u99 99) u116 116),Z3710,Z3710⟩⟩,⟨⟨Z558,(R (R Z5246 u86 86) u96 96),Z558,Z558⟩,⟨Z1557,Z5788,Z1557,Z1557⟩,⟨Z2837,Z7204,Z2837,Z2837⟩,(R Z3994 u76 76)⟩,⟨⟨(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R Z5386 u117 117),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1819,Z6761,Z1819,Z1819⟩,⟨(R (R Z3258 u125 125) u128 128),Z7441,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩,(R (R Z4531 u102 102) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4666 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z915 u86 86) u114 114),Z5422,(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,⟨Z1897,Z6794,Z1897,Z1897⟩,⟨Z3351,(R Z7477 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z267,(R Z4847 u76 76),Z267,Z267⟩,⟨(R u71 Z1169 71),(R Z5571 u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2166 108),Z6919,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3574,(R Z7705 u99 99),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z430 65),Z5019,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1385,(R Z5673 u112 112),Z1385,Z1385⟩,⟨(R u57 Z2509 57),(R Z7066 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3760⟩,⟨⟨Z652,(R (R (R Z5294 u86 86) u112 112) u117 117),Z652,Z652⟩,⟨Z1614,(R (R Z5838 u112 112) u114 114),Z1614,Z1614⟩,⟨(R u57 Z2945 57),(R Z7275 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4239 u86 86) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4746 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z999 84),(R Z5442 u96 96),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1981 7),Z6848,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3388,(R Z7529 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z310 7),(R Z4882 u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u57 Z1242 57),(R (R Z5599 u96 96) u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2241 u99 99),Z6943,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3620,(R Z7761 u116 116),Z3620,Z3620⟩⟩,⟨⟨Z486,Z5056,Z486,Z486⟩,⟨Z1406,(R (R Z5718 u102 102) u112 112),Z1406,Z1406⟩,⟨Z2625,Z7107,Z2625,Z2625⟩,Z3808⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5340 u96 96),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1706 u99 99),Z6713,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u57 Z3030 57),Z7335,(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4334⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4786 u76 76) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1044,(R (R Z5488 u112 112) u114 114),Z1044,Z1044⟩,⟨(R Z2024 u99 99),Z6869,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z3456,Z7589,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z338 7),(R Z4939 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5618 u96 96) u112 112),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2334,(R Z6980 u116 116),Z2334,Z2334⟩,⟨Z3671,(R Z7798 u99 99),Z3671,Z3671⟩⟩,⟨⟨Z535,(R Z5233 u86 86),Z535,Z535⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5749 u102 102) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2674,Z7190,Z2674,Z2674⟩,Z3859⟩,⟨⟨Z773,(R (R Z5366 u102 102) u112 112),Z773,Z773⟩,⟨(R Z1762 u114 114),(R Z6741 u99 99),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u64 Z3089 64),(R Z7416 u99 99),(R u64 Z3089 64),(R u64 Z3089 64)⟩,(R (R Z4446 u96 96) u114 114)⟩⟩,⟨⟨⟨Z141,(R Z4824 u76 76),Z141,Z141⟩,⟨Z1129,(R (R Z5515 u96 96) u114 114),Z1129,Z1129⟩,⟨(R u121 Z2115 121),(R Z6894 u99 99),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3531,Z7626,Z3531,Z3531⟩⟩,⟨⟨(R u71 Z370 71),(R Z4979 u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1358,(R (R Z5637 u96 96) u112 112),Z1358,Z1358⟩,⟨Z2426,(R (R Z7020 u99 99) u116 116),Z2426,Z2426⟩,⟨Z3716,(R Z7846 u116 116),Z3716,Z3716⟩⟩,⟨⟨(R Z570 u44 44),(R (R (R Z5261 u86 86) u102 102) u112 112),(R Z570 u44 44),(R Z570 u44 44)⟩,⟨Z1566,(R (R Z5798 u112 112) u117 117),Z1566,Z1566⟩,⟨(R Z2850 u56 56),Z7224,(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z4014 u76 76)⟩,⟨⟨(R u1 Z823 1),Z5395,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1825,(R Z6772 u99 99),Z1825,Z1825⟩,⟨(R Z3263 u125 125),(R Z7446 u99 99),(R Z3263 u125 125),(R Z3263 u125 125)⟩,(R Z4563 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4706,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z940 u20 20),Z5429,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R Z1921 u69 69) u102 102) u117 117),(R Z6811 u99 99),(R (R (R Z1921 u69 69) u102 102) u117 117),(R (R (R Z1921 u69 69) u102 102) u117 117)⟩,⟨Z3357,Z7491,Z3357,Z3357⟩⟩,⟨⟨Z271,(R (R Z4861 u76 76) u112 112),Z271,Z271⟩,⟨(R u71 Z1175 71),Z5586,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2200,Z6926,Z2200,Z2200⟩,⟨Z3589,(R (R Z7716 u99 99) u116 116),Z3589,Z3589⟩⟩,⟨⟨Z452,(R Z5029 u112 112),Z452,Z452⟩,⟨Z1389,Z5686,Z1389,Z1389⟩,⟨(R u121 Z2547 121),Z7072,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3776⟩,⟨⟨Z663,(R (R Z5301 u86 86) u114 114),Z663,Z663⟩,⟨(R u64 Z1626 64),(R (R Z5843 u112 112) u117 117),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u121 Z2955 121),(R Z7285 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4262 u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4768 u76 76) u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1007 84),(R (R Z5457 u102 102) u112 112),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1990 7),(R Z6854 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3424,Z7543,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4887 u76 76) u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1270 121),(R (R Z5603 u96 96) u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2282 108),Z6953,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3642,Z7771,Z3642,Z3642⟩⟩,⟨⟨(R Z490 u76 76),(R Z5207 u86 86),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1415 u20 20),(R Z5727 u102 102),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2634,Z7132,Z2634,Z2634⟩,Z3823⟩,⟨⟨(R u7 Z714 7),(R Z5344 u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1724,Z6719,Z1724,Z1724⟩,⟨(R u57 Z3034 57),(R Z7341 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4366⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4793 u76 76) u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1070 u69 69) u86 86),(R Z5493 u112 112),(R (R Z1070 u69 69) u86 86),(R (R Z1070 u69 69) u86 86)⟩,⟨Z2052,(R Z6881 u116 116),Z2052,Z2052⟩,⟨Z3472,Z7594,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z342 7),(R Z4945 u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1322,(R Z5623 u96 96),Z1322,Z1322⟩,⟨(R (R Z2344 u110 110) u125 125),Z6996,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3679,(R Z7810 u116 116),Z3679,Z3679⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R Z5237 u86 86) u96 96),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1490,Z5766,Z1490,Z1490⟩,⟨(R Z2690 u20 20),Z7194,(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z3868⟩,⟨⟨Z779,Z5374,Z779,Z779⟩,⟨Z1773,Z6749,Z1773,Z1773⟩,⟨Z3211,(R Z7427 u99 99),Z3211,Z3211⟩,(R Z4461 u96 96)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4828 u76 76) u96 96),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1139 7),(R Z5525 u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2123 121),(R Z6899 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3546,Z7654,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4984 u96 96) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1364,(R (R Z5642 u96 96) u114 114),Z1364,Z1364⟩,⟨Z2444,Z7026,Z2444,Z2444⟩,Z3733⟩,⟨⟨Z620,(R Z5275 u86 86),Z620,Z620⟩,⟨Z1578,(R Z5806 u114 114),Z1578,Z1578⟩,⟨(R u120 Z2859 120),(R Z7250 u99 99),(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R (R Z4026 u76 76) u114 114)⟩,⟨⟨(R u65 Z847 65),(R Z5401 u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1834,Z6780,Z1834,Z1834⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7458,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩,Z4586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4735 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z944 84),(R Z5433 u96 96),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1928,Z6823,Z1928,Z1928⟩,⟨Z3375,Z7507,Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z297 u69 69) u86 86) u102 102),(R Z4867 u76 76),(R (R (R Z297 u69 69) u86 86) u102 102),(R (R (R Z297 u69 69) u86 86) u102 102)⟩,⟨(R Z1203 u20 20),(R Z5590 u96 96),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2213 u44 44),Z6933,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3595,Z7740,Z3595,Z3595⟩⟩,⟨⟨Z461,(R Z5037 u112 112),Z461,Z461⟩,⟨Z1393,(R Z5691 u112 112),Z1393,Z1393⟩,⟨(R (R Z2581 u54 54) u58 58),Z7076,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3783⟩,⟨⟨Z679,(R (R Z5309 u86 86) u117 117),Z679,Z679⟩,⟨(R u1 Z1666 1),(R (R Z5849 u112 112) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2962 121),Z7299,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4278⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4777 u76 76) u86 86) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5472,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1996 7),Z6858,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3430,(R Z7549 u99 99),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4899 u76 76) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1277 121),(R Z5609 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u112 112),(R Z6969 u116 116),(R (R u108 (R Z2294 u76 76) 108) u112 112),(R (R u108 (R Z2294 u76 76) 108) u112 112)⟩,⟨Z3649,(R Z7777 u99 99),Z3649,Z3649⟩⟩,⟨⟨Z499,(R Z5213 u86 86),Z499,Z499⟩,⟨(R u84 Z1429 84),(R (R Z5733 u102 102) u112 112),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2660 u99 99) u116 116),Z7147,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z3833⟩,⟨⟨(R u7 Z722 7),(R (R Z5348 u96 96) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1734,Z6725,Z1734,Z1734⟩,⟨(R u121 Z3048 121),(R (R Z7381 u99 99) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4422 u96 96)⟩⟩,⟨⟨⟨Z88,(R (R Z4800 u76 76) u96 96),Z88,Z88⟩,⟨(R (R Z1075 u69 69) u117 117),Z5502,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u120 Z2075 120),Z6886,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3501,(R Z7603 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z362 71),Z4952,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1338 u122 122),(R Z5627 u96 96),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2401,Z7008,Z2401,Z2401⟩,⟨Z3692,(R Z7822 u99 99),Z3692,Z3692⟩⟩,⟨⟨Z551,(R (R (R Z5241 u86 86) u96 96) u114 114),Z551,Z551⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5773 u112 112),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7199,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z3947 u112 112)⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),(R Z5378 u117 117),(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨Z1789,Z6756,Z1789,Z1789⟩,⟨Z3231,(R Z7432 u116 116),Z3231,Z3231⟩,(R Z4486 u112 112)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R (R Z4832 u76 76) u96 96) u114 114),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u7 Z1146 7),(R Z5540 u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2131,Z6905,Z2131,Z2131⟩,⟨Z3551,Z7666,Z3551,Z3551⟩⟩,⟨⟨(R u1 Z402 1),(R Z4989 u96 96),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1372,(R (R Z5648 u96 96) u117 117),Z1372,Z1372⟩,⟨(R (R Z2452 u79 79) u112 112),Z7043,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,Z3739⟩,⟨⟨Z632,(R Z5283 u86 86),Z632,Z632⟩,⟨Z1597,(R Z5821 u112 112),Z1597,Z1597⟩,⟨(R u120 (R u118 Z2907 118) 120),Z7262,(R u120 (R u118 Z2907 118) 120),(R u120 (R u118 Z2907 118) 120)⟩,Z4058⟩,⟨⟨(R u65 Z854 65),(R Z5408 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u108 Z1855 108),Z6784,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z3318,Z7463,Z3318,Z3318⟩,Z4618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4655 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z882,Z5419,Z882,Z882⟩,⟨Z1871,Z6790,Z1871,Z1871⟩,⟨Z3333,(R Z7471 u99 99),Z3333,Z3333⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4838 u76 76) u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5566 u112 112) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6915 u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3569,Z7702,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z424 65),(R Z5014 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1379,(R Z5665 u112 112),Z1379,Z1379⟩,⟨(R u64 Z2474 64),Z7055,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3756⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z5290 u86 86),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R Z1605 u79 79),Z5830,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R u57 Z2939 57),Z7267,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4211 u86 86) u102 102)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4742 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z969,(R Z5438 u96 96),Z969,Z969⟩,⟨(R (R Z1949 u46 46) u54 54),Z6845,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3384,(R Z7524 u99 99),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4876 u76 76) u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z5596 u96 96),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u108 Z2222 108),(R Z6939 u99 99),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3611,(R (R Z7752 u99 99) u116 116),Z3611,Z3611⟩⟩,⟨⟨Z483,Z5049,Z483,Z483⟩,⟨Z1400,(R Z5703 u117 117),Z1400,Z1400⟩,⟨Z2619,Z7083,Z2619,Z2619⟩,Z3801⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5327 u96 96),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u65 Z1695 65),(R (R Z5859 u114 114) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z3021 57),Z7310,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4318 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4783 u76 76) u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,(R Z5481 u112 112),Z1023,Z1023⟩,⟨(R u71 Z2018 71),(R Z6866 u99 99),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3446,Z7578,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4930 u86 86) u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1302,(R Z5615 u96 96),Z1302,Z1302⟩,⟨(R (R Z2318 u46 46) u61 61),Z6976,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3665,(R Z7789 u116 116),Z3665,Z3665⟩⟩,⟨⟨Z515,(R Z5221 u86 86),Z515,Z515⟩,⟨Z1464,(R Z5745 u102 102),Z1464,Z1464⟩,⟨(R Z2665 u99 99),(R Z7165 u116 116),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3841⟩,⟨⟨Z769,Z5361,Z769,Z769⟩,⟨(R (R Z1759 u102 102) u114 114),Z6735,(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨(R u121 Z3059 121),(R Z7409 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4441 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4812 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5511 u96 96),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u57 Z2095 57),Z6891,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3519,(R Z7621 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z367 71),Z4965,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1347,(R (R Z5633 u96 96) u112 112),Z1347,Z1347⟩,⟨Z2420,Z7015,Z2420,Z2420⟩,⟨Z3712,(R Z7831 u99 99),Z3712,Z3712⟩⟩,⟨⟨Z560,(R (R Z5251 u86 86) u112 112),Z560,Z560⟩,⟨Z1560,(R Z5789 u112 112),Z1560,Z1560⟩,⟨Z2838,Z7205,Z2838,Z2838⟩,(R (R Z3998 u76 76) u96 96)⟩,⟨⟨Z811,Z5388,Z811,Z811⟩,⟨Z1821,(R Z6762 u116 116),Z1821,Z1821⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7442 u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩,(R (R Z4539 u102 102) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4670 u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z917,(R Z5424 u112 112),Z917,Z917⟩,⟨Z1908,Z6795,Z1908,Z1908⟩,⟨Z3352,(R Z7481 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z268,(R Z4848 u76 76),Z268,Z268⟩,⟨(R u71 Z1171 71),(R Z5576 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2177 108),Z6920,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3579,Z7707,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z431 65),Z5021,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1386,Z5679,Z1386,Z1386⟩,⟨(R u57 Z2512 57),Z7067,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3762⟩,⟨⟨Z653,(R (R Z5296 u86 86) u112 112),Z653,Z653⟩,⟨(R u64 Z1615 64),(R (R (R Z5839 u112 112) u114 114) u117 117),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u57 Z2946 57),(R (R Z7276 u99 99) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4251 u86 86)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4747 u76 76) u117 117),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z1001 84),(R Z5447 u112 112),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1984 7),(R Z6849 u99 99),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3390,(R Z7537 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4883 u76 76) u112 112) u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1248 57),(R (R Z5600 u96 96) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2270 108),(R Z6944 u116 116),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3633,Z7762,Z3633,Z3633⟩⟩,⟨⟨(R Z487 u76 76),(R Z5198 u86 86),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1407,(R Z5723 u102 102),Z1407,Z1407⟩,⟨Z2629,Z7112,Z2629,Z2629⟩,Z3809⟩,⟨⟨(R u7 Z707 7),(R (R Z5341 u96 96) u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1712,Z6715,Z1712,Z1712⟩,⟨(R u57 Z3031 57),(R Z7336 u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4342 u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4787 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1046,(R Z5489 u112 112),Z1046,Z1046⟩,⟨Z2030,(R Z6872 u116 116),Z2030,Z2030⟩,⟨Z3458,(R Z7590 u99 99),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z339 7),Z4940,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5619 u96 96) u114 114),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2336,Z6981,Z2336,Z2336⟩,⟨Z3674,(R (R Z7801 u99 99) u116 116),Z3674,Z3674⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z5234 u86 86),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1484,(R Z5754 u112 112),Z1484,Z1484⟩,⟨Z2680,Z7191,Z2680,Z2680⟩,Z3861⟩,⟨⟨Z774,(R (R Z5369 u102 102) u117 117),Z774,Z774⟩,⟨(R (R Z1763 u102 102) u114 114),Z6743,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R (R Z3095 u44 44) u58 58),Z7418,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩,(R (R Z4447 u96 96) u114 114)⟩⟩,⟨⟨⟨Z156,(R Z4825 u76 76),Z156,Z156⟩,⟨(R u7 Z1132 7),(R Z5516 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),Z6895,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3533,Z7637,Z3533,Z3533⟩⟩,⟨⟨Z386,(R (R Z4980 u96 96) u102 102),Z386,Z386⟩,⟨Z1359,(R (R Z5638 u96 96) u114 114),Z1359,Z1359⟩,⟨Z2427,Z7022,Z2427,Z2427⟩,⟨Z3718,(R Z7848 u116 116),Z3718,Z3718⟩⟩,⟨⟨Z599,(R (R Z5266 u86 86) u102 102),Z599,Z599⟩,⟨Z1574,(R Z5800 u112 112),Z1574,Z1574⟩,⟨(R u120 Z2856 120),Z7227,(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R Z4018 u76 76)⟩,⟨⟨(R u65 Z840 65),(R (R Z5397 u112 112) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1828,Z6774,Z1828,Z1828⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7448,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩,(R Z4567 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4715 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z941 u20 20),Z5430,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),(R Z6816 u116 116),(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,⟨Z3359,(R Z7499 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R (R Z294 u69 69) u86 86),(R (R Z4862 u76 76) u114 114),(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,⟨Z1177,(R (R Z5587 u96 96) u102 102),Z1177,Z1177⟩,⟨Z2207,(R Z6930 u116 116),Z2207,Z2207⟩,⟨Z3591,(R Z7725 u116 116),Z3591,Z3591⟩⟩,⟨⟨Z453,Z5031,Z453,Z453⟩,⟨Z1390,(R (R Z5687 u112 112) u114 114),Z1390,Z1390⟩,⟨(R u121 Z2548 121),Z7073,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3778⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5305 u86 86),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1627 u30 30),(R Z5845 u112 112),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u121 Z2956 121),Z7293,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4263 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4771 u76 76) u86 86) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1008 84),(R Z5462 u102 102),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1992 7),Z6855,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3425,(R Z7544 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4888 u76 76) u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1271 121),(R (R Z5606 u96 96) u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R u108 (R Z2290 u76 76) 108) u112 112),(R Z6957 u116 116),(R (R u108 (R Z2290 u76 76) 108) u112 112),(R (R u108 (R Z2290 u76 76) 108) u112 112)⟩,⟨Z3644,Z7773,Z3644,Z3644⟩⟩,⟨⟨Z491,(R Z5208 u86 86),Z491,Z491⟩,⟨(R Z1419 u20 20),(R Z5730 u102 102),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨Z2635,(R Z7135 u116 116),Z2635,Z2635⟩,Z3824⟩,⟨⟨(R u7 Z716 7),(R (R Z5345 u96 96) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1726,Z6720,Z1726,Z1726⟩,⟨(R u121 Z3045 121),Z7357,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4370 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4794 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1072 u69 69) u86 86) u117 117),(R Z5497 u114 114),(R (R (R Z1072 u69 69) u86 86) u117 117),(R (R (R Z1072 u69 69) u86 86) u117 117)⟩,⟨(R Z2053 u56 56),(R Z6883 u116 116),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3475,(R Z7595 u116 116),Z3475,Z3475⟩⟩,⟨⟨(R u7 Z343 7),(R Z4946 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1328,(R Z5624 u96 96),Z1328,Z1328⟩,⟨(R (R Z2345 u110 110) u125 125),Z6998,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3689,(R Z7815 u116 116),Z3689,Z3689⟩⟩,⟨⟨Z547,(R (R Z5238 u86 86) u96 96),Z547,Z547⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5768 u112 112) u114 114),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2691 u20 20) u56 56),(R Z7195 u99 99),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,Z3875⟩,⟨⟨Z780,(R Z5375 u112 112),Z780,Z780⟩,⟨Z1782,Z6751,Z1782,Z1782⟩,⟨(R u64 Z3219 64),Z7428,(R u64 Z3219 64),(R u64 Z3219 64)⟩,(R Z4462 u96 96)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4829 u76 76) u96 96),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u7 Z1141 7),Z5530,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2125 121),Z6900,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3547,Z7657,Z3547,Z3547⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4985 u96 96) u114 114),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1365,(R (R Z5643 u96 96) u117 117),Z1365,Z1365⟩,⟨(R (R Z2449 u79 79) u112 112),(R Z7029 u116 116),(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,Z3735⟩,⟨⟨Z621,(R Z5277 u86 86),Z621,Z621⟩,⟨Z1579,(R (R Z5817 u112 112) u114 114),Z1579,Z1579⟩,⟨(R u120 Z2860 120),Z7252,(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R Z4030 u76 76)⟩,⟨⟨(R u65 Z849 65),(R Z5402 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1837,Z6781,Z1837,Z1837⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7459 u116 116),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩,(R Z4594 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4736 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z945 84),(R Z5434 u96 96),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1931,Z6839,Z1931,Z1931⟩,⟨Z3376,Z7509,Z3376,Z3376⟩⟩,⟨⟨(R (R (R Z298 u69 69) u86 86) u102 102),(R Z4868 u76 76),(R (R (R Z298 u69 69) u86 86) u102 102),(R (R (R Z298 u69 69) u86 86) u102 102)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5591 u96 96) u112 112),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z2214 u44 44),Z6934,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3596,(R Z7741 u99 99),Z3596,Z3596⟩⟩,⟨⟨Z462,(R (R Z5038 u112 112) u117 117),Z462,Z462⟩,⟨Z1394,(R Z5692 u112 112),Z1394,Z1394⟩,⟨(R (R Z2582 u54 54) u58 58),Z7077,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3787⟩,⟨⟨Z680,(R Z5314 u96 96),Z680,Z680⟩,⟨(R u1 Z1668 1),(R Z5852 u112 112),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2963 121),(R Z7300 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4286 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4778 u76 76) u86 86) u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5474 u112 112),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1997 7),Z6860,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3433,(R (R Z7550 u99 99) u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4900 u76 76) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1279 121),(R (R Z5610 u96 96) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2295,Z6972,Z2295,Z2295⟩,⟨Z3651,(R Z7779 u99 99),Z3651,Z3651⟩⟩,⟨⟨Z500,(R Z5214 u86 86),Z500,Z500⟩,⟨(R u84 Z1435 84),(R (R (R Z5734 u102 102) u112 112) u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2661 u116 116),(R Z7153 u99 99),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3835⟩,⟨⟨(R u7 Z723 7),(R Z5350 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1735,Z6726,Z1735,Z1735⟩,⟨(R u121 Z3055 121),Z7398,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4423 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4802 u76 76) u102 102),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,(R Z5504 u117 117),Z1077,Z1077⟩,⟨(R (R Z2078 u102 102) u112 112),Z6887,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨Z3503,Z7604,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z363 71),(R Z4953 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5628 u96 96) u117 117),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2402,(R Z7009 u99 99),Z2402,Z2402⟩,⟨Z3696,(R Z7824 u99 99),Z3696,Z3696⟩⟩,⟨⟨Z552,(R (R Z5242 u86 86) u96 96),Z552,Z552⟩,⟨(R Z1499 u125 125),(R Z5777 u114 114),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7200 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z3974 u76 76)⟩,⟨⟨(R (R (R Z806 u76 76) u79 79) u112 112),Z5380,(R (R (R Z806 u76 76) u79 79) u112 112),(R (R (R Z806 u76 76) u79 79) u112 112)⟩,⟨Z1790,(R Z6757 u99 99),Z1790,Z1790⟩,⟨Z3254,Z7435,Z3254,Z3254⟩,(R Z4491 u114 114)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4833 u76 76) u96 96),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u7 Z1148 7),(R Z5544 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2136,Z6906,Z2136,Z2136⟩,⟨Z3563,Z7673,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z415 65),(R Z4990 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1373,(R (R Z5649 u96 96) u117 117),Z1373,Z1373⟩,⟨(R Z2453 u79 79),(R Z7046 u99 99),(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3741⟩,⟨⟨Z635,(R Z5284 u86 86),Z635,Z635⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5822 u112 112),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u120 (R u118 Z2908 118) 120),(R Z7263 u116 116),(R u120 (R u118 Z2908 118) 120),(R u120 (R u118 Z2908 118) 120)⟩,Z4082⟩,⟨⟨(R u65 Z856 65),Z5410,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1857,Z6785,Z1857,Z1857⟩,⟨Z3319,Z7465,Z3319,Z3319⟩,Z4619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4658 u112 112) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z892 84),(R Z5420 u102 102),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1879,(R Z6791 u116 116),Z1879,Z1879⟩,⟨Z3337,(R (R Z7472 u99 99) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4841 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5567 u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6917,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3570,(R Z7703 u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z427 65),(R Z5015 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1381,Z5670,Z1381,Z1381⟩,⟨(R (R Z2476 u44 44) u46 46),Z7060,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,Z3757⟩,⟨⟨(R Z650 u69 69),(R (R (R Z5292 u86 86) u112 112) u114 114),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1611,Z5831,Z1611,Z1611⟩,⟨(R u57 Z2940 57),(R Z7270 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4215 u86 86)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4744 u76 76) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z997 84),(R (R Z5439 u96 96) u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6846 u116 116),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3385,Z7525,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z308 7),(R Z4878 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1235,(R Z5597 u96 96),Z1235,Z1235⟩,⟨(R u108 Z2225 108),Z6940,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3613,(R Z7753 u99 99),Z3613,Z3613⟩⟩,⟨⟨Z484,(R Z5052 u117 117),Z484,Z484⟩,⟨Z1401,(R (R Z5710 u102 102) u112 112),Z1401,Z1401⟩,⟨Z2620,Z7084,Z2620,Z2620⟩,Z3805⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5333 u112 112),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u65 Z1703 65),(R Z5864 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z3022 57),Z7322,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4784 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1030,Z5483,Z1030,Z1030⟩,⟨(R u71 Z2019 71),(R (R Z6867 u99 99) u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3451,(R Z7586 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z336 7),(R Z4935 u86 86),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5616 u96 96),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6977,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3666,Z7790,Z3666,Z3666⟩⟩,⟨⟨Z518,(R (R Z5222 u86 86) u96 96),Z518,Z518⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5746 u102 102),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2668,(R Z7170 u116 116),Z2668,Z2668⟩,Z3854⟩,⟨⟨Z770,Z5362,Z770,Z770⟩,⟨(R Z1760 u102 102),Z6738,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u121 Z3060 121),Z7411,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R Z4442 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4813 u76 76) u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5512 u96 96),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u57 Z2099 57),Z6892,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3527,Z7622,Z3527,Z3527⟩⟩,⟨⟨(R u71 Z368 71),(R Z4966 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1349,(R (R (R Z5634 u96 96) u112 112) u117 117),Z1349,Z1349⟩,⟨Z2423,(R Z7016 u99 99),Z2423,Z2423⟩,⟨Z3713,(R (R Z7832 u99 99) u116 116),Z3713,Z3713⟩⟩,⟨⟨Z563,(R Z5256 u86 86),Z563,Z563⟩,⟨Z1563,(R (R Z5796 u112 112) u114 114),Z1563,Z1563⟩,⟨Z2843,Z7212,Z2843,Z2843⟩,(R Z4002 u76 76)⟩,⟨⟨(R u1 Z814 1),(R Z5390 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1822,Z6764,Z1822,Z1822⟩,⟨(R (R Z3260 u125 125) u128 128),Z7444,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩,Z4558⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4679 u114 114) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z935,(R Z5425 u114 114),Z935,Z935⟩,⟨(R (R Z1919 u69 69) u102 102),Z6803,(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,⟨Z3353,(R Z7486 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z269,(R (R (R Z4852 u76 76) u102 102) u112 112),Z269,Z269⟩,⟨(R u71 Z1172 71),Z5579,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6924,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3585,(R Z7710 u116 116),Z3585,Z3585⟩⟩,⟨⟨Z436,(R Z5022 u112 112),Z436,Z436⟩,⟨Z1387,(R Z5680 u112 112),Z1387,Z1387⟩,⟨(R u57 Z2518 57),Z7068,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3763⟩,⟨⟨Z654,(R (R Z5297 u86 86) u112 112),Z654,Z654⟩,⟨(R u64 Z1616 64),(R (R Z5841 u112 112) u114 114),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u57 Z2947 57),Z7278,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4254⟩⟩,⟨⟨⟨Z35,(R Z4749 u76 76),Z35,Z35⟩,⟨(R u84 Z1002 84),Z5453,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1986 7),Z6851,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3413,(R Z7539 u99 99),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4884 u76 76) u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1265 121),(R (R (R Z5601 u96 96) u102 102) u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2271 108),Z6947,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3635,(R Z7768 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z5201 u86 86) u112 112),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1410,(R Z5724 u102 102),Z1410,Z1410⟩,⟨Z2632,Z7129,Z2632,Z2632⟩,Z3818⟩,⟨⟨(R u7 Z710 7),(R Z5342 u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1718,Z6716,Z1718,Z1718⟩,⟨(R u57 Z3032 57),Z7337,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4350⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4788 u76 76) u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1049,(R (R Z5490 u112 112) u117 117),Z1049,Z1049⟩,⟨Z2031,Z6875,Z2031,Z2031⟩,⟨Z3469,Z7591,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z340 7),Z4942,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1316,(R Z5620 u96 96),Z1316,Z1316⟩,⟨Z2339,Z6986,Z2339,Z2339⟩,⟨Z3675,(R Z7806 u116 116),Z3675,Z3675⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R Z5235 u86 86) u96 96),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1485,Z5759,Z1485,Z1485⟩,⟨(R (R Z2688 u20 20) u56 56),Z7192,(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩,Z3862⟩,⟨⟨Z775,(R Z5371 u102 102),Z775,Z775⟩,⟨(R (R Z1764 u102 102) u114 114),Z6745,(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨(R u108 Z3107 108),(R Z7421 u116 116),(R u108 Z3107 108),(R u108 Z3107 108)⟩,(R Z4450 u96 96)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4826 u76 76) u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1135 7),(R Z5519 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),Z6896,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3534,(R Z7641 u116 116),Z3534,Z3534⟩⟩,⟨⟨Z387,(R Z4981 u96 96),Z387,Z387⟩,⟨Z1361,(R (R (R Z5639 u96 96) u114 114) u117 117),Z1361,Z1361⟩,⟨Z2439,Z7024,Z2439,Z2439⟩,Z3719⟩,⟨⟨Z609,(R (R Z5267 u86 86) u102 102),Z609,Z609⟩,⟨Z1576,(R Z5801 u112 112),Z1576,Z1576⟩,⟨(R u120 Z2857 120),Z7248,(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R (R Z4021 u76 76) u112 112)⟩,⟨⟨(R u65 Z843 65),(R Z5398 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1830,(R Z6777 u116 116),Z1830,Z1830⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7450,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩,Z4570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4730,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z942 u20 20),(R Z5431 u96 96),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6817,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z3372,(R Z7505 u99 99),Z3372,Z3372⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),(R Z4863 u76 76),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1182,(R Z5588 u96 96),Z1182,Z1182⟩,⟨(R Z2210 u44 44),Z6931,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3593,Z7736,Z3593,Z3593⟩⟩,⟨⟨Z456,Z5034,Z456,Z456⟩,⟨Z1391,(R Z5688 u112 112),Z1391,Z1391⟩,⟨(R (R Z2556 u114 114) u117 117),Z7074,(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,Z3780⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5306 u86 86),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1659,(R Z5846 u112 112),Z1659,Z1659⟩,⟨(R u121 Z2957 121),Z7294,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4266⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4774 u76 76) u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1010 84),(R Z5466 u112 112),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1993 7),(R Z6856 u99 99),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3427,Z7545,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4892 u76 76) u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1274 121),(R (R Z5607 u96 96) u102 102),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u112 112),Z6961,(R (R u108 (R Z2291 u76 76) 108) u112 112),(R (R u108 (R Z2291 u76 76) 108) u112 112)⟩,⟨Z3645,(R Z7774 u116 116),Z3645,Z3645⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z5209 u86 86) u96 96),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u84 Z1422 84),(R Z5731 u102 102),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2652,(R Z7143 u116 116),Z2652,Z2652⟩,Z3825⟩,⟨⟨(R u7 Z719 7),(R (R Z5346 u96 96) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1729,Z6723,Z1729,Z1729⟩,⟨(R u121 Z3046 121),Z7359,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4382⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4797 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1073 u69 69) u86 86) u117 117),(R Z5498 u114 114),(R (R (R Z1073 u69 69) u86 86) u117 117),(R (R (R Z1073 u69 69) u86 86) u117 117)⟩,⟨(R Z2055 u56 56),Z6884,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3498,Z7596,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z344 7),Z4947,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R Z5625 u96 96) u112 112),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7003,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3690,(R Z7817 u116 116),Z3690,Z3690⟩⟩,⟨⟨Z548,(R (R Z5239 u86 86) u96 96),Z548,Z548⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5770 u112 112) u117 117),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2735,Z7196,Z2735,Z2735⟩,Z3881⟩,⟨⟨Z782,(R Z5376 u114 114),Z782,Z782⟩,⟨Z1787,Z6754,Z1787,Z1787⟩,⟨(R u64 Z3220 64),Z7429,(R u64 Z3220 64),(R u64 Z3220 64)⟩,(R Z4466 u96 96)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4830 u76 76) u96 96),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1143 7),Z5531,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),Z6902,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3548,Z7659,Z3548,Z3548⟩⟩,⟨⟨(R u1 Z396 1),(R Z4986 u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1369,(R Z5645 u96 96),Z1369,Z1369⟩,⟨(R (R Z2450 u79 79) u112 112),Z7038,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,Z3737⟩,⟨⟨Z625,(R (R Z5278 u86 86) u112 112),Z625,Z625⟩,⟨Z1592,(R Z5818 u112 112),Z1592,Z1592⟩,⟨Z2868,Z7254,Z2868,Z2868⟩,(R Z4042 u76 76)⟩,⟨⟨(R u65 Z851 65),(R (R Z5404 u114 114) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1839 u44 44),Z6782,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z7461 u99 99),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩,Z4602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4738 u76 76) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z947 84),(R Z5435 u96 96),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1937,Z6840,Z1937,Z1937⟩,⟨Z3378,(R Z7510 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4869 u76 76) u112 112),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1206 u56 56),(R (R Z5592 u96 96) u114 114),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u108 Z2216 108),Z6936,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3606,Z7743,Z3606,Z3606⟩⟩,⟨⟨Z472,(R Z5040 u112 112),Z472,Z472⟩,⟨Z1395,(R Z5696 u114 114),Z1395,Z1395⟩,⟨(R (R Z2585 u54 54) u58 58),Z7079,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3789⟩,⟨⟨Z683,Z5317,Z683,Z683⟩,⟨(R u1 Z1672 1),(R Z5855 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7301,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4287 u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4779 u76 76) u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5476,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u71 Z2007 71),(R Z6861 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3441,Z7552,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z332 71),(R Z4921 u86 86),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1280 121),(R (R Z5611 u96 96) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2310,Z6973,Z2310,Z2310⟩,⟨Z3658,(R (R Z7780 u99 99) u116 116),Z3658,Z3658⟩⟩,⟨⟨Z503,(R (R Z5215 u86 86) u112 112),Z503,Z503⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z5736 u102 102) u112 112),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R (R Z2662 u99 99) u116 116),(R (R Z7156 u99 99) u116 116),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z3837⟩,⟨⟨(R u7 Z725 7),(R Z5351 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1736,Z6731,Z1736,Z1736⟩,⟨(R u121 Z3056 121),Z7399,(R u121 Z3056 121),(R u121 Z3056 121)⟩,(R Z4429 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4803 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,Z5508,Z1079,Z1079⟩,⟨Z2083,Z6888,Z2083,Z2083⟩,⟨Z3505,(R Z7610 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z364 71),Z4956,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5630 u96 96),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2404,Z7010,Z2404,Z2404⟩,⟨Z3707,(R (R Z7825 u99 99) u116 116),Z3707,Z3707⟩⟩,⟨⟨Z554,(R (R (R Z5243 u86 86) u96 96) u117 117),Z554,Z554⟩,⟨Z1553,Z5781,Z1553,Z1553⟩,⟨Z2825,Z7201,Z2825,Z2825⟩,(R Z3986 u76 76)⟩,⟨⟨(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),Z5382,(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1791,Z6758,Z1791,Z1791⟩,⟨Z3256,(R Z7437 u99 99),Z3256,Z3256⟩,(R Z4499 u117 117)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z4834 u76 76) u96 96) u117 117),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1149 7),Z5550,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6909,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3564,Z7675,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z418 65),(R Z4995 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1375,(R Z5652 u96 96),Z1375,Z1375⟩,⟨(R u64 Z2462 64),Z7048,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3750⟩,⟨⟨Z644,(R (R Z5285 u86 86) u112 112),Z644,Z644⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5826 u114 114),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u120 Z2914 120),Z7264,(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R Z4199 u86 86)⟩,⟨⟨Z859,Z5411,Z859,Z859⟩,⟨(R u108 Z1859 108),(R Z6786 u99 99),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z3322,(R Z7466 u116 116),Z3322,Z3322⟩,(R (R Z4650 u112 112) u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30585 ok30585)
