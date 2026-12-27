import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s38095 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162411) (lf 90117) (lf 90117)) (node (lf 121506840682645) (lf 94568469331996) (lf 121506840682645) (lf 121506840682645)) (node (lf 12684992669) (lf 1008923971792142422) (lf 12684992669) (lf 12684992669)) (node (lf 140202833862815) (lf 7969876249829001691198) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 1253513) (lf 3440993) (lf 1253513) (lf 1253513)) (node (lf 55528357404707) (lf 102266124582956) (lf 55528357404707) (lf 55528357404707)) (node (lf 14564253833) (lf 1103472078054785036) (lf 14564253833) (lf 14564253833)) (lf 131407546245347)) (node (node (lf 10805715085) (lf 810733704162213916) (lf 10805715085) (lf 10805715085)) (node (lf 103915728511147) (lf 1008905279423381556) (lf 103915728511147) (lf 103915728511147)) (node (lf 14966989007) (lf 936845487771353136) (lf 14966989007) (lf 14966989007)) (lf 13651140118577370775602)) (node (node (lf 7895918115861830975622) (lf 85772107743256) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11363464594523139899412) (lf 1053944574500438074) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 135804653068439) (lf 7674512144379207122956) (lf 135804653068439) (lf 135804653068439)) (lf 140203773386943))) (node (node (node (lf 1204359) (lf 3211577) (lf 1204359) (lf 1204359)) (node (lf 6375596059) (lf 819740902141902876) (lf 6375596059) (lf 6375596059)) (node (lf 140200551833759) (lf 1053965466160939104) (lf 140200551833759) (lf 140200551833759)) (lf 12986944728738600517712)) (node (node (lf 112710479126669) (lf 3457387) (lf 112710479126669) (lf 112710479126669)) (node (lf 10846928735012479320070) (lf 8265060173910305767468) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12175328513094792527882) (lf 1103472078725873686) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 7315742797)) (node (node (lf 12013707411) (lf 98965375467572) (lf 12013707411) (lf 12013707411)) (node (lf 7449485359) (lf 102266795671606) (lf 7449485359) (lf 7449485359)) (node (lf 15101206735) (lf 1103496271203270726) (lf 15101206735) (lf 15101206735)) (lf 8121147479)) (node (node (lf 5972893717) (lf 810731503327019032) (lf 5972893717) (lf 5972893717)) (node (lf 3691307031) (lf 13691191372) (lf 3691307031) (lf 3691307031)) (node (lf 6510288921) (lf 5903633724897170210836) (lf 6510288921) (lf 6510288921)) (lf 3514795))) (node (node (node (lf 4630618117) (lf 3211591) (lf 4630618117) (lf 4630618117)) (node (lf 53328528777233) (lf 10469965852) (lf 53328528777233) (lf 53328528777233)) (node (lf 13624729795) (lf 139646433427568) (lf 13624729795) (lf 13624729795)) (lf 141302345375905)) (node (node (lf 385031) (lf 3408249) (lf 385031) (lf 385031)) (node (lf 1450121) (lf 1144008871808630828) (lf 1450121) (lf 1450121)) (node (lf 59928820162629) (lf 972865488697360416) (lf 59928820162629) (lf 59928820162629)) (lf 62129856929839)) (node (node (lf 86321931657363) (lf 14362402902) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040583343) (lf 8265105215404137693238) (lf 16040583343) (lf 16040583343)) (node (lf 5973368853) (lf 7674476113383164837896) (lf 5973368853) (lf 5973368853)) (lf 1007675)) (node (node (lf 972861642219094152) (lf 112160387203096) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8120623129) (lf 15704342628) (lf 8120623129) (lf 8120623129)) (node (lf 122059885199514) (lf 8781397859094644441110) (lf 122059885199514) (lf 122059885199514)) (lf 3293455))) (node (node (node (lf 581639) (lf 3375445) (lf 581639) (lf 581639)) (node (lf 1008894837687255184) (lf 1144000075715608604) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 56630687948871) (lf 1103473177297993736) (lf 56630687948871) (lf 56630687948871)) (lf 1603340847750594628)) (node (node (lf 1433759) (lf 3408255) (lf 1433759) (lf 1433759)) (node (lf 129205167022243) (lf 112162266251316) (lf 129205167022243) (lf 129205167022243)) (node (lf 8707854109071898132620) (lf 1103492970520854566) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 62129856946257)) (node (node (lf 47832447000599) (lf 1138808) (lf 47832447000599) (lf 47832447000599)) (node (lf 12148170915) (lf 112162668904506) (lf 12148170915) (lf 12148170915)) (node (lf 48934106488855) (lf 7674728314962298044424) (lf 48934106488855) (lf 48934106488855)) (lf 1941693)) (node (node (lf 6862900449933387776138) (lf 963853890657894424) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 855787295844221082) (lf 8634085144969901506636) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690001951) (lf 7969759141945038684196) (lf 53332690001951) (lf 53332690001951)) (lf 3440925)))) (node (node (node (node (lf 155659) (lf 3457325) (lf 155659) (lf 155659)) (node (lf 8117288054694580748428) (lf 774704905331245084) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 69823216705583) (lf 117655261184086) (lf 69823216705583) (lf 69823216705583)) (node (lf 17114587343) (lf 7969903271426765963326) (lf 17114587343) (lf 17114587343))) (node (node (lf 614411) (lf 3391845) (lf 614411) (lf 614411)) (node (lf 10773132750418740527108) (lf 837764096207568940) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14027366537) (lf 855760903269236748) (lf 14027366537) (lf 14027366537)) (lf 131407411962059)) (node (node (lf 11879456905) (lf 1008892087766876188) (lf 11879456905) (lf 11879456905)) (node (lf 97318390243469) (lf 98962892423220) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 1103489673596534846) (lf 16040714443) (lf 16040714443)) (lf 2007219)) (node (node (lf 1253401) (lf 702645111464624152) (lf 1253401) (lf 1253401)) (node (lf 103915996881045) (lf 102262635282490) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061571222) (lf 7231799293808627335180) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1153061708313116862))) (node (node (node (lf 1597579) (lf 3473723) (lf 1597579) (lf 1597579)) (node (lf 10805829787) (lf 837755299443458076) (lf 10805829787) (lf 10805829787)) (node (lf 1144019321196232862) (lf 139646433280100) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 123710025212113)) (node (node (lf 112711552835717) (lf 3375473) (lf 112711552835717) (lf 112711552835717)) (node (lf 88859811120685952352403462) (lf 9371864818334892130348) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206375243971) (lf 1103503964563554326) (lf 129206375243971) (lf 129206375243971)) (lf 7584194605)) (node (node (lf 14161207443) (lf 12214255623) (lf 14161207443) (lf 14161207443)) (node (lf 4228243495) (lf 117659958689846) (lf 4228243495) (lf 4228243495)) (node (lf 15101206673) (lf 1103496271471706186) (lf 15101206673) (lf 15101206673)) (lf 8523800631)) (node (node (lf 5972893705) (lf 7527091320773662916632) (lf 5972893705) (lf 5972893705)) (node (lf 105015642742935) (lf 14362132566) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272279) (lf 7010483405318030360596) (lf 15101272279) (lf 15101272279)) (lf 3260681))) (node (node (node (lf 10000343173) (lf 3342663) (lf 10000343173) (lf 10000343173)) (node (lf 88521357631641) (lf 918820092736274460) (lf 88521357631641) (lf 88521357631641)) (node (lf 15235375299) (lf 134700510175258) (lf 15235375299) (lf 15235375299)) (lf 9445746397716005126304)) (node (node (lf 81605370723245044590002182) (lf 3506553) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 58827831877675) (lf 94566053969964) (lf 58827831877675) (lf 58827831877675)) (node (lf 100344827939107644646129676) (lf 1103478676735262756) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 69826438324327)) (node (node (lf 99516339658901) (lf 819207) (lf 99516339658901) (lf 99516339658901)) (node (lf 11216124826914795126800) (lf 1008906380142968886) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6241853461) (lf 7010429355525432049672) (lf 6241853461) (lf 6241853461)) (lf 893021)) (node (node (lf 85231410240267290920763402) (lf 10201382936) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1531963) (lf 15704342630) (lf 1531963) (lf 1531963)) (node (lf 6510321693) (lf 8781505945485701529622) (lf 6510321693) (lf 6510321693)) (lf 3162391))) (node (node (node (lf 1630343) (lf 3490133) (lf 1630343) (lf 1630343)) (node (lf 2886000675) (lf 1053928082765594652) (lf 2886000675) (lf 2886000675)) (node (lf 12027736550504854511622) (lf 1103489669972656136) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1603340847750348836)) (node (node (lf 1187857) (lf 3539327) (lf 1187857) (lf 1187857)) (node (lf 8633913990596238000266) (lf 12080431156) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5436465227) (lf 1103512761730449446) (lf 5436465227) (lf 5436465227)) (lf 13577312605488510795824)) (node (node (lf 84023517438318590189256710) (lf 112159515082828) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12282388627) (lf 12483084346) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151174) (lf 7969930263337716285448) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 69826438225983)) (node (node (lf 33537319477275) (lf 1008889886260592664) (lf 33537319477275) (lf 33537319477275)) (node (lf 1548349) (lf 1053954470105088076) (lf 1548349) (lf 1548349)) (node (lf 12913153249393488019486) (lf 7305766428382346068006) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3178785)))) (node (node (node (node (lf 548883) (lf 3244337) (lf 548883) (lf 548883)) (node (lf 8117414157133615890572) (lf 810733701544968220) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11732696719070564040734) (lf 117655798071382) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 9371954918370892693662) (lf 8781587032269226901566) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 1663115) (lf 3539301) (lf 1663115) (lf 1663115)) (node (lf 99517413499043) (lf 117659287601196) (lf 99517413499043) (lf 99517413499043)) (node (lf 1777873) (lf 1103496267310956556) (lf 1777873) (lf 1777873)) (lf 1071986469458690250)) (node (node (lf 14027202705) (lf 94567328940076) (lf 14027202705) (lf 14027202705)) (node (lf 8707655931444491223180) (lf 1144013269855141940) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1712209) (lf 1103503967247908926) (lf 1712209) (lf 1712209)) (lf 1859795)) (node (node (lf 48930482233367) (lf 8264916047727113371672) (lf 48930482233367) (lf 48930482233367)) (node (lf 9002857884217955877012) (lf 1144016568390123578) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777753) (lf 7010483400919983849484) (lf 1777753) (lf 1777753)) (lf 3162371))) (node (node (node (lf 7158066364012550996100) (lf 3244351) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10671579287) (lf 9371783744745506291740) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 139646433427556) (lf 4765294659) (lf 4765294659)) (lf 123710025113761)) (node (node (lf 7527046280383705464964) (lf 3482023) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 819750800901554310) (lf 963864886311043116) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15772278987) (lf 1103503964831989786) (lf 15772278987) (lf 15772278987)) (lf 15906726093)) (node (node (lf 1220629) (lf 100064887242806) (lf 1220629) (lf 1220629)) (node (lf 11879702695) (lf 128655075131446) (lf 11879702695) (lf 11879702695)) (node (lf 5839151123) (lf 1103500669920936016) (lf 5839151123) (lf 5839151123)) (lf 17114783959)) (node (node (lf 88520954929289) (lf 819738702581776408) (lf 88520954929289) (lf 88520954929289)) (node (lf 855784546461073558) (lf 139652339056726) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123159866687640) (lf 5903651740395191353366) (lf 123159866687640) (lf 123159866687640)) (lf 3195149))) (node (node (node (lf 13221601413) (lf 3260747) (lf 13221601413) (lf 13221601413)) (node (lf 123705863938201) (lf 963856089010061340) (lf 123705863938201) (lf 123705863938201)) (node (lf 6778626117) (lf 134703462965318) (lf 6778626117) (lf 6778626117)) (lf 6913040483)) (node (node (lf 1433745) (lf 3391869) (lf 1433745) (lf 1433745)) (node (lf 102816082665643) (lf 7896026217641687826484) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724082829) (lf 1103492970386636836) (lf 114912724082829) (lf 114912724082829)) (lf 140203773485263)) (node (node (lf 702645114753925252) (lf 1138790) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 97318457409680) (lf 100063612010550) (lf 97318457409680) (lf 97318457409680)) (node (lf 1531274456747098132) (lf 7010438362724686807048) (lf 1531274456747098132) (lf 1531274456747098132)) (lf 2105589)) (node (node (lf 102815008792731) (lf 139648178307096) (lf 102815008792731) (lf 102815008792731)) (node (lf 32439015923739) (lf 15704457322) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843421) (lf 7010483408616565243930) (lf 1843421) (lf 1843421)) (lf 3293463))) (node (node (node (lf 1188959098322862084) (lf 3277145) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15235063971) (lf 7896017206044386557996) (lf 15235063971) (lf 15235063971)) (node (lf 14430101703) (lf 1103500665089097736) (lf 14430101703) (lf 14430101703)) (lf 13208400242012121219142)) (node (node (lf 5435957261) (lf 810731505138958360) (lf 5435957261) (lf 5435957261)) (node (lf 33538393350187) (lf 139650057355316) (lf 33538393350187) (lf 33538393350187)) (node (lf 5302214727) (lf 1103500667370799146) (lf 5302214727) (lf 5302214727)) (lf 974931)) (node (node (lf 87421443301523) (lf 117657073287254) (lf 87421443301523) (lf 87421443301523)) (node (lf 1482805) (lf 139650460008506) (lf 1482805) (lf 1482805)) (node (lf 135804653084887) (lf 6051198665889813790732) (lf 135804653084887) (lf 135804653084887)) (lf 14093884496544365527102)) (node (node (lf 85837127663781805736280084) (lf 83569729634328) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094074925) (lf 112158239932492) (lf 4094074925) (lf 4094074925)) (node (lf 15101321431) (lf 7969786166841337839658) (lf 15101321431) (lf 15101321431)) (lf 3227941)))) (node (node (node (node (lf 1204357) (lf 3473717) (lf 1204357) (lf 1204357)) (node (lf 4228128799) (lf 100066027552796) (lf 4228128799) (lf 4228128799)) (node (lf 140200551866551) (lf 1144031961552978006) (lf 140200551866551) (lf 140200551866551)) (lf 53332690018337)) (node (node (lf 81000833945388945089052676) (lf 3457383) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 99517413499013) (lf 128654404042796) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663051) (lf 1103472078591655956) (lf 1663051) (lf 1663051)) (lf 1071985919098699946)) (node (node (lf 1812111379) (lf 12080701492) (lf 1812111379) (lf 1812111379)) (node (lf 1433647) (lf 1053941276368257076) (lf 1433647) (lf 1433647)) (node (lf 12396716465226540220432) (lf 1103500669115629636) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 2007221)) (node (node (lf 18143619751945) (lf 7896017195049270280216) (lf 18143619751945) (lf 18143619751945)) (node (lf 3691405351) (lf 13691027532) (lf 3691405351) (lf 3691405351)) (node (lf 66526963769431) (lf 7969786150348663422988) (lf 66526963769431) (lf 66526963769431)) (lf 3252619))) (node (node (node (lf 2483101701) (lf 3547567) (lf 2483101701) (lf 2483101701)) (node (lf 14966579351) (lf 10469802012) (lf 14966579351) (lf 14966579351)) (node (lf 13356277955) (lf 8053981286) (lf 13356277955) (lf 13356277955)) (lf 123709890896033)) (node (node (lf 385041) (lf 3473779) (lf 385041) (lf 385041)) (node (lf 1368201) (lf 1008900882584829996) (lf 1368201) (lf 1368201)) (node (lf 44535388921925) (lf 1103489671583268896) (lf 44535388921925) (lf 44535388921925)) (lf 1957999)) (node (node (lf 3556974613) (lf 13690830855) (lf 3556974613) (lf 3556974613)) (node (lf 12819226795) (lf 918834386253217846) (lf 12819226795) (lf 12819226795)) (node (lf 1728707) (lf 5460866824533992112136) (lf 1728707) (lf 1728707)) (lf 8121147481)) (node (node (lf 119307817394325) (lf 7896044216647034552344) (lf 119307817394325) (lf 119307817394325)) (node (lf 1107989974220062870) (lf 15033303136) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122060556353738) (lf 7010510428015306260502) (lf 122060556353738) (lf 122060556353738)) (lf 3162383))) (node (node (node (lf 7231862348606289805445) (lf 3490125) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8264866511433774596240) (lf 8634085118581622439964) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 13758931077) (lf 1103464381204840456) (lf 13758931077) (lf 13758931077)) (lf 15772442787)) (node (node (lf 1695883) (lf 3506557) (lf 1695883) (lf 1695883)) (node (lf 129205167038635) (lf 102266661453876) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306155323533) (lf 1103478676869480486) (lf 130306155323533) (lf 130306155323533)) (lf 131407344681134)) (node (node (lf 810733705035423876) (lf 1138800) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 3959873587) (lf 1144014369366786102) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 7969714090555602108424) (lf 1761367) (lf 1761367)) (lf 2007277)) (node (node (lf 12550643867) (lf 918817894920978456) (lf 12550643867) (lf 12550643867)) (node (lf 105016045559979) (lf 17046683768) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101304989) (lf 7674701306558673305632) (lf 15101304989) (lf 15101304989)) (lf 3244315))) (node (node (node (lf 1122437) (lf 3277151) (lf 1122437) (lf 1122437)) (node (lf 12013887651) (lf 819749696892747820) (lf 12013887651) (lf 12013887651)) (node (lf 14564335815) (lf 1103463281961631756) (lf 14564335815) (lf 14564335815)) (lf 61030076604459)) (node (node (lf 3288604689) (lf 83572212662296) (lf 3288604689) (lf 3288604689)) (node (lf 33538393350181) (lf 8265105214304626065460) (lf 33538393350181) (lf 33538393350181)) (node (lf 7449731143) (lf 1103489672657010736) (lf 7449731143) (lf 7449731143)) (lf 1007667)) (node (node (lf 118208171548823) (lf 9329049700) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094074917) (lf 8265105217603160948794) (lf 4094074917) (lf 4094074917)) (node (lf 122609976631447) (lf 7010429357724455305228) (lf 122609976631447) (lf 122609976631447)) (lf 141304358756543)) (node (node (lf 88521223397517) (lf 83570937610264) (lf 88521223397517) (lf 88521223397517)) (node (lf 12685107373) (lf 1144026463994773580) (lf 12685107373) (lf 12685107373)) (node (lf 123710025162959) (lf 7969849220534656024624) (lf 123710025162959) (lf 123710025162959)) (lf 3227943))))) (node (node (node (node (node (lf 155653) (lf 3195179) (lf 155653) (lf 155653)) (node (lf 103914654638221) (lf 774704904525938716) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564735) (lf 1008923972329013334) (lf 1564735) (lf 1564735)) (node (lf 14967038159) (lf 8781532989073698357310) (lf 14967038159) (lf 14967038159))) (node (node (lf 106507) (lf 3490145) (lf 106507) (lf 106507)) (node (lf 55528894275619) (lf 837764095402262572) (lf 55528894275619) (lf 55528894275619)) (node (lf 1630345) (lf 1103475376589717516) (lf 1630345) (lf 1630345)) (lf 131407546245323)) (node (node (lf 11879456909) (lf 10470088732) (lf 11879456909) (lf 11879456909)) (node (lf 97318390292621) (lf 1008905280094470196) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730831) (lf 1103500667773452336) (lf 16040730831) (lf 16040730831)) (lf 2023669)) (node (node (lf 7896026202252887867526) (lf 7526974227183351070744) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103915996995749) (lf 102262635266106) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804116066455) (lf 7969660049559096819724) (lf 135804116066455) (lf 135804116066455)) (lf 1153061708850118878))) (node (node (node (lf 1335431) (lf 3277113) (lf 1335431) (lf 1335431)) (node (lf 4228112407) (lf 9371765730346996776988) (lf 4228112407) (lf 4228112407)) (node (lf 860289795624386718) (lf 123153356292192) (lf 860289795624386718) (lf 860289795624386718)) (lf 12986944728738600517664)) (node (node (lf 112711552868493) (lf 3260783) (lf 112711552868493) (lf 112711552868493)) (node (lf 10847144907794593103878) (lf 918828888695078956) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13893214411) (lf 747680009770287126) (lf 13893214411) (lf 13893214411)) (lf 7315742765)) (node (node (lf 14161191059) (lf 98965375549492) (lf 14161191059) (lf 14161191059)) (node (lf 3154468903) (lf 8633913996089433210934) (lf 3154468903) (lf 3154468903)) (node (lf 15101206733) (lf 1103500669249847366) (lf 15101206733) (lf 15101206733)) (lf 8121147447)) (node (node (lf 2214797321) (lf 810731503863889944) (lf 2214797321) (lf 2214797321)) (node (lf 34638307581975) (lf 139651667968076) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120901657) (lf 7010438369321756573716) (lf 8120901657) (lf 8120901657)) (lf 3178761))) (node (node (node (lf 2483200005) (lf 3227975) (lf 2483200005) (lf 2483200005)) (node (lf 10625473221738958618640) (lf 139648446742556) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14161600707) (lf 134699302215688) (lf 14161600707) (lf 14161600707)) (lf 9445746397716005191888)) (node (node (lf 385055) (lf 3424633) (lf 385055) (lf 385055)) (node (lf 96768164659336) (lf 94566053888044) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535388872717) (lf 1103503965234642976) (lf 44535388872717) (lf 44535388872717)) (lf 69826572574823)) (node (node (lf 99516071190675) (lf 14362001419) (lf 99516071190675) (lf 99516071190675)) (node (lf 8781505959783715651750) (lf 963870382527004726) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6241804357) (lf 7969624018563054534664) (lf 6241804357) (lf 6241804357)) (lf 1007725)) (node (node (lf 972865490711134344) (lf 117657945423896) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8120606745) (lf 917604) (lf 8120606745) (lf 8120606745)) (node (lf 1810525) (lf 7305766419586253045782) (lf 1810525) (lf 1810525)) (lf 3326223))) (node (node (node (lf 1122439) (lf 3391829) (lf 1122439) (lf 1122439)) (node (lf 1335331) (lf 85769423994908) (lf 1335331) (lf 1335331)) (node (lf 12027664488512300269574) (lf 1103475376321282056) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1603340847750594596)) (node (node (lf 1695903) (lf 3441023) (lf 1695903) (lf 1695903)) (node (lf 6862972516324592599178) (lf 117659824472116) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854107422429315212) (lf 936839990213214246) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 62129856716849)) (node (node (lf 47830836371475) (lf 17046757502) (lf 47830836371475) (lf 47830836371475)) (node (lf 12148170899) (lf 117660227125306) (lf 12148170899) (lf 12148170899)) (node (lf 52232641470535) (lf 7969885227341442498568) (lf 52232641470535) (lf 52232641470535)) (lf 1810621)) (node (node (lf 1286173) (lf 963853891194765336) (lf 1286173) (lf 1286173)) (node (lf 855787295844155546) (lf 1008918474234003532) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 69825364418639) (lf 7969786163542802956324) (lf 69825364418639) (lf 69825364418639)) (lf 3473693)))) (node (node (node (node (lf 286731) (lf 3522861) (lf 286731) (lf 286731)) (node (lf 8117414157133615939732) (lf 774704905868115996) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11732412989545260630046) (lf 117655798054998) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 17114587295) (lf 8781560010671462629438) (lf 17114587295) (lf 17114587295))) (node (node (lf 1155211) (lf 3424613) (lf 1155211) (lf 1155211)) (node (lf 10773348923200854310916) (lf 837764096744439852) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1777861) (lf 1103489670241091596) (lf 1777861) (lf 1777861)) (lf 131407411962027)) (node (node (lf 14026940553) (lf 85771236081692) (lf 14026940553) (lf 14026940553)) (node (lf 103915460010125) (lf 1053941275965554740) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972615) (lf 1103490773108179006) (lf 14966972615) (lf 14966972615)) (lf 2023651)) (node (node (lf 1677910037) (lf 702645112806801432) (lf 1677910037) (lf 1677910037)) (node (lf 1098981675319574692) (lf 1053944575440011322) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9076770979996205891734) (lf 7453160222693544607756) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1148553160883421374))) (node (node (node (lf 1335443) (lf 3506491) (lf 1335443) (lf 1335443)) (node (lf 10805829783) (lf 8633913981795782049820) (lf 10805829783) (lf 10805829783)) (node (lf 1144019320927797406) (lf 128650377511012) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 123710025179345)) (node (node (lf 112711552966797) (lf 3408241) (lf 112711552966797) (lf 112711552966797)) (node (lf 11745419427) (lf 963864884968865836) (lf 11745419427) (lf 11745419427)) (node (lf 15772262603) (lf 1103478676064174106) (lf 15772262603) (lf 15772262603)) (lf 7315693645)) (node (node (lf 12013756563) (lf 12214919222) (lf 12013756563) (lf 12013756563)) (node (lf 7449468967) (lf 123157516910646) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229322190992) (lf 1103500669518282826) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 7986798679)) (node (node (lf 88520954929301) (lf 7896026202248525037592) (lf 88520954929301) (lf 88520954929301)) (node (lf 135802505322663) (lf 128657222615126) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622509721) (lf 7969849205141493235732) (lf 123709622509721) (lf 123709622509721)) (lf 3293449))) (node (node (node (lf 11074084997) (lf 3162443) (lf 11074084997) (lf 11074084997)) (node (lf 123705863954589) (lf 918820093407363100) (lf 123705863954589) (lf 123705863954589)) (node (lf 8338874188302428700867) (lf 134701181263908) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 9445746397715736690848)) (node (node (lf 1187979) (lf 3187075) (lf 1187979) (lf 1187979)) (node (lf 90067113590792198824411146) (lf 1144008871808794668) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939109294114897932) (lf 1103486373316771876) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 61030076833839)) (node (node (lf 99516071190661) (lf 1106020) (lf 99516071190661) (lf 99516071190661)) (node (lf 1369155862660497424) (lf 100062404050998) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 5973254165) (lf 7969660047360073564168) (lf 5973254165) (lf 5973254165)) (lf 892989)) (node (node (lf 10404098780955983101962) (lf 128653061865496) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 33539064422427) (lf 983142) (lf 33539064422427) (lf 33539064422427)) (node (lf 761933) (lf 7453367393773962166294) (lf 761933) (lf 761933)) (lf 3211543))) (node (node (node (lf 1122313) (lf 3539285) (lf 1122313) (lf 1122313)) (node (lf 11208532131) (lf 85769960947740) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768159698950) (lf 1103490769484300296) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 56631493189671)) (node (node (lf 1140957193) (lf 702645113813434392) (lf 1140957193) (lf 1140957193)) (node (lf 8633913991695749628042) (lf 128654940913716) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465223) (lf 1103478677137915946) (lf 5436465223) (lf 5436465223)) (lf 1657386792527724592)) (node (node (lf 84023517546404981246148614) (lf 112159515148364) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12550824099) (lf 128655343566906) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151126) (lf 5534689831825006821388) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 14093884496544902529118)) (node (node (lf 15944730714125) (lf 1008889886931681304) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094124085) (lf 112158239916108) (lf 4094124085) (lf 4094124085)) (node (lf 12913288357932668928030) (lf 7453340380972290916390) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3244321)))) (node (node (node (node (lf 548899) (lf 3309873) (lf 548899) (lf 548899)) (node (lf 1302559) (lf 810733702350274588) (lf 1302559) (lf 1302559)) (node (lf 96114251522628260181950494) (lf 1053959968602800214) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1843297) (lf 8191327250706466537534) (lf 1843297) (lf 1843297))) (node (node (lf 1155085) (lf 3359079) (lf 1155085) (lf 1155085)) (node (lf 12148121765) (lf 123156845821996) (lf 12148121765) (lf 12148121765)) (node (lf 1712265) (lf 1103500665357533196) (lf 1712265) (lf 1712265)) (lf 1071986469458690218)) (node (node (lf 7674638256168252833928) (lf 94567329038380) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8707709976289488486540) (lf 1053941275965571124) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62128917192781) (lf 1103512763341062206) (lf 62128917192781) (lf 62128917192781)) (lf 1859763)) (node (node (lf 1677910025) (lf 774702706844860440) (lf 1677910025) (lf 1677910025)) (node (lf 1098981675319459988) (lf 1144016568390189114) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6510288983) (lf 7969732107153134878732) (lf 6510288983) (lf 6510288983)) (lf 3187075))) (node (node (node (lf 1089541) (lf 3277119) (lf 1089541) (lf 1089541)) (node (lf 12819095707) (lf 112160655638556) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 128650377511014) (lf 5033730115) (lf 5033730115)) (lf 141302345490593)) (node (node (lf 7527046286980976582794) (lf 3359091) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11208532105) (lf 1008900881242652716) (lf 11208532105) (lf 11208532105)) (node (lf 15772246211) (lf 1103472079396962336) (lf 15772246211) (lf 15772246211)) (lf 15906726061)) (node (node (lf 1946329107) (lf 12483354682) (lf 1946329107) (lf 1946329107)) (node (lf 12819243183) (lf 12214730806) (lf 12819243183) (lf 12819243183)) (node (lf 1761491) (lf 1103503968992739416) (lf 1761491) (lf 1761491)) (lf 17114783927)) (node (node (lf 119307817394327) (lf 819738703118647320) (lf 119307817394327) (lf 119307817394327)) (node (lf 1107989974220161190) (lf 15033204832) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14967005387) (lf 7010456384819777716246) (lf 14967005387) (lf 14967005387)) (lf 3244301))) (node (node (node (lf 11074183301) (lf 3342667) (lf 11074183301) (lf 11074183301)) (node (lf 123705863938193) (lf 963856090218020892) (lf 123705863938193) (lf 123705863938193)) (node (lf 6778560517) (lf 134705073578078) (lf 6778560517) (lf 6778560517)) (lf 7181475939)) (node (node (lf 1695889) (lf 3416479) (lf 1695889) (lf 1695889)) (node (lf 129204361732267) (lf 819754094939258932) (lf 129204361732267) (lf 129204361732267)) (node (lf 112713566560397) (lf 1103500666968145956) (lf 112713566560397) (lf 112713566560397)) (lf 140203773485231)) (node (node (lf 810733705035423890) (lf 15704580202) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1466419) (lf 1144014369366769718) (lf 1466419) (lf 1466419)) (node (lf 1531272257321074708) (lf 7305586267904576503816) (lf 1531272257321074708) (lf 1531272257321074708)) (lf 2105581)) (node (node (lf 10671595675) (lf 8265060162915189489688) (lf 10671595675) (lf 10671595675)) (node (lf 94905178124558541550665770) (lf 139653681234026) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1810637) (lf 7010510430214329516058) (lf 1810637) (lf 1810637)) (lf 3326231))) (node (node (node (lf 1188963496369373188) (lf 3293529) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11476983971) (lf 810742498980167724) (lf 11476983971) (lf 11476983971)) (node (lf 963883583311200390) (lf 972852294557827080) (lf 963883583311200390) (lf 963883583311200390)) (lf 13208400242012121219110)) (node (node (lf 2214731785) (lf 10201653272) (lf 2214731785) (lf 2214731785)) (node (lf 26941055131661) (lf 7896125296833490157620) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 1103503965905731626) (lf 6375989323) (lf 6375989323)) (lf 974899)) (node (node (lf 100615582834835) (lf 1144031961552699403) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094074931) (lf 918836586081779770) (lf 4094074931) (lf 4094074931)) (node (lf 122610110881943) (lf 6124985642184786214924) (lf 122610110881943) (lf 122610110881943)) (lf 141304358953199)) (node (node (lf 85837127663780156267462668) (lf 83570400722968) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094074909) (lf 1144026463994691660) (lf 4094074909) (lf 4094074909)) (node (lf 15101321423) (lf 7969849217236121141290) (lf 15101321423) (lf 15101321423)) (lf 3309861)))) (node (node (node (node (lf 1335429) (lf 3506485) (lf 1335429) (lf 1335429)) (node (lf 6375612447) (lf 7527091322972686172188) (lf 6375612447) (lf 6375612447)) (node (lf 140200551866543) (lf 123152819322976) (lf 140200551866543) (lf 140200551866543)) (lf 53332689952801)) (node (node (lf 81000834017446539126980612) (lf 3359083) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 810742502000967812) (lf 11543642156) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12175202411205714526218) (lf 1103478675661520916) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1941613)) (node (node (lf 1812127763) (lf 12080021515) (lf 1812127763) (lf 1812127763)) (node (lf 3288719403) (lf 9371999930721760002100) (lf 3288719403) (lf 3288719403)) (node (lf 12396716473473078771728) (lf 1103503967650562116) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 2023543)) (node (node (lf 2214797333) (lf 8264952076524132401176) (lf 2214797333) (lf 2214797333)) (node (lf 3691405335) (lf 13691043916) (lf 3691405335) (lf 3691405335)) (node (lf 53332287348761) (lf 7674701295563557027852) (lf 53332287348761) (lf 53332287348761)) (lf 3318163))) (node (node (node (lf 4630585349) (lf 3195205) (lf 4630585349) (lf 4630585349)) (node (lf 14966841503) (lf 10469818396) (lf 14966841503) (lf 14966841503)) (node (lf 13624713411) (lf 139646433427558) (lf 13624713411) (lf 13624713411)) (lf 141302345441489)) (node (node (lf 647185) (lf 3506547) (lf 647185) (lf 647185)) (node (lf 11879620745) (lf 9371954890327439704108) (lf 11879620745) (lf 11879620745)) (node (lf 44535388921869) (lf 1103490771094913056) (lf 44535388921869) (lf 44535388921869)) (lf 62129856929895)) (node (node (lf 3557007381) (lf 13690830859) (lf 3557007381) (lf 3557007381)) (node (lf 16040452267) (lf 918834386387435574) (lf 16040452267) (lf 16040452267)) (node (lf 1728659) (lf 7010393326728413020168) (lf 1728659) (lf 1728659)) (lf 206716307161176)) (node (node (lf 720660063086346376) (lf 8264979098121896673304) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9076653868811560468630) (lf 15033368672) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122060556353690) (lf 7305658333195195957270) (lf 122060556353690) (lf 122060556353690)) (lf 3211535))) (node (node (node (lf 73735) (lf 3178833) (lf 73735) (lf 73735)) (node (lf 1008894837821505688) (lf 1008892085954936860) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 112163408068740) (lf 1103466580228128776) (lf 112163408068740) (lf 112163408068740)) (lf 128658095751330)) (node (node (lf 1302663) (lf 3539325) (lf 1302663) (lf 1302663)) (node (lf 102816082649251) (lf 8264979113515059462196) (lf 102816082649251) (lf 102816082649251)) (node (lf 8707854109071898132676) (lf 855775196920397862) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1144045712696787118)) (node (node (lf 1237015) (lf 983047) (lf 1237015) (lf 1237015)) (node (lf 3691405347) (lf 1053942375879884854) (lf 3691405347) (lf 3691405347)) (node (lf 48934106587207) (lf 7969849198544423469064) (lf 48934106587207) (lf 48934106587207)) (lf 2007261)) (node (node (lf 102815008776339) (lf 8265105198911463276568) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911276699) (lf 963882478497087564) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832738461) (lf 7969849211738563002400) (lf 14832738461) (lf 14832738461)) (lf 3277083))) (node (node (node (lf 10268844169) (lf 3318163) (lf 10268844169) (lf 10268844169)) (node (lf 15235113123) (lf 8633895976193365557292) (lf 15235113123) (lf 15235113123)) (node (lf 1712327) (lf 666609718919331852) (lf 1712327) (lf 1712327)) (lf 109412288176133265261609034)) (node (node (lf 5436088337) (lf 83572212678680) (lf 5436088337) (lf 5436088337)) (node (lf 26941055082509) (lf 8634040095779488186420) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 1103490772168654896) (lf 7449862223) (lf 7449862223)) (lf 811091)) (node (node (lf 118209782161559) (lf 9329115236) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094074901) (lf 963872582892437562) (lf 4094074901) (lf 4094074901)) (node (lf 118211661586583) (lf 7231790286609372577804) (lf 118211661586583) (lf 118211661586583)) (lf 140204310388959)) (node (node (lf 86322065875085) (lf 1053925883742339096) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685107357) (lf 1144026463994839116) (lf 12685107357) (lf 12685107357)) (node (lf 140202833862871) (lf 8781505959779352690736) (lf 140202833862871) (lf 140202833862871)) (lf 3260711))))) (node (node (node (node (node (lf 286725) (lf 3244331) (lf 286725) (lf 286725)) (node (lf 121506572181645) (lf 774704904660156444) (lf 121506572181645) (lf 121506572181645)) (node (lf 34638576148527) (lf 9371954913417183887446) (lf 34638576148527) (lf 34638576148527)) (node (lf 17114587351) (lf 7969885257028256448574) (lf 17114587351) (lf 17114587351))) (node (node (lf 221195) (lf 3514795) (lf 221195) (lf 221195)) (node (lf 55528894341157) (lf 837764095536480300) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564335813) (lf 1103478675124649996) (lf 14564335813) (lf 14564335813)) (lf 131407546245291)) (node (node (lf 14026940557) (lf 10470121500) (lf 14026940557) (lf 14026940557)) (node (lf 95119232770189) (lf 1008905280631341108) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 1103503966308384816) (lf 13893198023) (lf 13893198023)) (lf 2007267)) (node (node (lf 7896026205551489900678) (lf 7895909108658213191704) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 103915996995733) (lf 1144016568390025274) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076798002144061571270) (lf 8191020978444014092300) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1153061708850118846))) (node (node (node (lf 1204363) (lf 3359035) (lf 1204363) (lf 1204363)) (node (lf 6375596055) (lf 102265050841116) (lf 6375596055) (lf 6375596055)) (node (lf 1144019321196298414) (lf 1144037459111116896) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 12986944728738600452128)) (node (node (lf 95118293049477) (lf 3285391) (lf 95118293049477) (lf 95118293049477)) (node (lf 10847144912192639614982) (lf 8633995055385167888428) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129206509478091) (lf 1103478675795738646) (lf 129206509478091) (lf 129206509478091)) (lf 7584194661)) (node (node (lf 10403111059) (lf 98965107179572) (lf 10403111059) (lf 10403111059)) (node (lf 4228243499) (lf 837769594302578742) (lf 4228243499) (lf 4228243499)) (node (lf 14027432081) (lf 1103503967784779846) (lf 14027432081) (lf 14027432081)) (lf 8523800679)) (node (node (lf 48930482233353) (lf 9371756720948718764056) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015642841255) (lf 123159664394326) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769369) (lf 7969669061156398088212) (lf 66526963769369) (lf 66526963769369)) (lf 3211529))) (node (node (node (lf 4630814725) (lf 3260743) (lf 4630814725) (lf 4630814725)) (node (lf 87046200935750735069642768) (lf 8265060165114212745244) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15235342531) (lf 134699570651148) (lf 15235342531) (lf 15235342531)) (lf 8302034753247350751392)) (node (node (lf 647199) (lf 3449251) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 1053936878321745964) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947140) (lf 1103473179177041956) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 62129856897103)) (node (node (lf 99516339626131) (lf 14362435670) (lf 99516339626131) (lf 99516339626131)) (node (lf 1450033) (lf 963870383869182006) (lf 1450033) (lf 1450033)) (node (lf 5570600981) (lf 5534689829625983565832) (lf 5570600981) (lf 5570600981)) (lf 1007709)) (node (node (lf 972865490711117960) (lf 123155503644696) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 171527438237720) (lf 983140) (lf 171527438237720) (lf 171527438237720)) (node (lf 794717) (lf 7453340372176197894166) (lf 794717) (lf 794717)) (lf 3195157))) (node (node (node (lf 1237127) (lf 3424597) (lf 1237127) (lf 1237127)) (node (lf 2617548835) (lf 85769960865820) (lf 2617548835) (lf 2617548835)) (node (lf 12027736546106338197510) (lf 1103478674856214536) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1603336999258325028)) (node (node (lf 1695919) (lf 3473791) (lf 1695919) (lf 1695919)) (node (lf 8633859947400709554314) (lf 123157382692916) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854109071898083468) (lf 1103500667102363686) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1657386792662171728)) (node (node (lf 47832447049751) (lf 17046790270) (lf 47832447049751) (lf 47832447049751)) (node (lf 12550856883) (lf 123157785346106) (lf 12550856883) (lf 12550856883)) (node (lf 47834326425623) (lf 7674755336560062316552) (lf 47834326425623) (lf 47834326425623)) (lf 1153055660864929980)) (node (node (lf 18143888236565) (lf 9371909843336049639448) (lf 18143888236565) (lf 18143888236565)) (node (lf 846779546229620890) (lf 1008918474770874444) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 69825364418591) (lf 7969849213937586257956) (lf 69825364418591) (lf 69825364418591)) (lf 3490077)))) (node (node (node (node (lf 548875) (lf 3178801) (lf 548875) (lf 548875)) (node (lf 8117414157133615939724) (lf 6715425576528734748700) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11732696719070832541742) (lf 1053959967663243350) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 140202699579599) (lf 7969930293024530235454) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 1269899) (lf 3457381) (lf 1269899) (lf 1269899)) (node (lf 11611185315) (lf 9371783753541599313964) (lf 11611185315) (lf 11611185315)) (node (lf 14564237449) (lf 882782501033508876) (lf 14564237449) (lf 14564237449)) (lf 131407411765419)) (node (node (lf 11879587985) (lf 11543830572) (lf 11879587985) (lf 11879587985)) (node (lf 6936768500368374268044) (lf 98963563511860) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040714439) (lf 1103492972131467326) (lf 16040714439) (lf 16040714439)) (lf 2023635)) (node (node (lf 18143619768329) (lf 94568200896536) (lf 18143619768329) (lf 18143619768329)) (node (lf 1098981675319574676) (lf 9371999934020294885434) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9076798002144061472918) (lf 7674521151578461880332) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 17249067233))) (node (node (node (lf 1597587) (lf 3522875) (lf 1597587) (lf 1597587)) (node (lf 12819112095) (lf 837755300114546716) (lf 12819112095) (lf 12819112095)) (node (lf 9371806279240076607646) (lf 128650914381924) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 123710025179297)) (node (node (lf 6346382602072256233604) (lf 3441009) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12282290339) (lf 963864885103083564) (lf 12282290339) (lf 12282290339)) (node (lf 13893198019) (lf 1103490770692259866) (lf 13893198019) (lf 13893198019)) (lf 7315693613)) (node (node (lf 14161240211) (lf 12214255627) (lf 14161240211) (lf 14161240211)) (node (lf 7449600047) (lf 12214632502) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 1103503968053215306) (lf 1728595) (lf 1728595)) (lf 7986798647)) (node (node (lf 84122774184073) (lf 819738701776470040) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802505322647) (lf 14362214486) (lf 135802505322647) (lf 135802505322647)) (node (lf 14564384921) (lf 8781505944386189901844) (lf 14564384921) (lf 14564384921)) (lf 3326217))) (node (node (node (lf 10000375941) (lf 3195211) (lf 10000375941) (lf 10000375941)) (node (lf 123705863954585) (lf 918820093944234012) (lf 123705863954585) (lf 123705863954585)) (node (lf 1613893) (lf 134701986570288) (lf 1613893) (lf 1613893)) (lf 9445746396616225063072)) (node (node (lf 1187975) (lf 3219847) (lf 1187975) (lf 1187975)) (node (lf 90068884478223274941366282) (lf 6863008549512073887796) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082885) (lf 1103489671851704356) (lf 114912724082885) (lf 114912724082885)) (lf 69826438324303)) (node (node (lf 99516339626117) (lf 1138788) (lf 99516339626117) (lf 99516339626117)) (node (lf 11879702701) (lf 1053942375477182518) (lf 11879702701) (lf 11879702701)) (node (lf 6241689621) (lf 5903633718300100444168) (lf 6241689621) (lf 6241689621)) (lf 761917)) (node (node (lf 10404224881745549475850) (lf 10201464856) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 34638576115755) (lf 17046683750) (lf 34638576115755) (lf 34638576115755)) (node (lf 761885) (lf 7674728322658879438870) (lf 761885) (lf 761885)) (lf 3227927))) (node (node (node (lf 9739988966106397196292) (lf 3359063) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11476967587) (lf 1144000075715772444) (lf 11476967587) (lf 11476967587)) (node (lf 13893165251) (lf 1103492968507588616) (lf 13893165251) (lf 13893165251)) (lf 61029808136231)) (node (node (lf 2214731789) (lf 702645114081869848) (lf 2214731789) (lf 2214731789)) (node (lf 1417261) (lf 12080513076) (lf 1417261) (lf 1417261)) (node (lf 6376005711) (lf 1103490771766001706) (lf 6376005711) (lf 6376005711)) (lf 1007735)) (node (node (lf 84023517546408279848181766) (lf 1008923973604081750) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12550824083) (lf 12483166266) (lf 12550824083) (lf 12550824083)) (node (lf 103367511405016791359471638) (lf 5682263784414951669772) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 14093884496544902529086)) (node (node (lf 18143888187405) (lf 1008889887468552216) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094124077) (lf 1144026463994675276) (lf 4094124077) (lf 4094124077)) (node (lf 105785658228184424395685918) (lf 7969849215037097885734) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3277089)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391797) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2214846491) (lf 810733702887145500) (lf 2214846491) (lf 2214846491)) (node (lf 105015911309487) (lf 9371999949413457674326) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332690051161) (lf 8781623061066245931070) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 42334217805837) (lf 3408231) (lf 42334217805837) (lf 42334217805837)) (node (lf 11611185285) (lf 11543543852) (lf 11611185285) (lf 11611185285)) (node (lf 1777801) (lf 1103503963892465676) (lf 1777801) (lf 1777801)) (lf 1071986469458493610)) (node (node (lf 1204243) (lf 837768496066019380) (lf 1204243) (lf 1204243)) (node (lf 8707709974640019669132) (lf 98963563528244) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192721) (lf 1103490773510832196) (lf 62128917192721) (lf 62128917192721)) (lf 1728691)) (node (node (lf 48929945346057) (lf 9371720692151699734552) (lf 48929945346057) (lf 48929945346057)) (node (lf 1499191) (lf 117661435084876) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 7969759128750899150860) (lf 8120901719) (lf 8120901719)) (lf 3195139))) (node (node (node (lf 872488965) (lf 3309887) (lf 872488965) (lf 872488965)) (node (lf 14966579355) (lf 117658213859356) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 128650914381926) (lf 5033746499) (lf 5033746499)) (lf 123709890961617)) (node (node (lf 7527046286980775231620) (lf 3391859) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1368229) (lf 8634085127377715462188) (lf 1368229) (lf 1368229)) (node (lf 8634004080183119200394) (lf 1103478676466827296) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 15906480301)) (node (node (lf 3556941843) (lf 12483387450) (lf 3556941843) (lf 3556941843)) (node (lf 16040468655) (lf 12214796342) (lf 16040468655) (lf 16040468655)) (node (lf 14430134467) (lf 1103512765085892696) (lf 14430134467) (lf 14430134467)) (lf 16577650871)) (node (node (lf 119307280507017) (lf 9371765728147973521432) (lf 119307280507017) (lf 119307280507017)) (node (lf 1107989974220161174) (lf 15033221216) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14967005339) (lf 7010483406417541988374) (lf 14967005339) (lf 14967005339)) (lf 3293453))) (node (node (node (lf 13221666949) (lf 3391821) (lf 13221666949) (lf 13221666949)) (node (lf 123705863905425) (lf 1008892085149630492) (lf 123705863905425) (lf 123705863905425)) (node (lf 11953940561512599404548) (lf 1103458883646619656) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 7181492323)) (node (node (lf 1302667) (lf 3441021) (lf 1302667) (lf 1302667)) (node (lf 102815948431523) (lf 819754095744565300) (lf 102815948431523) (lf 102815948431523)) (node (lf 130305886871693) (lf 1103503965503078436) (lf 130305886871693) (lf 130305886871693)) (lf 139654017663182)) (node (node (lf 810731505810817156) (lf 15704612970) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3691421747) (lf 100063075156022) (lf 3691421747) (lf 3691421747)) (node (lf 1531274456344330260) (lf 7969669054559328321544) (lf 1531274456344330260) (lf 1531274456344330260)) (lf 2105565)) (node (node (lf 102814874558611) (lf 918817893578801176) (lf 102814874558611) (lf 102814874558611)) (node (lf 94905178124558541550665754) (lf 983152) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810589) (lf 7969849208440028119066) (lf 1810589) (lf 1810589)) (lf 3162395))) (node (node (node (lf 1188963496839159814) (lf 3342681) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 12013854883) (lf 9371756731943835041836) (lf 12013854883) (lf 12013854883)) (node (lf 14564253893) (lf 1103503963624030216) (lf 14564253893) (lf 14564253893)) (lf 1925227)) (node (node (lf 3288473609) (lf 10201686040) (lf 3288473609) (lf 3288473609)) (node (lf 33538124898341) (lf 918833288083767348) (lf 33538124898341) (lf 33538124898341)) (node (lf 7449731147) (lf 1103512761998884906) (lf 7449731147) (lf 7449731147)) (lf 1007715)) (node (node (lf 118207768879251) (lf 1144031962425442390) (lf 118207768879251) (lf 118207768879251)) (node (lf 3557187621) (lf 918836586618650682) (lf 3557187621) (lf 3557187621)) (node (lf 119311441649815) (lf 6272559594774731063308) (lf 119311441649815) (lf 119311441649815)) (lf 141304358887647)) (node (node (lf 85837127663781805736230924) (lf 83570937593880) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4094009373) (lf 1053954471044661324) (lf 4094009373) (lf 4094009373)) (node (lf 17114603743) (lf 8781505956480817807402) (lf 17114603743) (lf 17114603743)) (lf 3162407)))) (node (node (node (node (lf 1597573) (lf 3522869) (lf 1597573) (lf 1597573)) (node (lf 2080595991) (lf 8264961085922410414108) (lf 2080595991) (lf 2080595991)) (node (lf 140200551866527) (lf 123153356193888) (lf 140200551866527) (lf 140200551866527)) (lf 53332555800657)) (node (node (lf 95117487743109) (lf 3391851) (lf 95117487743109) (lf 95117487743109)) (node (lf 1368103) (lf 11543707692) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 1103489670777962516) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7584194667)) (node (node (lf 10134659219) (lf 12080734260) (lf 10134659219) (lf 10134659219)) (node (lf 3288719399) (lf 98964100481076) (lf 3288719399) (lf 3288719399)) (node (lf 14027448525) (lf 1103512763743715396) (lf 14027448525) (lf 14027448525)) (lf 8523817079)) (node (node (lf 1677893641) (lf 810731502521712664) (lf 1677893641) (lf 1677893641)) (node (lf 4228309031) (lf 128656551526476) (lf 4228309031) (lf 4228309031)) (node (lf 66526426882073) (lf 7969849200743446724620) (lf 66526426882073) (lf 66526426882073)) (lf 3326211))) (node (node (node (lf 1409392645) (lf 3227973) (lf 1409392645) (lf 1409392645)) (node (lf 1318945) (lf 128653330300956) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 128650914431082) (lf 14161584323) (lf 14161584323)) (lf 123709622460577)) (node (node (lf 253963) (lf 3252619) (lf 253963) (lf 253963)) (node (lf 1450149) (lf 1053936877919043628) (lf 1450149) (lf 1450149)) (node (lf 42336231399437) (lf 1103492970118201376) (lf 42336231399437) (lf 42336231399437)) (lf 69826572574827)) (node (node (lf 3556941829) (lf 13691347020) (lf 3556941829) (lf 3556941829)) (node (lf 12819226791) (lf 918834387058524214) (lf 12819226791) (lf 12819226791)) (node (lf 6241853523) (lf 7231754255613330292744) (lf 6241853523) (lf 6241853523)) (lf 1040507)) (node (node (lf 7969714099905612644488) (lf 837753101628162072) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3691421721) (lf 139653010145376) (lf 3691421721) (lf 3691421721)) (node (lf 122060556288154) (lf 7453232285785140805654) (lf 122060556288154) (lf 122060556288154)) (lf 3244303))) (node (node (node (lf 188423) (lf 3244369) (lf 188423) (lf 188423)) (node (lf 1008894837821505680) (lf 1008892086491807772) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1630279) (lf 1103469878763061256) (lf 1630279) (lf 1630279)) (lf 55531981545509)) (node (node (lf 1433735) (lf 3359103) (lf 1433735) (lf 1433735)) (node (lf 129204361715875) (lf 837768494254080052) (lf 129204361715875) (lf 129204361715875)) (node (lf 8117504253868195217548) (lf 1103489671985922086) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139654017433774)) (node (node (lf 30238650343447) (lf 1106040) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282405043) (lf 100063612108854) (lf 12282405043) (lf 12282405043)) (node (lf 52232775721031) (lf 8781505937789120135176) (lf 52232775721031) (lf 52232775721031)) (lf 2007229)) (node (node (lf 12550660251) (lf 963853889852588056) (lf 12550660251) (lf 12550660251)) (node (lf 105015911211163) (lf 1008918473428697164) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826911) (lf 8191210140623480274976) (lf 1826911) (lf 1826911)) (lf 3293467))) (node (node (node (lf 10268844169) (lf 3342687) (lf 10268844169) (lf 10268844169)) (node (lf 8338730055520019054755) (lf 819749697698054188) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027382921) (lf 1103469879031496716) (lf 14027382921) (lf 14027382921)) (lf 109412288176133265261609002)) (node (node (lf 5436219409) (lf 83571944390680) (lf 5436219409) (lf 5436219409)) (node (lf 90673421238057828838834188) (lf 963869283820683316) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027448523) (lf 1103492971191943216) (lf 14027448523) (lf 14027448523)) (lf 811059)) (node (node (lf 118209782145171) (lf 128652189450342) (lf 118209782145171) (lf 118209782145171)) (node (lf 3557072917) (lf 1008908579166224442) (lf 3557072917) (lf 3557072917)) (node (lf 135804653068487) (lf 7305577262904345001996) (lf 135804653068487) (lf 135804653068487)) (lf 140204310388927)) (node (node (lf 121506572230805) (lf 83570937692184) (lf 121506572230805) (lf 121506572230805)) (node (lf 12685058221) (lf 1008923970986836054) (lf 12685058221) (lf 12685058221)) (node (lf 123710025162911) (lf 7969885249331675054128) (lf 123710025162911) (lf 123710025162911)) (lf 3309863))))) (node (node (node (node (node (lf 548869) (lf 3391789) (lf 548869) (lf 548869)) (node (lf 6936696433977169445004) (lf 8633850931400998748188) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 69823216705591) (lf 117654590095446) (lf 69823216705591) (lf 69823216705591)) (node (lf 14967038111) (lf 8781541996272953114686) (lf 14967038111) (lf 14967038111))) (node (node (lf 352267) (lf 3375461) (lf 352267) (lf 352267)) (node (lf 55528894275589) (lf 8633913990591875072044) (lf 55528894275589) (lf 55528894275589)) (node (lf 1712325) (lf 1103486371706159116) (lf 1712325) (lf 1712325)) (lf 130307900334283)) (node (node (lf 10805715081) (lf 963856091493089308) (lf 10805715081) (lf 10805715081)) (node (lf 130303739125901) (lf 9371954894725486215220) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972619) (lf 1103512762401538096) (lf 14966972619) (lf 14966972619)) (lf 2007251)) (node (node (lf 7896026205551422750854) (lf 8264843990133075312664) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 99517816152213) (lf 1053944574500454458) (lf 99517816152213) (lf 99517816152213)) (node (lf 8191327264458147414166) (lf 8781316788803793485836) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1153061708849987774))) (node (node (node (lf 1335435) (lf 3391803) (lf 1335435) (lf 1335435)) (node (lf 6375858207) (lf 837755299309240348) (lf 6375858207) (lf 6375858207)) (node (lf 1144019321196298398) (lf 8053899364) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 12986944727638820388896)) (node (node (lf 112710479093893) (lf 3309935) (lf 112710479093893) (lf 112710479093893)) (node (lf 10847144912193109417990) (lf 918828890037256236) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13758980291) (lf 1103500666028621846) (lf 13758980291) (lf 13758980291)) (lf 7584194637)) (node (node (lf 12013723795) (lf 98965375615028) (lf 12013723795) (lf 12013723795)) (node (lf 7449468971) (lf 112162400469046) (lf 7449468971) (lf 7449468971)) (node (lf 123709085556881) (lf 1103512763877933126) (lf 123709085556881) (lf 123709085556881)) (lf 8523800663)) (node (node (lf 5972959257) (lf 100065759117336) (lf 5972959257) (lf 5972959257)) (node (lf 100617327796375) (lf 14362116182) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691900407449987498008) (lf 7010456383720266088468) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3227913))) (node (node (node (lf 9463472261) (lf 3293511) (lf 9463472261) (lf 9463472261)) (node (lf 10625756950164884619280) (lf 918820092602056732) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14161633475) (lf 134700107522068) (lf 14161633475) (lf 14161633475)) (lf 9445746397716005191840)) (node (node (lf 647215) (lf 3473785) (lf 647215) (lf 647215)) (node (lf 32438747504683) (lf 1053936878858616876) (lf 32438747504683) (lf 32438747504683)) (node (lf 100344827939109294114947084) (lf 1103475378200330276) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 62129856897071)) (node (node (lf 86321931657349) (lf 15033524320) (lf 86321931657349) (lf 86321931657349)) (node (lf 1369121227842879504) (lf 9371909859828724056118) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6241853509) (lf 5903624711100845686792) (lf 6241853509) (lf 6241853509)) (lf 1007677)) (node (node (lf 1269787) (lf 10201366552) (lf 1269787) (lf 1269787)) (node (lf 171531867439128) (lf 17046683748) (lf 171531867439128) (lf 171531867439128)) (node (lf 6510321741) (lf 7969849206241004863510) (lf 6510321741) (lf 6510321741)) (lf 3227925))) (node (node (node (lf 1368199) (lf 3473749) (lf 1368199) (lf 1368199)) (node (lf 2885984291) (lf 1144000075715624988) (lf 2885984291) (lf 2885984291)) (node (lf 12027736550504384708614) (lf 1103486371437723656) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 13134568224772871192612)) (node (node (lf 7600842271574581133446) (lf 3506559) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8633913991695816810634) (lf 12080414772) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1695823) (lf 1103503965637296166) (lf 1695823) (lf 1695823)) (lf 1657386792662171696)) (node (node (lf 84022336846697872777953286) (lf 112159514984524) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282388643) (lf 12483067962) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 7969903241739952013320) (lf 52232641372183) (lf 52232641372183)) (lf 2089087)) (node (node (lf 18143888236557) (lf 1008889886126374936) (lf 18143888236557) (lf 18143888236557)) (node (lf 855786745484361882) (lf 9371954907919625748556) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12913288357932668993614) (lf 8781505953182282924068) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 3522845)))) (node (node (node (node (lf 286739) (lf 3211569) (lf 286739) (lf 286739)) (node (lf 8117414155484147122316) (lf 98966515908636) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11732696719070832541726) (lf 117655261200470) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 140202699579551) (lf 8191291221909447508030) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1400971) (lf 3506533) (lf 1400971) (lf 1400971)) (node (lf 12148056227) (lf 112161729380396) (lf 12148056227) (lf 12148056227)) (node (lf 1613961) (lf 1103490769752735756) (lf 1613961) (lf 1613961)) (lf 129207851638955)) (node (node (lf 14027071633) (lf 11543863340) (lf 14027071633) (lf 14027071633)) (node (lf 8707709976289488486564) (lf 98964100382772) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040845519) (lf 1103500668712976446) (lf 16040845519) (lf 16040845519)) (lf 2023603)) (node (node (lf 2214797335) (lf 7895981166252251250712) (lf 2214797335) (lf 2214797335)) (node (lf 1098977826827436180) (lf 102262635364410) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076798001593970114710) (lf 7010456379322219577356) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17249059040))) (node (node (node (lf 1597603) (lf 3162431) (lf 1597603) (lf 1597603)) (node (lf 14966595743) (lf 837755300651417628) (lf 14966595743) (lf 14966595743)) (node (lf 1597507) (lf 8053981284) (lf 1597507) (lf 1597507)) (lf 141302345490641)) (node (node (lf 7526974222789667537028) (lf 3457393) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12282355879) (lf 963864885774172204) (lf 12282355879) (lf 12282355879)) (node (lf 129206509461699) (lf 1103496268250480666) (lf 129206509461699) (lf 129206509461699)) (lf 7315497005)) (node (node (lf 7748434236364146507923) (lf 12214951990) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702699) (lf 12214648886) (lf 11879702699) (lf 11879702699)) (node (lf 712787) (lf 1103512764146368586) (lf 712787) (lf 712787)) (lf 7986667575)) (node (node (lf 119307280507029) (lf 819738701910687768) (lf 119307280507029) (lf 119307280507029)) (node (lf 135801968320663) (lf 14362280022) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101272217) (lf 7674755343157132083220) (lf 15101272217) (lf 15101272217)) (lf 3178765))) (node (node (node (lf 11074117765) (lf 3244363) (lf 11074117765) (lf 11074117765)) (node (lf 88521223381137) (lf 9371864809538799108124) (lf 88521223381137) (lf 88521223381137)) (node (lf 6778560579) (lf 134703328747588) (lf 6778560579) (lf 6778560579)) (lf 1859683)) (node (node (lf 1302673) (lf 3375485) (lf 1302673) (lf 1302673)) (node (lf 90068884532267569981440010) (lf 100067638165556) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130306155323595) (lf 1103490771363348516) (lf 130306155323595) (lf 130306155323595)) (lf 110621361574202983892762670)) (node (node (lf 6641530511650192507012) (lf 1106022) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879686289) (lf 100063075139638) (lf 11879686289) (lf 11879686289)) (node (lf 1531274456747098180) (lf 6124994647185017716744) (lf 1531274456747098180) (lf 1531274456747098180)) (lf 1711434935858593852)) (node (node (lf 10404224882845061103626) (lf 10201530392) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 34638576050203) (lf 15704391786) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241755165) (lf 7674755344256643710998) (lf 6241755165) (lf 6241755165)) (lf 3277079))) (node (node (node (lf 9739988966106397196292) (lf 3490135) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12013838499) (lf 98967589650476) (lf 12013838499) (lf 12013838499)) (node (lf 14430036163) (lf 1103496267042521096) (lf 14430036163) (lf 14430036163)) (lf 65427854647335)) (node (node (lf 3288473613) (lf 810731504870522904) (lf 3288473613) (lf 3288473613)) (node (lf 26941055131685) (lf 12080578612) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449747535) (lf 936842189236469802) (lf 7449747535) (lf 7449747535)) (lf 974947)) (node (node (lf 84023517546408279781031942) (lf 117657073139798) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 6863008549520194945170) (lf 12483231802) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122610110881991) (lf 5903624713299868942348) (lf 122610110881991) (lf 122610110881991)) (lf 14093884496544902398014)) (node (node (lf 33537319477269) (lf 9371954879332323426328) (lf 33537319477269) (lf 33537319477269)) (node (lf 4094124061) (lf 1053954470105104460) (lf 4094124061) (lf 4094124061)) (node (lf 12913288357382309134366) (lf 8781505954281794551846) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3195173)))) (node (node (node (node (lf 1138821) (lf 3424565) (lf 1138821) (lf 1138821)) (node (lf 2214846487) (lf 6863008536317934354460) (lf 2214846487) (lf 2214846487)) (node (lf 105015911309471) (lf 117655798153302) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332690018385) (lf 7969930297422576746566) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 80999653353768227677749252) (lf 3424615) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148056197) (lf 11543560236) (lf 12148056197) (lf 12148056197)) (node (lf 972891882010476680) (lf 1103512759985618956) (lf 972891882010476680) (lf 972891882010476680)) (lf 1062978719843958954)) (node (node (lf 1543675923) (lf 12080021511) (lf 1543675923) (lf 1543675923)) (node (lf 8707709976289488437388) (lf 98964100399156) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12396644407632502292496) (lf 1103492972534120516) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1108019663920054450)) (node (node (lf 5972893719) (lf 98966247473176) (lf 5972893719) (lf 5972893719)) (node (lf 4228309043) (lf 123158993305676) (lf 4228309043) (lf 4228309043)) (node (lf 5973401625) (lf 7674638245168773726220) (lf 5973401625) (lf 5973401625)) (lf 3227907))) (node (node (node (lf 1409359877) (lf 3350935) (lf 1409359877) (lf 1409359877)) (node (lf 12819095703) (lf 123155772080156) (lf 12819095703) (lf 12819095703)) (node (lf 5570617411) (lf 1144042956669141094) (lf 5570617411) (lf 5570617411)) (lf 123709890961569)) (node (node (lf 253969) (lf 3424627) (lf 253969) (lf 253969)) (node (lf 1450151) (lf 1008900882047959084) (lf 1450151) (lf 1450151)) (node (lf 1679437) (lf 855771898385514528) (lf 1679437) (lf 1679437)) (lf 130307833036972)) (node (node (lf 1946361877) (lf 102263910498362) (lf 1946361877) (lf 1946361877)) (node (lf 11745452199) (lf 139650191573046) (lf 11745452199) (lf 11745452199)) (node (lf 14430134419) (lf 1103512765488545886) (lf 14430134419) (lf 14430134419)) (lf 139654554370230)) (node (node (lf 88520954912905) (lf 102264782405656) (lf 88520954912905) (lf 88520954912905)) (node (lf 1107986125593821334) (lf 128657893703776) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14966939803) (lf 7969714098252183502870) (lf 14966939803) (lf 14966939803)) (lf 3326221))) (node (node (node (lf 13221798021) (lf 3457357) (lf 13221798021) (lf 13221798021)) (node (lf 725166411895472272) (lf 1008892085283848220) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 13758931139) (lf 1103463281693196296) (lf 13758931139) (lf 13758931139)) (lf 15772442819)) (node (node (lf 1433739) (lf 3473789) (lf 1433739) (lf 1433739)) (node (lf 129204227498147) (lf 819754096281436212) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912724033677) (lf 1103512761596231716) (lf 114912724033677) (lf 114912724033677)) (lf 139654017663150)) (node (node (lf 810733704834072708) (lf 1106032) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3959857203) (lf 100063612026934) (lf 3959857203) (lf 3959857203)) (node (lf 1531274456746983444) (lf 7010483398720960593928) (lf 1531274456746983444) (lf 1531274456746983444)) (lf 2105533)) (node (node (lf 10537361555) (lf 918817894384107544) (lf 10537361555) (lf 10537361555)) (node (lf 94905178115550791936065562) (lf 17046683760) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101305037) (lf 8781505947684724785178) (lf 15101305037) (lf 15101305037)) (lf 3195163))) (node (node (node (lf 10268778629) (lf 3162463) (lf 10268778629) (lf 10268778629)) (node (lf 15235080355) (lf 100067101294636) (lf 15235080355) (lf 15235080355)) (node (lf 1630405) (lf 1103512759717183496) (lf 1630405) (lf 1630405)) (lf 59930564976683)) (node (node (lf 5435957257) (lf 963853892201398296) (lf 5435957257) (lf 5435957257)) (node (lf 24741897609229) (lf 9371864822732938641460) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 1103486374122078256) (lf 6375989319) (lf 6375989319)) (lf 1007699)) (node (node (lf 100615985504407) (lf 123154631426144) (lf 100615985504407) (lf 100615985504407)) (node (lf 3557187605) (lf 9371864826031473524794) (lf 3557187605) (lf 3557187605)) (node (lf 122609976631495) (lf 6493920523659648335884) (lf 122609976631495) (lf 122609976631495)) (lf 141304358887615)) (node (node (lf 88521223397525) (lf 83570400739352) (lf 88521223397525) (lf 88521223397525)) (node (lf 12685107381) (lf 112158240014412) (lf 12685107381) (lf 12685107381)) (node (lf 15101321375) (lf 7969903260431649685546) (lf 15101321375) (lf 15101321375)) (lf 3211559)))) (node (node (node (node (lf 1138823) (lf 3178809) (lf 1138823) (lf 1138823)) (node (lf 4228112411) (lf 819740900799725596) (lf 4228112411) (lf 4228112411)) (node (lf 140200551833775) (lf 123153356210272) (lf 140200551833775) (lf 140200551833775)) (lf 53332287299617)) (node (node (lf 95118293082253) (lf 3441003) (lf 95118293082253) (lf 95118293082253)) (node (lf 56628540203047) (lf 139649520484396) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175328513094859710474) (lf 972858891627593748) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 7315742821)) (node (node (lf 10403094675) (lf 1008905281906409524) (lf 10403094675) (lf 10403094675)) (node (lf 4228259887) (lf 1144013269855305780) (lf 4228259887) (lf 4228259887)) (node (lf 123709085573325) (lf 1103492972668338246) (lf 123709085573325) (lf 123709085573325)) (lf 8121147495)) (node (node (lf 48929945329673) (lf 810731502655930392) (lf 48929945329673) (lf 48929945329673)) (node (lf 4228309015) (lf 13691125836) (lf 4228309015) (lf 4228309015)) (node (lf 8120967257) (lf 8781505939988143390732) (lf 8120967257) (lf 8120967257)) (lf 3482023))) (node (node (node (lf 2483134469) (lf 3162439) (lf 2483134469) (lf 2483134469)) (node (lf 53328528777241) (lf 10469900316) (lf 53328528777241) (lf 53328528777241)) (node (lf 15235326147) (lf 1144042956669255786) (lf 15235326147) (lf 15235326147)) (lf 141302345441441)) (node (node (lf 385035) (lf 3375481) (lf 385035) (lf 385035)) (node (lf 1351817) (lf 94566053871660) (lf 1351817) (lf 1351817)) (node (lf 59928551710733) (lf 1103500666699710496) (lf 59928551710733) (lf 59928551710733)) (lf 62129856929871)) (node (node (lf 83417800140907063963435012) (lf 14362001415) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040452263) (lf 918834387595395126) (lf 16040452263) (lf 16040452263)) (node (lf 5973368901) (lf 7453115184498247565320) (lf 5973368901) (lf 5973368901)) (lf 1007723)) (node (node (lf 972865490711134356) (lf 9371783742546483036184) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 8120623157) (lf 835684) (lf 8120623157) (lf 8120623157)) (node (lf 120960373571738) (lf 7969741119849947774998) (lf 120960373571738) (lf 120960373571738)) (lf 3260687))) (node (node (node (lf 319495) (lf 3342673) (lf 319495) (lf 319495)) (node (lf 1008894837821472912) (lf 85769960849436) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 56630687883331) (lf 1103472077786349576) (lf 56630687883331) (lf 56630687883331)) (lf 59930162274341)) (node (node (lf 1695879) (lf 3383707) (lf 1695879) (lf 1695879)) (node (lf 129205167055019) (lf 837768494790950964) (lf 129205167055019) (lf 129205167055019)) (node (lf 8707800064226900869260) (lf 1103490771497566246) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1144045712696787118)) (node (node (lf 47830836387863) (lf 983051) (lf 47830836387863) (lf 47830836387863)) (node (lf 12550840499) (lf 1144014369366933558) (lf 12550840499) (lf 12550840499)) (node (lf 52232775720983) (lf 7453367386077380771848) (lf 52232775720983) (lf 52232775720983)) (lf 1941725)) (node (node (lf 12550627475) (lf 963853889986805784) (lf 12550627475) (lf 12550627475)) (node (lf 855787295844221098) (lf 1008918473562914892) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 69825498701911) (lf 8781505950983259668512) (lf 69825498701911) (lf 69825498701911)) (lf 3326235))) (node (node (node (lf 1187977) (lf 3408225) (lf 1187977) (lf 1187977)) (node (lf 1351717) (lf 819749698234925100) (lf 1351717) (lf 1351717)) (node (lf 1777863) (lf 720652914447876108) (lf 1777863) (lf 1777863)) (lf 109412288167125515646877738)) (node (node (lf 9731940489) (lf 810733703893778460) (lf 9731940489) (lf 9731940489)) (node (lf 97318390292645) (lf 963869284357554228) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448519) (lf 1103496269726875696) (lf 14027448519) (lf 14027448519)) (lf 679987)) (node (node (lf 6715326495144419672198) (lf 139647305891960) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 33538661720085) (lf 9371954898024021098554) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976533143) (lf 7453151215494289850380) (lf 122609976533143) (lf 122609976533143)) (lf 140204310257855)) (node (node (lf 88521223348365) (lf 1143997876692516888) (lf 88521223348365) (lf 88521223348365)) (node (lf 12685058205) (lf 8634085150467459645526) (lf 12685058205) (lf 12685058205)) (node (lf 140202833862863) (lf 7674728344649111994430) (lf 140202833862863) (lf 140202833862863)) (lf 3326247))))))
set_option maxRecDepth 524288 in
private def p38095 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20041664243834a0912036c24300d93a7e115806503563a7a03ac61f00e93da632b80309ecf1e3c3b2480991622022104c065045606c40bf420784121d8c1034f65863e203e07c83469007203c4014f638c5a096a239c06908e53d8675c88309e1f1844785c5330b7d20d643d88349d1703d478747f98652017c10f8f0b0ff23a2a7afc3a10ff91fe63fc88bd106136f61ce839f1b79214e41b88528fab232c3ea4f5d805a116a7adc22b01cd3d66017845a9eaf05cc0974ea39d460b3a75bc05f1d6d1efe07e8e8681931efc0644f558b5e19327a9c11109fe039a7a8c52f1c5d3d3e0888f4d8a02039a758ceb101353d2e249864c9e9316a412f4f4780b63ab27a2c6e30a313d0e41f87a29e8316bc3214f3f9da2091a78ec4351e393cf60d9825e9e77016c0d1806d000a0a8275aceb501913ce61918e8a9e6f173c7174f3582223cc2799c841109b23344264f31811e0cbc0734eb7873a0aa23dcc05b01921ee446587a300e2001474648438ed217ba3dec0c91d6e05a2037c0c90f721ef446588bd0f46210c037800708c53cbe033833101cd01d603a8ee3048d3cae10f80851e553cb61d187fc9e57046c794c3a31dbd3c9e29280e69e4b00d404d4f239dc22012762c4e900b63b1274ace9501913c8602d800700dd1f0e3e180c89e3f016c0c681689e3b19e42504f1b9dc2217278cc2ef068d3bde0c68ef69e2f1ee406447a78f4e22f4408834a9e2b016c03a4f1381921ee446587a300e13c4623f85889d1b3a341514f0f83261ff245ac8d3116a1c02786c05b007201b2785c3cf08153c2677088109d0b3a1403a4f07831a03cc18e87fc9e0b016c0374f0380b600ec0374e9d8c36146a3fec05b1d8221ec3fe82a1001e001474e4ec180b61eac3e88ec09d6b3ad41534f018ed21042419c8a510653bfe03282390ae6060241ec8bd1079212641b88489d633ac406447bb8f760322121cee304853bf602d80eb012e01bc77dcee10f650b2e04382ca9df32384413c8d3104d3bde02d80f3042e090c0b38ed19d721faa184c08b02060c247684ef58e9e230446988d09de7163c0d985848f431e8443448c3918a230a3e0c7c101913a26437888511cd218e469886290033a244004ef1855e0eca3b7c7270bbe1dba777c359080e0f52741c1011d05237646f88dd102d3bb611b84289dd7140c07347f581fe1fd2751c0c91d46200a774c8cb10013b9e134866d05513b9645e87f89dc71fac770c8bd0f4d3b7e02e80c91d6e05ba412c8df10493b76087863d04bd1ec646687b09c5f1c043a78e2f11653b6e76b876e9db3205c76bc74f1c5e237276ace21110d3b4e3318e978e023a5c4434ed1809e02b275aceb50ff13b1e02f8ec69d631ee446587ae8feb022c02380ac8f37011c024820e8f271fd43fe87930f361e8c4238eb09d9f1ef40644ecd860a0b0a758ceb100e13b2e45e88429d931ff443d88469d8f09a41514ec5886a1192761c4350ace11aa3e6c1931d591e6602e80f5032603243dc87bd0f261e643d187cd1d8301b400181669d7f025c1a387b1101f23344074ebd81223aee27e80e69d673acc0644eb9917a1f3275bc7cd1d6b22f43de4eb38f7e39440b348138f36204a758c00708c93a0e04581ff1d051f2646587c89d5f017401c80f3031a3ab60368e8581923a143d147db914a1f6a755c33908513a6674c87f49d5308740b34ea791961fd23ebc8cd0fad3a060678e80907f232c41f4ea581921f5c751c8cd0f753a8619984289d2b3a543e04e9f823a05fa3e7c7cf114a1fea74ec16700da3a6e3e48e9991961e8a3e2c8cd0f893a5e46f88b29d2b0a84749c79b0ff93a4619e83b69d1f238444ec8d311393a363fe80c90f361f02745c26905413a263c9880d068d3a1e1a380c9101a3a1646587b89d07013405648af8dce1e7e3cf88ae9d0303442144e7f8e3a1db4711ce230e75109e28884da884b109c070842484ef09d413b87168f431e844644e7d8b9208fc3114e7b82f60eda73cc0a109c9205e38e8816902b234c40a4e7787fe052473ac71906ba0e32738c74f0c4a39c44684e738e521dba738c8d310fd205e39e876e84e31d3c1388816916f22dc38047e18fc22196462886490db237c4364e6f87c20f8c1b582e49cdb39a438b4e6b918a205a734c02b005a196a733c5db0142094c1064e6586720b8a731c33705c9398635885d30956136a72fc73d0ed61b9446e88df115139763108881918623144404e5b87c20f94047826d06720b9272cc57f0aee04ba72bc1ab023a053a72ac3f907c920be465882e84b3034c07182589ca72114728c8a50f9d393e1fb835f0715393606c80df0061392e3528e498cd2391e3a7888b04e3231446a426f84de09c438b4e458a1e039a721c5d709c1390638587110b1138fe016843d087e055c1c3871690ef232c43b4e3d823a054271dc5d709c9098606680db04b9096e13080cf04b538e654e83f916dd38de070825c9c6b04341a8463982860a44018458d866a1b722c3c58d0e1a161a317c6410c721d92314c62f0c521d92719c5db08021d92718c5db0ec938be46f88ce9c5b1a1419d82e69c5709cc1714e299182222646988889c4f1d3c40488b111ad3896290852901cd388e45f8e2191be2372600c59f0b2a300270fca3f07de2db270ec3f51535386e13983370561386635385c70989) (ReplayFast.packedGroup 6 0x1b6280fc13b03e5407616c869287af233c1ab882507ad3bd677a873aa0370b641ef4dc584da0b92041c089010637126f5c8c3113d371628984c68eff1dfc1f04dbd9b8a36f41d08deaa033194c33f50178a121b623f1c8570fc5405602f88471d963a4c767800b0545404e045810101cd40463b0876309b5403e2e985bea01b19cc44c88b2a01701440574413879e104a7dac10f1f6921063d888409b2f03dc07580f51b2d402623290079e8601c2802c22f021e3d32729c05d0ace2364729816ea0070c7c2055001863e1f0441a840a9fff17641084ffd9e863c127fdc047015d3fe619a8ff78a061b626e2cdbd1b893fd609282089fe7180c7f8c5330b713fbe118812503c13fb635a84e29fd70e7c0b3464b8b5e191632587550c893fa6095835f03c13f9e10c806c9fcb088c1d181669fc714cc2e885f10b713f860bf81870ae607127efc11f045207dc0f04fdd83c204b42dc4fd58f1a3f5274ac08500be0ca410f8e949ed319647b44fdb87463db2167c323059d3f6619983509faf1ccc3c14fd58b523f4e2fd86429fa3111422187169f9f21242314ea387fe0e2a402c087064a0f3c75142cf84d20f3c1ce8805059d3a661328f0d1d320a827e6c35d07153f2e08c8fa49ee70c8c7b94fc98a1611ca138c27107013f1e032823701cd3f16398878d0bf61e1a7e1c03509863c147e0cefb01313efe3d6885f0a353ef611c817e9f771ac434b4fb1885210ac1fd8fb09f730e7479c4f5b80ca3d6a7dbc0eb006a3c127dac63104b93ece1e7821f03913ec61b283e49f5f0ccc11d8f4e9c8b08ec72247f184ce0b343f8828a9f5b05440ac812107153eae30f85169f5310c42314fa7823a061a7d2c04306fa04fa262c85709893e8e00984649f43143c7cf4e4586823912771cf1b0a2d091677182449f3f1e047c94f9d87423aa27cdc35707a53e6641288ce9f2f212c3e187a3109201c400384629da318642af82451da205a27cac56702dd3e4e1a086dc9f23051414780309f1f0e542114f859f0a108a7c6c6970cb20a6a7c5c43908e53dce1348ea71dd20a847b982ce9f1315642394efd9d261eac78a48059dfa20127c3c42508461cc47c2c3410f053e0e39887829f0308dc188c11d02fd0c36188876106193dfe35288849efb0d043bb84288617013c080830b0407080c0564f7b8d621d927bcc781068210aa7bbc02b024e0e3414d4f7587423ce43e78ea8900309a404388009ee70e547b8c3c908453dbe7708f149ea71acc1894f2b810e0bbc7954f3b81ae108a791cf2300e13cae13388009e4b10fc21e87169e3f0d043bb842a9e3b1e3439885fb0f051fc63f888049e2f0c7475fc0ef007e0bec75f4f0790b2235277ecee51e713bbe0c68ea89dcf3a4c3d580709db7062478a43b983021cd41d943b187621c3c1dc4ed99d921192761cee100e101d602d807490030c6c4004ebf81063afa758c0831d613a3602f8e8c9d6b017c75a4eaf8e7a3b6a71fc0551c7d3a760798f3a8f2701843c94e7f842e3aba31cc14b0c7139ce2768e9c9c3b0c7c1a54e1981123c72421c4fb1085237e1948f2a91b7018477348d989e63b0a46bc73d1db1234e0418efc91a301a47a948cd842e3c7a465c2171e0d23160418f24917b1d0477748b78e7a39fa458c73d1ce501c602d807080e7016c039467f8e7e19fa33ec73f0cf919ee39f867a839302140e442a180be0a8204dc08301350b3604382cc839702140e541cf810a073a233c06108cd11960308464812f020c04b449d81121272231c06108c511ae030846a88d3018423442a580be0a92154c05f05510a8e02f82a2854f017c153416f80ba05ba0b4c05d02d105ae02e816a82db01740b6416780ba059a24dc0890935127e044849e8133020c04c48a78a263862167c087059d128604484a08ed71cf43b543d38e820f4a1ebc74107ad0f563a083d48edb1cf43b647718e7a1dc20e6c0850399229670e8a3e9143231445b4897918a225a445c8c51115221646988d090ab234c42a480791a6201a3cbc8bd0f2d1fc645e87f08f8f22f43e3484b91963c5a3c8c8cb0f2120e6465884a905b20e4416481d90722072405c83910151f9e41c87e691072214441486f910a21ba434c88510d1216644288588fcb22143f2489b9162228244cc8b11131215e4588856911b22c4446479d91be1e72449c8df113521f646f8892906f20dc43e4875906e21d242fc83710bd21ee43d88a68fe721ec3f94879914a21e2438c8a510e1208e45288228fdb22943f64795919a1e5241dc8cd10751fbe46687ee8e9f236c3a748d591b21d3a468c8d10e9d233e467874e9177235c3a748b991aa1d3a380c8bb0e0122ce45c87008f3b22cc38040158f3a00523cbc79700291e563ca80148f231e4400a406d81e6016c0364f6d879e087c192840a9e73017c79c4ea982360174754476f8e7a1dba731c08f1cc539960478e64816b022c05a40b1811602c21c7c719071d0e4638c8390896b024425a42b180ce0ac2175c08f05d50b8e04782e285cb023c17242e7811e0b9a715c08f1c550ba604782e89c5b023c716417f80ca05fa0c2c0650309061e0328186815f022c05740ad811602b2059c08b0165060e0328182830301940c0438d8e320e321c9c71907250e2e38c838a83c302340f04e4f8e32393a70dc0671c353dae3c687649003)) (q (ReplayFast.packedGroup 6 0x198a8c6c7110e16162a8c5c84d0fed46263288660a30f0ca479651858e3a1daa8c1c4ab0d21460635a80ab09c945fe21a849aa2fb0a143568668a2f7427478251798b8a188a804c013000a40228bbc131047a06ea47fc3fb11fd45d62019070a2e71e8c41f84629083210404c51718d4a44aa8b7c52f0a9d45b639286c30d4a397a6a6c1971a9945ae0c78d449a8f35340c58d469b43068c0ce81931b4145a615487cf02dd4206200908091ff17540ec820a91d723fc47543bb80ce019420c83650775459e033806506ba0eda790c7a9108a3c8423150038432400a7afc1931ebd1e4e3c982a2a2cb1c4438a827ca2c70fe41f0516184ca457e19582a2a2bb145c761cec310b93cf607180d31e79456e39987849c630fec718411b843a046c0b751598a6a455e2248716a2ab06ac0c0515386460aa28a8c5d309463fca859c5a90c8642cc712514f8a121a2422484b4a29b12642de5141a0464502508c8bb113619ea4c4ca11027604e44c44a11933a04dc50848eb91d604ec47748ff826e04e447f514b80ca060401280e6a293230444486608fc302541fa87e0a28f1c7c39d51458e6a1c5a8a1c6530cc145062ec8648a27f08b4852513d8e3a1cea2a2c6fb0a8a199a838c5c520e144e61fa9138a27712ac271485990b2223a89cc6af012a22ec42b84caa0cb1cd42c24f078d4a1af432990650cf5229e2e38f07114d44de35d86550cf544d620086b501560c4a3f0c1f50fc215527aec0191eb944ce1a286e6a263222c4564dc19b920e746e051178bae445a897c72d0caa38ba896c9270276242a6e6c5c506b2101c8784d8d8ca238ba6c4cdcd1b1a12e46c44dcd897612f46e6512ba14e188a894c2850701449e291864ca24b38843b651178122022c3589116a2471c04890c8690a9d447e04081c0a23b176c27049018d5e240288dc6dd0d31259e2e88966a23302040e151178a46138288ac6ab122120664468818a22704c410751118e9e1f9c0f9510f8ca6198a4b3c091011a17d42de49018d5a259a478c901026e04ec478490191da04e4480486b903a21aa25fc4bf12c124161fe8904a20322ec3cf86e49053226c41448af915e22ea87dc8bb12cb22343304935913619f225fc4bf126a43ec497840712c943ee06a80251b22061a814d0290cf943d676b876ca1e31d041f690f09b23024404685330c0a1702482c293062912fe880890501aa035c21190f50b8624d401281870122022c04683ef0a663f8c2e085d30bba15cc30290fb127a25946ce8e09097e235a6c7cd911b1d43d606a8025220a061a6d4cdab03d636726c8d0f51b5207ac6c84d8f9b1e3742886c8690aa1442e2fd8646a213009400b871902ad441e6ea8ddb03ce3672882c091011a3c2a881c0351e0a3bec4625101811602344b0910522021d543ab91029e77035479d5105811602343af87612207083474f820ea20343f438c83ff20fd43fe045808d0bb2094410650fd925e0efc48e50fb8b3e251a3d0c7a10aa140b681688b8a1f341742a750f78e7623046d3c889110a1bd43314d8f9b4e07b46c750f583ca079c6bc50f39d36059a878c6a30592233c41283d2a1df09e413d8716a1db417c20080aea1d713c421a846b1e661282874c62d0c21439e088852a8f23017c1328790a1cb13d421a866d08d5438e3368468a1c312d486fc5d320d9437604484f31095436e19482271d9d43661328288a1af052c1c950d58c2e17b2869c23307ba0782868c7250ed9433e08690cd845a039a865c10d219308bc07350c7865e0bfc13682e2a15308b485450c58d4a41ea46ec8dd117d430e29a857d088a1c5a860c46f006142ce03290b2a17f14cc81750bd8ca6199a85dd0a501ce02341f250b9897612e46bd50b78dce42d63cf88c69ffb3ff423141959b0606546b550b380d2161a858c50d0f0542be08781011b0142b6275900708d142ae01a84bb013142a61998422a14f220c46a50a5811e0ce407350a38d621a4a850c5d5041d427e08b811b1ad942763ca87a48f7b01743de509b80ae00c284cc78d0f05425e2fd8424a12b034c06887810db5200e18d834710060b2a166c31b04ce0bbc16650938dc60d2a848c231024a061a847c35d07fe0e32846c23307ba0ce4211508b87ba39923f1c7e303e5422633e908788060b141ef508588520f6c7d8508385921af46fa50818bb602ac108507f8baa1d9283ec6c31cbd36fe1cf8dbea0f7194433150798a5e164c2a850778ce641d643e8886a0e314bc8384ed38ca23b4a839c74d0b26177c3b7862311cf220c47350718b261dbc2a8886511c541be0a4838ca0db14cc2dd4159823e07820a9c1590032054a835c6bd0ed941a619c842aa0cf041429550658cc2418e445889ea0c322ec3cf86eaa0bf0414058505d90d2235282dc4ab1fc541660ec905786be0f9282ac8631112198437d854ea0a71134820505186be0e32827c1d9041d413639a858ea0970d7481f50498e6a0ed2823c0810389411645d889b0cfd410e1ae838ea083148c730503f8e6a05ec1da503d85b2395281dc5d3095616e281cc5d5205d40de3f288d4a06b129c2dc50338e6a05ec818c5ad0b1140be0ec85baa05b21942a8502b8a261a9c26350299126233a813c59f0aa2153c098844d0422139411e85110c4d40961fc8764a047094c12580e68d071a0c3c150218682) (q (ReplayFast.packedGroup 6 0xfd453752019172222c8d34279a402480c8fb8e63012209e28aac5bb16371c1c3b24279a05e0fec0ec90bf041a039407184ad1c9a16ec1078e6f04f21c348aa8b1a97d314240734aa597d21ab43558aa497d32af43578be8a59f1a8c3508aa2a59b09440aa52cb9c4e0bf2900c02b005a4802522c5cb0b8a173452252c9809e02ba963c5cb0b9a28ca962c81907014af64478891103a21a495e8380a47b48f450752c389fa190a960c6a1257f1a7c5cc52bd8dfe155295dc6a10d3e2faa95cd1a71c5244f295bc6a10d3e291a95ac8690aad4ace3908bb0a5630efc59b52af81260c52956c4490cb54aae29d81df0b754aa627e84b4a54f206c40e88690e9e1bdc2aa52a588321ccc3c3505da0ba155a951cc1d0b26302a950c8c10b2a1cea94fc5ad0b094a76220850509694a6e2d78256a5331c9c7574bff8b2a2ffa94bc73f0ca61a7c94ace470cc5284639f86530d3e28428f4d1e90b0d4a4e3988716a5230f0c4e2528f84fe0e02946d22f226d4a2e071842a9103188c440873aa45348a457552899fbe191a943c3bf12554a161f58b6ca5070fac5b7528187d62dc293fc3c3139549f63918b30a4f714d401852798aae153c1be8544a0331a7c80c52778492039a912c24f02a9409e2ed88c11192218c4419026a42f485c91246659d2e199293ac55524e721a44475271a4d22bba937c5ab0b0949b6388870b0b0949ae36188b6a4d30fcc520526790ca0dec2a85037a06e07d2932c8690aa9498e32886a521f5498644e925f91561b9292ec7250d861daa92dc417076949665e786c31791495e1f98a3ea4ab0fcc521525386523d7a58ac6bd0d922c52928c03106da493e29b8716a49b122c321524b8a6e05f48265249827604e44c051d7a3ae070a923c6bd1c45239e3b788e722f149162ca8551248721a4464913ca483232439d523f8d7a22da91ec3bf14312c6e1db842a95f72c6c3b78afaa477226c472876ca47304ec53552378d86434291ac22901cd48ce1f98a36a4631cf444288c1227948be6f59146a45b418c331522b8d3a30ba914c3f31479489e460873aa44b2b641f78a0ea4472f14910c3bf1659487e139833705d5487608f8156a43711642725219880e22f477c876ca08b1cfc34f904487af0fac1eb50458ca641121ebc74107ad485e1f583f3144944461f9813b222148561df8b30a427484c34e869f1785484e5e092118d4a2f3a907cc3d0d4a30b236dc33b0db548362cf859315fd482e114825c961b167c2d089a29617482c585869d1619482e352869f16311f862e687e0a2bb03dc8ae51398b9e44e2904c05708b53f8611c8fe09f230a5c7c84ed184363b42402c21f100901d607b80749eef04747bb50a781f2429a8cbc725232d3c8607b8f20a40f14cc819509381fa424a86dc05f21b5090e0798242a1ab13b486a50ad81ee42b2729c2251ca5104e19284129d170c747454da98d3e36a22b6c7210ad946ae35991aa813700fc04d513b8442073a885c5d32275436601c90d8a1c713e487150cf8666433a874c22f21d13fae3c6910a9f87088c7f540838d4e020a739c0f11f85387607d8e729c3303e470e48db89e23862421c22710850c9e19388da91b3018446c51fb8baa47ea8dac4e9236946062ed9180a2ab08ac8aa50bd8d3e42f289bc69d226d41be1ff906ea40b0cfc1584f7984763de283cc5c520f143b608290eca17f175485f4fb5845e3ed2462c0eb118947961af91e4a22b1abc88a4e2b866e38aa8fbd1f7240602c2817c4b5005e111c81782e884b306cc12c520380360074900c2e501ca12d28ffc75f0ea61e0c3c4870d07ba16ea8fec66d0f2547ee0ec85bca3f31d843af81d90b761c541f251f781a2034c172802f096947d6287833b01cd47ce2898620a3e31d041f588baa3df0a1417e51ed86ca0eca8f5c88b0cc547a68328e9ea3cf16b42c351e587ee0f7a037c06f000200347fe42038202080a8f1c6a50cc1402680482a4a3c303d43c951df9d363c128eec715076d476e0cc80371fcd47661af83f707c1475e0c28fa7038902ce08280b2a3ab0bbc7b251d38a120cec34686d88f2740243c951d1832601ca8a9c26922a5473e39885330c0a16128e6c60520d9472e1f58996a3931e343c351c780a6055a6eac3ef146936a622890bc8adb1654297856c993b0fcc1fa8a7292d736a46ea4927924e25ec485896b0276114464e4d4b9b4235540c58d4aa38b1cac3908727187535160d08d4497df1a9486286630ca62fba8e1c3e505fe396a8e0c45117e1234e01a88d2a37f44c437351bd8c3e146a8ddc26506520a827fdc0ff1ff506b6024811d035a05428dcc23502b1388e38e8e230ed546de2e2859f21ed46d621984b90935398e1398e62a3670ca41ce8eb4a363068c0798f049faf10a47eb8422a35f1ac432b84a90d2146b62c9859517751b5e13582b08dab1b5407286d6a3570b6418750778ca243143619076a35301440564da59a96064c6d251a78d5619828afc66d22bd467e2ed8210a14f07b48cf463ba14e189a31ac6350c761d928d2c3952119468e11291a18ace05a28cfc2fb012d46762e984e0a3370e8c465409b85f6026a8ccc2650541465e3618670a32b18bc0e14ec784d23a326b2c3231d8d35066b284bd1a81464e0ec836507c10eee39983ba848b091478651918f3a22fa8c7c6530d3e) (ReplayFast.packedGroup 6 0x2f6413d8e630806396c2ea936f244a4cfc20b9363094645448fd85dd0ee21b249708c1107e24a6299fc3fb26c217540ec906927564cfc3c79154a7a3114495a8da8a79f1af417a527d8d5a1a7c563510fa4fa443c9e783fb15ce0efc9aa8b2ca79f0fec9aa835f165a0f0483789c6a4fb443c5e251919d2e41ea887d37723210be6306878285eb1ab417a8885119e4a5c45588930dce0bbc9dc42f585f222ac444889d221e0bd49dc5191a73a46445dd8a93176e2e949e78ae4a3232af49e9939d07f6076499d859f0b8a4f4493e8a91153229dc390852f0e7e194c1aa91910e7549f62e2828507e246dc96a927ca7a30fec0ec933b15d62b44571873f0ca614bc39d930711822b8445a835327a14f4e2e2939d175e2f4454e8aef235a14bc39f869f0ca60fc487c88b908a241cc5d08b3506ca4f460ec85d527520fec9b08ddd1cb60f941f093271cc6107400d827b244a4d8a9e7d1ad0e420a1435693cd8e7638a488753cb8b4616544ed53bb9112218c88793bb0aa14f261a88103021a08329e3c59f0b4226ca397c72f06aa1c02892d12511514f1606488790bd14b7e1b292de9bbb0fec0158ddca65b4cb457253c38f3a221c88753c1814e467a9d7c5d503b20fec25393af26b14efe12f939ea77b222c862507386aa1cbc4504e8fa0e64cf48384771a7723a3c3b853bb826209fc1c8463b8a2618ea916c27f07150be632986e705e20be491693b8957b47fc55e5347a68e2bc2404c285101148ee91d93b98ca619f2405c3f115290bf614282fd1016443a9dbc1ab0b1509e62ea81d904f216f29dac5d503b20fec81c85bf26d64d9a9d9c73f1c8e450a9d8c3f1050a45f417e880b901622429d7c147014e083a53aca7520e229c29d5c5d503b20fec9b0906904924cfc9d553ad8baa07641fd835f23b24d84834933f045a4eae2de84d5041924d645d865312694e461fd81d927214ea630484a30b794dbe1fd936f264d4e9e30684710b0d3c9e28e8f26a74b15549399142a74709fc727507f8d6e41fa9d0cfd108e54e7e105820d009a05529cec3fb03b20d7c9c8539b81c614aa9ccc5352525109e24c8426a72f168c4e253958a6a11bc22553938a6a1c5a9c8ce5b1c9d4e3e2ef925ca71b0144107538b8aa24cf4895506987ca41a41f0536f803600ac9b75389889a43e29c3c5cb17c54e1635e87290ed54e0e44288e10ed54e061df8b5a9cdf10ac737537f8e7a1cfc61f537d8a0e12d29bdc13117c14de639f8884a16b4d0c85a91468c4314442ee862097c3082c107810101612ad637890f895432ad435086a315412ad65f086af15694dde30290bea6eb4cac57753738e3e19548c89146a6e31ca43b6536f82aa4d329b6c3bd132d4dae06a933ea6d3128c26d53678a0e184200fc08d003e4d6a9b2d35907bd4d8e011827d05b6039a9b0c08d004e4c9a9afc10f1cf12d6638e87230e3e2d629aec6550d7619f2568c7230e422b429a6c3fb269a0f84116820aa6b70f841f1808f26b1383e046808f07c537760ea93269bb33764707861f1bb9376630c86171bb1384e6ed8e0d0c36384a9acc36b06da00c29abc08d0116083a9aac36508321ccc96f53538e461c84594535184be08329a7c5990b4a270a9a6c20b041e040412f43bda6462cd41de89cea6970cec3c253498d7a46129a3c3f1153d2a969678aa4a1131954364908921a139f673e86a30d3a2b229a2d3450d421a8c5535345958e1abc5fa4a7d8d461a7453e507d8e3a41f29a1c6c30dc94c2e710930aa6832eec1df8b2aa67f038411d8e6ea2271754107820b23ee128c8094809917222ec735880907020bf40499112a67b04c411e820aa6770d9420c83e0a6730d9420c83de898f144c04a84c69cfb30f43548ac69857177c73e4ac58ca24314443888d1c4221f4463925d232e15748a34abd958a1aa43528abc958b30ac3568ac4a66f01340564807900e230299ac17f0b1d4cce1f88a98a6631be41c0532f87e22a5a996c3f11525282e1f88a0aa5bf4b7c1ef532b87e22a72994c04d020602b2993c3e507c20ce4172532581ca4a2a991c3bf0786269a990ce290e754c7e38983dea6334c645dd4bf38e3a1c7c5f9531d8786271a8ffc69f23fd4c6e1e08acea63317245204a5da63229342e38a5ca633173c2e48be4948f4c642e385c9148d4c665ee85cf14a94b4e36492d31d1e434272ece5d22794c5e1b283e6a45f1a7c91792d2a62b1ab44425121a242223a989c45117414c469018a0ea5d70fcc9754e798bb639e2987c3f1050a3922986c6ab08a243e2985c6c90e4a1daa984c45120a94b561f892d4a60f114496ed2dd10ce153a982c3771c5d4c0e08080aca3ff1a8c54a51f9911641ea817c75f23f240bc28491fea60322ec45c888d1cd64bfe1c086fd0cc54ad695a888ea5fb105c85252fb8b9622ea97cc1dd083a16ec3868786a5ef0efc53b4a1d8b8a287297ac3550e5a1e72979c45d0ce14bc62cf8b0091cf177c47352ef8a664192976c0e104ad4bae1f88a00a5d3171451b515587f607648aa522581420834912820ea5cf14cc972c73502f61622971d0870ed94b8658f86c9162d4b7e73191ec8993132442c8666a5bb22348a152db809e02d296cc73d1c91455e2239156a5af071c2dd4bfd8b2a167c5fe52d5850a4a5a967c69f259d4b4e32a86c90cf54b4622891a6a407)))) (q (q (ReplayFast.packedGroup 6 0xf9499383e10a3e008c97e42db87f607641f2932726660b6c88944cfa73e133c13c827b221e094426a85910bb2148c7378e8e89ab13547b3827aa3d700949664f678f1a17647b3910f8b464db226ac59106be40bc1fd827b0f1a176429186430c9a17fc129929926dd133e13c939f09aa164413d83fb099e1d4c3a88e6f0c5218bc88787152071133e13d85d907f6499c4ae91eb0e2a1c249c084cf0ec947ae13d91eb244139be13d85d907f6076499990690e2a40e49c08633012239bc06e933ca66709ec1fd936b04961912933c591266609ea26ac27b09aa1c5493353338bb24ccc326536f87c24c9c9b783e4a21f09ec2ec83fb03b2443c106862909a247ea9cfc2790b2209ec291939f06be09ec1fd93ad0c8a4c6c9d553ad86be09ec1fd824b27570764834539f86be13529cecbaf0b2e273a9c8c58b1f7a16129c5d13d25661cea991d091041529d69918a748cff0b1433f538183b216fa9b7c02321494d8e12581f720d14cce128933e8cff126433f51ef81a2033c2154e2795860a1458b4b1984a219321dec6530cf50bf69c08b1884f309e417e835f06ca1dc417e835f0e121c5413c827b0bb20fec93390390bba389c1de93629c4f2bb49238af0900f0ccc2154771a42a2baa17ed391157a09e41fd81d909aa0f841f2877108060b140498e270b960bf41fd81d907ca4c9c16d83e115da2e7c88983bf082e2cca17ec3fb04f24e440ec84d507c2100c1f282c50ee2024c55e8e270e9a0bf45758bd3153247bc403913c9c4f4ccc5768bd715360fc48f7873d1c4d4cce17e8aeb266648c45e942fda47e4d1c57882fd153d4c76958838aa16f1af485b913c84f309e4384827b0bb20fec98e93638d6e1d9413d878d06ca1c542ec83fb03b240e42df85f70be618cc04884b5041a39bc00e80d101614d862d49126a69716ac1288feaa67b0d7c1b6871507f607642df93af273d4c761af8715263a2bbc1dec3650e2a09ec2ec83fb03b240e42df85f7012239bc06e93af07794c76933827aa59b005c0aa9356a4cf17d481c4fd38f1a3f4a85fc5f1217d497e564828516393776444925e8ee3377413d85d907f64c9c106820f00364b3213cc4d524ce2a945e883fb03b20f941629327005e0f84201827b0bb209e42ee85f3096a16fc2968bd90ee21af45fb85cb260d4c6e1fd81d126d52b1e3938ac70ed5499e6ee827b0bb20fec0ec8e5b07c24c9c1f2801b0672444c2fb824b23f6082c10684d10c960e2c0aa52258e4e1ca45a252218bb20fec0ec915507c20f9473385f30bee42928f5c3fb03b2443c1f08415082e444a8a6c653050a0d549e14ed79dae48da895c8e10ed9444e1fd936104f607649938e670046039c25185f323f5443e6ee827b0bb20fec0ec93ad275641a4125939ea08b3a5c862502f87f610740e883e0a03343145e54f6784a23a3e2918f54980b1aec17a4ac188364d2c1ef48e78a4e147c07344d584f61e341fd93610bb207642fa83e1264e4be48fd91550836008c8178e672752039a13dc4d5176609ec26a8bc084f709ec26a8c0511cd29c698e8ae691cf239c88783fb03b214cc9958a71264e0f9439a871921dd239e2e284d504f62ff488783fb03b217541f084031d1e1a8c5608aab20e24cf44734e8f87f6076499380231d1e0f8420b8415221e4ed429683e50baa135413d8bfd0e7e4e44573880b11aa21a42a881310416444c11e912b23f53a3e26a827b27222f82602c36506be2f869108ae689ab13541af8be0901302c410644d5a21e20241b883fb03b217545388e5b07c20f949b784d5082a398c04093c905852bee2ca8c049013202457d8bb69d1307641f04afb90122bec5724a7194e24caa57dcafb04f62024837939695f709ec57d869f0e3a0fec822838a95f720248878bbc958f3a242b54a75a636265a3dfc31f0f7d20264048f67272229c66ee83fb03b214cc85f85d507c24c9c2df86070c06105400d8023005e12d491290ba90132b1c538827b0ece0fec0ec93b507c20f942968403058a20242cf85c514ea1a7c54c4a759522177c3b788d724ce238a404c5c507e20a1435685d503b21cf41fd880911721bf48f54a71958e1d9c13d939107f607642ea83e108062bec538859911ce4cf453a4afb87f607641f282c507c2100c2ea86ad1d1e17143b3873d110a22ec46b88e11136177457d914d20313a3e7478ae29ecf2b1c3b38f6726570fec0ec932b217d3d9e563876709ab0fec0ec85d5276a0f841f290690e0e4dac11685bd04f2083426a8f66a67f0ef4577512b8bba44aa995c60720d14b8634f93cca5630a3c14b8030a53307dc1c6527da5622bc2822c27f27992b1e8878bd304f6443c2cf85c507f607641f282c50baa1cfc34f9391268e22e48228865093216fc8fd852d0bba4e2a13dcbc51776443c2e2939d24fa4dfc1fd81d90baa2f841f083e504f6100c1628acb14e62b1c9959045110a126447085bf0ede14cc5584be18baa076488783fb0e2a1c3c1b2836d276a40e42df91050c06181c73780dd01a24efc9d784b5253a00745f080b1041a06e49db427b84f62f4273dc7351cf509ee0ec83fb07ca4c9c00d83e1080649f4887937f0b8a4e749ba88b910ca17545ec827b04f22f842ee81312532114475786f10aa94a6696a8af484f7443c93e939d07f64d846ee81d907c20f9416293270036) (ReplayFast.packedGroup 6 0x4f6aa6dc4210301536680791b9a37216e2a6bd055244d535616a8e54a9a7013405a5409a81200c2a09c50f2825534625591faa99f1cc430787869b2b08d46ca54cd8ba616e2a65c05b00ba01846a94ebf863e3afaa64c75f0ec20832a63d4a31e1903fe39a817b0b15011e02380fea98b101c1ac83d2a9871af433e54c1823e048c2dd54bf811e0ceca0c54bda8c227faa5dcc110b2e27e29b5c70d26d552e65e68b69080e2cbaa5bc4f923f952d60758070a9671b5436c850f0f0d52c619d82eaa95f190c0878646a95b17344424ed989f23b62a55c4f904ca3b662188ed89aab063c0d181a71aa952a687782e2a94f08cc1ee8fdca94b43bc73254a39e120d1aa50c2191b65527e21a84f108c952760948186a93708d40f05499847206128b5c19b047a36848b5549784ce0bbc4014f2b9aee35c47958d7486df00bc016836f1e49525610b8f3f02cd079e043831b05de3a1a01fc1e7007e02626f4c3a11bd1384e244848d0c9937666ec8e12a7c304949f054938a0a11042395491a02a1194006c00d00263a32a47cbbd13a208fc52146cf89f61b3aa46c4ab201d522e2e885f50b75522608e8182a58717cc96185b8a90f2c9c1df8ae0a90b05ec0e15483867e1b5aa40c0571eb20a6aa3fc4e90a3151f69df803102860e32a3dc3f7072149162979244a8f31a94a3bd0f70dde1bb494a54758e2a1c3c2c454738b46167c4c85471957216844c9546f8d7a37748c7546d89721b928dfc6c3237e4312a35d077073a51827cdc2c51f3551a627682270f7d519e35286c30cc2221c710887d246e19cca32c403053a0ecaa31c4b30b71518691b8ed52189517e3b18648a8bb16bc999545b87de22129edc653111a226c9ed8662a4c3498433d545980ae3662833c4d120cd4ed630293b4a3c30c748f054579112218c442866906fe1552a2ac6ab17e9514e16f82d104f53aee114808d021e3aeaa28c22903c13d1607e8f449e27016c789544f87423ce2a26c4f71f51512e27594498ac23ea27a6c10b00c608ec7a65447811e0cdc073544589e210d423142438c32086c1214f95844a3e5236dc68d0db5510e07a8070a8831ea478248a78d4e229a81cc71507c11dfe387870d03b240e41fd877e8a63479c4a04117822e14c42b5543f853e19caa1ec3c3123150ee0ec83fb07c150e627c82651db150de14290c4a3e7171c8f9543586ae0fac1ea54338cea1b62a18c27f068a0b0aa17c52f0ad150b63368e229bd30e7c6f44dc3889a144424b4db980d2019c0328dc91b7219b46e152018ca21aac90051338f3e44caa15c06700ca1c4c38583b6a8531d041ab879ca84f0d4c3ce509da13a01c2a12c52f0f431e8439d54238ace23329edd31104fe0b14187501b87f2406a9dcd01d05b24c7a80ec6b32039495692a8af0a0ef1c9483b50a7807a429a849c3212125104e10f84129d170e8474551138156444a9b7c3ff26dd0ef634f83bca70317549c053a98ba64ea2988c69f2771480e1f99202a5d74bac98851438d3e450a8d5c3f92355026e077809aa2171ac488540838b8e020a897c5d127b539be2ea8e6ea0a30fdc8284b8d8e7a2e32800c73f225d3ace02e8eb29ffb086480044df866a0d42122c0f30489137626f875f09b93c861ce91ba9db319b476c915e919b06347908e51119a00440018ffca8231e342e894108b3b1c842ce873aa8430ff4149838aa83f16ac7f5541d87fa1d92a0dc363071950660878eeaa82f0a4c7275415894616e2a09c335219550462fa8648a81f02040bd85ad0381237646e913c9bc302340458de0a81b022c04884e2a817023404885bea8134ebc927540782e60eda972c17b25ca1c548244fb18142138200fc3fb011a023c06a80d71f62007a07fc0ff0161501625f81c2a8074d045724ff38baa3fca99fca75267d5006389870b07694ffe156827ca7fb08ec2144ff3a21e16fc7f9823501cd4fee0bc81c2a7f3048c10753f780aa05529fac03103aa4d6a9f9c53508954fc61b28e7aa7271cd49c953db8be241b25c6c7410e7e2e329a8c08d011e0f926f8c5c50b962f926f1c14700b1378606580d526a12f9e2e285cb17cd366604893da9b2b08ec1f04d939b2637c46cc82f71bc5364e6c982ef05f636526c9cd9305e637829f7c5c515254fb62808610a7d717143134e6f83ae39ba9f4c32f05cd45162999144a7cf3c3c2de53e5865e0cd434953e3865e0b8a9f0c23103014f7e13682e89b4b36940ce818b1aa94f76118812502fd4f6e21d80309f370fac7cd53d9876e0ecc11b8180958f056c5635367a6ce16fa36fc3410dbd4f269e48acaa7af129c26d43b987720ec29eac1d30b754f4e1f68b70a79b0edc0948716a79330fc1648b92a49f1cd492753c3828a00c29dfc36106c600c29d7c367275d4ede11c81c2a76b14cc88753af86d200c23b5c76b0e4a2f2a9d6cb6f080e2cd2776c3b707660ce4776539d899e4e729d5c7350a6e0da438b511d815644729cfc17b07614dbe0a48392a6d71c541d9533d93a22f641e18af0a667094432252fd8e4a2d5a966cb590e7501be030806ea53304840918716a44b1c74912527781a6038c12f5267845e1842910c24f24ed444e2ed8feca21f17542dc4f6784d22012737c53b0b7513563538ef4899f16542d189c285b714e425a402384f21644267836504f60fec0ec82db1cce)) (q (ReplayFast.packedGroup 6 0x34c46728c7119a606742a04665856e0af4160810d002206242d68d3119ca31c4669854181ee3c341be87a30f4a3a9c3f78f2121b2343c1768fd88997317c24a8cd2854b11c42c541bd81ee03d467f41a184ca0a9204cc6ab0996216433440118b221d6c38187510e0e004447881a10a9615042a481bd02721ecc2cf87b7013227744f3858508f6190a04cc7b7002223c40d0854b0a8215240de81390f66167c2c8875b0e061d4404c866513b623dc4f286470c8647243c1824b06823892332c5910eb61c0c3a887070b0a11ec627864313d621044f44099802223c40d0854b0a8215240de81390f66199404c47b7802223c40d0854b0a8215240de81390f6621cc09c85490a82152c3db89f1013327dc39e837d01311ede33287b713e5199638e873d0ca20df41bb86648f6f1cf41bd87b7138d21ce439801111e206842a585410a9206f409c87b30b3e27bc2f889e490831a944204873802223c40d0854b0a8215240de81390f66167c43985fb138921ce00888f10342152c0de81390a8215243d989e113ba21cc4dc86a50e820fac1be8e4890e71d443ae87030e122b046ca859f0b221d6c4ed88f70bfe53d23d9c1bd13ea278c3d989f90ca227f43528661110e223471091f1137a21cc2ee925d0c0a27fa439c9f50ca21a94330888710fa164438187510e0e161422e8c4f232e4bd44ff92a5278d1ece2c889e311fa27b43d989ff0e7a27d40de89fd0d4a515c455859113c623f44f687b313fe27d4352873d0f8e169c4fc831910e61b0c93188130dca1b9c1f880fd068d06f62c887030e321c1c58688eb124a2bfc5878b050f662c7458b8b1f0d4a194439286c30cc2221c710887d24ba06f433848eb8e322c342c887030e12168c4778999133a266c3d989a1133e1ce44d2946726d921061bd837d23f222e23e3d4f729f2094c30147b38eb63f1478e8fd31fd60d04a7c941889a722fc71088c711321c0c383919724ba06f622e85dd0b0906860d084d3002206f438c88eb131223c42c8875b0e061c243d989a3161a152c4cd899f0e721f1c4d2946713411f1e7e28fd30842107c71247b78d4a22ec446837d21891ece008813b1301134e00884d28f5f3a5c33044d389a61c649b646038eb61d4485980e689a71c642d181f9827204dc50a41bd930a168ca7d409986f6392a008c5910262020400881c4812f3d0c039403d89a6116a008d505026216440409503037a53843ad87070a96004401b803d18d2315408081f904b900462a585912a061c1c38194e90b1605d4098940f2a0a02040de94eb29c206240088c6b18d2121c63784eb012e097406880e90202043462a8c651f4a180c21d85b708b6316c25b811903d602643d987af0f6e3b2c77087c70faa217c09f8f452a023de463b460398aa31bc3ad87590e3231b427084bb0c06521c09d8af4812f31a4098875b0e0e025c0fcc1f90b7e134ca84409783c63154301809718d9180e07894450976210204bc75d0eb634ba008c54b29d25414a7080810312164403987a30f4a20fc3d88011092e345408785011f6a14aca2281e3096e345c8338c8b01d60262008d5032a0a180c2c8808129c2540ca74854b031201cc3d184870f4a1f143d888390a92541409881bd281e00446288d2101ee025c12e81e3188a323c0fc8cad023204fc9a0837b0b3e2f2c5e2926317a931160f18099096e12eca848d1e812f062438c80d1020204346478fa5188a32b40f58fcb0132025c66784b705da5202622cc8f1a421d6c3ac85b709c2347c22d84e9097610bc24d40118b220204a70950329d2062403987a3107e121c3d6885f0f4a1ec43ea87070e06162c0ba8131281e4d44a8281bd29d61d6c3ac8cd101a203a4080810d049e3e94694845b096e13842db8011192232bc0f58098802315242a58719215a13ac28b851908c6167c00892712a16498c3a08c49188a07ac0e6550b8e322c3c09d8a5e9a535114217843b08c613ac6944fa58036015c670c2b1058533463d1883f288a1e943e2813104ba039c0f18ce12a1234a42758463085e004422d8fa500ae3342a84c75b0eba10ec22d85b7271933863ad875d08b2115c0188263055633842698d2f8b6e083a670c319107e51147538ce121c60a84697839d06823432a74d5050262540c2c8808129d154160989503281e1644a7087030e0e161438c854b0a925414a83c59f28055416627871917962f145ea8aef06f6498a87dc65121f5313e23b8c4ea2ab1d6c3a8875923e245545bd5503a9c22e942cf8baea9f71c64a7d5501827604d409e807318d6316c633837d288a3ecc62f8c6d18c609b4a2c54e1aa0209442f894e0aa031d6c2c887510c860944381870708f61614a7054678ca2519aa7fc5fd0c8d4ece34f93b2a9fb1c0c3848ef0a9f72bfc529c13b14a553e63818707045e08ac2c450b38bf242caa7bd4eb0eb61d44323864d0bfa3892a7ad0231c4a1932a79c59f0b4627a2478c1310eb61d7438c935711e153c62cf85a313d553be0bf94ed80560ac20dec7030e0e05e42c4822f037944b6098875b0eba1c649ab912ca6a31c243ae9350a9d71c0c383806500d2162aa74c57f03814d469a884bea9cf168c4ee54e58a52538e12a864c930b1c644cc813b1309538638c8ae3027628d2a6fc7290e7a101c1f790f4a8db1aeca369136a9bb0d3c18b53db868a) (q (ReplayFast.packedGroup 6 0x361c6ba87811c8a0f747404faba9ee018404484e901f6212c42d849501f613a46c194ef1f5553de18e94f6aa0313ac28b94ef891e42e2761c0611aee03f401c80710f4620fc7538ec31ae60c74132947f0542361c1ca850f0a1236146bf90dd288a089411085591ad642446b64ec39aee03f401c80710f4620fc27387a71b0e143c2848d851afe0224a2285590ace15746b58d83036653bc9f083a91ada35e410f8ec2a9f7061c6b54f4d89ee3d346c254f7857235ca9eac675059a35d28a5d3d5091e10c46bd4e95858235da083c55929ee3a546b5822b020d3a562b094f4820f041c0d893e1030a452c6b68395066a0d0419d833f092635dc6bc8d751ae6360407e82691d2953de2878d850aba53d624a8d82a9d703dc0384ec7810e3b1aa74d09309263602849d4e11022424aa70c66d09f23b2c77284652937004c8af547f81fa51ce19594b69e9b13c42758d7f1b0202447a654719d1635aaa33cf151a713cb66b581951e594f9e3b386108f4f35dc19080fd296e35cc37182b51ae200e43d38070a7ab0ae415f8d73287235c29e3cd8526db16dc6b64e6587b21004732535f89de03dc3718fbf1e293df67be8e450c85261e4c3859f13154d461c58e7500a60542940d28115e14c864e08ae107862e82850d0a1264229ba88cc5ad22314d062cf8bb2a64342841f68ad8a62f2cb42038b669b6f29dc5408407153d15de2bb857d04ed35668fc89d10b42168c6124d4d9a9a35640c98db69a9b06a46a65241a75a2f628fcd3ad0b3e2cac2038b64a3972ef42cf8bd89e130fe478451bd948204ec5775179952645ae2cf8a9ca2ab51cca38512d8b061c5a88dd3af209144560bc81c0a2071cd42c450b38baa4f52850c3f107d62a0282bc5db09b536be8e589b6897b415c6d784bd1b01415e26184b91afd3b0e18f8f1290df03dc7618f488ad715ac4379240a01f47046134fcb842e15840b64fb589d646f27d2c0eb22053e0e0268156807b014401e4f5980aa055a01ec43b00793d2625c947e9e37006c7ac451b81ee146c78d8f049e8715842ae8ca89e13395411983de9de709343224e97849a191a72fc27f2355368609581e09a8f36848b58d469c9704ec2aa4e3382924d5a31dc5c70c7534c6045808d214125b62ca859f12d9242606a80cb04b907d61f88095027607d2483c08d0b2a167c483912f121134be29785950aa134a6048808f011a0f8c1f387630e2a16fa482c08b011e241247dc5a311f523e62d188f89a4317647b54d1781fa525a668c8f507862472480c901222a2a3a662d10503020ed2657c08b011e3d4a656c0d901aa024404693e699431ad47194c918dba1a52627c08f011a0d9472a4c458c222c362e885be95ab023c0468419262d2b0606c80d70122023c88d49f7811e02341fc83e293e3023c04683f720ad277629985c093b70a4c9b749c58e7e1a842e78884934b00b429c900f1343526c2dc499f947e290c91b8a3a933b4c848a1499b87f20c0c19983e50466039a30ec4e509c2113424c8f068c2b1d2430a861d1cbd26661fc898905aa4d924c4c03103be4d6a4c2c4a30be616e2492c2d907f246ac47ec315020602ba47bc3fd05260c3a475c6051f05066e1fa85c9110904f609e88eb11ee0df41bd819b002204c44398ba7010207145d685af28f217145d248f7833604f40988873175d23ae38c8ae3027a066c09888738b5a411a2a0c1792061132e2289142833704f40088541033a066c26545418a8204f4008887311d623dc1bd837d124a23f42e285f1138924963ad87510c9227142e288fda8f2273247bc719132d23c630d821b048d150638c88f10a82268a478c13d033a066c00884cb997e125462e413d827a23c409e84cb0a8121061a086928a8304e44e744cb827a2f542a085ad0022132c09e854111e20df489687091a62340ca7c94eb19a61b8c69a88f7108240fc6878b35073a0ad467248f7849e04ec52048f18e322bba420c3411c8a039c28688408a8304f438c8aff027253ec4f18251180617141be837b181608f40088c170d4a30446d390c510fe22348bc85dd22a904f609e854109960044098871915c62b9c2d68d311a060204a078aed159e1b8c391873b1182231c444889915d21944477d0c50ce609fc14e82c2827b150409883bf027a2eb4a078b32827b0efc2a08131027a2e9ca078b2c827b00441bd837d28f21a942a0813d0b8a1534334888d118e451c47785ad0b5e2e92477cd311a3211dc2478d23215a31c22a0c0110eb61d4443988eb0a820dec1be83c3139a51e42e289c50b521ece2f886428a83132c38c801111d64cfc1ca88f10eb61c0c3848751132e2464576818b033a04dc50785410b521f1c1298643194e0abc3d983b28a831d6438c854115ca041c6388c6f0a26122c9af8ae091d71c644e183c315c521ce4e3871907862b9a42ccf092125210638187071de51ede71490c48f6701946818d310e3239142bf8d351a461b8c8498ad510220ea476590e319c9150638187090e324cfc12f822d04560ed2265c54109961ecc1be87030e120af415b8ca1076e331433283a116891ece38c8ae289971504265871903662b8c008837d057a334a332c3bf1651132e0088719057a270c0ce84cb06fa2b8a2a0c0110e061c2438c82c1057a0adc33285410f660ecc99f47b3821a08b47a44541821a) (ReplayFast.packedGroup 6 0x3aa46c084eb102235cc1098f3f1b06237c6b780fb119a159c6c2823b046a35e46b6909f06520e8c0428eb3031a5462466cea91b02237c6b784eb01f6233469c8f3f29e9237e7548d8109d620446b98015045208bc1168d391ada36146bc80f70ace237a79fcea91b0213ac4088d730ac23cfc6b78015045208b469c8d6d1af203dc46f4f3f9d52360410980fb0c3e064479f8191102235cc7e591a12aa13aa675484931a713aa67548d7904763614aaa82371ad608cc84f822d1ade03cc243847b1af635f401d91df23453aa64088d7304260ca47548d6b046208e41158d6d1b0a35bc04280f3230e55643f49538aab320446b9805f0426212c27b8e9caa73091c30c84911b05461ea9c8ea9aa7a20446b983a30652084c8c38ea91ade03cc7af51878fa23a4c4088d730746084c8c391bb01ea35c415e8d76aaab08b411b8d6f031a35aaa9fd53f102235cc02f82131d5a02146b6823104665552aabd0ef05d555567968d78aaa30e8c6bc4811902255446b78015045654ec69c5551aaa6068c408d52d1022553e07c80f51e3335bc00a8d3890233c644088ee12aa13c66aa782b51ae2386c6ba831b1e3146861098237046608ec6b5909f23423612aa8d5512aa70ae469c5551856e0ad46bb8d7101ea3c32aa7c2b51ae2553ca964ea9845608a46b58ea91ad9553e15c8d3900720e5410980f51e0a1e8c41787c92a6e55346bc5537845a08dc1198d6f2a6e35aaaa6c0f5063e531c20582ed05de35d41e48e2aaa9739443d48f14aa930ad46b85547832634e2aa2c18f1add550e2768f12aa8308ac0d38d6e908b21e4422553f9b0606540d2822b1add54f60d18d6f045654ee0c98d6aaa7335ac11581a31add54de7778d6caa6b08f40ad8d7903760e7c4d355338a1a11ca761c237030d23c619f851105720adc15a8d391aee365c6b88039229635f427594eb0f461ea477488390fda54c40718ec30a1e35bc6c281a311e154c66bb833f0db219d41668d7523a654be6bf84350941452e01c851108ee452c6bd867529d61e8c7748839059a35d48e98d7f097a13a4219849caa5b0adc6bb514b867e143436c4ff5886a119223cc39f1ad5041e2408d7c802b120c6be80151af23a54a7b82b91ae6452c6c382bf1ae2124c247839d233236046bd87ff09d610c4424810708c5005615c822d05820afc6b98d7104ca00546bb831d23321ffc424914b1b0e0d047a681071f52123c6bd420988f236020d8c4811b0500566b883951ae6017c1d08d6b1fea08240d88d6d022a06142478483092602142ac8d7b1afa360402284eb08623f3c00a552b879e073aa94c22300ba0e8c8b48ecf1dbe3b9400782a8a2d300240059168aa4f085c10c95259ad60ea46bc4e7f80b639fc4258d6b042a08646b68d7907524242a91c1111b0213a427584ed1afe35f46c295218afe524aa8fcfa11b0d3dc60c4818d02fe35aa165c31b05de3dc4165551d856e0ae4a8dc7a71a7153ee2ac856729f5546624a8d38aa2f1f2470d8395075235ac0c9816caa2b15fc6c24c4584761e043468c44aa273d7c6b9550f8cea0baa7b7c0911afe124c6c084831f5635f2084c0630212039a207c767072a0f2420c840f1af112166c284850aba360c0d98d6f04363a9c03e83950312016c0748f6f1af20ea46b98f150f521fb4a87884b00160a82a87c21b01d2034c06780cd1e6a543c6c04f6f843620bc03e8173072a062402d80e9019e544ca598d770222360430d82471ede1faaa89c085017e00046b6840b00da0f24a86c1e303c112166c2817b00fa20fca868d6f00d607140c480e908c6001c2188f051af61ea43f69513090a3602a89c21b0312543e30d8246aa1b42bc12a81b31b06185c2ae8ba4a967086418f884a9dfb474c6ba47f9810e0c9476741b58db20ad433a8f2a80fb05dc0328189072a139c0da8d390ff201f4a598d7d09e213e477e8d7f1b0e35cc048833f01cd52ce0bd950d106311ec6c047f982f61fe4a868d808ff306d469c84e702f605dc63c84791afa543c27b84f109f236146bf8d870c5620c43088d730e661dd42d983a7067e1c5c34494b2836b06d43fc4e9d88f635f2418c06b018a031c273851102f605dc0c483952a1e35e4a898d6f038a18ac3088767082220c47708ee51d39544e03290af1df93cd618e83231aee3cd46ba55118a061e043158610aa1f05ec0bb806509ce13c427b84f91afe36146c380910f023914308862b00f91fe60d8950f1b021fe46bc847d1afa13e47a683411b0d543e0bd950c80fb05eca87807d0389543e857950d89d64db62748d7d292635fa3fcc7f9021607123fcc7f903893bf605d80c709ce13c427c8d7f1b0e0244073833b1aea09a477e82a08ff305dc032839509ce11f46be84f109ee13e46bf8d851b0e0244073833f067635cc6ba87f926d954160d98efea1373c9484d550380ce31e47868f051ae200cc135803b00623c946bd4fb5831206a477f8d829f5703ec21a806109d2022403182c11aee53dc7d5884f10ba3b3c10c821b042e08546bc8d851ad635b409295031f6a360c0da8efeaa07023427486e31b0e391484a95018cea1282a77c3a91ae53eae27480fb00c20224a7b8fab1b0a086c30d884b10b654027d5c4e9086a3b2c23294450ab23b940318fab0432085c10a8d791ad635b40469091072a0ea46b9866d1e72))))) (q (q (q (ReplayFast.packedGroup 6 0x2c8c3fd8ee510663b3c366841288c304940948021004a003c23080e901f6039c3eccd8109fa14042e044618fb235f403081251ada53b41d48d79043e049c0948c79075e1c5c1ca80850172203c6c384611b0213ac3e08835043e02e40158f6d081635d41e4868b296111860928d6d29da0e541d48d790fb235f44078d8700c2087c0b9817d010a02e40108025001e50642818d6f01ce042c69c81a31392270c2308e84901f018410f808501720084012802b001e13e43e08835102654746c0883701ce42bc0888d6f1aee203c80182ed1eda0f241718d74906f360410f80b90a023c046c247df856e1e9a3ecc12529da04a40be802d292611cc28585c0817f12841e4950e81730c6401580bf01720ac23cbc00f1f2a059c0b78d850ab215843088d830c5a551205cc395017e030c05c8115056e35dc18f8d79075235acaa981931d51127e016802b240a1a241b4924f2a650f661ee8d6c825f14ec09740c1a2c6398c1f340bf863235cc1958d87017e1b646b983231aea0ca46bc80c107ba00b4012802100324d6405f832b1b0e00ac63c868b07b2361424f853724a21604097449f8a7631121eccd73064635d41958d870d1a35fc33a83291af203041ee8d6d07920c746bb800f004a0c6405f81091a7200848678d6f1e6a3604063811522761f643ef8ee110a6128424f8007086a42e46be84750fa6360a060cd73063a35dc0078025063202fc0848d39065235e401090cf1ade3cd46c083231aea0cac6c380c7017200b40158c7905d61a2c2118eab06d2493c3c08fe51b0a04a4a998d6b284635f205fcd73065235e418c800f106e10a41958d870a1235fc2868d7d086a143c6c280211e6a36041918d75063a35dc1948d79018e030405f8115005a006401283c926b20f741ec8d6d22761f643ef8853094246d433a8d7b238635c413287970072123c69c48378656361c2848d7f0a1a35f421a850f1b0a008479a8d81064635d418e8d77065235e406380c3018202fc18c811500561d9c36882e505d60bfc1e483dd1ae235b4132913b0fb21f7c3cb8837007217ac69c861b1e7d3cd61958d87001e140c79a4fe58efa1a2c38b4f6f8f061c2c3484f198a121a2487045e98c2e13b441b84771af6146c2f445e79a72185c27680fb08ee35ec781851b0f4621dc2f4451b80d2185c07d82210436089c6b68d6f1af202340d48f030f5a217c40884410a0a433c6bb84730ab2141401d861709da03ec781851b0f461b8c43b8d871f261d9c2f34eef80b6185c27680fb1096216c40884410a0a3e249e24eeb83120602768c05d00be53bc6b54ec189de13e427a8d811afa35fc04888d0800735bc074818d042e0e540078ec1106a103c0018ea9aa96059a001c18d042e0454001909f2a1a01b270ec4ef065a3b3a466cd751af21e8c7538fb890eb19b40f4481181f614446bf84bd09d2145a03ac1a500e9201619a8eea8fa703cc0d28f048f731ffc75388490f4611940038072853f236c6ba4107820e07a615b8d72820f041c69c84eb01f60184007866d1b0e143c19a86d91f4219d46bc81e91e62039c6ba808d04d220146b641e9865201946b582231ebd041e00780151ade3dbc7d58d7f0a0e3cbc0848d73066a19b46c3400f9d52360407d88cd1afa20446b9800f09da361411c823b046a08bc6b58d791ada35bc1d181071a72063477781b19ca21ea48c341919e0635ea083c8cd1afa06c44088d731d52360400784ed1b0a08ec6bc82391ad60e8c1178d6f046a427c07d861f03225252007cea91b0203ec4088d73042631ec14f8f191ade1ee469c8fe5001e35e411b8233047635ac6b6909f1b0a186c0c781071b06157c76887bd02d207a419587d310be21d441b8e1d0a2e169c86a86a7295a1c7489541078f7234e44668106801f3aa46c080fb053e1ee469c8fe51e3235bc4668d7d102235cc02f8213065203243f6800f1ad608e46c2861b048e1204aa08d82801f20446b9805f1d52360407d8fe504260ca47678ee5119a35f41d182a9001e120475991a18322360a7f2cea91b0203ec4668d7d102235cc04280bf1ada08c411982351ad635e46c295290abe06c23dccf191ade3aa46c080fb102235cc3dc8085000200246b68231046635ac6bc818d23be3f92771cf150f461f247ce47b99e3235bc7548d8101f623346be88111ae646846c384771af61ee419483231af235d411d955523a6361478184bd0c363b8a3dccea91b0203ec14f88111ae6084c3dc51a19d52360407d88cd1afa20446b9805f042654f41958ecf1dc2461e7818fca9e333aa46c080fb102235cc1098015045608b469c8d6b24a635e207dc0f701f63c6279fc0151add0a7e4668d7d053e237e2418d38853f237c4088d7306520a7c6bc95552a9654da46fc8cd1afa237c79f8fcb88ee35ea79fc03b2a7d237e466847f1af923367548d81102235cc10984eb119a35ac11b8231047208ac6bc8d6d1b0a35bc194808501f63cfc69c88df0aba360c2458d7b00763c4a46fc8111ae623346b582371af20ca410982311ada02147548d81045635bc07d82391b0a017c27580c910f23b3c765861b01c6038446f85ec9e7f3aa46c084eb119a35ac1188d6d010a084c4088d7300be08ac6b780fb046e35e419480c910f23b3c76582391b0a038c07084951b06157486a88dfa1c61d9c36e8d86919b) (ReplayFast.packedGroup 6 0x1eec216c0fb1061104e0928d6d017e072c6bb83331af20cbc6ba83cf024e0454120c7d7039d072e0e58d73024a35b405f833d1af20cdc6ba83cf2a9e525caa441cbaa9e072c6c284fb048234e4a7483d1890635f2120c12700be04946b6808501723b3c76587c11d26003c1208d7d0cda457c75a8013000a0e542358ead0ab206240c24241824e04946b6808501723c4c01d8fca8397072c27784f90bd5072e02f954f024e02fc0928d6d010a02e401687c11d26072c6bc8127024a35b404280bf01ca00b41208d7d0cda46ca0e5c0e5067235d4134915f048235f2093c0bf01ca03440928d6d017200b40108025016e088410a821f1b0a35bc6bc8e45002a0cf46c38d391ae60904a5b8d7c817f04946b6802d017e072c6be812704423614120c57f08e5049e0e58d7d048235fc0928d6d010a049c05c94930aea396423b847b0906360c6c28d7b1b023bbc69c41cb8396361c0128021001e02fc07380e908c235cc0928d6d017219b427c83d08483072c6c380250042003c05f80e701d211846b981251ada02e427a82411afa19b41e8c3d11ade0854a4843d181d2096600a94b71a71090605f802d08e609043b381cb1b0e13d40128021001e02fc07380e908c235cc02f81251ada021409380b90ab239646c28221019221e42f742418396361c27a80250042003c05f80e701d209046bc84611ae6017c0928d6d010a049c05c811504b235f41e8817d1cb210b46c283c904423a9489d43d184b235f405f83cb805a11ca12cc1cb1b0e11846b9866d07a1072e00780bf048235e42308d73024a04a4093802d18f2096420986771afe072c3fd87170d1610ac6ba839502fa3ce43fb884d0795072e0078241039635e233bc68903961c5a209c259017e090436f8d7887a30094010800f017e039c07484611ae604946b680b909e2524410a8d6f002a1e4c69c4259804a008400780bf01ce03a41208d7908c235cc02f81251ada0214094812701720454016802b18f21d9c3be87810e2e361411082591afe13cc06487c10f861f6c43c8e9310a644ec2f783c90ab20f2c1758d751f1e3ce21e5c675094254cc21a8d7c84b31a2442141cb8efa0eb421540bf88c235cc20980bf1aea139c02f81251ada021405c81cb1afa142c282850d1b0a35fc6c382210cf21f0c4298258839711846b98413017e35d413484e700be04946b680850172045463d87d91b0e143c2848d851afe088421a80c91d9e1f0c74687db1d96214c335866f2276072ca2284a109360f2c1e885630cee3cda3ecc26909ce04946b680b922be19b43ff8ec7109208844078d85086a141c6bf4413824a04a407d87d8817f139c2308d73024a35b405c80bf044208546c28d6f0a1e142c00a8d871afa47f469c40bf89ce11846b9805f024a35b404280b901921f0476787c30fb63a4c7658853017e361c20985051afa19b4a4d880f89ce1192209c1251ada021405c84e708c235cc02f80c90fb61f0c42980bf1b0e3b3c7658115005635fc40782eb079244ec209480f9afe139c04280b900be1f0c429867504b1104e6c2850b1afa19b47fa425989ce128421a84331f9635f205fc4e7022a00ac286850f0a1235f46c28d7f227610d405f424188c235cc02f81251ada021409380b9022a00ac201821f04820f9c40787db0826139c286850f0a121f0c6be8d851afe214c89d8435079e09642504413901e1f6c12083e7024a35b410f840308c235cc0948127022a00b401587fb106635fc41b8412906700b41208845106635f41f381251ada021405c821f08c235cc02f812702521fec3e18853101e1f6c2018115005610d4a808413882654ac6ba484584820f9c0928d6d010a02e410f84611ae6017c016812702521fec3e18853101e1f6c2018115005631e46c288451afe44ec1e78d7508261a2c33a8717094210d46be85832a6521166b68837108712d42e985ba906f017c33a868d1ece35d23fdcc790ff6361427b84f31afa35fca998f1922591fee63c87fb106715fca99480f84820f9c0928d6d043e11846b9805f010a02e406486cf1b0a203c27584e91afa54846bf480f824e04a412081251ada087c04280b908c235cc02f83e70192139c3678d8518f220c43fdcd7d09e235fc36c86dd0d121dec38b46cf89da13dc2f5c8311af90f9e0108025001e03a407d80e70a063602120c1251ada087c20184611ae6049c05c811500420094015800f1b0e0f9c07480fb01ce360427f850109fa35f46c28d7f0cda1da43fd855d1b06090445188510d9e236c12cc675082635d2120c0fb1b0214046c280bb0fb621e40e585eb03c6184c12082591add1fee872884510850f9e6c381251ada087c2308d7300be021405c86cd0f8203247678e9310f23b2c1f385590ff635f4336846b00263ada3fdc5590afe210c6c243e7824a35b404280b9043e11846b9805f0d9a1f0c42987c110f63a4c3fd8d8507ce19b46be949308f635fc23b8d81236a35ea1f3c769080611846b98127024a02e401586cf0cea104c6ba9153072a0f9a3fdc4611ae6017c0928d6d010a02e410f86cd1d9e3b2c3e08e93005a3f246be866d073a0aa67d182a88d9b049c09284fb09f213d46c28d7d1afe3964a4943e7824a35b420184611ae6049c05c802b082635d41ce83e688270bac8b182e487cf087c201805f010a0b141e7915307ce)) (q (ReplayFast.packedGroup 6 0xac40648e510f2e1e0439983b48393554c0b48d7d017e35ac2b08d830ab2049c6c2812d0172045401583e70392085c1118d6f1af2104c23c449b83be10a223ccd87021611ae0b487df1af9104e287878121d10f9e0938d85021235b4193c0890361072675983950561042e0938d85025a04246b681691afa02fc6b5805d017200b40108025001e360480285011ade039c10b810b1a7206342db8d7f011210d43dd8f47109a00ec01c849b1af635c425b9208825b0084012800f01d203ec07385011b01049e0e4812d072a00ac0938d73039f0cf4158412d824e35cc0e4833d017e35ac11281691afa159c0848d6d025a04ac05c8115005631e42f78edf010e02246ba8d7f07ba487c158868f07561c5a0e4c1271ae617bc6bc81691afa045405f8d6b08263e5475c81271ae608942b381091ada04ac02e80b900563b7c3fc8d75066e04bc1588d87076a4124399876912e5049e28c81271aee05a46be81c91b0e19b40e780bf1ad608942b380b9022a19dc8b48ede839f05a46be80bf1ad6045419783331aea35e41d185eb1f2907260938d77017e35ac11281691afa159c0848d6d01720454007833507ce04bc3de8edf039206241ca83a31ade35e4086842303aa095a097c1091ada00ac04380891aea04bc6bf41c9824e35dc19a83e7017e35ac11281691afa159c05c81150481049e05f8d6b044a05a46be856701720454aa781271a7200546b781cf1b0e0724120c18f0f7907260158087011235d46bf81c90d1a52c20e7d54f017e35ac11281691afa159c05c866d001907260848d6d02d235f405f8d6b022a0f241ee8d7907463e547b09002824f553c093412f8d1a077c1754127817e35ac05c82251ebd003680a800d08d5042609382411b0e04bc6b980bf1ad6087405c8025001e0cd41f381c902123d7c69c41c98482361c05f8d6b043a02140b48d7d00ba02e427385090a1e1f0c6bf8d85109210d42b38462824f02fc6b5812f1ae60e846bb8127025e35cc0b48d7d017e35ac0108025001e07246bc81cf09ce13ac7a680e7215e34e44658d6e839f35dc0e48d792a9e09046c380bf1ad6087404281691afa02e408a8021004a003c76f85590ace15846c28d830a1e39143c0951121d2125408941c9824e553c1208d87025e35cc05f8d6b043a02140b48d7d00ba02e401581cf0f76157c0e4884d1aea0f2417586750d1a54ba0e7c1691afa02fc6b58021004a003c27384eb01ce360408590af1a72466c6b741278482361c0978d73017e35ac10e811506820cec6bc8d75079e049c0e74241825e35cc05f8d6b043a05a46be80b90cda13e43e782411aee553c36683a308f235e2120c7cf02d235f40978d73017e35ac10e8115065e0ccc6ba8d79079e0e8c12083268f9f05a46be812f1ae619b405f8d6b0f9e0e8433b47cf817e35ac0978d7307421b360b48d7d09f202fc6b5821d0172021402e87c310921f04749812f1ae619b4154467782d235f405f8d6b022a0084012800f01d203ec0738d810a0213f46c28e531afd04be09785efaa9e54b2097c1c70bde02fc6b5812f066e0cf41988d751af235dc1cf855e825f02fc0e3802b025d17be0b48d7d017e00ac27c8d87067e04be1588369025d097e316825e839305a46be80bf1ad6021410e811501723b7c2b08d830ace3614759818900ba1eec3eb8ffd039235bc0f18f628abf05a46be80bf1ad6021410e811501723b7c2b08d830ace3614759818900ba1eec3eb8fb3079e078c7fe8f631add146605f83a11ad511e619983391aee35d4aa78ec682d702fc6b58021004a003c0b5416982d220c20b5cfaf022235e479783a31ae505a6016816b08e602fc6b58021004a144407d84791b0a15bc2418d39032a05a40628217044608746b78d791ada433c6bb84771af63c0c3d6885f09fe14642db84bc89ff1b8ca8f449f807621bc0d8c5b71afd05a6016816b08e611e46c2856f017e120c69c819501f615646b58115036205a223cc0fb017e35ac11284ed11be00b40b584730ab202fc6b580b9022a127c0b484790f79127e05f953a83970f746ba416b82d60e5405f8d6b0056039415883a11ae505ae05f8d6b017204540b584e70a16141427f8d851afe3604112808901f63b7c2af819188fe360a0b5c0bf02d639443d484831a7206446b981cb1aee127c230d54f230d072e012800f18f2072c19888d11d8211846c04191890634e40b58e510f521f4474980b9085a06446bb80bb0395064605f847f08ee06540c843cb879601c2216d44307970014150416b817e35ac2168225042e36146b780151a720f2c05f8d6b022a15642b7819502d510b605f8d6b022a059c2169546893f11fc0ca442d802a12048d08d6e839702fc6b5805d01720454016849f06660cbc6bc8d750446021c0e5842d1d9d17ae3e79152893f02fc6b580b9022a0084012800f01ce0424074810d1a7235bc0c6821702ce3acc23cce5100025102230c4e91b0e35fc24f86d8882702fc23c41cb9d723e240b7411b856211cc1ca85590235049e3ee88351fb502fe05f81cb1b0e0cfc6b983411af20cec6ba8fb9017e072c6c381251ada0d046bc833b1aea0f3c0938115048309043fb41cb88261fdc05f81cb1aee0cc46b983331af20cbc6ba84611afa0e741934461817e072c6bb83311ae6017c09381251ada021405c84130d9a) (q (ReplayFast.packedGroup 6 0x17400790931b0e14242878d7f1b0a022421a816d0f82212c7678e930f463b2c23194fb0aba0e541548d8282db0174007821b044a35bc6b58015025634e4a22884710923a4c3d68f15079606240b7412d844a089ca92411b856e11fc285805b18f235dc09684730ab215fc2bb8d6b032a11843d18ee10f920c9c158811b072a35b40b682231af213fc24f8fca864f03ec19e8337067e35e46ba8d870446021c70e412d887235ec01d84411afe142c07d807110de1b8c6c3833f02590b3e1e4900284eb3f846c2424184c60b2c6ba406b856a35c413a87a3107e0ad46b882750f4620e477480031b0213ac03580d301960b3c1209530859f0ad46b882750f463ba4a228d7f056e0a7e6b880d301a235dc36c91d327a909d601c825f81d201c212cc275074e0ac2120c33f0b22019c02e800f0ab215842ae8d6b1b0a060428790cb0389072602e800f0ab215846b583a9030d06d618e954f00ba003c7708ee51e2a10b40c4819502df0e540bf416b9af600ec27f886f1afe05a63d68591063a553ca4984770ab235ec2f48d850afe35ac0978d7909fe3a2c10e849f1ad904be6b582231e5904b63d6885f0f4620e427484771af642e42198f45093a50cc6c340bf80720c84aa794b700e235cc3d180671dd2003c19082cd296e35d4a238d7281730fd48804003817235dcaa78503001e124c23d8491090e34e46be8d831af606a478a843102d21e8c774883f1d4e000c087812d1ae602fc6ba808f297e3d6c0978d6b018a512205fc10f0a0601740078f39289e0e546b581871eb6156405f8462825b003c0339447056a1b646ba8d710cea0b32001c4931a7202e4281816b1ae6000c096416b8922124c0e28d6f017235dc69c954f1b0606a478a87a31d4e20fc0b484871af611ec6be84310a06144402e800f02d635ac032817f03020e542ac8f3908c635d406280bf072a0c740d1954f0d7231ec0b78d7b007646c403687a90f561fb44118813048e0f141a3834b0b920fcc354910082df0c740d1954f072a3a646b8826d00b6017402b8d99006235fc21c80891afa13c474387c105da20d436e840f05c505ae1d088ca800735dc6b781a301a2553c15a86dd0db235c433a8f0d1e561e8c70d882f072a549c001954d2a4905a6aa7834106760cfc6bc8d751ae60e7479c8ea70f46124c69c815d83523c52097c06300ca51c469c412d9aee553c0078067067e511c0da40b9892202e403180651a7207040ca88f28173140c6c18ff90cea0cd4088800f01723cc40468d751ada124c24382b71a7235ec6b981a900760b3c0398d791ee61e8a095c05d001e15642ae81810366360a093c05b1c361b5c6ba8d71010e0c9401c8eac81933ba40648d750cf20ad46b882cd2a59032627a952d04e60cf4044805d068a553c15a8e1b07523b446b5884b043a35b486983dd2116399417580c78d660c5a05dc43509ea20fc232866d1ae651142ac8061011221d415a8d770f4e35c4aa78d81109639fc6b78511215e20e4033800f044e36142809447053d02e60888804816f34e405d80c5018e02e405f800f016e0cd47a740bf812235fc2788e9c8173019ca8940b79ade34e46bb80b709ce003c07380b90192000c05f41098fd63b843e940bf9ade34e405b80be819334e40c69534817f139c36e40b989ce3e7a05bc33f068235cc8cd8d7880bb05a46be81091ada017427b84f10362361202ec0b7024e36140958d87025e04b40e480bf1ad602e408a805d1ade085c120405d816e04ac6c3812f024e361409681c9019235cc0b48d7d017e35ac02e80b90042009400a94131a7235dc7cb816b108e212474987ad085a057478a416b82d235f40938d85039204246b69445036104ae05b81271b0a05a46be80c91ae619b409681c9017e35ac05c800d042e09646b740b7839203246b981271b0a04246b680bf1ad602e408a85b71afe022405b812b1b0e0d046bc82231e5104ae05b81091ada049c6c285b71afe07240648d7302d235f405f8d6b017219b4a9490eb1af219e419c8d74816f03940e481271b0a02fc6b58115016e03ecaa78d811aee05ac19a832f02de361c6ba87cb109a04aa0e4c0c91ae6049c6c281691afa072407d954f025a36046bb80e502d60cd41978d871aea19b48a9918b025507260b48d7d017e35ac2b08d830ab203246b981271b0a02e40e48217044635bc6bc8015082634e4a5b8d86839302fc6b580c91ae60e841938d7902d235f405f8d6b0ac2360c2ac81271b0a02e408a81c904be361c09784132a8a3aca193c1691afa02fc6b585611b0603246b9805d01720e8c0e4825f1b0e04bc7678ee11dca0aa61e5951884bf03246b981691afa02fc6b5805d017219b41f38ecf1d963b9415441c9824e36140848d6d064e03246b980bf1ad6017405c8ecf1dca07246c3833b1e7235d20e4c1691afa02e433682a68193049c6c280c9066e35d419f8d87010e02e41988d772a9e02fc6b5805d067a35e411187c310a604ae0848d6d02d235f42db88db1afd042e0c4825f032903260938d85021235b405f8d6b01720454015800f025a03240858d87025e0ac41ca8edf044635e43c0849a821704ac085415f83263c52095c2b908d634e2064c10b02d235f4064951d1b0d032605f8d6b0392057c0b081271b0a04b40848d6d025605a46be805d01720454015812f0a1e) (ReplayFast.packedGroup 6 0x2fc6be806901f600cc6b9831d002a34e4aa7800f04d235d417f8d7b0076088478987a30112002c7538d7f05421414852839d1af10bfe05f84771af909a609780fb006635cc18e80151a72553c02d80871d9e005469c80fb006635cc0b68d811dc208846bd80bf1afa11d40da4221807653aa104c2171add05b605f8e9c825f02fc6be88310442361407d80331ae60c74aa780151a7205b4104812f1af202fc6be806909de13a46c38d7f01223912110c0fb006635cc18e954f002a34e40b68209025e35e405f8d7d00d2003c27684fb09e636046c38d7f06823af2104c0bf1afa08846c284ed0411088605f8d7d0ade082405f936c82db02fc6be805d001e08840b68180844302fc6be805d001e01f40c3816d8afe1b3c6c2416183660602095c66d000502fe05f8d8101f600cc6b9831d002a34e4aa794b70007000c6c340bf88ba03ec0198d73063a005469c954f001e51fc0b684eb1b0e02fc6ba808f0676039c0328d6b0256058404491d31afd058602d884b1d9e3c4c7cb87a31dca001478a8161054104ae11182691af102fe0198d73002a34e407d84eb28fe361c22e816d00ba02fc6bc8341025609a46b58fc7011a02446b68d7f0442085421a8d851ade1e04a8286df036a19d442784a084d308940d8cfa11b0904ae0198d7304d2021c27580151a7203ec18e954f00b60174007884b1d9e3e5c3d18ee50ab23c54150818902c204aa05fc0331ae609a404384eb002a34e407d831d2a9e016c02e800f017e212c7678f970f463b942ac8f15054206241d1812b830235aa05fc4eb002a34e407d80331ae60c74aa7805d001e088c6b580bf05421ffc75387a328863c540038189030215647e740bf80660e746b940bb802a04ac69c4033817e0cfc6c380fb0176360437184ef066e35d4043833d1af20c6406b80672a9e005469c80c91ae209ac0d88d7d00660a2e08d8d848067005469c805b00ba089caa1884b0066216c1a541b1868a0054a8d412b90b253aa05dc0bf01f60cdc6ba8087067a35e419f8d870632553c00a8d3908f6121c6be8d7b09f200ec0388f130f46089c10f80bb1b0a06c46b640c980720bbca518070817f019c007812b1b023af46bf80c9017e35f2064c12b106102fe0958d8100ce03ec00a8d39001e03246c28501288e35d40018d870cf202fcaa440c989e202240958d8101f6553c00a8d390006361c19080c91e26068601c95488193005469c805d001e04b411382251af235ac064817f0f463b6a095c12b1afa03ec1a280151a721e9c4788d8683230c6c1a4412b81f6553c00a8d39056a046c6b88d85007213b40958d870dc611840c8412b81f6005469c82b5229635c207dc12b1b0235dc1f380fa825735dc23d80fb83d235f407d84871af610c40018d872872041e15e8d7081f704ac0078d8101f6041c6ba808f1e5e06846b94107851635fc6be8d8103d2041c00a8d391d8a211c7498d64851735f46c084eb002a34e407d812b020e003c0488f2f1ae606841458d748343041c00a8d39001e0cbc798835100ca0bfc6b58d7107420682145c3230f2504ae6be810701ca037c06c80151a72003c15e82b71ae235cc01c828b1b0e45843ff8ea710921e8c8d88d6f29d636047a784fd1b0a35fc46c90e5025635aa145c0151a7200e402e800f0006143c6c08d8501f642b4a7d83950341041e00a8d3900ba003c63d82b71ae60af46b8803907a2103c6be866d0cde19ac6c3800309be360417684eb020e0a2ca758d850f461e9441f8ea710721fbc79090d91af20dd418085091afe10d4a22856329f622cc1ca889b1e721462180c66d1b0e0cd40078c790dba1b643bb86750d663dcc3b283011ae9103e41883e7856e35cc1f3850d1b0e0cac20744338a2212f4437843329d61aec3d1883909390f9e03480151a720af46b88039056e35cc132805d001e3cc46ba8087064653ac3d18ea70542513c1ca8d6b030e15fc1f38d8487a31d8c3af80151a720af46b88039056e35cc63d849b01ca139c1e88d8106a20bb418a82c508d635f4336866f0cd6041c6c394eb0516361428487a30f4a35fc41f88390fde10d4a2290d90ac60dd4459889b0a334c44250446b9b0203ec27385c3002a34e401c8c7b0a1614142868d851b0e0cac28d8d8308d614647af8d6a8a3700e430b846129d60a2c8ae87a5097a498c3f7837921b114662828d7f0112142c6c284e7002a34e402d805d001e11ac2ba8eeb1d59126e24d8d810ec61d7c00a8d39057a35c401c82b71ae6003c28c8d7d00d23cc418a835129d60ccc4664519893636043b1875f002a34e415e8d7100720adc6b9800f0cda041c6c394eb1b0a137c3d18315107e3cc48e980651afe35ac2b3944489370adc1e88d7288f33dc46b7446b843608946b78d6b0c6e3cf2230c6171f7e53aa207c50b0a0a36146bf808907cf11dc6bd847f1b06005469c851b1ddd0a2e132803929d60a2c3f987aa87a3000c6c3866d1d3906860d080391dcd0f2ea8a8d6a869700c421c8441069635ea1a4c2ef06910d2e7a48d7e859f0b3c0f04327aa9e091a00ac0151ade120c2498d7d1b023eac6bf834b064e3a521a5cd6f043608549e3432787a2125400a8d6f1f5635fc275806129ee03ec6c1861f034e0ae41238d730fd61fa4a70884b1b0e021c77e42a983c235b20b6cd7d1ae60c7403080fb09ce)))) (q (q (ReplayFast.packedGroup 6 0x3f0a03ec3a3054101be01980e9002a34e402e800f04423c14857847880d735e400a8d39000e35ac0c980151a7200240038d6b044600cc074839f00f9002e6bc800b1ae601ac0378d7b00ba021c6ba8273011235fc01980cd28b235c40428d6d001200041ca80071ad6088c07480151a7201f40ca80bf0f461f2423a8d7d1f2a16dc6c240bf802a34e405dc25f006501f60b38e9b1e1901be035800900020e540038d6b044600cc07480151a7201bc6bb810d1ade06348798f0480df01ac0428d6d00120e540038d6b044600cc00a8d3900ba003c03790af1ade06340b38ef70fa2078c41a82ce80df0e540038d6b002a34e403787c90326059a037c0151a721e8c110406b800e35ac11180151a720e5415b87991aed0036135909a8017001c14e83b0800f00cc00a8d39000e04346b781a30066034c068806b00de35cc05d800b06560ca46c38d7908321b72005c06f1ae60034753806b072a3ce46ba8033000e02ec03e8735017e04346b780e9002a34e402d82a10016212c8f6821507b102fe0199523000d02ee0378d73001a3a9c03583951e7235d443b8033000e04346b781111b0201f42ac80e9002a34e48638d711d3246eca9180c3065635e46c38e810f021d9c6c2861b0bd901be15b800680d7001c0f4800f00ba05fc0198007021a01f400a806b001a20fc0198007021a35bc0888d8100fa156407480151a72017427590e3288a361c6bf91d31aea0c8c037821b04e901ae0e285751af900363d18033000e04346b780e9002a34e40d18f14800f01f40038d7d0afe36142ba8d83002a34e46bb806b1ae600cc07481b50fd621740068d8109da185c28b8477217235ec6bf81690441003603e80071afa15fc6c285751b0635dc00a8d390066043c6b781a50436186419340079aee01ac6b9831d00fa156400687a3107e3a9c003812b0546004c23340078176360c03e8559001a1e8c41f94451afe35dc0358d73063a005469c803301d252dc6c38ea71dd20344066805d001e31ec6c084eb1f5247842318d7b0cde19ac0038013086e0a8414f839528b209b46ba8399073a22cc6bc889b1ef23dcc6c2913708c102ee00687a31d4e20fc6bb806b1ae60c7400a807d0ab200cc02e800f0ae6361427b812708c604ac0098113054206cc0b7400d802a34e401980e900ba003c0068edb02fd003600a8d391aee01ac6b9807d0ab200cc0748395001a36142b9815c801b0c7400a8d39006613dc006821b1ade42bca75842d000e3f3c3ff400d806603a400a8d3900b6003409580bb1b0101ae6bb807d0ab200cc07480cb002a34e402d805d001e02fc0bf873507520e9c6bc831f020e35f403587a32a063ed40d18d851ade13dc09690af01773e5c00094ea80d7041c6be8d77017e20bc00a8d39001e01740bf83a91af20c7c1ca803301d2016c15a8d7100d6360c77f8d8509ee04b40f390dd082235d46bf876923a6361a035c0151a7200e41ca8033035201acaa68d872a4e02ec8578d6e820f005469c8d77001e017405f817f075235e41d3807d0e6a0e5401980e9019615d42bf8d831b0a06a409695030f4620bcaa69548817f01f401980d118f205ec0838d7d0af6160c05f4107831200cc07480151a72041c3d18f14820f01f40bd8189020e36146bb8ee900660344007810b1af20ad470d82b1048235c2093c4f7107e11a2085c4f7006603a406880151a72089c093410780fa00cc0688c790af2160405fc277056101f601980e90196005469c805d001e061c0c08189017e35f40838d7700fa35cc1d483af074e35e418f95030f461eac417848510260d1caa482ed063e06241ca803301a6034400a8d39001e0bbcaa68d752a4e09cc1718d6f079209549f3840c80fb041c6bb80bf1afa01740078187030201f40c48395006603a406980151a72016c14e831d021619b40958d87022609540b0824f1e2a06d43d18ea7090a0a84308800b0f021ccc7678d7923da087c154410b820e35dc18e80151a7202fc6be805d001e061c0c0807d006603a43c94107817e35f402e800f030e060403e8189072a00cc07480151a72041c6bc83a91ae63c543d18ea7090a402401980d301a219b46c387810db9041e02e800f030e06040c48395056e35cc01980e9002a34e419480fb9d32041a05fc47f00ba003c0c08033002a02fc85781c4817f005469c8d8300ba003c0c3818103120e5401980e91e2a1ea43d6882310be02fc2cf83c6817f11dc6bd9493102100ce00a8d3900ba003c07d80bf1afa05b46c082690066142c2868d851b0e086c1128d6f1ad6042c0b581611b06185c9af410b84d202fc6be80330a1636141128d6b002a34e402e800f031206a40c085751b0500ce13480151a72003c0978d6b044a085c6c28d6f021602fc6be80331ae609a40978d6b044635e40078069214a35d417f87a31d4e513a097c16b02da360409780bf1afa01a407d80331ae60c7400a8d3900ba003c0c38181072a062417f87a31d4e3ce415082a71aea001404794931f16039c6bf8d7b067610cc6c342ff802a34e407d954f1e2905760ae8d8282d70bfc6bc826902da360405f8d7d002a34e407d80331ae6553c1808d6b044a36142b78d83032a3c5423b816a860315640b68d81017e35f400a8d390aea15fc6c18d850352179a17fc269017e35f41118227079509a60b68d81025e) (q (ReplayFast.packedGroup 6 0x15d6576856f96660efc5ea42fd8ace0bf435e86c3242a2c4a17ec2fd162a1b241df8b548acf159c61c86c91879159e35e86c31869158e93e8bd88ac330ec62086bb187d157ea3e814b1ce9146e09d8a428a2f12ac28b451994721a9451f45178eaa1d4c34b86950e221dd42dc450b8c16142c2de85b904661c343c5450b8ebe1d547b745059fe612c407384ff8c0e42ca279c7330766536c1db44ef8d5e066a273c4ab29b214ec0a88055009a442a25ec5a313c9127e34b869109370cec36e4485a24a1b9223cc6c3025511d62c5811d272111ae1ab83eb070111a61fd81d9264d119e119842a88c3194496844358d6238c2219c149038910b630292e6882714fc71744118e820d6445a43af8ca20eba207c5dd24b91036302920687cf09fc9b743d98c0a0f46299903a875f23841d788e28797194438f86a50dca22ac45683af9112225c47743ab8d5a0a14444881525fd0e9e05b8711291909c62e285a102720e9c2e2813904e10e9e37f902c874b164c06143a38b963aba1a5d10320ca05f4860434994020fb4512432b87ea2a4a193cd610976357a191cd891b950c0600d802b02a10bfe06892ec859f4e1476a914285971d04a2d42a98d7a4c42121cf850f0d04260848242854f53ac275917285470834026820a853f014c027820e8517401ca2242778592041a13ac8b90dea1982137c451274909a6091927a84bf19f441483d2820346e478540af8202013405742458d660d42120c5f7216508963589182844300bc17182e9067646ba10dc59f1de9082635982d907f20c520f6c5130dc907a62e88f6a83cf1a7c49a41cb829a0022092c125076907260bb836524b506d61ae814b071d06ce16283d283631bc437685cd20590686200820a8097014c02581c0832b0d7473d419184aa192a0b6c5cd02d906361ae942082df16a42c3416d826e40b20b3c5a302cd05ae0488067067e2fa20b4c0910a0e43220b3c5970b42300a0b0c5231c75057e0af89ed0b26278a0afc59f279505764e9859f13b104be3868715076904b663f903682571a9432886e522621982093cd551a99046e2e9810a82270fd435780950b9e4b2a085c7192839041e34e935c81f70b241ac840707da0f4a062c595018714bc22885cb0a9d02fe99181ba817b1acc16c86968177196417080b789563eea042c6b10d6a09ea037c7550ea6136c271806b820a02b202ec6b5223900ce389870b076500566d2819703523512007c341219900364d389d1080e26da005c1ed1d7d001e268905f003a4aa2001c6d50dba142434b4001802a002c0008033000e35dc08983210005001e0f480071ad6005469c800b1ade063400080c30066033402e831d1e6a0cac19483231aee36046c38d791aea00346b683dd21a6431c0f18d71048a186c0d8400d800e35ac01980151a72002c6b7818d01d23b8a005c001006604346bb831f1af20c6c6ba83211b0e0c746b980c3000e35ac00a8d39001635f400687a32a2e15640e485671b06104c6c2400d8066005469c80071ad603a40af400b80020c7c6bc831b1aea0c746b980c3000e35ac01980e901a6032c00a8d3900ba31e470d83a507564e840c985592a06545c3d14001800e35ac01980e9002a34e400080c500160034857400b8002005400780330226002c74e400f800203140038d6b006603a400a8d3902223604006d513001635f400a8d3909da0a2a005c0071ad600cc00a84eb09f213dc6c090af1b0e02dc6c24001800e35ac00a8d3903260002004c35f28f500060038d6b0012082400481070f56204c3d1883f1dd2001c6b582251b0a08746b6800b00d635cc000806f1aee00cc02e90af001e0e941d580851afa00346b880bb1aea09cc1ee90d32116487c73280c6817700cc07482cd032219d437190951b0d003601990af000e35ac06680cb002a34e402e8c79001a35ec218944b08c6360c2ac87a70826361a042c033215e001c6b582251b0a005408d8d38801f00cc00481070f463ba40038d6b043a35b4005806b1ae600040378d7701a2003c8468d752a92099c1654009801601ac6b98001006603a400a8d3900b606847564001800e35ac01980e901a2005469c800f010e021405e8001001235d46b68f0507ba1e8c3e48f8f02cd01ae0038d6b00d635c413280bb0f463a9c1d082a0817701ac6b880151a7200e405d406b802a34e40038d6b032602fc6bb800b000e35ac01980d1002a34e400780fb00d6087411282171ada36146b790af020e1e8c753810b1afa51fc6c38f790f020e542148f390395042e01980071ad6085c6b790af044a361410e8d6d0016034c06680cb002a34e402e8c790b6a042c6bd84ff093d042e02b8439006209bc2be8f8a820f00cc074801528cd01ae035803281f7001c6b5803301d2005469c8087010a02f46ba8d6d234a1ff205fc0071ad600cc07480151a7204346b782171ebd01be0038d6b006604346b7821700d703a400a8d3900b63a12005c0071ad600cc07480151a7235e40058d77021a35bc0c6806b1ae60e8c07d400b806603a400a8d3900b6001c6b58d790446002c7678ee510961e8c0358d73074610b2035c0151a7206840038d6b1af2088c00a8d3900b600cc07487cd0017002c6bc80071ad600cc06680151a7201740438089000200246ba8d7f00d635c413694591af601bc3d187c90326) (ReplayFast.packedGroup 6 0x2b841f98a329a7327341e18aec98031cf43a08b92843b30046118593182d085e70d82c2842b085410e82170446374210acd39042a087c6da4d39a94236c2668ce1b0d2531fe0c9818b1a9131ee6d1819d1aa131e61fc82d91ea52f8e1fe8293072521ee43d8a4b0b922f8a622c08f23e90f6e11983db1b4119ee07a805b064213e475644c1898212e433d46219cc2188481d4c05a28e37ac0834bed8752073a5f4c5330b112f5e2e685cb14992b2e55f8ac9159651845614b5b8cae12cc34c46878e221a1c2df49ab96b626cc2ca89aa96b7165c2d18b4496ab16846124b478ba217cc2de4b238f0a504c3c347c388ae1f0a17ec2fd0ac52c663af8753163115862b38560962b3ea401d80969627204479994449403172c22892b525a1279627091a909b5275e4eb8beb0d5e2afa4ebc6ad0d562a9a4eac6ad0d562a3a4e9c4011481269639985f52391268e2c881be93431a946c649858d4a0b2a4b9c5130dd524d60bd9118924f024c27148f18bba40ca274c0f109d123be09d8a6c91bf1cc42fd87871fd6236e116824291b31cd42c5812f067a1bfa42fc0d7275e217a468cacd0276285a303c6071449232e84b8f8690eb0a3414a80308c0f181c521485f8e6a3a4488d4607880e2862274c4bb09d23ac228dd4af04ae191a28cc5190b52146a0fcc1f9131604ec4d1451b8eae1d8c1fc85190802217a28cc51b0e6a1c6c1fc840110a614641fe876307d20bb42b1873d0c0e1714467882511963abc2ee906d038e21d44688ad9117a2b3a468c3bf286a2c8243ac3e90b8a233c4128875286a38e2465c3fd07d20fe42b1873d0b8a086c9d6460787fa146c39a94028a370fe420088530a320ff43038bd910a60fa45788b710e82290c37091cb0a361dae0d88ef48c0f181c465873d0ec614cc2dd85dd080214641f49319110a23845e5876b0d862f52465c4010a320fa437092310b3e100439e87630a66181c2dd85dd0a320fa4370888511c246145da86c31771181e1f483f90a3210047f788cb0c0e368446888d90bba236c46b88df0b3e48c246fc40316ca101c1da8b2a91b7100437048d987f2100442988d9148617245de48d988020fe44298b7111a20fe420088cb0c0e36847f781c710a614641fe83e90e82233c4128af1286a100c1df83b5166d234620083f910a62f641fc84011196181c6d08fef038e14641fe83e905da38e439e8bbb14822bbc2e488cf104a22f4a1a8b3508060ed2465c40107f23fbc299885890f7171c2e78a5a90eb2b5c50a8b1f160a2b7c45e85c91f31214e3b187570c0a47343988787089221d2424ce2121a11b862e692e88a33214c2f885dd07f2100428c8449109221ec3708ba10b3e2e5a370cba1172e1d245d18e5d1c461b845cf487b87f2100428c8735242614cca468fef0956232c43d84910b152336255919c919714cca4684ab1cc23fbc43d848b0b15228e2d08c2290f71d8c3b0847708f6136a43bca0f13020f0c52048538a3214cc3b1840107f241b47f7873510b1112639a85330ec61d743ab860511d647343c38853084216e4224868903c200ac32d451987fa4cfc2d6851890bb5234575451988021d8c1fc83e90eae1d741fe88490a3120ae2998605239a1cc47f785888a3321dc352869d10ba2e64299851917822d9c5968ae70956416ca4681011766071c7f7882b1179217642e887b178d2176299885d17d921ee8a8860511d61cc41ec88a290ef21ec43b485d8c0a23ac42e8852914740843c3487797ae2e7c1ec887690f714cc5b68b9f166621dc203948d2076071c2ee88bd1df222c243ccb4f0d3e2d6a43bcbc30d3e2f3a43ac233048521be4ea86a513ad21aea438ba090bf44bc2f886431fde11ec2c3485da29e16e242dc86b07012166788858e90a714cc30291cd0e621e1c94982331b4115ce2b98fef20d9214698b8bc690931aac422c6a7178520ae41587e50af608f411f81bf138d210e89785f12511183630690b0906f12ec7d248358d4a537a419c9a10b7d1dbe203876e90631c8c38e8b468cd71aac33545ef821e17ba2bdc3f30af51a3621a868c821300ec084407d865201f2414c4a71349206634e94c2807f03b401f48158ba24b0a3e6c5cd0f992046278917e832314a40c8480f89d63ea208dc6b5023520162e889848fff00d4a5a47fd89fa419a36dc5090db51fee2ae944c83ff019ca23401f8052007a057c1ff015d135638f84d48ed746143b547f98d5a45323fbc719124d1fce1fd93f48fd70da49e647e98d3e48ea3f0c69f260d0bd639f82f48fbf1cf49e744c78b92131a3eec69f25b9132635584c88fb7173488847d98e7e30123ebc5cb27a11f469bb932a8f9f1ab49d847cd87e6407a3e5c0191eed007e00b801e8f87174c9eb47c199a225823dec71d25651eb62eb8e8e8f4f175c9b047998b8e40aa3cbc60b25f10cc619890ca8f27175c326875309b51bfe38691dc8bd719442ca85ea8dbf171c228859f29ad1b3e1a286cd8a221baa347c651074a49cc968468d84f61ad4718467d8e3e1ab477a44858d8612122f5c5eb22dd07b635381ec8cf3175c7b5467788360f8a335c5cb2611187e09b87a08c371ad4812461787ea1aa445c45ef8a06003a2f6c5ab0b0d17ae93986608bd3114429781370fc1179e34e90b68b6b073c70d83de8af704ec2e681f08af3198c2bbc81908d5))) (q (ReplayFast.packedGroup 6 0xa5c0da4a558b8a173452a46398c720e2a780c3f927713bfe08f81509a2f345c372461f8b46187a5f4c5f117d13bf62eb864c9def0fb498a4ef389323f8a777c4b30d213bae20080ab0bb60832774d12f0be23fbc5f44ee78d7a3692772d0ef05d13b8e04a812c9dbf180474b4edb910e224c9884ed1a9c6039a6afcd5f0f0538de2ad92de9a83193c6b74d3f869a0d3c07344c381a238da25cc789045a3f5a193c0d301c6095a191c32303260c9c6a084b9098634fa744c3fb06ca106474446cf8d9e4602763c1c5038209240c34db3880236ca05fc2bf017d3b1635a8da49b4714bc718439186020e42031c0631b4531160318c449af7018c6bd4d6f80c635ba6b6c0631ad9357e0318d5e9ae7018c6b94b2380c62c8a198c063066121d6031887490bf018c42f450580c614122f7c0630bdd157e031855e82d3018c0b4426980c609a2760c06322810d2e031834a9d7f018ca2c400f80c6003a75ec0631ef9266e031899a8c07018c301499980c626624c4c06313111f1e03187c69d77018c9b24eb980c63aea75bc06328f91fce03187f29d6b018c9104d9980c63662759c063277d239e03188e69d63018c9d74ead80c63c9a754c06325613a9603193589d3b018c9ad4e9b80c644fa74cc06321953a5603190a49d23018c85d4e8f80c6433a746c06320253a2e03190229d0b018c8024e8180c63e4231cc0630c71039e03180e69c4b018c712403180c600c273fc4191f89399632b93989cbf106499d83b5a7c20ed272ed3a3231d39662ee8be89ca70d9420c903e9ca323cc80e4e458bea40ea30dc61b086a008a16dc5f529160b6c2de4e3986a60e3a718c6510e5641122bcc2850af138767ee85bc9c2f1d342288dd10dde1bc489091e29bfb05248404df78df64b426e9c5cb08a201a437786f12242469a6e8c66b244d370613f8dbb8262410a6dcc5a302d9014602882029b671ad405583149b4b1e7c35293db0dcd353e13f838e9a7b0d6439188a099b719443d74ca385b24c7c05e4965a7ca040c1a8496392ae0f74a46495d8a1e3c3a4abc6b109563e8434a4953a07653443888940929f0e6c4a5c27f026200224a0c5d3095602dca5385bc9267174439888ac9257018c6b69463006124662e885f50e221c2c2dc86890f0124361fd904e92071d0c37a9149228d23ce0318f68915b018c2fa89671abe1e0244bc1430dbd1e062fa90988dbf018c98e45658ba63dea061d2d124e6030a2adc063051e4ac432b8d6e8a6317d43c68646888f1acc3b244378c0a1622079c03b01e645ea1ddc2d50bb602ac1dd843d088e3fb21ddc06307f61fcc01883dd27f10ebe031814d27850e7e08e8180864f0c9c69e439b8dda1bdc3d042618a5e40b2122c4910c9106ce1fd919281bf3a9c3d1944281bb02c410340db880202ac35a831680cb219c3528064819b1cfc9b940698d561b7a033c5cd1b490196328896480c725740d980df00c61ccc8b3406381be252c0d9895701ba036c034806512560f044798063084641441af8e4f0292508413f8903121a17341fa947904c216543c0853080c70f0447980df129e252c32889570366036c066806500c6091435c8067228e164488f81c3029209742ca8fc51281019e352806700c6230446388890f3e198ca1886e6848b09141e088f301be253c4a586510e3e01a403382611b72451c6f4839b0742230466d8ded116a16b42b28940848b0f0447980df129e252c328871f12ae01a4033806500c60e5c1cf839d1946353c6dd82450d7209848a38dbf118216b445a852f128109860d9806500c6164488f81c30292098478e85951281091632886a50e3e40343398437112a226444b8889118e22b43308663228e1b94022855b054d037e4a5894f0e3e255c06f80dd00ce019403189630dba1b0c1d7923708060ec4495839f1b8106ce4ae894f12ae246406e80cd00ce018c4a586a51b6609fc1618345036616448a388c1118e209c3cf86e70d721b0c35d896312a60914943806700ca0ec4a1583bb08061a4c7cd89328367252c4ab894f0d4a194448c8db300c6019c13f82c303661984226834500d2019424b85110dd622b4454879f077e230c710892b0762100c91b8963077624cc8f88547228d06ce1a2895701ba03340338065110e222441288ab0dce0efc1bc83750d721b0c35d892b12c6254c1d8942b077609142018693036624ca6d9c9571232019c0328063218a221c448888d077e50f4710881d118e24ac47991470762164420181c1246e04c44b1846b1b65373e34f93ba9b971a7435d86e49b670eec4994db1844a1c4481d4da58b2a45ba6d1c7151ada368617083e49b1701549c64d898ebe360a6c3c69b1b062a926c2cdd3074236ca6c1c6910d2e0ceca5444c18d7613043724d818b9a04dc6974d7f86d240fa010c02d0042423c7c88fcc877b418c1de40c7861a1464063921e9afb16ac7794d7b811a48d26bcc0d513e210a26bbc3f907bd35d670b86e31bf920c639088309ae74e4ca04415f82ce057a6b8c595174935be38b8d6d8a7635b20d0c2510bb206826b5d1f923950c8e6c483231ad6362a6b6c539006135ae2618dce9acb1ad40b04d618a262e82043c087011237da117c64d045e190a6afc78d2392191c2f78642875f1a944729133075d35562e5859509a9353605e8509203935261a28e5e9a8b) (q (ReplayFast.packedGroup 6 0x442634e92608ff31cfc3fc47f7a2121fda282c5330a09079e39f81e6820314cc0804d2981f252ca0fac5cf03e926266948988924b1acc49247c78b521f1a4efc9df2975464e07a94c6a317425c5e54ebb8d4a51ba707c6a5237d1f862e587e0898f1abc263499993ee26625a6ce0f1d7521e643c86a50d3a2d328c3c3f114ed19fe6d9867f22252a1e50c823f165528ae02a8fac940f281c1fa83ed1455281e54383ef140d4436970888f0de244328c1c3c122ff26041fa898ca2f728641fa8a7686570cac51b517395220fd451a4dcf8ca6373a8b4c3c122cf2c841f78a18a2c726041f789b6a2c328dc1f78b649bab37545b1515d976e41e45d54dcf8a5e509c6e7515394660fd45474a9f94860fd454f514f95320fd451e514d9ba2452e5b083ef146545265b583ef1479272e4e583c1166145062d5878d1f8a17ec465823728e944fe35a80a329b90bae35a829307fa2f8ca10836122763eb4054831705d60c5289dcdb301b60bae1a682ea9fdb1c547f6948aa2733c9402a845a8197032c06b8350a26721443568db680b301e422c80a700b144c62cf8bb89af3035c6bc512d87fe0e4a895c3c11395237e3c685a911bd42de3c688de9b7352b450f4d178e461cec463879f118222749708653247e1af485b8819080e345a4d5c3c11355288e44288c1227a3bd43788723136a36e45115125a95a28d2748c41d08363a4288ec5cd1469236e46d91c8a1e700c4073824d218d3c0e4288f0294373acc87949a99172222c44288c10e761bbc3788723223a4b4481689a9026e286a88ec7230de226b46dc8a1e95074cbc5744a2784f64282405c80b15cd280e5018a2707ea2a0a501c3ed07de280a88cd11916cd446e9428aec95132d9c1f58ae6945b09ec7b64a09951228b41f68a0895130fbc1fa8a88a2330fbc51c44338b5e094421951118b3e4e5a580c5c5160143ce75b802b0dbd43be10792771af543ae30290369fab14847ea50e98b523ca27d2c5a90bf640842908fa4a1cb173451c489787ee225c82850e3a3ae08dc0e149838b96260a4f0c5950b4627825a0c59f168143862ca8ae2a1ab04c4869c5af208d1486290902094af17142e68a569493173452450cf827634ba57cc59f0b2a2be252dc5c50b9a296a810cfc520423c72866c5951685432e2ca8c08a1932ba41f98a3aa18f071408e81c2a1833c4451c50bb84663c7a85cc2370f0d2d062ca8b4095f7167c57d4f5383ba3d4a858c1dd215e16f438a8d94a15f07742df50ad8b2a2ec231cc35f0c724142852c1791b2a479a7e3c73101ce3f1c3078588a13f17145d9509b89fe18141214b3b8de21c8c38f8b3b261a2d2a84cc0c517513f5e2e28bdd8b962f72542c5a3139128a67eb8a38940b28a450283ef150928a61fa83ed1451425e59783bf15d1425651d83f5152d424e1af908893cf168c4f350678a6641b42dc8fef253a161a1edc3db046641960ac838ca0bf0fb45b240fb81f6269a827c5cb173141268118297051e4052822c5c5165540de27f85331cde4cd281ac451224510ce0408432a0571c541b19390a0470ffc7518393029a3aca80ac3ff2029407e11d82370b0d405675983af0719404e59083ed14ed293e2e685cb149d403680483c10b9a2602804c5cd143129ee1e08a1881f7272c4c680fb136d29e68048a790d3e29ea804c6a30d5a2d32233c35f07ee393c6e284671cb537161af83f71b8a393a802c451227137166e283de87230d841c850038df6199a7fec04b05353fe65cc85cf14712e1e3a0873f170d3f3e04a8fce9feb0f044e44f7d9efa0c3a7f9cff316653fb62fa8fec9fe70f044e64fed87b647227f2c10525913f8611a86109fbb2a545e080fb16cd3f6e7d98b2c9faf0fd454a4fcf826e00027e5c1d30bea090a7e1ca9b07da2db27b3c5cd1ecd292e2e685cb14953efe37b854e9f730efc507485b87e6216a7dac5d1106528762e68a1c9f670f044e34faf877e2b9a7d5c5f50f0217446b690170b713e9619386449f474a640a84ed19da217fc6af4f9f8e821cfc5b545ed82f617b27cdc6051fe13e665cf86af15353e562ca8bac9f230d948444f279fc64a747934bdf8b8a172c5ef4f8f8b8a4e1a7c5c0d101ca14aa152c5ad054935c62cf8d709543167c5504f89a92613727c2c1bf038201ec9054f7da5920c4a7bcc0d301c609727bbce6925313dce39984210c021e1a7b8c9c907862ba27b7c59529cd277e2d1859513bd29262e58a489edb2a541f68b669ed32a5c1f68b689ecf0fcc09d902c9ec70d749a88f619cd24eaa4f3c59f13cd3d7e93986669ea735b42e04a818ba21d921a4c34907de0fd45404f4fa7c20ec25c0c741170113fe29984fe9e9b20cc08f85be9e931c442dc4f478b5e09542fb4f458b721d6c38b4f3f883e039a79ec415082e039a79cc0a101cd03061b291ed076a030279bc3af211d3cd612681c2897b165425e4f339f8e070a798c1d91ca93cbe11d80e69def1d0477b4f2d84aa003a795c5a901020944a424f298bf6357a793c5f125dd05b6297816c9da316bc3c68edf1c4a3b42456c5d1115917de2e8864d0c8e17dc712436986d2501a6afc78d1abd18ee353863a9c6f1ccc20c8e369e33100c1628d769e230fcc5734f0d8a7240d2782c73d21e93c0e5e0906b178d2e0639f8b808fd71fac9ec485b8a5e04ec42d8550836b) (ReplayFast.packedGroup 6 0x1f744e58a2d148a4b3c54289c5172d2a162cf83e6945b167c19549cb87ce1f7413d8aa10b3e2e5c2e5898d138b1cfc45c888b09964d024c6c59f14e91f764e287dd131a033428c83e70e7e1c8c52293410d3e194c9d99297117209fc1c583530a7e22824e2c7dd131a0f9c2cf941722c1263607d89db0fbb541c1f347d186be1f42360d23315c9171e44284c18436172c5cb43e78e7e1c8c07d84c10d822af41f38bb31732171c77a8a2d14510f9e39183e7148a0d6c8a98dd306550f9e39183e725c11b0639186c1148a0d6c36084c10fba23d6a0b91188fbb1c8c970827f1c9e4532360c4c113b603ea325cdd11a89130639194031f5e01a4a43435b8e7e1cec77a88c106b64ada0cdc2511bf90336260873f0e46066c3258ba7147214bc2ca85cd177e2f0c34e80cd1dea0d4ca108a288d7f218c2978d2f116a04c471c464b83361304391864b0d7e230439d8595146a2a445d685cd0fb22ea235fc6530d3e1cfc6c086230a5e0fa41fb8411295a2892325c6530d3e1cfc1fe862311821cec2ca8a35282e50842e68dd506a6189e20993b28c471a7c39f88890c46463c297827f224a393c6ea46238ca61cfc44488b5231e0d4c9164515a926125a0cdc19b098203ec1df8faf141e2b8c29785cd0b2a1f743f0844d0b5e020443585d70a46125ca498575212e136c3ec86b514dd07be39f86530f5d066e26081ef0e461cfc6b886e10e76230445f8623157a14540cd46239ae21cec46086e10c462e9c5d68a35282e26145b146238e76230443186e117c604c46974515910a0fa46e78a2886b71cfc44289c5257d07be26083bf2806283c57c8575077e2b8c391873b11822324441873f0b921a7477a83e91186185c53788631112231c48b891b1f5e194c8a1918f008a23d483c852f089e1ad409981ef116a3694313862306b61e5436086bf0bc214543dd44c181f6130412885d90c9605241ff820b212216bc0df464b877e03ec260872315c6081e12885af040e020409881c323ae165429782390f42192c2e5852310d5081e2ec82510b5e06fc848820b040e1d5c3d686470c9a08e48768019030d1b3e13f85e68d472f0c9238bc689831c8c260873f01f62e94a01852f02920ffc1c6839317c60d4c13f8bb5157a2ecc32a9190898335c439180fb0e76230443186a3131a1cfc391821b0d3e13048ff46a38e4635c439d88c1113a222407d86cf13961a8c8c791a504fe4dbc51346cf8e4635c439d88c10d9e19ac5d346cf8e9a0fa43918d710e76230443188bf077e1cfc83c81310d46373c3674a75a0be2a4a4e5c863131b04c40a483bf20f22b8a335c66b172923d63678ae68d4728b4260cbe31f5d03ee4e580fb134e168c26040fb81f60f044c085cd16422634351917f0982271c329873f11724a5c9d98a7504fe14fc7278d3d136d03ee1e08b21098216444c6939d11ea444435191b113a229d482483ff003a2a148d38ea304fe271c8c788871c422094449908901f52c862608b210782444453a8981273a271c2e6869f28420d7c5428ff31f4a26dc35d94df13a1237e79489f111bd2c86260859114ea4e741e088f528422f8c0a691a694fb0d548df49c384fe463c59649298e1a472243cd1811b320172367cae3018a2b82260d12b09822cc22f3c6cf01b5130689585e709821cfc53b8b2d22f62cbc804867c898344ac4e188790a322cb45978b330ca61c7c8a386bb133a23044638da5113a1e7c35a84c1164d179e89589c314fa179c85f8a7716662cbc8d98b208bcf270c53a8a7d22560bb414991b5259a231c45f879f1c4224a44968b330bce2cda53ec73f2256301413d8a7d20262cac597871f043530168958a7505262ccc597871f180a460c1628db2a37729dc5958b2f165a171433e518396562cb40348b268bcf1a7435e85e7247e4d24a3486e4a257460c89551b99cd24a4a7bbcf7702a146d6398878d0bf640840718e4f048546864c683c314dd460e7d987230e7623048dd91a1157a1cfc4e19183236a52b48dc8a3ea36b1cfc8da51bba3763eca8dfc35915b146ee8d0827907823fd47f9898d136e46ce1648c04a12748c44e84fdd957a2efc5e390931fb92a3e54783ed16c146867d98a75052646cc34f87230e7623041e0900d2342393c16589b6a373345c52151b5a95a086c7d28a36a36729d41498723078250847278361227637444e051b18bb243a28d4cf2901b240828d3c70f205611bc75951a58d3e46924e1c9c31662270c89551a5a5c2194c4ce827f089a19fa8d1c09f01cd260e2e6898293874d4c39d89c3118136068b991249387218c44493530e7e29d44e189a716522cbc2978d810caa22d48d083531d46508413f8a7920f62cb24e1c8890e7e3fd41e08655138614bc45a841106a626dca108e4f131a09fc351907b1f6503760c290912912033c11580dc83372a4451a8ba50d46066a365c6550d9650fa8d0ca7b1301289e51392eaa1d31cc4874489786be225a76fc78d1dbd3ca63988f289ba7167c6e9461b8bb6186a010c3ff00410eae1f883aa9fdb1c3c7f6519b8d4a4622486c5d51219328e1fc8ca29afb17f46be46878ebe1a1a306c7310c1920a62e988289ee71e347b94f9780c23e5a813c5c5204d40a639f9028a13b016c84e44e78ba6139a137c6ab04dd086e2e2821a86370d749a840c9863603224cdc08b1335)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd7c31c846f165e42248e78b36882309442ec814926de084413f80931de61322137c0c50e7e001c07d935304de2d0c866852f0e762d2c4608655116a1afc1a9829320de29e48bd8db884df09bc06293530e7e001c34f84111dea16545944411a6a61a8c00380fb07d2066c5948623254109be0038b2d000e104406293530d461cfc07d826f117622344e1426f87d20bf48b3905116522c9c098852f04dd0bf612885d902924dbc105827f2122268c970419b8336008c80940c597c2194c34f86a30e7e001c07d80c5290e175c4e285ab0c3a4ecc442844d112a148c04090971fa6125c38f82fd25e5187635180fb0b56175c5f0800707d2255487f88b31e521ad4055861d0ae9271634f873f16521c842ca8ef5040e2552062cbe108a2132c9d9888f12aa21a406289c51651270e2658b268ee3125c35a949309b51a8e351800720891a8e39f8771000e1a8c52c91ba8ee3001c59580fb000e1dc44e183fd0b3e2cb453ec73f0d3e4a5c77a827f0de20e4c098902c93872cac2cf8b2d13b6459c727905104fe270c098910c8d471a8c8bd47718e7e2f84a01869f14fa541c3b88007153223048a3909695332274444874b165a289c3299143231e113413f867f12a929f610d871f212d29662cf8b2a92ab2b3c1f98a188ee3001c3b8494f96763bd23b8cb2b164e374c59646a384f6404a208c69f0d422ce2066c5c50b9a2962003c0cd17821dc455e8a7d0d462a644aa872301f6253c2eb8007229e28f42e684111f3e2daca568ef511c216442ca8bab1e522f245e78bd3080e48da208c7230b9a175c4aa835f07ee2f3c2088bab0b563ca45e9873d0c2e222c1c5827f129741ec5e444118a5e16543d0894b21ed001e06680fb0e461dc43518a7d004609440a483ff16d63ffc0038bab0a5e165439d88c1082219445e4494f819a2f043518771157a2a643918bb70b8a167c39d88c11dee2dac13d914f129d29f60668b9d0d461dc439180fb14fa172c2288dd10b2216545d58627229e2f2459991891f3e391a599c9551c9e09fc44b8e4908de1cf48e78bd2906b2304461888904e91dc60668b330d6a1a8c1fe8719180a175c7b58771147a2f045e98d1716d617345e792591069301606686a30ee21c8c5e08bb7180a345c7cf92110435345ea0b86a2929f167c10d894f1b4d3016a0b91488a63174429844378a661cc421b4b338ee2033451e8b9d0b9e2f043518451282e2f247cf914924c62f3a590c88910c62c2e3308aa18df6155253ec72300d22eda3d9c59f27d51dc607d89db0d451b3e6fb94568d4703343b843e78b2a37421adc52f204d07be047808b06290336066835b03de1b3c1f386a30bae03ec2d58a7d0eae148c3d94a7d8a4635f453e46a386b60f9c06680fb03de27c47f18535894e225a1f3c6cf07ce2af439f87230dc214d41a486a31dea45e489887d9145b167c5da46a384362eca29ac6cf01f603341ad81ef0dc20f9c39189f107ee0d7c1c5827f112e2a8429a85d3094e16e42ee8a2d26821a8a516d297145a4b82550c73106be27c438c8a89912e2a168ac85d31f351b3e0f783ff06b6176c07d814926ae033483787132092115c23784a727e50f9e07d81ef019a0d6c28c83e713b6148c6be86cf14fb44bc47acfe920c91b3e35a89f10f8618e21f3c0fb03de276c39f87230dc20f9c5e1934111ea1a7477a43e781f603341ad81ef13b61b8439f869f0ca616b436783e70f1e046a367c59f1772505c5da916116ca498c45c853f1a790f9e39192e104fe393c2e9882a879720a450d4397889a1b3a0f7c35b019a03ec1cb81ef07ce16ac2eb90fd1e520efc2ba8faf0ac629bc50785cd0fbd07be06683cb06b6176c07d85ab04a23fac1cb91ff0e460efc2ba8faf0ac629bc0118d170fbe29f42a3853d03dd22ce850802310150f2e1cb91ff0e7e1c8c513821b28050e5e1ad86b5019a146439f872301f62a141e585ab0bae0efc2ba8faf123a283c58586531e52158c68b8ee70d7a23943b683971166173429f8aa111750f2e35a85190e460f2c86087dd2a0e1cec4638da50d764322542c35b0d6a033407d85db01562a142d582511fd615d47d7861d8ac6148c30e4a8586b61c8ca838faf0e7637ac8d244ff8e62426a1f3d2eb07971cfc39194031f5e1a7c10d435b819a0f9c07d85ab1fc60f2c1ad862709fe1d5c590827f0ba244147948499258e2a9439f8a850e9e22ec4679297105a226c7108fdc950b454c4528a9f14521144783462784a205241ff8fff000f16ac7f185f1000e4cca27fc5d10be2419c2e88fe30be214cc94e864723d241421e5c35b07964b1c97584fe87970f9c066835b217e428427f85cb290d0d6e1e58a8507ce033439f872301f64b044ed92c706b6221445c88e11116505ca108a8906a6450478186530c4d0f2e54284ff07964b1a27fd2c10e7e0efc45c8ae115ce222c26543cb81f603341f385d904a2507c28c90ff09fe17c4a2e85111c4a3ebc2ba909705fa02041a683ca964317442f88e4f20cd2a1607d8a85164203341f385ab0ba217c4a0b906696432a141f38d452182033422887dd154317447f18fd509323c1c92a4a8581f6276c5424a899786132c5cf4a8587ce03ec4e280cc93971444a2e49c58b5617641288feb217e3f8c2f892811512446c24c945d0ca61af428891088fbb495c57643e787ce) (ReplayFast.packedGroup 6 0x49ca448fbd16d605740d18dd922222eea0aed2410b46057208dca2b07260e2c1c8812d00f2393c12d85910b62046c5d585dd20ce393c2128393026205740c7411b94560e4c1c58391025a1e3c727811b001a458c4e78425196e16440038b591fb61acc08585c30429046e38c838b0e1e1c541c98a2b009a0e4447f812d1c9e0c44070830d068a16c424885910f1e1094098815d0ae6046c2e18cb71a7636046b38d9b1ac244648a584510a2637fa6cdc6a70d4a2faa6b0cd6120c132de12d873d291e32da69dcb591fb645a410acef50d4a3fca0aec78f0c0e21449208b590b9a37441cd811b167a452c4a7412d80f201347278349084a0d4c098825b1b6a0c447f4909b024e00344c0815f22aa2dac5ce807509ce001c98c8d5680eb261c10a8a4502ba02540968d3b00ea366a84dc25b0b2216c45d585dd1f5a419e0069065939e417e46e89d09f5b0d24212818f1e2f181c6db885124821ab42e68bf987361daa4dacde51b3a37b46fc91071e2d26c61af90511dfe41a24d7c7cb02fd26b64d889af135a51844da49f3a8f23fca437c86f0d4e1aac4f94b739c2e452a59ec6a50d562cf45fc840716e52d3e1158b4e9cdb1c647d68151070e048c736502786462e826a8cd511b8e064c6ad4d51832e06a46a848ed897e022c0468d47001a363c47641a39ab6068c6ed50138602255418883871b6b033c0708fa49aaf001c0068993137a43c44fd418f9aae068c0c78d509aaf36d40c98d56a0130d7c75982211ed5260688389809f6727d47d989ac934f0e844d34feb896620ca7eec0e1019e0d427d7d3dd1f020f8253dca7b14813e961a88ce09f331a4c71582c293db463c8628c3493bb278c4f689f513f21a3c4ec45e9959217a44fe42f98e621b4417c48eb8e3218144758d6d13ba12cc3448eb325253dae3898a051d6525d62ca89749bfb41ac6fe8c210bbe304a6b1cd6315920fd45354f39917622343cf8d6317de3074781c1ed17d5358e61e9297185d32b641485d3195a00c2503cd63140d2fbe724845117dd3bce39d88c110c6155a773c96d12ee164c4b849eb8cae281434b8b33088210ec7c5849690f72a8c41889eb10f53a7e1718b329c7b12cc7da45e997ee29ac61785e9182d27ae39d8ef5118222244f54e3993fe3abc39492fc9bfb48947574df798322fec61885e914d937ae7fc8a4b149251845274de98b52469a6eac4571d5a36fca49846d1e7213726e7cb5b1f4224aa6dfc2bf092d121639284849b732b046b94da58cae2a6472686dc940b12a47dd4a038d362af4a0688f293d7280c8628a0493d327b44f589ef24d627a234cc6570d312ede5db8bf49b032f9460e88b3183d35a69b385ba8b4327e42d08c1e91472d544ff44ef914627f2089c4ef291a044c5368c3b13fe30c446f8bfa89df52346b341138e7a044c91b946109dd359e5fb8c2f116630e2089cbf102262992277cc1d14be2fac27788e09ac7295497080cc9aa753c44fe4d4393ce27d269eca2324621d045c24aa39f321aa435386a51545345e34d8b331579301635486ad185d2f3e22287370e2d2ede61a88b318592d765648c3d171e308c5ae8dcd18812eae387871510b12e7635486ad13e52dae387849108f640aa186c30d062e1accaab4a098d622cca148d02305220a6480a42cf9692308c6108c25059e3072503ca071de921ee43d8a091de92d4e2c781af0b092d3e74f941b02fd2d2e6a18d691ace358c25d8b1296870b7c6bd4b3b84f60b848f24a07940e4b845014b39812212a450d4b379b2e3c52599c0030d252cc619d82e295331a4c34a809111e50e8654c83a1073a371a54ccdbf1bd929f69a98ef494f306bc1db4a59805a00740a84a2b9f5a0e4a50cc7a31d4e3c821dec3bd231d000601b8035000128066f48d52938b015402b839293871c4c22549a3821e14aa4aac38b071a014c71e492f8b9a1d041f7902c91ff28ac1c948df826e22ce3288a008ee31cd42d5817b17d11afe2d48f268d471ccc45646398102148c3b846278b2a2e9a16dce8b054507867b987330ba2188c2fa87811c3a142425a82db005a0782311c4191349187639987808a4f173452144ff8e3e1c845d444d99f36473425381d7006113262288b9688231c842cc8ef4818b503c0bd873506ca4fc472a82ad03fe09a41524007800e031459842fda6ee13fa0fac23d03e9081e09887a081f7461c56740c58d46081c06280fb05fa001c80489db0c4d0bf600380c5201203ec00386a3018a081c38c85c304a205241ff821105fa2d0c86687210b9623fc39d8b39117e10445a78e2116a621448354411a822136469042fd840e0ffc35180fb26a60bf2103cbe1018a170c351800701f6194c10385ab0b9a28642f88fe3220a4ccc24c85751e5214442b186bd2211081e06286a3000e03ec59487210b9a081c50c426f9d0602b4293864c83370cfc3c240c5800e2cb435180fb04de16ac062873f0d3e194c0cd93b3252e113413f84110bae237c264820306a62d64209c4131de9080e1c5838f0ec21d5c0a5816104061eb2264d29704fe4ecc34f873f119e194c1fe838b06a629f429f87390f3910460cd869f0e7e22ec44680071385066e35180fb04de03140038411033645eca0b916688231a8c00380fb0822189c8bd441187d2194c34f85ab125e2c9c4e18451110e3884449841122ce)) (q (ReplayFast.packedGroup 6 0x2dc24bfc53f08a225fc6c68b9a92ff2fcc8e0872d167d25de14b90d682370e4c1c5814b0e2a1c3c389811a8edf12cc29c844a84b3044c12c828f052e26e412c876f148a001c920863706922a9413f800726fe22e44458b5d218a24c60038bca8c6f2e0c5a88c2d06b218da3b7c259148a044c0408297051e0d244df8c0113ae233c710876f139a0cee040833a8edf1c642d689e91d6e24c44bb893712fe1dbc4b849bf8226020412c8297051e26fc4e68259051e0a5c0898081137e0cee32b802d005212cc6b688330ebe27ac348833b1d3d26fe212825925b626fc08983490b2216b441889ab148a2a8c77a49e98cae00b401484b31ada1cdc31f49bf948a096413f8349137d273675b8909280926fe8998851137e1cf43a08b771ba62dfa4dfc8511172222c83d94b8937332b441480251d6d26ae39e8741191228c45bb8095151923b63588fbb16621a4212cc11307260e2c0a588ed04b20d2421289ab11fe4c6492089b916b9096604093291d0602b416181c301a209624dccc011cfa2214470838b06c20ba42b086d51bce37d46cf93c905ee48dc56148ff82260e2c389870f0e2a0e4c0a5814311fd26ae089838b0e261c3c38a83930296050c4d548ed8716044c1c9814b028604c42c885ad11d926c66e68c2c91db0d84389870f0e2a26c4656924111da300498c83491546221447088ff205a1bc42978dfd183126c6389870f0e2a26ae00388ff8e3218fc04884b3143518fe6c488328c6f2e0c8788abe82371c6459c86b11b05044e089811b06be393c828829702a226c46ca85e98ba24aaa1eac8a51452385c8a9411b8226046ca10829317c61c541a988ff145601346b28637001a458c43785e9180226f44d989ff17ae1d3c3948eaf105a17741ea85d125ad17a66b285e9273a21bc8b192c7212518de089811b05262f8c515807928421c54212863f248226aca448d51031e18b431b8fdf0b7526ae1b185a91aa22d3c7de8b6b0c8918fe089811b052623fc5f18a2b009a359403c8131284210942f494890c7e354442892c7273a26aa31fc11302362f8ca10829311fe28ac03c804d1aca001c35985e92912109431f818f258e26e231fc63f0c6e042a4dcc113023650842c88be3052623fc515804d1aca17a4098885113572cf430389ab297222cc8a545e98e1e16a4774411b9372046c2f4498b937e40342e6898a937f0d244e7939d139a51e47d945e9801a09fc096c12d13fa27e4a5e89f4825b26b47f98fb31fea51844e8411b8236173453d411b937209fc08d812d069217a40038e7d26fe2214470939d26fe26fc4f4922520d6304c0b68a6893d3305c0b68a6a937f30640b68a6c8cbf489487a45e9822610944dc811b04fe0a5c09689bf06920afc32f823d169e4c0c6a88591091627a44f78c01159637dc2f4922521ea27ce3618bca93df20c487b8d3c937f0a5c38c8aa30bae445c7bd900912aa0afc32f863f1aa104b61a486071b6e214492086ad273a1734a3c812c823726e414b827f084a044c2d4811b137e0afc6a84197800e1b542b08e15032e37224dfc3490c0e36dc428924129721ab438f907b111a40344df88ba9327264c4fd49b9937227bc0068391072610944c184e7000e27ec17486d5132726f44fe8993210627fa4f7c38b11fe044c1c98a2b009a26e41a98d5713d22a8c00680790e2a0e441a48db511ea17442dd85dd1c72235c4e849b9872228ac03c89950726013447f8425022626e4a44818f0692181c6db885124821ab400389e9258e26aa4f4c5230d6238ea4d5d241106226ac4dfc6f70c3d26ae4d58a7c937328ac03c8391072616a48098127132b0bfc71a8ce0931f263c4ca499189ce21ba4c7c99120e2263a1fac3f51481197e0c793dd12aa26bc1c380cf015a197a4d4c23f177523b66118c1720e231023e5cc05263216845aa8ed709dd0c361d08a871bb5079692085a30692181c6db885124821ab42e681db826e2fe208dc955097e1f2c8d381828227046c14b8293051e09fc15f82b503ca0d7c82889b11f5e04c40a880e103b63654091846707c20f9420182c502260c342b8cd5313722744a308d42861b274439e8fb322fe5234186411384b6049c2c885b110b21c6c08992cd118222242b88a55145223b41cd8a2291db437c5514571842a41ec52b909521ed044e0898aca842b1ab43528a9a83cb09fc12d84250692085400689ad196e3ecc4dd89e90ae20e34476871306c63acc4d483a10e261c5400689e91f66109465b834908fe16c4245844b21362eac2ee85b720be361498c898b13fa07948b849a982fe03841718d170b8a26a22b8c27f069208540068425196e3ecc4dd89ad070e25542b883a0937745546a98987173a26e43289461252a17244f749b9a9e627e24d4d295144619444fc45719f6616440a8811f026210940068cb706920c342b884e71cd915c62d8857121bd0c365228aa31352276445989f8842b0d24212827f04b608541c68d4711da0d8c9ee817f0306033c8d380ad0b220c3432fcd8f14f50c3642892410dc227ca10ac25b02620e1c4aa81270b223eb20aec9bb137e41c44dc412d975a05b439e87411721046e515839307160e4447f812d00f2046c0ae89cf1c9e10940068cb722c61e3c0038b591fb61acc08585c322223794700865f1de905761c98e4f084a0e2c1b1813104b6) (q (ReplayFast.packedGroup 6 0x14e4225848b0052039449586110ab211342ee8f8b0d36109424782c304fe00046b580dd042208f421f81631be22f9c7c78bdf0d86044a21fc7470e7a1d043768c0116fe46dc5c24163887e3db44eb8162887f19a4724888f1f8629d454788830a26189206ec149062235442b8400184fe10bc00e80dd02920002102cd9b11ea30ba043c099010e1434102904901ae1b7221ece331bc10816043844301320b1c2378204858f0244220904885432e0c6188b51157e26c460e42919176417487c888d0a890a2e824865704cf088450240878132021c2ed87190f1e3dec36a42058baa443c2df850f1fc1080624f80e51d3d057606880d30db9046e36a88f30d161a0406b8da482171c54389810a810f0264043897702360574837871513b61c4c38c870f1b0e4dbc13f836302921ae415e82bf1d8e07040e285590b0a12fc12785dd0a1e4124058852b089611340008d6b022637c456581631f863db47b4946127a5058e60089ee822726345ac91cb11ae3e3c5ef861528c22f72000c4251696044c6cb80011c0a0a2c704415d8132021c83787130e2a046c24586d50217112c5609048810f021ca1087130e2a128408d80990216123c160844b0daa32bc148410b8f1e508438a83630e1e4e440af8be329120bb42128467090e1b54359810b04020814093800d106d021e08d80990daa021c03c848f057e0e2c38a871306c2112c5609014810f2a8c04c84a102361ae4233844d1eba271422d843d087e121c017842f010e09fc15e82b501ba057c6ac93910e3644446008df109de228c2d090f528c23db206ec27f154610940898e051c1238346ad8df91bda0c740ae855901ba0e846a889ac82bb03dc04484f1288a3e5c15388470426001474989af07420a82089c851248219a471492cc810f1b54212871907260e2c6da813106a61c3c815817f1b06057ca658e2d010e044c7028dc71c1237cc7068de51ab6354427882670072474407b898f02ba0a9c84e87a3058e058c425411390a2490408994b9120620c42978cda88cf125c2818466894302642ab84a12091155e2ea8de08943046c36a86570b62122c9f9411382262ec2233cf8b0db9046e04c8091209212cc36a41139652101c5b140998e32044c4bb811b13e2505c44b80990942155c21c806f0afa175c7bd846701a202b43b7c52309b915f608d835f0e3227c408988970aae3f4422184a10132505c42791af08ce03843b785d30afa16e2427c557023627c4089889706be1c64286884f1b2a430c308484f823627c408988970aae110c25094cd0131155e04c811b13e2044c44b8e4f0aae213c4f4c52308ae36fa498c07b04aa070a427c5570b5e044a3ebc73d2705155e2508099023627c40898897005e505c1af89770aae1dbc6ca8f528edf174c29c85b90c22039428791af08cd155e25080990236393c13f89f10226225c016802f20a2505c4bb82690102115c2d684970896144432b926d0ba6280c003937f0bba4c642b08d630dca44044548a9f212a4c2c8a7453585be2812250c099023627c429a81128133046c4f88113112e0d7c38c84a1022602642d780810236393c13f89f1112e505c1af89770e32155c39b8f25092e1dbc72d86b7212246523b7c11312ee046c727827f0132155c39b89f1112e00b41af87190ab5155e2d7808113e2225c016802f282e2a8c7f18d990966125c003856126fe14445eb8d6322022a7c5148ebb229d13d61cd8ef4894311bc2218bce8133046c4f88113112e505c04c8f8b08ce195c243847b0edd118e259844a8133044c08d9417154629144bb90510262393c13f89f1112e00b41af8719057e14e404c8737179e3c942ad8497000e4dfc2c885611e722edc51487d722a50266089811b282e27c444b8e4f057e0af4017835f0b6a2a8c5228977016a4144098827f085e00b40c487190ab216b423789311b7e41a4226843b087e3c9438d855714461ae44f489eb0ac2026433a869116b61d7c846892b0b0236f427a84a1109e3b2c7708463166e2802511caa3148a27a44f591cb144628a48a990950256144c1954a238e7a27be7248bc4813329fc59f8b4916a2026451049eb914a30bc96c8c4093d3167c8e5873d0656275e72493408133025428980988aaf2a8c5228ef31696359c59b87a3107e155c6ba84f908c5155e6b38d810aae219c446879f0cd23c0a498c46f214923f629c8b5b0d220b7c3af90af01cd20de6ce8e0d1c1220dc6ad48f58d4a1aac5fb47ef91fa0c3a08dc11302360a4c176842503120dc447a8007248202042b086d51bce3574144c03900e61e943f7828921b2099c6f78e1b1be9242e7fd821691eb044c4bb811b0d66241450d94210e261c542598691093e038c28788f50b8123fe35286ab173d096600392410c6d046e089825911fe046c4bb890a8c0f1734303490b957a2e3400383490ac24904485888511c224c48688bd8823725dc59c91170236286c147865711d9242e4148a1b0b9a242a47fc425022625dc05a88ff10a226ac7fc8aa30692233c71089cd978e2f0c91b8bbe91ff2a8c1a492c711fe132e5c680070ac2490445c88cf1116388449890d1187e132c5fd48ff9546044c4bb80b50692109447f827f137226ac4bf49bf943635b40168e3c92ff22e44458e49252a41ec37786fd238225fc77a49b9a972194494a873d0e82) (ReplayFast.packedGroup 6 0x119e74f871701c2527221fc8512266181c4dc430d80ea1254108c00107ee0ffc1fe85ad03ca10943b180e504fe04b42b9819281cb00041fe83f70ec20c3203ac00107ee10941fe83ff07d204c421f846700ea03943fa807901023bfc12d815f1302441c53d40e580ea10fc0008389070a0ff41ff83f70ec61d840728143029611040178659005211cc24f849703fa08948738f9881cb0c041088db50e2205646b4407580020ffc21f8075035a0394241918c81cb00041ff807500f2020477f81ad00fe0fa41fb83fd0ec204c4233843f071210943b187191f460c8c38d808104b61fd42498483057213942c389b5154629142ee8eaf239501d600083e907ee0ffc1fe87610262119c21f8389084a039400d814b009a08446da825b0e221c2c0ac831108ea049c23d89911302139c03a40e5887e00041c483850ec20ff41ff83f70ec60fa438c846d0286110432c8029093e07f454c80e51c560b7429982c31c6a1c5c87381c30b06125a236c13108ce109412d830102a23bfc108811d1c82463409385dd09ce11ec4c89065016a01d603a915488cf490478b859f23f22ef221fc00107120e14098876107ee10941fe83ff07d21c642c8843f0b621cdc040814302963c5c220865900521c5c24f852d09562a8c52280b5135640b2220c087042110fe09885ad060211040a88079042236d43888311087d11062d68301026204740918495087d07960f2800c887f16b412d8591042211fc3858fad0b1e00342ee90648867196404343a1800e2f62191d3e506a10c361c7871306c2084674f93e504210a9e9db91d6842310fc66882c281cb1a4c71580e5058507f6344843f034f1b6c00182ab04f905c60b88fef1ad1065e5c182c9157d046e885806b1cc103969f28098817f0c344d34099a6520d4408884e4810f23cc08d808f153100a607280d316660d4413982c28003000404c8719005227c41af8e4f20a24124a1081970e6e455c79280871cb607ec3b78099005241441af94211c9e021c72d81fb20de000400389cf0e3227c482481970e6e3c948ab8faf26c61adc15f81270b2218d413c832317d5021e014835f0e3202644f890490002065c39b8f2522ae3f44727905126c604c414b906f284210bc04383e107be074416f8e251b7e164405f8dbf092a3ebc0d3818e810f47bc04380b103f9069e7d7840307c207ec1918467204d065e1088028821711bc2d489e8817f271c4e088b3139100a604c80bf000e00a44b090488053000404c8433005e02fc0858be305d2001c92084250daa15846d6802d0052264c0c1818b1b91042e04c80bf000e49042128149005252244e780070ac21b540cb8495021500a605f80070002490421286d50ac20074014802f1bd216a4a108e1505d2264c0cb81a7169e377a0c9cc7f18f5042e6e481931ab902fe04c80bf071a00042ec810b054e4124560871128150a9e0a287371d460a5c38c80290ab5042e04c80010bb2042c88290488217026405f838d028a3a8c14b828f0002176401485f1125502fe0008099054e02fc04c87131582412400e844109660d8c1499009054e060c212846d273a02641c3827f057e0ad40858015074226b2085c47f0916042a236d24110a200349ce8b591ba2119e1e08b268887120423e864c888302643898ac1209200741b183610002176422086b3125612cc2f9849e88830e4c04c8713158241241b0870f0e2a00042ec871909662c346c181f70ea6110424a8f4a888310fc5ad8e2b27c60b0a21fc15d09be3e9421cc33f05850a9e04c870f0e2a0a9c000442f88ae1ac4254852320ad0b3e1f68b6e817f17640a4936f04a202fa153c5d928163f8c2f89049088249bc81b42a183b21754110c539096616fa0fec6570d321a4484694c88003000472782b5057e02641af942104f627c482481fd235e41448378719044216c40af87371e4a3f4424b8f8b054247bc9cd842a85433ebc1f081f7024e269a110c00104231f4404c41fd800202641af942104f641441af87190f1e021c1f083df03fa1a143b240879f260d0494540018132021c0009049011e005c012843d0ebe170c2ed89051532001c4808017011e10942b0924108b625ec5c68e031bea47049e4872508a22a3c87a41a997122b0c61a8c3b183e37345ab41639ed24ecc61a40f78ca219c483a86628003058c0008099005e021c8d780f70442001c2128abd054215845ae8df52792084423781a8842348943b688e111ca22243cf89ed0dce09fc177936f22aa16c470a41a9a35e158470384b70ab2129c5898e0a82c7021c00091af000e490207bc2932275000604c8001087211141638087084a11bc236847f01ee001c92085611c0638542a5815f029236b207bc01d005a00a401786910d321d7c35982e301c2184449540dd873a41da000c0dd013200040038087084a49042b08e071c16058c226848f0916121c6ae8e151c2203dc0d48f150f4620fca2285930aba0b3a0b1c0070ac249046f8802f084a044c70194211d46403c1748b5d0c6e09fc6fa94612791044e38a89c281bb10ec04c80870002001c920842f084a1c642b08e071c060374a10829313b61c3c6f3804502263854815815e8227125424885b11aba38442ac82a681bb1e3c83f4001810e195c25986910d661a64715802f27c602643af82e301a20074058802d01c2)))) (q (q (ReplayFast.packedGroup 6 0xe165b48b6316c22d9c3478b648707306c3548ab286573bd438f8723165d0c362fa89191c8a2504494430b944a187c4db42e594ea3db46e98a8e859f17d42e885e912550afe3588678848b27c412282898542412212cc1d52699018e3bf81d900c61c5a122c001048a45ec82881310e461d341af89f10e320cac1e0917f112e39942cf942522e5091682881311c9e09fc1af89f100021c6411786e1048a225c73293531ae243dc9a99425174d0916727827f1fe609641e08b2b048a2cb212cce4f04fe271c8889478848b1694a3c422f845e1aa43568bc2845f2a6c3528a948423254c3bc85648403176c2558fb10a0907f616281c7074d07ae95d945483cb0fd454e41a9939e26a452040e181c20b940b841a797a21f6454e41a38bce11348cd419d8bba1ae46d8418f88a249d49684185830a10d20b7c46f02dd062e5e58ba108a2498a0c2c42f0f1d046608c8e1e82eb0f7c215817187be08cc1f2413f8d6623da094c02b106504665b9911881cb301456486a5157d02fe1678a9c80eb02042d68873222a0972028c4bf121206ea01bc713071d00362288a4c800300041fb842507fa0ffc1b8800d00ea062404080bf0b5e05c40e281c11fde039400386d50ac249046ae8dad1bae00dc08c80730f4a1f1409f81eb00a2367a072c00107ee0ffc03a80bf0b5e02040b881c11fde00341fe876101ca0a3c14b81851eba04a4a464171800201d405f807f0102062400683f7084a0ff41ff876106e20e141c48055028602b40b880070daa15849208d5d1bce367c14482f705f637d49f48dfa82e31104219802f0052127c191845b034e0b0c70d90a2817f00043b18075010200341fb83fd07fe1d841f480bf02e20e241478297030a062c0e281c11fde08ac0ba81291ad1062e245800c82e300041f483f707fe0ff403a8081017e00343b080e500aa050c2208433005e00a424f84ab08b504b635686a5156d01fe2d787630eae539203ac00d00020fdc21283fd07fe1d8c3ab807500fe04b400386d50ac249046ae81710712273c0ce8dac82e305c41b08301071d05c603f848b132a121c326412d80021d5c3b183ff001a01d403f83fd07ee1d841f4812d04fe0e241478297087e07f40c28f5d0a46190c82d949902e1061675f8433040104b600087570ec60ffc006807500fe0ff4072805514b20c0422d848b132a449a03fc07f091a12240d4407580020fdc1fe83ff07d202fc00083f7084a0ff41ff83e903ca01d40c280e504fe04b465b825b031e062c3fa81a2831f45542d187ca81cb003424780e4830b01d4006848d042216c203ac00107ee0ffc006805514b2139c22d400d80021d841fb83fd07fe0fa403a800d000e2af40c287f502c22f5c2658258830b003436a800107ee109400392410ac2380c1fe80751aba06141c493df1b5a06744c9854b0b5e38520c2c00d0daa00041fb8425000e49042b08e031aba00ec1fe8abd171a01d430983e9030a06242d780731c2a1ea443885a70ab2151c32f83a0830b0034003856100020fdc92084250daa35741fe8719030a0e3c6d687150e1e06747728992830b00041fb800d000e490436a842507fa0ffc18082e91b6a26544c98311031d003603a80010ec20fdc21283fd07fe0fa4006827f087e06143fa822e830b00040068075030a0ffc1fb842507fa0e242d7904706160fa43b0827f087e08be0b0822e830b00041f483f707fe0ff4006827f0ec60e2421f8075084a1d5c0fe824502e24e740c2822b08cd091600083f707fe0ff403a800d07d209143ab876102c20c2c3d3424584fe10fc21292db045f2a8c4d58deb110a23844bf89cc83fb16a40b89499030a08ac122400d80ea00041ff87630eae00340fe80e4801b01d400083ff0ec61d5c00681fd810201fc24a8493035308bc12b864c801b00041c280750ec20ff41ff83f70ec61d5c1f4871903521cdc00685af0286052c22080270cb200a424f8717274207f42d984970d263a5c16e8e24801b1094a4483011b6a26540ac82bf0c9a049c291800d01664e744c042bfa91204c4212859109223c5c324818f0bba0c34026816115460afa186c5dd09ce2a8c05a82bf9356260c53e8e388353000403a83f70ec61d5c0c9c5a91085062e6d5818b14f6371c9ee896a82e309fc2128193131501d600083f707fa0ffc1f48075017f001c55e8561000e49045c69319110a06a447090d1074101d600083f7084a0ff41ff807502e20c34040825b03ca0afc1c7838306c60ae40af8183017d0e0e040838f0e1e120c815430d82e2000403a83f7084a0ff41ff83e90e32039413f8383087e0c3439b846d208e07044848f7909863d6c9d0810f1b7d11b612d815f08cd0c3603a80e5052e0a3c0b8800107fa0ffc1fb8761061a411c0e08909098605d44798e9e861b00041f483f707fe0ff403a80e504fe10fc0b8842504b632dc233830d024e26ec7d9430d80020ff403a83f7084a05c4072827f07d20ffc21f825b08ce4f741868711291a4b6c6c78a7b130d119e0d1812c861b4f7400083f707fa1d843b1807501ca0e0c14787191d3e03840bf85370e2e1604836417180021d843b1807507ee10941fe83ff07d2164418685b10102039413f828f052e0e0c21f81710376130c1858e9f0c9e12442728aa3148a26ac43d9295178905c639b85b10e32119c3888171010d) (ReplayFast.packedGroup 6 0x502c79b8267209d10261ae87190ab603546bc8cc487ab09fc1ea84090e3e1c745e644098e764b84460888912950f562ea828f04fe423c0a6814506ba1c641ea871b0f7a44142ad43d58baa423c0a6814506ba1c6439d88c1117e222443686630cd2193c37d844d1582451479b892b1ada12cc13385dd089611742b4866a8237046c7b684088237046c37786ed0e3e3da494a411b8e7643dc4608889023508be1ff8719057e0a2a0d8c1590e660d7401b8ea3051e09fc847814d028a0ffc73b8719019a0f5427f8abd045e06c21ead145255a4ed2117c5d50e6609fc11783d508fa13cc157909f129a3eaa23ecd9109b111064b38faa87ab1adc6908fd6845f1cec460888925c2198c83d897d1a8106c60d888c1228e1cec5df8f69170e1bbc94a41b1911206c408dcfc31eda43147b440cd8baa3a8c1ff8719061637842ad4037845e00da035c35d0e32139c255838f051e23b4388870b291a40ec7f78441280100de035811b02b20d7401b83f71c9e414418d827f051e04c4091811f07c24c9c201948d07aa37ac204403780d6056401b80cd0e3e1c742e68a66819b01ac0ac8037019a173451d40cd819a056403580370e764394463879f118222242e1907b231209fc2268fcd0ec24b1c2e68a3f084e28f2066c159023601ac01b873b21ca2304444835d019a292427384ab071e09fc14786630c9e23b2066c06b02b21cec4608889023600dc83d827f2086139c9634037869200dc918871f179901ae0ac811b019a08bc03540cd87ee4cec0ef831a80d7046c0ac806b0b86033422486051cea530418d40cd89fe01ac2e187450236056439d88c1118e222444c879f08fa11b450380cd14ae291452a827f133a3f34226876114b6109e6e58427251911f623e8a55061a3fe223ec73306ba1c6423e861d12320c3435c87eb14920a74328867288fb295c522907b09ce353a035c11b02b20d7438c847d00d6451422486051b2219647e68e7506360a5c77f94c104071d54475406b88fa0d240ac806b048a0a5c821813109fe13d208dc159036a046c82881430252393c14783f713e235b4101869b157a2a8c0438b392076089423ac50f093d080e0ac81b5023627c4727828f1ada41440a18129026209fc44b83f706ba1c64101873520961dc40bd8fd10ab6100c82685dd11ba2a7c2048a5714aa033438f92e0881313d437686f12059080e38c87bd0e762304444840909ea11d4525820314b511d63de90e50b861cec45f886d1182222433190c525c219a43278a49089a129c03785b9089615942ee845d285e3032204ca29114a431484a41299c9e0fdc4f8835d0e3238da08dc11b069206240ac835d072a0dc40ca87bd0e76230444488630252120401b84091496080e5e185cd14c641ec8c4827f089a080a204d0e50b9a1ef439d88bf1c42231c44c84750a4e0f1488e8a3b133e207c56286510d86102475391990ce500de39d88c1246222140d88741170a00dc6e88b7689031ef439d88c10dc21222094cabd1546120425585d30e1a1c2c09488ec89130d2403581b0890716ac794411b82b21ccc0da824502361d0c3a48abd087e120443488651192451c39d872114a22ab430b8c0e89032a8c55e874902b2120c24486a9181225e4240448982b224442408aaa89071d2435286ad155e244c240cd2f08ce36ea122c24508d9046e0ac811b08fa291452a8a5b14ae03348a3871f251a4b844ce88c7093209fc226879f1f9a372c288901088fb0d240ac81b11182451c39d8b870dde1bc445c888b10ca11f413f8663177d11f682181310aa106c644488850dea2e04331827f1b760e6a08dc159036a10fc0358a4514aa295c8a388c11112046c8c4406b869201ac8a3873b0dde1bb439088b9180e294444586631b8206c2035c349118222143a086ed00d62304442874116ca2d846e98b6688eb17345124195a096065429982af27fa40ca236c9a51ee617d430e85d1083e405c70e446789560a3c47681b506ba1c642ad8d6d02e6500481d8441a94a255a21fc1b506ba1c642248e651b22286a122c73306ba1c647b985f50c3a259c48c85d11c3a35bc8e9828f27fd046e226811a82b300040ac8e4f051e001c12289f1052e0b3a0acc001048a001c0ac830b8bb217d44b38e6f209200bc00e892a82b30914185859102b110de28a84da82b300043c685f50ba214c445694af02b20bfc193870d1af6522a185c245045e0d241858001000e0c34963894e86170c2c195c5af02b10c2e3a286f70dda1d04185415980021e342fa85d1115a0e8474b870d291642440ac911e85cb3fb429888ad071e0b1e3868fdf291509160038001048a0cac1ff828b15460b941e082c7268210dc2e1843d209235c42598f9a886f167c21b43c18782253c8228bdf0e46451c1c2c5c711810b1e2c88741087e473c16393b485170ffc2ed843d05150cae003824500020e14220832b1ae200041ec8006865708bc1a486e1065511061a480070e861d04376874507b210fc035cb67006f1cec25590f7106a09fc2268e61221601ac00d804d006e23b221fc5950b3e2de21fac491091639821c2c007048a0d240008aa307ea0e1221bcbb9176a132493143f5948a0e842c8894f07831d043768b611ba22d9a1d0c6050e6220ac21b87552172090a1c2c34915464d4c52283850e8222144608d710e75)) (q (ReplayFast.packedGroup 6 0xcc0c6829300022f8c08c83fd07161c3c38a8e4f07421814188c85906223e0420541198066063400386b305260ff45f1844b07161c4c38787151c9e241400081190296286c21f8d3f09660f6a08cc46304b600cc5f1818d2912112c1498e4f058216c40af8127023221bc1e04463806606341fe800105263fb41c5444b8066063400386b307fa0a4c18b890b027d111630590b2887f12bc3688690809b24940268208881715cc3aa94ce88131e347e285a905f23f1a1edcf4d0c161d543c383db0b810f5677f80ff8b5a03fa1c4c7190ec63d8a1a8c71920863d84754433ba28a4ab47f142b3888a2d4a144c73309e639a43f5427d8a123872080d145255a04020bec2b502f909be01b810a83033d3c1f0417d852e0a3c1ae87190e6a36e41db83b30cae05f46bc8ea882b335b4231410b91e6099c01840d59532023c4798eef006101be1ee8dce806f03546bc8ac103025002019c0370b2205641ae8719051200cc267873500de27c41fb8e4f20a2396c96f8f610dbe0a5c7bb81d1082a3c947e8840904f501be0ac80370066133c144835d00de3a8c137827d13ce23e4085427d82b20d7401b82890066133c0378ea304de09f4a788959021509f60ac803705120acc019835d00de3a8c13f8469099e09bc39a819511f653cc085c10b20910656a30946520ed01be1448159006e00cc267835d0e320654147826f105201ba137c5911e4e44420cac159006e00cc267828906ba1c64821830114b201be32d9144806700dc2c8815906ba1c640da803313e2393c44b828f1ada01bc39a8fd101fd01be14481590066393c0da8e7720a227c413f8897056600dc2c88d710ba20654253845700de09bc0d5419588162af4313827d0e7a06545259297252a194461941958e7a4b1c0ca427d949e4a5c2ca8c148357148c22b8f891b7d06567238bee8067056473b82b3006e065401981ab004a02446bc896d1f6a0ad49b541ab851200cc9ef828f056605640ca8e77036a1b5401b859106ba1c646b681ab1d5220a435b8d711f6a3afc94e9157095a36fc13e8529056a0af43ab838906a2447c1d6834284fb2a042e880811b7e18a432085bb1fde070a0d5c591028605cc88f403382b20acc0ca8289171a06d473b8abd006e16441ae90431f9a050c3ab8763006610fc04680911af225d4483940b12da0f542de812f0bba06ac32685110a4641f48658969200a244a019c2ad06763f749f48ea1006609f221fc763171a2af46b68031106620a494e84ad087635c43ab83490b224b1c040807f092e0d4428882af058616541a2906117590d46073824d0bed0ace144815905660fdc9aa42b38566056401b835d06a2005c00c801d209210fc36f4351856600dc0ac835d06a23a8c147844a86a30acc0ac8733051200dc2c887191eee39d43b191112352133a159c1590e6600dc2c881b506a204a415944099c4a36fa1a8c35d028610241c743238e66107c77842b382b239dc14480370b2211b42168d7085130d440ac803705660fdc7279051051e0a5c191827f05121204888428993e20a22240ca591dfe26248978403097a3dbc4f0946113bd11ce8d7849f02ba140c056845709b90d4615989f1112e195c0ac8e4f051e0a5c1918d6d09660d44358903b08ea46ba1a8c03702b239dc1ae82b313e21c647278297051e225c32b8d7308164b1c1a8440b8b2a45ca1a8c2b313e2393c14b905102860a3c01b827f0e3205641ae83231cee225c32b8d731ae2174449585dd1ada12cc58681c71546062409883c9072a0dc43138da711c20f1440f882f215a1cf48c288170e9e4a54196840b0fce194410c81f114750c8e3998419056a47b2159c71902b200dc19182b3099e0d741a8828f052e36e43888591222217442f8940b069511a62d189d086a305647e687630eae410c01b82b3099e164442191108677020416142b382b206d419180370b220d4414782b30712050c19d808d011e035c06c8ac10d0e1b7454c433b836a39dc2c8855f137e0cea159c28f036a39dc73a87610ec60acc2198ac108930a3c6b68feb1d510ace0b9840903821c2c1598e9f07620d0419c869286a3056419181951cee06d401b835d0e32410c7e681430ec21d8c2198ac108921c3441984b300620ab413e82dd1ae2020403f8351058511266b782ad1dda09f2191c03702b20c8c224828f052e112e3998591115a057c30285331b220d2a224c323006e16440ac835d1f9a3a8c3ab8763099e44447b985fb0a3510fe3998591115a11240af4323806e0c8c0ac440982e60da415981c087ab16544b741ad876e06b41614323836a39dc399859106ba1c64122843f1dce0444147855b1ada050c0b98f851ead044604081b506ba1c648218fcd02861d844798d6f005e0ab416189650646034c0888473092e233422d43b9a4622f1a1dac35d07ee393c14780e11b8a0abc1dc411b8236198a145c7210e3e301a08dc88d118e13fc39d403782b20d7401b8ea3051e046c4f88f37054211a20d8c73326aa4cec20c8e650769046e01b81590362046c55e8aa3010f0d74751828f211e05340a2828b0d62445c04382671e6d046e0ac8037211e04c41ae8ea304fe06c408d83d50812112c89e91471851112e460889d17862d9c54a8bbf04ee2f02204c0370baa06c40ac835d1d460a3c847814d028a39dc204870d0e16) (q (ReplayFast.packedGroup 6 0x41241ff8719205e06c40bf80790e6209a47328fd104f617ec2c7407980de00dc1af906f095a414201bc037019a00040c6806f07fe3f3413f908f026200cc06a86bf00f10356066806f0002423c09880331cee0f02066c06f019a2f8ca10870f13b6063401b803301aa25848248127027d035609884450781033601b806f07fe00cc05f80cd01aa041c7e640d5819a00cc05f803701aa041e13f8df1020d0356066806f07fe0e2c9b7870f02320354824812788de43aa08cc03300de37c41ff838b06a64dbc01b846302be2f1459a8bcb174212245d740d580662582067c44b2821033601b806f07fe1c6435b8d20806f01bc1ff8037019a00040be8fcc819b01bc0678145029a052401b8731019a01bc01b87150baa4ed4a0584b32091033e03783ff006e0e341b0836307260a5c2ea8d310c0a24aa03ccaa3180237c405f80ce806f035403783ff0066176403c80011cee423c7e6814d028a0a3c01b904911e635b4120892b09660e7c2f98b0d093e07dc3a9812702b2110c2ee847f0231049e70985dd0916046632681270a2227fc4fc89f522da27f203cc30b00df1c6403c89f107ee0d7c727905128420a3c14b8d6d0316000403787351ae6046472d865b1fa20f5208cc07903160004727817d00df00cc037807917ae0d7ca1081a680df03540c580791c9e0a5c4f8828f1ada414401985d10232225c0a18657096624ac2df85f300de127c8f287530d0a0b7c7a388fc831701e4727829713e20a3c6b6905106be1c640c592930e6218140f08f770566196a0f0c6050e620a5c147835f13e21c642ad81df0405062e03c835f07ee50840c5871900661adc0f4813e831701e47278297051e27c416780d482df45ac55c40d5806604fa03cc079000200cc5eb818d18020352080c35d0e320c041c4810081ab0d240c540cf917622345e28197201e43141ac40b5855a0abc74f407980f202d40c6942117c61c541d086050e6216b418840b58066033c05a8a5d034d033e05a80790e32033c1ae8e6501aa05bc0a581431cf624d41568909006105be06780b500660354a6981311546085a06ac07910a639d2067c079019e16b41d040cf80f202d4522834900660e842c884a10e82062a05ac0790f1a17ec05a84452042148430685ed24960c9ca2f831a816b01e40198fc51e3a0d042fd878d05f202d41ae8f730b52258407390e903221d8c73a831b12aa048c88140b580f23f1478e83410bf61e3479d88cb019e08dc87485a902de10243b194750a6e1b7a03cc033027e01e40f080b480f300cc09f82890d665084389836100f203540a1814b120a00c421f818d05260ff43f78e1b0e1e02042d782c31a7e093430090e323910a2603c80d505121ccc1ae8143029600cc38c896111e6156c6b78111055a29e2210cc0b20f230721acc45117ed065e46a88bb10d22234550866681ab00cc5f180d50512410c0f08a4504fe0d24083c463154a233c45d8893111a041c24a900f218a30f46d48bf6820f30b46178c27032e041a195c5af1da1065e0cb8c2c80a301445f1838f07261c3c1b083630eae066c6da82c3030e090c0dd860909863a6216bc5090f0503561448e750ec61d848218079056a0a3c0da873306ba0da41d9844901aa10847d080911c390a2601980b5027f2f145e58ba1175e1a3c5dd41139822164c60f40b5865601e603c80b503c2044c0198131031a534c9a28216822701e405a835d051102d605a815f006604fc5e240b5816a17447f685f512ce5084a608a591d520b5c36f40b597c601e4019846308d2096c52e815f178a0d6424087f5016a0064089446997c600cc7f6846885131c648218183856a0a2208cc131078101e625684af06c60d740c183610e261c3c38a80330e322f8c7f6863f012212cc0188079023112be25684ae85af1d8c18085f529820544024899505ad12be019942108d30e3c96d8468895b04c401983c0888b1e3422244a1937a2e245ba8b8311be28ba101c2032555123629b91b88317062c5ea44698902273a1acc3591365112e2fa878d03ee11a42254359937a0d6424643db8e2a1c3c1ed44958cce42f43288c34891b26cc4ec89f913c6122639686510a5e40d20cdc2b1039e066a240ca9d14823f3c5d0421784b629740f2821688d31c34a4544638e821cfc5c541a797aa2f140d38bca8897090c11687868227060c0af811285af1d8c3ab82d70c9111168108fc50bf6038c7c3440b8e161dcc3484217842e2a721edc78d1f96522a0c5c18b17890f065e2939d179622cc5d042d78922191a10bca41174206a4771413f9482273c5e588df1741046612d815f13ba044e2d88d4a806700cc0c680070d6624141fe829302320e2c5f182170296286c59c8f6b027e0c0c22b811308f6137209fc217010204fa10bc0330232085c1498be31c9e06342738006842f1c64019818d000e1acc00083fd0cf20a4c89f890501b702ac06d8db3069a0b5c10b83af0952115c88942178bb643bc8cf413f806606340038293042e04fa08cc033031a000400386b307fa0464149838b0e262414811843f0e2a0f042228d3e878300cc0c68001000e1acc1fe811905260e2c3898905204610fc38a8317027e027c169844501cd0466225803307fa0a4c1c587130e1e1c545f1818d000e1acc482800102320f040a58a1b087e34fc30785408783) (ReplayFast.packedGroup 6 0x3efc442412d8ebe1d4c0c941298ba216ea092c59b18550466390856a82233ab427241078fea3a0ca42402181ca167c01041018c56239c20f91c881ff17448744009809a0022070cedb231d036e16f80e681ab2df42c98b7a819f1b4c36880e6819b2db45b4919b16cd01a65b08b6500d22d9a05fc6a70d4a2e6205ace250c9900de01b8be4815b12ac2e9948d0b7a1c443ba822481331c44348408788a2480203fc01d1f9101be6098593184101ae29882c7115901563a089a0806f164c5ed403388a22f92016c1a903e100a652083ef16dd00860968382800300dc0198719005227c41fb835f000206347e6828f052e01546b9802d004223cc035402d805227c41fb80011f9a0a5c147871906be01546b98e7504d21cd4016865b1fa203fc52c402d8052000401683f71f9a05f402ac02907ee00040c6835f13e200dc019871900aa41bc82481b1030a01aa02ac0330002063402a80cd005201bc1fb80011f9a0a3c73a818d06be015401b89f11cb6047c36f84a7052e35b40708719100a01fc20a8f3d11ce095404381af075a38fc3c940878b5e24c203fc02900de00041af89f107ee39d40c68fcd00aa396c08f86df052e00dc6e280d1055e02b41d881af035501be01483f700023f3473a818d06be01544f88e5b023e296436f40558052000401683f7031a3f3414b8e7513e200dc3588055112e2ce432b847280ab054477f8123291900b61fb8fcd052e06341af873308324cec0928128800300a41af9421006e01542ed802d000200a40378fd504f501be1af906f0bb60fdc4f887190d620afc732843500de3aa4740825880df27c400481cb028a0ebc59d82e10eee2a6202ac001005a1cc4014835f13e200dc38c8a89005a0004014803707b21cc41af89f1006e1c642468055150a3aa202ac35f07ee1c64004839114b20352016c02906be50840148055006600b401b806b80462f1202ac02906be508402a4063a41e1a7c9154055805a00cc0668001005227c401b85d700aa225c2fa8f0c80ab00b4014835f07ee27c402a8a5906024c9c0ef86de80a31734534402d80520d7c016906f0e3200dc1fb8001057e16c481789f100a20a5c02a81451d0223cc29a8dd480ab4144014405186be00041fb89f10e3200240e5814511e6018a016c0370d620004014835f07ee27c438c8051112e25dc59c838b005a1594205855a80a31c6401b802907ee00044f8905114b20c042e984ab0aca145c10890b105be262475680551cc100a6037802907fe01ac0008fcd04fe014439a835d031a00cc03f81a70b8a308c60e8c25032a307a03fc06f00520ffc03580011f9a0a3c1ae80510e320cea037c02900d600040c68087006d01ae01b802900a2176c037806b029a3a8c1b0847c80df00dc01480510bb60a3c14b847c80d744b40144051806e00a41ff803300a200040c68e77211e3f340a6814504fe0a3c1378bd5153a2f145ec8bcb16de2f4486282c920c60aa2028c029006e014403589db05d501ae38c802900d60d741ff8fcd1cee01440c1406b8066014401b802900d6052409880bf00de2f540af8a9d020e01e62e28bba80df148c067406b806600a4028846307fe0e341c9835304fe0f6c5e28bd500d617140d3406b983e368c601405180520ffc01b8719057e08bc2ed83ff087a0a4c4ed913f01b500a6014805100020634019807f034d00a601b86b100a200040c6806b09ce050c0a58433158202d41338ea90216020416180290b1a0892035c0510002063401b8e7520861d8c147806b095623b4388870b2816119a028c051006e1ad448283fd00de25dc1e540758d4a2f52037cbe3006e139c175405180f20144206805100f200dc037814b013101be03c803700a201bc03a82970133174c414910510a6286a03ac731071e0e4c1b08757033601d40408873021a0b0a037c5ab00dd014603c8051036a0d741918733069200dc0198829048a04040988143263203945b78741117622e44468865084204447548098822325c4773826081333f343b0803301ca050c01b88290ba606d41ae8031055a06b41db8099035e1134088918902c5040603c8051036a091401b88290ba61ccc1a480331cea1d8407293190202502c49b8ee7281a14b43a093888203410c147835d036a00dc38c8d6f1d52119c73440518066014403fc5cd14810146028827f00660584072834911762234080405180a201e4019807f2631014602881310066046409f81618e822dba09fc0e5069222e44328baf20f22eea08cc07900ff16bc172405180f201fc040805082032f5480c8bc480ff00dc2eb8393071e1d841b083630a46046403f89e508b2366203cc037027e01e41ec85d310524414080835082b34ef445c413f80f21cc401b85d3074214cc302857310b101e601980e5069201e40af8a41139e2ebc5b7874102d9049e3288bca80f300dc3c685230bea0c3403c41198f1a00dc1c9838f0ec21c3c1b0816103361fd4161810309be3f643c2410788c61aa4467889304c230445bd827718250356299865b252501e6a08832700f1033698c81a680f30bfc36c84b880df175c85b403780de00dc82881451c9e0a5c147835f20de50844f8904907fe1c64066800100f21cd46b991391fa2195c13d80e1076a105471285a91b7d0336037803720a205147278297051e0d7c837942113e2))))) (q (q (q (ReplayFast.packedGroup 6 0x894a6881d921622572185c74107d6221217cc2f90fe50376000830d2806167c06e414b8f6e451a06ec38f0736000400380dd02961c8c1df873b118222241cf830b02e2462c13f83a086170c2c000830d2806171456c89850ae90e7e1c7839b00020c34a01814b0e461cec463879f11820efc2e2800701ba4bac53786ad1dee04fc56c844d01b615d20a5c38f0736000400380dd02960e7c0b8918b04fe451c4608889074343142ba439f871e0e6c000830d2806171400380dd25d629dc356813f28ee11341428575073e2b4439d88c70f3e036a1cfc38f0736001c1ec80dc82970e3c1cd8001061a001c06e85750d4a052a186c0dd000e0e3c186839b8002158a0a5ca1d02960f649a98a7d0e821bdc46887a08723100ca30436386c636321c7c00707221c7439e80dd000215d4352838f28060784975821a871f00042ba86a5000e0e4438e873d01ba416c17f81e10b2a4bac89e8ef5118217347dc838f14ed0e4600080070e3a1d9c39e80dd0aea485c352821b2806416c17f8595033a181c918438f91121734506917d071315341d5419d916e067446e40db8956174c3588e612216503428881050dca1ae46d8850b0d2a182406d41718d620fe416c82090152028c10b808b1d4a2d340b88e91019e129434a438587f20b648d58209042e022c0548ea5169a4c940e543278ca24bd20bac2d902e90be61708b4c85cb39848858525266d0b3e05484592215078625580bd19461c440f0414b82960b9206ec00101b907d683d8849110d0376a43923d01ba0fcc2e78245212d03761c2891d01ba158c003923d00120be49019217052a0a3416740dda47a173c355800904fe1cf406e83f303e90376004827f0e7a173c3558acf03ea425c83d88871c4203743ee41f5a52a194484b40dd81ba48da00cc081054d00260048b990002006400481f5148e28e45d38ae717661c842cc83890e7507d60048a391e2207d400c8009174e1c847fc8327071e2f1c3138ef50e82188c5b3438f8c4e48c2193c6a700122f0a0fac00917c101361568e7a803300040048ae71ff228e4788801917821a840038a7102f61cfc39a813b009900660048a391e222b9c7fc83c3138e0c9c5f08365207e2efc20c8bc70e7a07d454a8019268213545e141f595ce28e478883c3138e1abc3a787e703ea24d2193c00915ce28e47888ff90786271c09d8b670e822f843b89341108a1daa026c76b0b222fa49a04009801201341f483271f9a3512193c04d07d200247e6804d064e0e2e1c5838d8e420f9a1c5cae307e628d2193c04d064e374c3604327809a485c975800900321afa026c00100990a265ca9245174501369638327009a0a245198b9715c22e545cd8599228e0e264608863219d0c9e0269321001216b4216804d00124c845f98935047a16b40bd873505122e5c2cf8e591101058e27f893b12722b845ca8ba317362e7c39e86a50d862b140b187d7220222bc14285e30bca1efa144c327009a4c8400485af0d4628cc5708b9505122e8a1b1c37525290c9e02693210ee20022026c327148a0004193804d06c50e0e27f8ef486c71aac6b882b2809b00241b18327009a16b41c1842d23950e166e98ae487071aac15942bf95ca1044571404d864e1aac918873d1172219444582bf00990d8e000832706c3374c1aed29115c90c9e963832686a3107c157915b066a0b0a193c32706a200221accf730e66033c3c1915b0bfe3cfa1a8c7710677000419d43498b5e1a8a19dc6ab056616545718a35048a2ea2193c00110ee1aac15985a3132e09147b8431b8b2a2512188c4510aa90c0639e86ab11722194043909884df1cf40438f70809b021c574401986ca082480d91ab039617446a685f309623d22004c001000e0c0400483e925d6485c99f86b3041201348d58925069a022c7fd8103003215d470b8dd30b22500c0a181c1038a44543018f5b0c5e11c413740099a8a454c004914a861700045074301800221ac17c8dd328050be600085750d4a21ac96382b30b2a0be417fc66515c50be635282b30b22000417c873d1266158a17cc001010e425a175c73d11710b9656683ef14190b7e1df8b40858f0a14a3b42458ca2021c09d8244857f167c22892d1146e1bec72542b388a204fa14bd47724620a140d742938002020438e82c325e20a7432886c30ce50a3e5838dd315ed0a2609d924484df3fec805849684cf49742ae919684b30fcc88042458dee063a120c33d058508be39686ca84571d141cd42178cae2812079c05b01e50846353946c82db165c0b642038b9a187a0f8c5cd10b507a604783ba835706ac49541e192c6254a064c0f50191072e081899a836b450c8c48c36835b172c3558889035906c635982d9166506be55d8dd3155106b622886ce8357023404885bc835349fc57541a7870a1cea08cc15b0231064e20f82af273d06360528de2831718744d29411083e3fda0c2c73b0316230445f83e9113a38840c2418b9dea48c439f8bd2827f04fc460873b0dda2ad209fc863027d061e2979428830b1d2c9149255242e3e4486441839dea1cec39f88c115d6218c51e813b22b905fe3c690210bf618342f6417d82ae07120b1c71d21e90586243924c82a3123c24581c5218e3d620a5c3f307d6285a0a2c4ab044a174c05e849f0a1e038c70e4143838a07041158186827f) (ReplayFast.packedGroup 6 0x2ac167827584a209d2167c4ff1ae21cec46088c711121e7c1678b0120f646242e2827f089a179c58142cf9182222445f87450b8a2ed45d2865120f614bc1ba879c859706143a2874d09fe0204051828d0b5e09441a481c3038a056c09882b989fe0ae439d88c1117e218c335886d0b9614bc2b68b9b173e2e8c2a9845d1b8642d215cc5cb0b2a2e52133c89511c2099a146cd71034d0616051840105721764128828d057216bc04080a304a207140988001030a13fc870873b1182218c6e88d2f15e50ae6000818509fe028c2008d710e76230446388890f3e0ae435a80ab20aa11341658bad06b62c0a165c5e704fe41ec57442b989fe35c40d6cdd115c106160518401030a176412881ad051b1ad405582758a46390c10685b728b906b62d78081014609440e2813109fe0d241448dd105da3e54856873d06020de41c68451035a250c49f8ba908f22384a308e0f28d249720c2c4ff1ae21cec460888910c606041bc837b20f634bc5d441819dea51dc1be822a82d3175ca05880501cd028e19d8001014605a43528d390247060409141698146156419d800102d216a42eb85231fa6060443b8d391ee24cf439e83b50b46265c38f86510b9a0fcc931929506ea104a0c0c5d70b52148c7e985190d6a24d46be825502e60adc15a82af055a0c5c04580a9069505ce04083db27e24e7c75082c282d3028c28c855906761ad400086e102461f0443b8d391ee20d7438f859f0e760ed4460933d11124154165838b089a09fc89f814515b20d9499d832303ba174c1d54145a4920fcc5fc41238a321ad40008935281e24247bc80cd056e0ad418b830f227e3e0c74d8d7e819b24d404083db273e3a3c16140a38676000427f81810bae028c3a486a51a7216bc31c844d1f2a1cec460886307aa2bf40338a128147060400084ff067605a415b82b50146033443b84cf267a173491881852356485a066c001067606040b482af01460ab415c82b5056e175c27f86b50b5e18e4226815108b2115c12a81230e762674460888923121984334864f0df603340a28aea819b03348d58bc882470c6c879803102e607040918804840722e487d88651752433c51d40a38bae13fc35a878d0692028a0b4c181000213fc19d816904ea21dc69c8f71099e4cf41da873d0a5e3d9c101899684eb0cec0c081690a46175c00084ff0b5e020431c844d02a2116422b824d04aa09d4161834d051a1cec4ce88c11112462433086690c9e1bec16781b117910b3e750936b07623fbc42e80cd86fa03344978a3a851b0b3c6278d3f0bae0a3425189990be635b48b294a7168d0b3e750936b051b0c6c4028d3e84eb11342eb800109fe1ad413f82750cd200941b48173111a222c386870b0762231c39d828d100a3cf2146d2171d563af43498f9f1172165488e41698bae000427f86b50f1a05a4051c7c110ee34e47b884cf0b9a1cec46088c720aa1e7c2268d65084e028c1ac81a882d33dcc3c687330a46175c35a85af01020da43d686390c86095422b85ff04ea0d440b48e8d1c8509d635a828d1d7e21d40458e428303000427f833b1ae21cec46088c7117e222443188991c420f9c1c5827f059e34e47b8835d0ca20fbc99e873303020edc14e82750ce605c435d81a887df4e3c1da418180021ccc1db827506ca0fe420c8180859f00046b884ff0e762304444833b10c60f9c1c5827f0dc20204167818507de0adc15691ab04e90fbe13f80011ae21cec460886307ce1b84161834503c20fda1f3c6e10d4a0f5457642cf8e660f9c040800109fe35c439d88c111120cec35a838b07fe0adc15782ad04ea2b541fc81c9267644fc18b8ead01ce077c05487c31c9909d63708d710e76232444188c110c6222446192171dea09d40c18741089a0fbc48a8adb10521884167853b00610ffe39980010dc20b0c1a283f707fb10648f643f7a42e35c439d88c70f3e2304431888911863bd413a81830e8211341f78add0d9a39821f7c37d16c641e45b243e7800213fc6b8873b1182218c444833b04fe0ad4970836907161d2435283d512462bac43a821705b220a21eaca3f219e2eb21c5d07b2192295ca3b433b80120ad419d434b8b52039c30185f908e20d2c93687151ae50cee004827f000223fc96383d506761cd42d483db1a723dc432886a3267a1cf40ca929506ca485a19dc00109fe0cec99084cf1ba10cee1ea816386920004963838b0676058a1c5c38b1a890f5600088ff00120f541ed836186c24c821edc7350002503c1b491c687ab4b1c004827f09fe35c43259476876f00ac1b382ad27b10b4e2ec82511ea9092e1fd85db076d047e88b800123020174252811f04960b4a08fc0ab0802176c840811f04190f2e2ed80a724350b4e7458d3f05a644d21e1c29b04da3e32050c6b11c861a447dd80a118890f0635884ab0be6127c38888f303ae52321ddc4750d2102b6056830d87f60e3c388830c815b1ac42ed83fb015a2c6c1c743b7873e0ebc1d040ad83b202b214bc59f17fd06ae2ea8e6f03550a3e25484570cae4e520d7c1af051e0fc414b43b5a27a231c3cf88991182222438e865120f646249a1926b0d8619cc3388f211d92203a1d7c1d50282082a1d6c60928290b5e0b482d6823f047c9fb43ab81ce3ab49b443a1a35e428c1708030873f051c9e0438f89564e02186c5db0956)) (q (ReplayFast.packedGroup 6 0x4061428aee80d31cf45ec4043808643ec5614043820243ec58b4025804a010c00087c0804b010c034890f0d5a01a402180170002009408d81370b2a25147958157281d04de4878017004e0a6c045808f019616bc6c9411b8086251c2cf80430002009400b806902364bac0ab940f128e374c49e808b0b8a04fc22689450e42442c0c1411b808600044a38dd3127a171403485db128e0244047808d1e160e9c4a28a2704f63e7c20841178e1a0eda021c0010085016639984190181010e0218069023601649758137022e4684356814b028a175c2c88f29032a4cf20a5c6ad10ee4bac004932104fe520496d809508a232347244145a4620acc99e93210bae43a209bc04300b221dc03492eb23421ab40a5939d028a265c5718137045605b20a5c04300b2045e2e6887680b3046c02180690bb246843568059022e052c2c885a31e52265c99e83f1050a1cf445c92951c9239ac37e854b0701052e08b804300b201a48d086ad0236058c1f490a11cfe09e499e871d227a3744460932120aa1ac41478523089a415c1e58e7905f2129479e41178086016408d85cb2642416c7f181a90932052c99e81170a8e3c1c69c414ba2a2416c8104117a45e3dc2080c6ad261d0166034804323421ab408d8059273a05fc4cb8ae30b3a0e3446093211dee415456c844d208209e202cc11b0bb2010c9ce85cb2642045c399878d0d4626942fa83b70202107c69c94111d823dc41d693a9029635b40fb827f00b1045e2e59321273a01a48d0933d0f7a4e2c460811702b6227403491a115b206740d482c9055234e20cec88900d246843568f7120a6462208bc6ad0712045a0cad05b03521f7c69c4163a46246c499e415b84f206cc201819c8237010c034835d02364bac43b85c923421ab4888814503b6265a08dc16300860d7403491111ba61714990811b21424ddc0ad411b80d2010c8d086ad24624cf47b8867d26ee046a0bfc6ad07e20b1a0b1c04306ba01a40ca816325d6096c43b85c923421ab4a3b827f050a00244cb82bf047e1cfc66083f50351058e021819506ba01a40b18181214217148d086ad02fd0606399836507f6397a0bfd477050a0e0c3a08ad882c7010c1ae8069267a1cf438e91a10d5a374c10d932102b64282025c35902fd010e000804b0086058c0c085d7090605ce0bd85ab126224d41268173055e039c2fc84710bd90606034816300861b8449a940f0b5a3de409880cd030a085420692eb030228b48e591790ca21cf498a9295112a09fc142829315d90606975923104561dac5214163808604be02680a382f61cd4a0785ad0282051c018826908de162a025c06913aa010c0bd804d01464bac00492c704fe0a6ca3b85910095028e0218f2b00d22754021817b0146058c097806913aa1c74918932d1ba6060457041638e9a1d140d3871f17bd01361b3804c825f06bc0c989350b5a4e9c75a40a382f6028ca0787070e221c5437f8147055a35ca051c17b0e6a16442c58935281e0a94237814710be3ad2021c0010146062403483950102010c2eb821500fe113422c84571d6204cc0978ae915c62bb457881ad0bd61734507412f842a13fc08b8f95025e42b2099c73306460caa097c1170e7a16545d48a91035a0fc488e8202822f1cec460888910c604ba03fc5230b5e175c21b84970ea62c64a4987ad0c86137403f9302808713fc6b8873b118222fc444886310da08d45748ae512362b8c5378917078a19442e290790d5a3bdc41081630cc6010c56c844f05021e540998117141e1774a688022846b13fc6b8873b1182218c0c087430d5a2a4c54b8a9120f2194429783771169060639d88c11112060483d866315062ed437a821a8303060414293ee83471ac42558e610a3a127c388948d207608d49f64163911246245809054825f04bc334415b861a008a097c1a30cc1028e00080a302c6028c034815b0b5e1a8c04082510b5e071409889d5025e3e5485682890b2a11440d68ba8825f13fc4ea812f2715056e0518069010209442d781c302b60714098853113aa0ae20d6c6c3231204ac44385111c42103ca2e41a38df60df42a940a3800213fc03489d51ae2028c39d812f9182222409781ad03030de40c04195a69e0d72080cf730e6604020c2c3311d1e4b92097d07b1ba22e6a054c0a908b2359208fc35b0e75046e1ec8f9e818b076481e40a38e9a1d243a2828c80d3046c051800100d2176c35a80ab018a1f0469c8f71025e0d742918d651c8643a408f844d09324cf478381a8825f1a942e2859f228e2304463888920aa1e7c1cb907a818b1ad42ed940f126a05040a381f70492093c0628027281a121c43c40698e6a100400080690bb23cac8f58d391ee24c8487485cb08a2194499e92b904de168c4cb8daf06f20d940ca406980020d84000940f126a04c40a381f70492093c062893d00d2068c459892080d3031449e940f026201a44598950818b16b40bd81850e6a031407393a7054a10a409741a38b3e247a0c2c85f08de2362034c73911fe28b420691cb0e7a01a43a684c080d31cf42cf84c9128e43ec06283eb00d1046e0518001030a13fc69c8f71099e3744352873b0ca2046c99088c1118e09fc444879f03450616051840109fe061434d86a511fe3e542ed80ab0e7609d45dc835b175906160518401000206142e182cb0d6a) (q (ReplayFast.packedGroup 6 0x443c138837d005a21da062c025006600045b7807917964cf43a0807597aa1a94034d2630226021c22685111cc24c82028c00100f22f54352805080c7177c392873d0066000401286ab110a3abc43f840300c606cc43b4063824a273a028cbbb267a2ebc0348bca8087194c3528aef16de15e454e4033806600944b040338066010c000802524e2094449a80250002010c0198bcb17aa49c42ec93750e9616bc028836502662f640d6844d08a218e45d0405182b62bba021c03300ea188c000803300ea02040b980430b5e0d940128051018a175c31c844d2766058c39e819503c2018a0b1c1e1187d03160b180c50e7a021c5d040c5963e2fec043824526fe0314536405187f216bc04083650e92170c2e685cb032e06742918639089a46244438e211126068c844818503c201420c2c5230b5e06120d1c5c3030a29b20cec5c307f20d945eb825103b206cc0e1820d1caa0ea41818ecc832f16bc5f88a6502db148c0c24043804a065c07285af033a01fc291844d00861cf458f8c3b02da23bc0a5419d81ca058c989804302961cf40988b1f038a04ec1288a6c82c730ec39e8162832f17342e581971482148c2d7816c832f2f5c5fb8aa717e22fec57a81b3050a0e4208dc6ad023505b612883fb00460e7c1e0933280eb00cc2d786a300e9058e47a91c1032901d601985af00020094600817302c605b40cb85d70c72113403a8194832f300447a8ba108a206520b6cc010b5e00043a485c30b9a172c4e98ba10a4618e42268baf0a5e47140c28a1514ca05b4517418584a202ac02e93330b6e08320b9cf2b02e5058e040800101ca30040cb8ba100fe11345d780430a5e47142e6818502c62c7c58b81ad1429058e8e2852f1802058c2a4819d0ca246243d7888906ae099c5c9419d97122b0c713857722f9065e2e584510085065687d8183162d049e1ab81270f5d061658e8b8f02da30e20c1ce4911720df444588651615058e600874902c62b0c545816d8ca20d5c3d741638e923004142917d111e21a42a983771da62f2a0adc74706f20fac1b98b8f1712368c5bd40cd819a29cc1f68ade819b0fc41f58a8a818f0a140f84033804a031c0668bd5089a00cc000937524e2444c8c08bcb09321444328815b03062f420adc0ab2215046e142929482271cf43619100819b031c2268033004a0334026940f014604c498c811301ca046c20682e526fd046e000811a819b00cc063844d000200940ad86a502da03345828c1f18061944297872b030a06543a0873f02c62df409b8c20832b19441b14185a63202ac8899181221612642888c2103071aec88440cd82b61134012819d019a1d0439f816316de04dc5e840cd8002009457785c50d4a23544348651252a00941be80cc80d31cac361806882db00945dd80c7004a00cc000808102b6114c3528189072a17141e38a9d15de2f2c5d788230fb20a1432885930f522f4494a807307ea31ca0b1c1a326fd056e0128bd4825f14bc9828260824714bc395912281ab3b548cd40c780020094063927117aa2f2c8cd888f10d204bc5dd874d01aa05dc8b78afe81ab0dec066d079175d031e0128bbb000200cc06380cd02c60354089c04d0146048a06ac6a5004a044c8cd92632766223c39e87410dee21a42a7859301aa01bc09b8c188227044c0ad81830e7a1d0439f827f18762e240b88c3482c7000401280cd0d4a058ca07813102da052c58b416da81e04c49538001030a389c0b641638d4a00940ca919b24c6052c44787410dee21a42a781630b26035420c81b314a605da0cace270226060a066c6a5004a1d1498c85c5160a307c328919b110e223c4448e2110d20334601852f0e561ebca14837716fa154c74482671849060e14886f50dee060a063c0330002009461185c51872031c02680a3030a048c0724185a81e04c40a5416da662065a0a5c6510cc243ec44786f724c9031e32880251846171458e821d182e14bc395916f10ce2184434888d28522e3c1b280c70e8603940318701026e406c1bb91751881031e0128b1d018e199c0a5925e819b307c2069207081e3092063d05d06fa0a42019c025262600ca01bd29506fa40b2019c025000200cc9388bcb177604bc0b64033804a23d46f880330002065401b8519009a503c49a80a30b5a04c40578f79019a061415a93b316420c5c06388ab0d66394c2b08c2103da2fd201bc0251be206748cd92632766223c39e87410dee21a42a78177006e01bc06a8245026e0b641b28f3114d906760128bca832b009447a8df1187243ec0a5c73d0e821cfc6208b8f026e30f2034c5df0fad00ce034840d004a052c01991c102db2ebc3478ba082971034012800126ea37c4551816d02260874328919b24c6221c44887410dda1be443e881d01aa10640a5829d0ce61ae48ad875726722a741628177050a0e043e78131012624348de4177a41a2c120b6d3751be2056c37a86f702da05dc0c1d1210ccd05de7139121233505b66118c1717ee497c7af83a482b722ec45c888d10ca05b48cd815a82db49e458e4069804a4c4c034416382c61cf42c98c1882c719449ba88b9252a2194577828506fa41e45584069804a00049ba8df1154601a4021415ba4f22c5a0abc45117f5052e39983fc828b05dc79a413786ca106480d411b8236040454e411b9176223483d9301162d) (ReplayFast.packedGroup 6 0x65e74581958bea1e041a091c883272c741f58b8e829f3864694880c809301240db8001029d062e0298008830b00ec3e941839f6e03ac7e0417795f205da0c0c387238d05ee226911282b312ac358874d080e056435c8db10d2a177416288b11df253120b9c6bd0e921d341e9825f105a1bbc474906a82db17140b4c0250002500a0b1c1d70a7652320adc2ab03350566394874d080e1db44708827298a07f445e413fa4722c7209cc02523ad04ce16a82e1004504be35a8ead079621e2094cead00b9049e11e863a824b1b5419f8e1b1665047e012886a823304ec5104117804a2f8204bc02505fe2eba009c5011e5d001627c866d0f72457c0098005012e1192021c043193a2852089c23b1d290226030808909e23b3a083c31d233103fe01280dc81c3009499f40db804a001a06ac0252315034e1368001053502f6352815881471a7c9d992971176113413f889b0cfd028606a925c810f40f438980bc81070fec2ea86b109560e3ca6890b10e0e1c4431480a080f318b4a2881288097140c36e4025809600944a6404b8002012a033c593175d013674683168097019c025806701c201340438025281e24d40518a55177e2ecc098823d0e3e167c3d088810a5a23c202cc05925062b7a033c0e1004a01e40338349178d019e01280e100f22e9c5e180670e7a2efc3618087173235542ca8e230d4e3c4485a85dd139628e203cc0251786019c01280db174e009403c82ed0b262efc39580870e762e6446088c711921a9c28988550f3e220c04186e512e647cc3d986c70d8a03e42f089491d0d019e0708079004a034c2eb85af174e18e4226834900c62f1c5e28a3900ce165492140d380f21ad401280d3080202ac5d38bbf17661cac0438d71023d034e0128a55174e2efc3958bc5147235c429787a102762b9a062c52f01a6177c08c407f8a06127a03cc0c500f2012e070817b0b5624c40b9878d009501e603f8aa300fe038404080c50b5e021c0128ba717321c8403c8251038a165429785cb040d01e60128b9901c203142d786a3004a021c51c85cf0b2a01e203fc0e1010203142d78087004a175c2918bc3174e2a5440586a900fe116422b80ff1d6228e42ca852f177e04cc128945d178e070c2ee86c3158d01fe040807e81ff11342ca85cd027d0386043802514e1031606280db804a2eca062c0db018a021c0128a71152a01340bd8193126a16b4a0780a31ca6167c1718e351ffa041c6c940db818a021c0128a95004a2f0c354828b15ce00945d385990e76230484f8863004a0c2c5b384190366433c51c40d38e3a177c922917711010316043802510162f1c5e1873d0e3a2a54354821a815330fc9e48c3b0caa40a2043c025178901e640583b880eb298409d8b1080d31acc25983bb0355018e20085af0bb205b2028c13b14d1010e64e8a0a80671aac2288182805b1ac41004025800200cc3e08025000200b4938937500b22dbc0218bd1004a0004019805916de0d945ea83e917961aec028933d26720b1403180e080a30144031c37915dd010e1b2901b026e40f420a8043036101661f58aee80a31b243a583e903ea421c07040438cae07544798875014a082201bd2c5218900b6016803701fe00b401b803300024cf439e802517aa010c5e886530d7a2f2c06287251fc6126489b8f07077a2bbc44f854306ea2282021c025000200cc39e8bcb0086416c99040438b96021a01bc02d006e010c0198733076e01647b9878d004a00045e88baf0a5e1a8c30e89a5031611b42c8841f04a63b7400787e108820b5c9908459014e1372021c025000200cc5e58bd517a21aec39f8baf0e561944352933d00860d9402882f5205243d478c8a9c80a30d9401980010b961734990887703b20fec011943b07ca399c0548415082e07a40b44043804a00040198baf0d4a2f2c5e886bb267a1cfc39586510a5e2dbc021902921ea0f346c6404396de2f2c39f8baf0e561a9429785cb0b9a4c8443b8523139e2bbc0938139089a46040214037804a2ebc5e586510a5e00b401b878d1ee60d640688e250f1a0d6406980d1004a000401985f5134a2464760887703f225042e68074806f0094000803317962f54352802d267a1cf403480010b96173499088770d62148c1e583c12076045c0d5402d804a00040198bcb005a00dc1b2807900a2018c5e8873f0189018e012800100662f2c328813701ca2f5403186f71d120f640fc8075831e4c82031c88524c6021c455844d01b64c82028c00100f22f2c99e873d0e4a01445e8869f0d92233c50887d71c42224c24c85dd21121d8c7f84051800201e45e5933d0e7a01d201bc025000200cc5d7872b02be01e4328805117a2016434f80372679014601985b102be00940008baf00f201440c0813702a607e40728c9f04c101463958651004a00040198bbb267a018c99080370d5a078454e40378e7a0142016c025000200cc0168bd1006e2dbc3a08079018b1a7c44288ab119e224c45d8bcb17aa498c3ec86bb04222a7499085191d8900b601b802d004a00040198b6f00f21d045e5808707b24c82028c12f15dd00de012803302be2ebc5b780790a5e00045e587410ca22f54352803715dd00b6012800100662dbc3a0807917962eec99e872500a203145e8869f0d921d3c50881e721ea1f5c3f38499079e177429989cf15de)))) (q (q (ReplayFast.packedGroup 6 0x1d6c38382330b7501ae01282b704b6052c088875105fa0adc12d814b0e1205440ae820500d63f74215415d856e096c0a58111057a032c0ae8504840b096c5e582c1056e0af438c81af049a01720d7ccd719d231dc68980e100722864039415184b60b0415b82bd0daa158466b8ce918ee029c070803900e616b40d787a3100e3a9c7908d1282971c1438187090eba1d443ac8333065e4f9419a83b307be1e1492085611a25044605385ad04b609540538bcb058206bc088810d04b9044605381af02da1c64938875b0eb221cc863815102623e0c0888205023e052c0ba4255857a032c2d4825f04ae095212fc75b0ea253e4a7f425b857a032c15b8751044a096c3e385a900121e9ca7c82571c69096e38c8042844b1c1438187090eb20ccc1124257869e0d3430142558eb61d4471a80b484a71c640ba424d8d86063a112d3e50766001a0eacc6118d619b463b40cb8eba1d640f780ca835f53e49fd41938d7a227c47192e30551060607782fb068d02961b58da0811b3ad4053408785b20fec35980a5062a31e41a78295011a021c0488180811b0b641fd86b3014a0c5414a8c79069e02340c940a587f6022c04f80a50302064e0ea81d1035d048e0078117818a000408b40c78bb243fc8f540558bb24d2a006c00f001901462ec81aa801b00040068043818a045a006cbc517aa010c006822504aa09340b68bd10e7e2f2c398871b0002096c2978096801b0034021c733166900365dd826704aa0d545e5824d02da000438d8205008601543bf825304be0034028826917d501460b68f510e7e01444598bf4801b1d1c1f98123001a297a02ac52f00aa1d1c1f5819304ae2e0a02ac52f06aa0152021c52f06aa2f2c38d8043018e01561348beb17ee01545ba40c786aa2f2c3bf826917d62a9c0638a4c84d31a3c5e242538e161c3c12942678e620986000809684bf194432a8c2c84b70d5432886a513424bd4769886106fe154212bc65106aa1cbc71889a110d20dfc83c42258e161c34112877b20750196032916e84ab00045774253a0361df480e424d849a1cc400081770e660b7a126c73100ce2eea0bed0c702f909261168806830f1cac0c341d787f60be20a7c1d7029d03ce0eb80f2848b075c33d423f83ae3e5a11ac1d7278908ae0eb8f128453075c3c8421b83ae436a10ac1d70f7508460eb884a840f075c767420383ae3a1a0a5c4510295080610082f705f633aa100ccc705e63322047c339011e3a6c7994043800203343bf804280df087435d806e83fb1ca490c41f982e20e120fbc69d26f1075e0eb80011235075e4af8025077e24b2034c6b303ae10cc0178068830340f416c836d07c610740d7416385b21acc651808721761a52062c025000e0314000801502c6025c6e983d90301058e00080a701020054012800701ba1c842cc873b1182218c0b68d2f1ba604c40c083f50ab200940b18142818b009400080150b3e05b40b5873d000e0374053808103ee11440c085db227a031446080970b5a0654328805d0f1e3dfc26983e91ef507de00080150b3e05b40b5913d118241540fac6a500b907b62308ae083d3000402e417f83d205a42e2859f02fd07a60008195000205a40f48dd3030107a60b6871f004a037400381690b3e1cec4608ef70002020c56c41e78a463bf206bc08f0122035c06c8c9082eb045c0ba8b0e83c33884449876d262230fa0edd27101ba43020e0c0311d4a535208dc3f1023501b60d2806c80670fcc01941bb95a604ec50f41b99d1e2c8a0d9c1d5042e10d447986b1169a42ec349411b8ca2046a0d5c401088d060e2039370806b00d40c140f181e242aa0d4c3fb075d065e2e58310832b009484b418f804a158a0c0c025290d05d60129222824304840c040ad8e3e06aa041c083015905ae012839a8223503408841538d4e25ca083c5cb031d037e01c80df020d01e663c82bd041101ae21283f902e9012620380b6802b0094a01400f801e06dc298400f92ce17d43c685d1001e005412981f7291616f4386819505ae065a00ac5d10bea003ca60878d002a012446d806b0e1a01e2024c00f000217442fa94c100921e343cb81530e1a16e4a4581a90c8652bc75c841b0f1206cc0b591c7058506a600781b9014d054e0078001115a06e40a94015801e00540008152802b269430e85f50f1a4a947b989670ba2094413e8f2c801f00944b385f50f1a17440dd800f23921e247e2870d0d7216e4a458499212208a40d480cf02d6076c31e800709260b0c0e0801504fe27ec1de89f483b71e342fa85d10c8606de2d780a6801f06a411689670bea17440ed800f06821df428481b70845076e0538f1d0f021c34a4590910ba217d404081db0c7a07020edc78d1e8106ee4b3878d021a06cc854822d1d1e0ccc0dd87810e1a1dfc94d8814837708b44b385f50ba21df428481b7a3f60cac12b41b3821a17d43c685d123921e2438683350b7214244b385f51af6003c494948a8363094405341af819e3942061c4510ca2466c061888904cd06b62d782a68233046456b41ab8e4a1cac60c41a984aa029a0d3c7650e120f7a0d1c1bb014d05ce3ae870907c9042e0128b3481c3062405340b7859205cc87840a78002038202ec0250ae900b60b184ab0d62467402e802d014e23cc08582dd016d067607a82cd00723c8a037c29700dd) (q (ReplayFast.packedGroup 6 0x1c0c38287091e8900fe3a8870300161e1c00280030eba1d6401f8317061e041426b87fd00fa1d44381800b0f0e1b5400280030e0e147423d84910b0a02d403580bf01ea0324683406b83fe487c70d81c9018100fe25b87510e06002c3c3800500061d6c384875d0eb2147401f81a707c2126c292848708f61244013806b18ca01b45a180b480d71c1c3818585000601ac67c8cfb1a06341468384f90aba059c58a406b8ea21c0c3c380f500e21e8c3d2883f0f62011405c831f00fe335407a809b192a01ac3fe807d1cc501fe11384fb045500fe38287510e06002c3c3851d0eb200fc24f87fd099a12dc002800308f61244071807f141210e4349407f800638ac24d8ce91a0e335c6898c97065201fa071c0270e0a1d6435c86931c560324075832101c503ae6348c6b18be52ac63040e3815201c43d18ee1107e01140718d2519be13ec10d40e380b613e4a398211044e339a064c00319f233ec66494ab19b102a600180f501d6321201fc7510e06002c3c380030daa00fc054833705d2098c243847b016a02fc07a8cf919f6341c76c8cd8817f1b54002848708f6124401380710f4620fc06180b99a4e34d468e87fb1a6d02a63a8870300161e1c36a8abd02da1444001871906860abc155800716ba289c5e580cb24821214054403f8a3a0b9c29287510e06002c3c386d5000a008400180e70426121c23d8491004e02d401f80c31a0d02d636a80c318ed00fe07a80710f4620fc022803f199a333c66987fb19a901166848d0b1a1e1fec688403f81ea0c7c11580c919da13dc67940218eb61c1ca05400b8eb61c1ca058005090e009c288847b0922008401f80450016148c0b6806d01ea01c43d187a50f521eac41c87b10fda204c05a8c4b199e332c65981a5043238647b28fe7048a1aa405c40b5896e026c05f80b5197631f42688811197902fe25b8d0b190e13444088d0c816b069407a871904323d94123859f016704045e2406d8a4605b425b847b000a009c6348c5d18ce31ac62f80f9063e086403f8061086231542688c6d09e202240a7821504063b2c41e884d293e11543ec849c80170014013847b092200fc022800b00da023e01d8c6880db11ec28880f500e21eac409808f189633346678ccb1966086470c8f65034a091403680bf0a8e02e2047c0b501ea01c43d588130f521fb4047803b1a11023e0d280f5063e086412381810b3e023c5e28ba10a7e1974083404599a631c46878d23197e03d418f821900e208ac3d584f909e2204c69a8d2b23aa474c678400b8166334c6388d0f197e0c7c00591db0332464c0228c928167009c07180b30a9631a2071c54b199902ce05980b5807632e2059c0f500e21eac40987a50f62067c853803b011f34246458fe71eca01160f182ed016500fe001849108f6001467c8cfb18ca340c65a8cc90076000c67c81850f4a1ec43d1883f0a4600fc3fe8cfd235a511201fc4b700061d6c3ac84e3190a00fc2db8caa80431244002848700063a143188f8b096e008467c8c651a06152c64d8103190a1ffc77d80e2804311ec0028487004e008405a8cce804300142438027008a03d403887a50f623a143188f8b096e124423d809b011e348c0108c8e811f00142438027016900860478020808b11ec0028487004e02d46354027804e31a40228c5e816b3a143188f8b096e12442438005016a317c6668cd301ea01c43d287b10a9632640718c810207023c74140e39d0a000c4628201066e0b0a05ace850c623e2c25b83190922121c03f80b50ffa023c0108c711a5603d403887a310722042047c6311d0a02ac26140218c621ff411e85010bba144474180210246029c03e9267281e001a010c02102da1c640478b0f183a2afc1f885931ce20044623408f8e32023a05ac4b709220014001875d0eb21c6418b8c8b18aa324c21880f500e21e9441d8455018a023e080816e80ff026c3da8813030101f6382875900fe1a42002c07d090e31a4070847b1a2a0ad466e80050a221c6402e81750256035203ec27f0e0a1c0c3a887590e3202d4053803b00ba05d428e85250a46031403e849101aa1aec361818f0f0a023c3498bd081971c1438187510eb2386c0cd86930ac1030e06d8560816b09fc35c807d8a221c6402e81750d4a03546ee90c480771c640ba8451023d009e01d80391999000e3ae87590006009c15e81ee804f1c640018017004e0a6c065406b9a6e339ca398d2480cb2ff49514003856e000c112814a8007029c0018081056e0af403580b502da030c2c8848b08fe124403e875b0eb21c6404b817500ba03540328451023e139408183aa80fb0204381870902220ecc0c4807d0c16038c38c86dd035e017412680d480fb1c0c3a887190f0e054403e8ce71a4a0654a16816a81871d6c38381c3018608e411885ba818701ac09c40b58eb61d442d78647035a051405a4003821a029c035875b0e061d4438c809702ea020415b82bd01aa000c09181b91646052c0718fd906560b5c7bc801502521a3c08f40038e32035402e817500d6025c012810d0eb61c143ac818f04921b0c06181af023e0cd402586dd0006137c284830309c108169208d1282bb1c6402e407d8e121d746888c7519ce3354920803904ca0f8403990910f4632a4753807c82a31c0c3a887190bba1e1c00a8719012e177c0c741118476) (ReplayFast.packedGroup 6 0xd7c002401b88a2400c0cb401381ba00460008174801709442d58645073e147c0eb91af0936085a002d06f014d000e053808102ba000c002801b0022002c16180a7000606f40c48f150f56204c3d488230f461f540c4827f000606f43a8871902ea0354352907b110e224443e881d0042004c1e3835528d6063c013838124e24dd402c83f1010e0d1c1178bd0804f0d5438c81750ca204f48de8135027614bc0c381cd1c622dbc0ec8c488027009400940218e3205d41e28aef28d6048c0b5401b82ba1d64002875b0036008426d808e8043002c00182c3003631a401d8011000a31bc053801b0dc631dc8e9802504fe318c621875b0eb21c64272804f004216bc013918101aa076c01c40278e3200ac06a82f1007100863ac801b0eb6001427280a718c6002c6308c4300061d4438c84370ab204f462b802103f60b4c89a817301aa428401c4021814e1c64070817d1cae487462c8f7518b5006e002875b0eb200840ae801b09c2009462a800518de0044001875d0eb21b8c63b91d30626318c17980268037006c0028c6f0042315438c8f1b1eba3afc63684bb023d008638c805d00360014010802b060a00f43ac87050d2e09fc0088c6f1886000c3718c770daa048c5e58035226a009438c81db001e00e201ac719023e003c2898014805700940134021807a006c02b800b18c21d6438c82ed078611dc2458c6b18e200940ba80d5000e19bc5778b3517a24b5429e87f88037002c01f40118022078c002800319fe319400580e1189a1d4438c80a705860b4c13f817500ba005406a80c50a2600e401a811f26ea02ac6424011802200140018c65001633640de80e100361e8c3e487190586014c8e3921d023a32ac7ce8ca4802300140018cff18ca002c66c81bd01c200840158c9b0e320094021812301ba004403a815d03760e741df926b161100ae0018c8500361e943d88ee10eb61d740f1820f11a639cc01a80f105da33e425b8cfd08763c6ca8492091a0a0804276821b211633da010c0031936029c010802b0087542c0128719023204fc002800300163364626813d07320b0c297827f1c622f2a015c021000a000c67f800b189a1d4438c82d302da094c00a805d0586144c13f811f01aa02ac9ba80bc804300143a8871900420b4c02140218e32009406e817480231654008400b8042009470d800b00061d743ac830f000a009e05387510e3205d454e801381ba0b4c062400b8042009470d87030ea200ac5e5800b02b6009c009808b00061d6c3818cc91896331c05382f1065600e60b6871900ba02f40ba400b9c36000c3828759024a1a4c005402b8eb2386c3828123024a1a4c00340278e3202ca010c02504d61c1438187090eba1d443ac8e1b2906066c0e785b50d26001c06582048037038478a4013800608046428c8105de320a005c5611a0e335c1778cf4800b124438287030e121c1c0258061001600143ad87030eb21c1c00d8cd3090e11ec68c802119ca0cf4053803b0a4a50340098585004d008601c80031a06510c3d1883f1a4610c477080f500b61c0c383831d01be52ac11483951a6a04547d08d330b0a13dc76182071f520594653401b808a11ec00580050006008400d815f1dce0b0c013c33d004e070c087822d01cd009e11b8bed075200ac7d3814280370084002800b00c2121c01380650e0a1c0c3ac8707203e162c01f8bed0752006c13986928037006c005800500061d743ac871900d63e2c4d1852b020a0c5c053842304f605f2035c48700160014001875b0eb250341208eac804300140058061090e009c03280030a5201ac0108241002501ae29480610016000c3ad87050e061d443ac87830c8e3a6c34980bf01b603d42b08d0680cb1d6c381875d0e321c1c7c98fa10246161403285231abe031c3fb40659f421ae4288871902da059c773806502ee087403985ef0d4a1e8c41f806b18a232ec6928d1504b20422035c71902ee01940b3806b0aba117c7a18d1b19aa330c0128ec305060454079406b80ca1944352871902ee1b9409588a90ff614fc629802525ea2d12030c00b0eb61c0c3838c7108f631ac030806b1f263e840918c750b0a15744b885ef1abe317430c8c0280d711ec022848718d231c4005875b0e0a1c0c3ac870718ee075419e80250076386c2918525281a1a4c009858500dd018638287030e121c1c025c4fd0a023d12022c71901a900fe00182c28017002c010803f0ea21c0c3c3800500061d6c383847b0922148c0b085850c8e009c025804500c233546828d25063e01ac1098223043e38946548cb129fa4242035c0031a0a03d40388ee10456022427c8d2d1a6e474c36a806b19e50186001822700c233e468a8d1901ea0c7c27b855d047d01160018cf7008a03d480340618006089c0308d031a4603d418f84f704550186113805b0006018403887a3107e1fec67d8ccf063e01fc86e8d271a3e474c36a8ced00d719d40ce4061800603d40548cfb015e15740088c9a8097000c6328c6918ce31c46358c75063e157403084f70ff6089c0088ecb040e315c07780af18a900fe3a8870300161e1c383803f1f16012c243849108f616140358c6918ce31c463a8c7700ca1da457d815680d70014243802708f612443a887030f0e3e2c025806b0ffa02a403887a3107e011405c832d00fe00ec68d406b8e0e))) (q (ReplayFast.packedGroup 6 0x16ec319803880d3011402383fb0baa01cc8fd85bf0e2a0f841f281131cce0b1420185f1000a01a2039c045008e0fec2ea802b000a007403985bb263618cc10682a3010e0f940498ea501a2129c058408787f647dc73384a71d2a3a72039c045008e00741fd87150a720f9499384b502660042023c3fb0baa00142f985bb23f61c5424c84b107c2001c909840300de4b4c0b540458baa007413d8047008a12c48fd85bf0a1e0262023c3fb28a60f941f18713108101162ea801d04f608841fd80a5011a00e615180310352029a002c01d07f6011413d81d90baa02948e6802b0442011c25584b12926014c04880391b160a8c3cd89a31d6a0012029c3fb28a619da023c5d503b20fec8fd85bf0ef240e201ec02303d200ec14280bc8073075c01887791cdd00be011801d83b200bc1fd80730bb602ac1078eeb003a021c01c87790d6a106c026804700a600f2017c0731dd60fec2ed80ab041e021c00e803f083a106c06c92770282051c0e0802f025d01ce00e808700e6107420d83fb03b21754304808b041a029c0268eb48117022c8d14073800200ec00180730cea0fec0ec85d50b7647ec73785390122070425a829f05461e6c6c5818d24ed021e04382d113ee00741fd81d90baa0f8438a85bb0c12182c073809f011a0832043c3fb03b20f8a039c01d010e001a00ec1d9003a06c41fd801d0bb2083400e807306be01b2039c01d1caa0c14751806d800600ea034d213000e004403780c3015a01cc3f4888700da06d201ece6f0b7614e40e0401d807a026c2ea81d907f6007c3c7803500d20f8c8ec83e105a20c1c38a836d041a083c2df85bb26fa141c00e8eb502a901a6008809b00d217540ec816b07f6100c05482d5060e0834107822d014247ec2df8f0f0a7214ec05740a18142001a057d277028e3932054c403000e17540ec83fb07ca1c542df80a189324b4c037409b8baa1e3c025403d8f1e00f2049c3fb07ca0f8c11d9084811f14bc2aa408980ea537a00dc6ab0035020e40c908720d501fe1f981f3005a024c1aa928f062d01f6142801080f717340044077800200ea005c35706aa002a01fc6b5007d006639e818e8007000c00c4075800627ca033c00300cd01ce00181e080e3000c085406f80062f2a02cc00300b101b600181568053000c014406b80060792034c00303d50196001856680c7000c9204061800646f202fc00326e9016e001937e80af000c9344055800649c2028c00312b5013600189608087000c5b7403b80062bba016c0031669008e0018a9c8027000c5af400b80062c92004c0031481001e0018bd0800b16c424b40038022002c01280a7018a001c06e80030f1a1acc20080d7001200140a4803b07250026012800b01ba03140538063004e0e3400480968017004c0bf80ff0246002a009c00114de009497b400b8046002c0b580a70e7a0944009802725f611442e5888d0cc222e437d886521aa065a009c0a7004a09442d780070026148c0f391170eae00b403040238d4a07a2009c0a701fe03141fd80228017000409183e921424bac9a3801f0e3a0314012800700261cec053859101020944030800b218e070c0a38179001223cc021842f07423c7c0eb4013804a001c97590a11182020c4448013004a0efc07d403b83420a640348eb2802707b45414009824600945ac800904fe00042ac801102d6009c02e80d51c1e1b0ca308dd30d56114483b847901fa0c7407b80a100be13ac0284009802600944398055010216b40e18179000e0024091805b00ae0b0c403803b0542075a01dc025010216b400981c30012048c02d8057058621cc02a8007218e23cc0268117001201540bc8081000216b409693e51c4a125ca2e845b0b0200ea02dc01f097d015e0128e1b002621cc02a804d010216b40e18179218e001c02b802f05620cfc5ad405788b600c424b82ab1c4a045a02ac1470315013600985ad08f602040e1857f0c8a045a023c22d1d1e0132009c0250026094408b4019814e16bc00c8057014e094402381d91dd5011e1b88025014e011c0c7805d0022047c22880552666177405080d480ab00441b8811f08a200940538047031e0174288847901a9011e2ec825100aa011a02bc01106e207d40078025166a00949208371031e4a0c00c80a704a21ca45b7805d00ae2f4435e8f0503fa172c0e38eeb023d015e3948371009227cc78240498b96016a00cc0a704a2176400c83e90eae0fec02b8371031e009459a872916de0d5c0088a9d0d5a490402e81b70092191c5e885dd07463abc02dc159023d015e05382510bb201542d78025008f3b7c02d40198032029c011c5af00c9002e2ec8251035243fc7ff820b037e07140e8909100f601dc023802300ae23cc1258133211631140054065804a42fc030401986e2029c12880cd00321e3460085af00ca009405385af00c1019607280110be23f8c32284990a22148c08f92fb0b961144262406184a217648698081028e0a9c0e1945d0322424429188088033018401280a704a217640db86470bfa0062030c0a70b5e029c12885d90c8e029c12885f1014e009402dc08123ad014611382348007000c0284057800606ca025c003035501160018d208087000c30d403f800619e201ec0030d1900ee001836e8073000c650403580064092015c0030ec9009e000811e8043) (q (ReplayFast.packedGroup 6 0x2402b800100f600743a788cf103a0e0413f8005002a05c40058011064e01ba002c16b002602240214001800a001c000865300210006003800d0002007439f800300f6015446a88690e9e20743f388b900760184004804d002a005c13080190a321ad400f852d0ba647343028025038e07742dc807f094634fa00fc0010006015403d803b014e0074467806f1ca64bd40164017800200ec003873f0a5e41e483981690c4600b2006c001003a000c03d80550076010c1ab8025005a005c005c0030a5e00341304005800e000c03d800502d6009c35e800100aa07dc47080330062000c03d80090076015400e816b0026006413080110e7e2354434802b089a14bc32988bb113607dc47086bd0e4e284471787d70ba612641a985dd0b7a020c0e38761124e1f6a002c00b000e0074001816b0d7a1cfc03d80430012004c00c802300d6098430b87270a5e21947828403000a01840cb8010800b479416280048017001c001816b0d7a01ec1e4802903ee23840c18070800b1cfc97d889b05520042001c025000a007403b83710042002c021801f00c6000c1b881e9005a05ac01180b7000e012439480388007007c0318077005a000c0b5403980ea3c12001c0030e520dc401085d5003a05b43c78f050096019200fc0770ade00e403b801500861d041b88021003a22ec46a888d10d200f400380410046100401f801102d2007c1ec8066803f007c93c4041803a01dc021803906e200843a088bb111a0044a1b806e807b0dc40108741119e224c01e802304ee01ba01ec0150e820dc401080110ca6028a01cc00f02d900c60128062805704ec047401f895605ea00ec1e90d4a004200dc03900290036053800d002a174c3028533239a3fbc81840158002005408f4017a00201ba00ac017003a175400a874100020f2402c801b0c2605b445c8865003e473413083a50021007e00f8131014e01dc0408025002e00742ea804d000200541e480590036184c3a0816d119e209400681e9038e074ca1a8403005609848488593024e068a015c5ad0a66181443985850b721e2c127846f08e2033c25a401f804a00b400b801d0baa01dc00080150792016400d86130e8205b446788251172219473588bb1136215c0f4907908d6025c2998605239a16e40e3849900de50d41eb8799114e44dc202804105ee11443f8401d802a1d0400080170792016400d861302da22e4432800d00c241e404b8025014e16b429986050b123fbc0bc85bb0eaa090a00dc00f02d10056000800f002a006c02180170002007400292eb00f623544348019012e018483c401b8086000401d801d004e001400886f90035007600f8043004a0074000803b00ae005c03d80070e7e003c006816900564a7401888d510d241e413080a70a66181494f4031803a0004030402b8e7e00740078169000200ec02b807b0e9e207446a88690fca00ac09d80088057003400e80010076015c1fc9079001200b413083550a6618141c085b90b8209fc3aa87870ebe071c1ee92af0f99007e021800f0d66007c008806f0ca2000401d805700f604dc00b805d023e0054289802b117600c41a2815311562224230403185b20fe4359867505da3df463c91ab01a203a47f286d71a02338c4008cee805722343cf86631a921baa009c025007a00ac8f7801d00260b6435980d707f201148d58f7d009e02ec10b8ea50062077c81e4045807a00ac992801d002600040e583090492201c1b681f9046e3e0c7fd81a2807b00ac00e801305b2082463c8249100e3c2411b82bb0242068a015c01d002601e435980d700560b647808ca30a120fe4359858d09563df2015c2d91aee328c04e84b31d49004e012801302d6004400e805506be001c1fc802b11163972009c02503d2004400386532426016c00e807b07f20bb41e488bb119e22e43a7889b0f3e388473587e702d61af440c8a11058a000401d8009002604ec1c08287050600cc20183e3038e0c942bd87db043203b4028880309d21ba2019d0d100dd00ae0f4802b005900660028018805f0d541b892eb00f61cf445c802300c239ac894401b86e24bac03d802300c20a142288381257a206c434801a803307a40128023003201dc1b8818f00ee00b4354837125d601ec1758e6b06aa01841b892eb006500660118077003200bc00440398e7e18141e88006805f00bc1b892eb06e21aa400a813b00f614cc30291cd0b72071c24c8039023e0f44003873f119e224c89b806e807302543f184c6803301dc2e98018806f39ac019c07d070100be2e8804d21d1004e37e83530de60d54041801280571ca40c9402180b2007402f4019804e004400085d500321bd437b8061020d006601385d5001200442e18032802f000402e86a7023d001600f8005002e05348284017803a008413d875f000a005c1fd801903b20a8c029800d00561824046402b8ea61a0c8fd4019802200840b6801d0031001600e83fb000a034c82c80050042007413d83fb0536076405240059c9e00ac010816d00220074002801880571d7c727805d003a017c0378021005605b4008802f00760fec142811b0df207649bd80368033006402f803d00dd00ae0108085003d0086010806c803f0764002801f07f617540158045008e01a4052822100721c5429d83e107ca00c419c82da80730fec2ea8221014a) (ReplayFast.packedGroup 2 0x1e9004a000c03d801d00ee015c004837100c20004002816b005a00bc0084005804600940168355000a00dc30b40058036003c13081690b2601f40f840018002009400286b30e7a1d040b58043002a12ac2e981630069001603b8025005a0d541b8800300c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38095 : (runProg 6 (evenMask 217) (s38095,get4 s38095 0) p38095).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [57, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5891 := (m.poolC false [12] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5927 := (m.poolC false [34] [57, 60] 1 0 (by decide))
  have Z5943 := (m.poolC false [46] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h28 h32 h42 h64 h84 h96 h100 h109 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u106 := (R u42 Z2136 42)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u42 Z2971 42) 57) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s38095 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3517,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z691,(R (R Z4924 u32 32) u96 96),Z691,Z691⟩,⟨(R u126 Z1546 126),(R Z5799 u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2437,Z7772,Z2437,Z2437⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3760,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z871,(R (R Z5222 u32 32) u96 96),Z871,Z871⟩,⟨(R u100 Z1853 100),Z6046,(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2746⟩,⟨⟨(R u71 Z362 71),Z4060,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1104,(R Z5398 u115 115),Z1104,Z1104⟩,⟨(R u71 Z2012 71),Z6515,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R u57 Z2948 57) u58 58)⟩,⟨⟨Z541,(R (R Z4738 u32 32) u96 96),Z541,Z541⟩,⟨(R Z1313 u58 58),(R Z5573 u114 114),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2234,Z6896,Z2234,Z2234⟩,Z3257⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3582,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z720 7),(R Z4964 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1598,(R Z5848 u124 124),Z1598,Z1598⟩,(R Z2475 u64 64)⟩,⟨⟨Z288,Z3806,Z288,Z288⟩,⟨(R Z938 u20 20),Z5261,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1897 u45 45),Z6178,(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R u62 Z2780 62)⟩,⟨⟨(R u65 Z421 65),(R Z4296 u115 115),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1139 7),(R (R Z5418 u32 32) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2061 100),Z6634,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u28 Z562 28),(R Z4796 u120 120),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u28 Z1349 28),(R (R (R Z5606 u32 32) u96 96) u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u42 Z2255 42),Z7038,(R u42 Z2255 42),(R u42 Z2255 42)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z773,(R (R (R Z4989 u32 32) u96 96) u124 124),Z773,Z773⟩,⟨(R u65 Z1698 65),(R (R Z5872 u120 120) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2500⟩,⟨⟨(R u7 Z312 7),Z3859,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5302 u114 114),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1936,Z6335,Z1936,Z1936⟩,Z2829⟩,⟨⟨Z467,(R (R Z4434 u32 32) u96 96),Z467,Z467⟩,⟨(R u71 Z1175 71),Z5474,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u42 Z2140 42),Z6726,(R u42 Z2140 42),(R u42 Z2140 42)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R Z596 u92 92),(R (R Z4827 u32 32) u96 96),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u28 Z1404 28),(R (R (R Z5639 u32 32) u96 96) u114 114),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R (R u109 Z2347 109) u125 125),Z7226,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3707,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z810 u96 96),(R Z5046 u114 114),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1782,Z5978,Z1782,Z1782⟩,(R (R Z2581 u52 52) u58 58)⟩,⟨⟨(R u71 Z330 71),Z3882,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1067,(R (R Z5341 u32 32) u96 96),Z1067,Z1067⟩,⟨Z1974,Z6426,Z1974,Z1974⟩,Z2881⟩,⟨⟨Z503,(R (R (R Z4464 u32 32) u96 96) u124 124),Z503,Z503⟩,⟨(R u121 Z1270 121),(R (R Z5510 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2198,Z6858,Z2198,Z2198⟩,(R u126 Z3208 126)⟩,⟨⟨Z646,(R Z4873 u120 120),Z646,Z646⟩,⟨(R Z1496 u125 125),Z5734,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2408,Z7508,Z2408,Z2408⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3531,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z700,(R Z4934 u120 120),Z700,Z700⟩,⟨Z1568,(R (R Z5804 u114 114) u120 120),Z1568,Z1568⟩,⟨(R u109 Z2441 109),Z7783,(R u109 Z2441 109),(R u109 Z2441 109)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3776,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z885 u20 20),(R Z5232 u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z1857 100),Z6067,(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2757⟩,⟨⟨(R u71 Z366 71),Z4096,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1114,(R (R Z5403 u114 114) u115 115),Z1114,Z1114⟩,⟨(R u71 Z2019 71),Z6570,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2953 121)⟩,⟨⟨Z546,(R Z4745 u114 114),Z546,Z546⟩,⟨Z1331,(R (R Z5579 u115 115) u124 124),Z1331,Z1331⟩,⟨Z2238,Z6909,Z2238,Z2238⟩,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3594,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z733 71),(R Z4974 u115 115),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1603 u96 96),(R (R Z5856 u114 114) u115 115),(R Z1603 u96 96),(R Z1603 u96 96)⟩,Z2482⟩,⟨⟨Z292,Z3826,Z292,Z292⟩,⟨Z943,Z5267,Z943,Z943⟩,⟨Z1903,Z6222,Z1903,Z1903⟩,(R u62 Z2787 62)⟩,⟨⟨(R u65 Z428 65),(R (R Z4317 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1146 7),(R (R Z5434 u32 32) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2074 100),Z6654,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u28 Z566 28),Z4802,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1384,(R (R (R Z5620 u32 32) u96 96) u115 115),Z1384,Z1384⟩,⟨(R u100 Z2273 100),Z7073,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3651,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z785,(R Z5007 u115 115),Z785,Z785⟩,⟨(R u65 Z1704 65),Z5891,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2504⟩,⟨⟨(R u7 Z317 7),Z3863,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1032,(R (R Z5310 u120 120) u124 124),Z1032,Z1032⟩,⟨Z1949,Z6358,Z1949,Z1949⟩,Z2836⟩,⟨⟨Z478,(R (R (R Z4445 u32 32) u96 96) u114 114),Z478,Z478⟩,⟨(R Z1205 u20 20),(R Z5492 u124 124),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u42 Z2149 42),Z6739,(R u42 Z2149 42),(R u42 Z2149 42)⟩,(R u62 Z3191 62)⟩,⟨⟨Z620,(R (R (R Z4833 u32 32) u96 96) u115 115),Z620,Z620⟩,⟨Z1447,(R (R (R Z5643 u32 32) u96 96) u115 115),Z1447,Z1447⟩,⟨(R u62 Z2364 62),Z7264,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3422⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3713,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u1 Z823 1),(R Z5052 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1790 u36 36),Z5998,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R (R Z2586 u52 52) u58 58)⟩,⟨⟨Z334,Z3886,Z334,Z334⟩,⟨Z1074,(R (R (R Z5347 u32 32) u96 96) u115 115),Z1074,Z1074⟩,⟨(R u7 Z1981 7),Z6446,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z2902 u64 64)⟩,⟨⟨Z515,(R Z4544 u120 120),Z515,Z515⟩,⟨(R u121 Z1277 121),(R (R (R Z5516 u32 32) u96 96) u115 115),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2210,Z6874,Z2210,Z2210⟩,Z3231⟩,⟨⟨Z655,(R Z4884 u115 115),Z655,Z655⟩,⟨Z1500,(R Z5739 u114 114),Z1500,Z1500⟩,⟨(R Z2423 u45 45),Z7598,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3547,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z704,(R Z4946 u114 114),Z704,Z704⟩,⟨(R Z1578 u32 32),(R (R Z5809 u115 115) u124 124),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2452,Z7790,Z2452,Z2452⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3783,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z895,(R (R Z5238 u32 32) u96 96),Z895,Z895⟩,⟨(R u116 (R u100 Z1861 100) 116),Z6082,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,(R Z2766 u125 125)⟩,⟨⟨(R u71 Z370 71),(R Z4232 u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1125,(R Z5407 u114 114),Z1125,Z1125⟩,⟨Z2030,Z6590,Z2030,Z2030⟩,(R u121 Z2961 121)⟩,⟨⟨Z553,Z4777,Z553,Z553⟩,⟨Z1339,(R Z5585 u120 120),Z1339,Z1339⟩,⟨Z2242,Z6937,Z2242,Z2242⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3609,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z742 71),Z4978,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),(R (R Z5862 u114 114) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2489⟩,⟨⟨Z296,Z3830,Z296,Z296⟩,⟨(R Z969 u115 115),(R Z5283 u124 124),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u109 Z1911 109),Z6282,(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R u126 Z2806 126)⟩,⟨⟨Z440,(R Z4364 u124 124),Z440,Z440⟩,⟨(R u71 Z1161 71),(R (R Z5439 u32 32) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2099 57),Z6674,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z3056 121)⟩,⟨⟨Z577,(R Z4810 u120 120),Z577,Z577⟩,⟨(R Z1388 u92 92),(R (R Z5624 u32 32) u96 96),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2291 u106 106) u124 124),Z7173,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3666,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z797,(R Z5024 u115 115),Z797,Z797⟩,⟨(R u42 Z1729 42),Z5927,(R u42 Z1729 42),(R u42 Z1729 42)⟩,(R u57 Z2509 57)⟩,⟨⟨(R u71 Z321 71),Z3874,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1051,Z5318,Z1051,Z1051⟩,⟨Z1954,Z6378,Z1954,Z1954⟩,Z2865⟩,⟨⟨(R Z488 u106 106),(R (R (R Z4452 u32 32) u96 96) u115 115),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5497 u114 114) u124 124),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R (R u42 Z2159 42) u58 58),Z6755,(R (R u42 Z2159 42) u58 58),(R (R u42 Z2159 42) u58 58)⟩,(R u126 Z3200 126)⟩,⟨⟨Z628,(R (R Z4837 u32 32) u96 96),Z628,Z628⟩,⟨Z1464,(R (R (R Z5648 u32 32) u96 96) u124 124),Z1464,Z1464⟩,⟨(R u126 (R u109 Z2377 109) 126),Z7298,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3428⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3729,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u65 Z847 65),Z5199,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1796 100),Z6014,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R Z2634 u52 52)⟩,⟨⟨(R u7 Z338 7),Z3988,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1078,(R (R Z5351 u32 32) u96 96),Z1078,Z1078⟩,⟨(R u7 Z1990 7),Z6478,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2940 57)⟩,⟨⟨Z520,(R Z4616 u124 124),Z520,Z520⟩,⟨Z1288,(R (R Z5520 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2221,Z6887,Z2221,Z2221⟩,(R Z3235 u64 64)⟩,⟨⟨Z675,(R (R Z4889 u114 114) u115 115),Z675,Z675⟩,⟨(R u62 Z1518 62),(R (R Z5745 u115 115) u124 124),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u109 Z2428 109),Z7639,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3568,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z713 7),(R (R Z4953 u32 32) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1592,(R Z5816 u124 124),Z1592,Z1592⟩,Z2461⟩,⟨⟨Z269,Z3789,Z269,Z269⟩,⟨Z907,(R (R Z5243 u32 32) u96 96),Z907,Z907⟩,⟨Z1871,Z6114,Z1871,Z1871⟩,(R Z2771 u125 125)⟩,⟨⟨(R u1 Z392 1),(R (R Z4262 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1129,(R Z5412 u120 120),Z1129,Z1129⟩,⟨(R Z2053 u36 36),Z6614,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z557,Z4790,Z557,Z557⟩,⟨(R u28 Z1343 28),(R (R (R Z5602 u32 32) u96 96) u114 114),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2248,Z6988,Z2248,Z2248⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z749 71),(R (R (R Z4985 u32 32) u96 96) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1689 65),(R (R (R Z5866 u115 115) u120 120) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2495⟩,⟨⟨(R u7 Z305 7),Z3839,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5296 u124 124),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1925,Z6318,Z1925,Z1925⟩,Z2825⟩,⟨⟨(R u42 Z456 42),(R (R Z4425 u32 32) u96 96),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u71 Z1169 71),(R Z5458 u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6713,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R u28 Z3081 28)⟩,⟨⟨Z585,Z4817,Z585,Z585⟩,⟨(R Z1392 u92 92),(R (R (R Z5635 u32 32) u96 96) u120 120),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R u109 Z2342 109) u125 125),Z7218,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3382⟩⟩,⟨⟨⟨Z87,Z3677,Z87,Z87⟩,⟨Z806,Z5038,Z806,Z806⟩,⟨(R u100 Z1751 100),Z5962,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u121 Z2551 121)⟩,⟨⟨(R u71 Z326 71),Z3878,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1058,(R (R Z5327 u32 32) u96 96),Z1058,Z1058⟩,⟨Z1966,Z6406,Z1966,Z1966⟩,(R (R Z2874 u115 115) u120 120)⟩,⟨⟨(R Z492 u106 106),(R (R (R Z4460 u32 32) u96 96) u120 120),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R u57 Z1248 57),(R Z5502 u115 115),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,Z6789,Z2189,Z2189⟩,(R u126 Z3204 126)⟩,⟨⟨(R u109 Z635 109),(R Z4857 u124 124),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1475,(R (R (R Z5652 u32 32) u96 96) u124 124),Z1475,Z1475⟩,⟨(R u126 Z2390 126),Z7456,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3445⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3754,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u65 Z854 65),(R Z5216 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1849 100),Z6030,(R u100 Z1849 100),(R u100 Z1849 100)⟩,Z2735⟩,⟨⟨(R u7 Z342 7),(R Z4028 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1087,Z5383,Z1087,Z1087⟩,⟨(R u7 Z1996 7),Z6502,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2944 57)⟩,⟨⟨Z526,(R (R Z4684 u114 114) u120 120),Z526,Z526⟩,⟨(R u28 Z1299 28),Z5552,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2228,Z6892,Z2228,Z2228⟩,Z3247⟩,⟨⟨Z680,(R (R Z4896 u115 115) u124 124),Z680,Z680⟩,⟨(R u126 Z1535 126),(R Z5751 u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2432,Z7701,Z2432,Z2432⟩,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3519,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z692,(R Z4931 u114 114),Z692,Z692⟩,⟨Z1553,(R Z5800 u124 124),Z1553,Z1553⟩,⟨(R u109 Z2438 109),Z7775,(R u109 Z2438 109),(R u109 Z2438 109)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3762,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z873,(R Z5229 u114 114),Z873,Z873⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6054,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,Z2748⟩,⟨⟨(R u71 Z363 71),(R (R Z4070 u32 32) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1105,(R Z5400 u120 120),Z1105,Z1105⟩,⟨(R u71 Z2013 71),Z6518,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2949 121)⟩,⟨⟨Z543,Z4740,Z543,Z543⟩,⟨Z1319,(R (R Z5575 u114 114) u124 124),Z1319,Z1319⟩,⟨Z2235,Z6897,Z2235,Z2235⟩,(R Z3258 u125 125)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3585,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z722 7),Z4965,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1600 u96 96),(R (R Z5850 u120 120) u124 124),(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R Z2477 u64 64)⟩,⟨⟨Z289,Z3822,Z289,Z289⟩,⟨(R Z940 u20 20),(R Z5262 u114 114),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u109 Z1899 109),Z6183,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u62 Z2781 62)⟩,⟨⟨(R u65 Z422 65),(R Z4304 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1141 7),Z5427,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2067 100),Z6638,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u28 Z563 28),(R Z4797 u124 124),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1358,(R (R Z5607 u32 32) u96 96),Z1358,Z1358⟩,⟨(R u42 Z2258 42),Z7044,(R u42 Z2258 42),(R u42 Z2258 42)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3645,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z779 u32 32),(R (R Z4990 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u65 Z1700 65),Z5875,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2501⟩,⟨⟨(R u7 Z314 7),Z3860,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5305 u115 115) u124 124),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1937,Z6338,Z1937,Z1937⟩,Z2830⟩,⟨⟨Z469,(R (R Z4435 u32 32) u96 96),Z469,Z469⟩,⟨Z1177,(R Z5475 u114 114),Z1177,Z1177⟩,⟨(R u42 Z2141 42),Z6727,(R u42 Z2141 42),(R u42 Z2141 42)⟩,(R u62 Z3181 62)⟩,⟨⟨(R Z597 u92 92),(R (R Z4829 u32 32) u96 96),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u28 Z1410 28),(R (R (R (R Z5640 u32 32) u96 96) u114 114) u120 120),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2348,Z7258,Z2348,Z2348⟩,Z3390⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3708,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z811,(R (R Z5048 u115 115) u120 120),Z811,Z811⟩,⟨(R Z1787 u36 36),Z5982,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R Z2582 u52 52) u58 58)⟩,⟨⟨(R u71 Z331 71),Z3883,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1070,(R (R Z5343 u32 32) u96 96),Z1070,Z1070⟩,⟨Z1975,Z6431,Z1975,Z1975⟩,Z2888⟩,⟨⟨Z506,(R (R Z4466 u32 32) u96 96),Z506,Z506⟩,⟨(R u121 Z1271 121),(R (R Z5512 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2200,Z6865,Z2200,Z2200⟩,(R u126 Z3209 126)⟩,⟨⟨Z652,(R Z4874 u124 124),Z652,Z652⟩,⟨(R Z1497 u125 125),(R Z5735 u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2418,Z7518,Z2418,Z2418⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3534,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z701,(R Z4935 u124 124),Z701,Z701⟩,⟨(R Z1574 u32 32),(R (R Z5805 u114 114) u124 124),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u109 Z2443 109),Z7786,(R u109 Z2443 109),(R u109 Z2443 109)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3778,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z887 u20 20),(R Z5233 u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z6070,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,Z2758⟩,⟨⟨(R u71 Z367 71),(R Z4116 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1119,(R Z5404 u114 114),Z1119,Z1119⟩,⟨(R u71 Z2021 71),Z6574,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u28 Z549 28),(R Z4749 u124 124),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R Z1336 u92 92),(R Z5582 u124 124),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2239,Z6911,Z2239,Z2239⟩,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3595,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z736 71),Z4975,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1604 u96 96),(R (R Z5857 u114 114) u120 120),(R Z1604 u96 96),(R Z1604 u96 96)⟩,Z2485⟩,⟨⟨Z293,Z3827,Z293,Z293⟩,⟨(R u84 Z944 84),(R Z5279 u114 114),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u109 Z1905 109),Z6250,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u62 Z2789 62)⟩,⟨⟨(R u65 Z430 65),(R (R Z4318 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1148 7),(R (R Z5436 u32 32) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2080 u120 120),Z6658,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u57 Z3032 57)⟩,⟨⟨Z573,Z4804,Z573,Z573⟩,⟨Z1385,(R (R Z5621 u32 32) u96 96),Z1385,Z1385⟩,⟨Z2275,Z7141,Z2275,Z2275⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3661,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z788,(R Z5009 u120 120),Z788,Z788⟩,⟨Z1706,Z5899,Z1706,Z1706⟩,Z2505⟩,⟨⟨(R u71 Z318 71),Z3866,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1044,(R Z5312 u124 124),Z1044,Z1044⟩,⟨Z1950,Z6366,Z1950,Z1950⟩,Z2838⟩,⟨⟨Z480,(R (R (R Z4446 u32 32) u96 96) u114 114),Z480,Z480⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5494 u114 114) u115 115),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u42 Z2151 42),Z6744,(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u62 Z3192 62)⟩,⟨⟨(R Z621 u45 45),(R (R Z4834 u32 32) u96 96),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1455,(R (R (R (R Z5645 u32 32) u96 96) u115 115) u124 124),Z1455,Z1455⟩,⟨(R u62 (R u42 Z2365 42) 62),Z7266,(R u62 (R u42 Z2365 42) 62),(R u62 (R u42 Z2365 42) 62)⟩,Z3424⟩⟩,⟨⟨⟨Z141,Z3715,Z141,Z141⟩,⟨(R u65 Z840 65),(R (R Z5054 u120 120) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1791,Z6002,Z1791,Z1791⟩,Z2629⟩,⟨⟨(R u7 Z335 7),Z3974,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1075,(R (R Z5348 u32 32) u96 96),Z1075,Z1075⟩,⟨(R u7 Z1984 7),Z6450,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z2904 u52 52) u64 64)⟩,⟨⟨Z517,(R Z4548 u124 124),Z517,Z517⟩,⟨(R u121 Z1279 121),(R (R Z5517 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2212,Z6884,Z2212,Z2212⟩,(R Z3232 u64 64)⟩,⟨⟨Z657,(R Z4886 u120 120),Z657,Z657⟩,⟨(R u62 Z1507 62),(R (R Z5741 u114 114) u124 124),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2425 u45 45),Z7599,(R Z2425 u45 45),(R Z2425 u45 45)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3550,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z705,(R Z4949 u120 120),Z705,Z705⟩,⟨Z1579,(R Z5812 u124 124),Z1579,Z1579⟩,⟨Z2454,Z7791,Z2454,Z2454⟩⟩,⟨⟨Z247,Z3784,Z247,Z247⟩,⟨(R u84 Z901 84),(R (R Z5240 u32 32) u96 96),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z6086,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,(R Z2767 u125 125)⟩,⟨⟨Z386,(R Z4244 u120 120),Z386,Z386⟩,⟨Z1126,(R Z5408 u115 115),Z1126,Z1126⟩,⟨Z2044,Z6598,Z2044,Z2044⟩,(R u121 Z2962 121)⟩,⟨⟨(R u28 Z554 28),(R Z4782 u124 124),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1340 u92 92),(R Z5586 u124 124),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u42 Z2243 42),Z6955,(R u42 Z2243 42),(R u42 Z2243 42)⟩,Z3318⟩⟩,⟨⟨⟨Z35,Z3610,Z35,Z35⟩,⟨(R u71 Z745 71),(R (R Z4980 u32 32) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),(R (R Z5863 u115 115) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2490⟩,⟨⟨Z297,Z3833,Z297,Z297⟩,⟨(R u84 Z999 84),(R Z5292 u114 114),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u109 Z1914 109),Z6294,(R u109 Z1914 109),(R u109 Z1914 109)⟩,(R u126 Z2807 126)⟩,⟨⟨(R u42 Z447 42),(R (R Z4370 u32 32) u96 96),(R u42 Z447 42),(R u42 Z447 42)⟩,⟨(R u71 Z1163 71),(R (R (R Z5440 u32 32) u96 96) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6690,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R u121 Z3057 121)⟩,⟨⟨Z579,(R Z4811 u124 124),Z579,Z579⟩,⟨(R Z1389 u92 92),(R (R (R Z5632 u32 32) u96 96) u114 114),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u109 Z2332 109),Z7179,(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3670,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z799,(R Z5027 u124 124),Z799,Z799⟩,⟨(R u42 Z1732 42),Z5943,(R u42 Z1732 42),(R u42 Z1732 42)⟩,(R u57 Z2512 57)⟩,⟨⟨(R u71 Z322 71),Z3875,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1053,(R Z5321 u114 114),Z1053,Z1053⟩,⟨Z1957,Z6386,Z1957,Z1957⟩,Z2866⟩,⟨⟨(R Z489 u106 106),(R (R Z4454 u32 32) u96 96),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨Z1235,(R Z5498 u114 114),Z1235,Z1235⟩,⟨(R (R u42 Z2160 42) u58 58),Z6757,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u109 Z629 109),Z4852,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1469,(R (R Z5649 u32 32) u96 96),Z1469,Z1469⟩,⟨(R u126 (R u109 Z2382 109) 126),Z7323,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3430⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3730,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u65 Z849 65),(R Z5206 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1817 u115 115),Z6015,(R Z1817 u115 115),(R Z1817 u115 115)⟩,(R Z2635 u52 52)⟩,⟨⟨(R u7 Z339 7),(R (R Z3998 u32 32) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1079,Z5364,Z1079,Z1079⟩,⟨(R u7 Z1992 7),Z6482,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2941 57)⟩,⟨⟨Z522,Z4619,Z522,Z522⟩,⟨(R u28 Z1289 28),(R Z5539 u120 120),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2222,Z6888,Z2222,Z2222⟩,Z3242⟩,⟨⟨Z677,(R (R Z4891 u114 114) u120 120),Z677,Z677⟩,⟨(R u62 Z1519 62),(R Z5746 u115 115),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u109 Z2429 109),Z7656,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3569,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z714 7),Z4955,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1594,(R (R Z5840 u114 114) u120 120),Z1594,Z1594⟩,Z2463⟩,⟨⟨Z270,Z3801,Z270,Z270⟩,⟨(R Z915 u114 114),(R (R (R Z5244 u32 32) u96 96) u120 120),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1893 u45 45),Z6126,(R Z1893 u45 45),(R Z1893 u45 45)⟩,Z2772⟩,⟨⟨(R u1 Z398 1),(R (R Z4263 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1132 7),Z5414,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2055 u36 36),Z6618,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3018⟩,⟨⟨(R u28 Z558 28),Z4792,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 Z1344 28),(R (R (R Z5603 u32 32) u96 96) u115 115),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2249,Z7004,Z2249,Z2249⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z751 71),(R (R (R Z4986 u32 32) u96 96) u115 115),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1692 65),(R (R Z5868 u115 115) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2497⟩,⟨⟨(R u7 Z306 7),Z3840,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1008 84),Z5297,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1928,Z6322,Z1928,Z1928⟩,Z2826⟩,⟨⟨(R u42 Z459 42),(R (R Z4427 u32 32) u96 96),(R u42 Z459 42),(R u42 Z459 42)⟩,⟨(R u71 Z1171 71),(R Z5459 u115 115),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6722,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R Z593 u92 92),Z4819,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1393,(R (R (R Z5636 u32 32) u96 96) u124 124),Z1393,Z1393⟩,⟨(R (R u109 Z2344 109) u125 125),Z7220,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3689,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z807 u96 96),(R Z5039 u120 120),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R (R Z1763 u106 106) u114 114),Z5966,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,(R (R Z2556 u114 114) u115 115)⟩,⟨⟨(R u71 Z327 71),Z3879,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1060,Z5333,Z1060,Z1060⟩,⟨Z1971,Z6415,Z1971,Z1971⟩,(R Z2875 u120 120)⟩,⟨⟨Z493,(R (R (R Z4461 u32 32) u96 96) u124 124),Z493,Z493⟩,⟨(R u57 Z1250 57),(R Z5503 u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2191,Z6852,Z2191,Z2191⟩,(R u126 Z3205 126)⟩,⟨⟨Z637,Z4869,Z637,Z637⟩,⟨Z1485,(R Z5723 u124 124),Z1485,Z1485⟩,⟨(R u126 Z2394 126),Z7457,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3446⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3756,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u65 Z856 65),Z5218,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z6031,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,Z2740⟩,⟨⟨(R u7 Z343 7),(R Z4032 u115 115),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1088,Z5386,Z1088,Z1088⟩,⟨(R u7 Z1997 7),Z6506,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2945 57)⟩,⟨⟨Z529,(R (R Z4688 u114 114) u124 124),Z529,Z529⟩,⟨(R u28 Z1300 28),(R Z5557 u124 124),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2230,Z6893,Z2230,Z2230⟩,Z3254⟩,⟨⟨Z683,(R Z4899 u124 124),Z683,Z683⟩,⟨(R u126 Z1536 126),(R Z5752 u124 124),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2433,Z7704,Z2433,Z2433⟩,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3521,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z696,(R Z4932 u115 115),Z696,Z696⟩,⟨Z1564,Z5801,Z1564,Z1564⟩,⟨(R u109 Z2439 109),Z7778,(R u109 Z2439 109),(R u109 Z2439 109)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3763,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z882,(R Z5230 u115 115),Z882,Z882⟩,⟨(R u100 Z1855 100),Z6058,(R u100 Z1855 100),(R u100 Z1855 100)⟩,Z2749⟩,⟨⟨(R u71 Z364 71),(R (R Z4072 u32 32) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1108,(R Z5401 u124 124),Z1108,Z1108⟩,⟨(R u71 Z2016 71),Z6522,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2951 121)⟩,⟨⟨Z544,Z4742,Z544,Z544⟩,⟨Z1320,(R Z5576 u114 114),Z1320,Z1320⟩,⟨Z2236,Z6898,Z2236,Z2236⟩,(R Z3259 u125 125)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3589,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z723 7),(R (R Z4966 u32 32) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1601 u96 96),(R Z5852 u124 124),(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R Z2478 u64 64)⟩,⟨⟨Z290,Z3823,Z290,Z290⟩,⟨(R Z941 u20 20),Z5264,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1900,Z6190,Z1900,Z1900⟩,(R u62 Z2783 62)⟩,⟨⟨(R u65 Z424 65),(R Z4306 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1143 7),(R Z5429 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2069 100),Z6642,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u57 Z3029 57)⟩,⟨⟨Z564,Z4798,Z564,Z564⟩,⟨Z1378,(R (R Z5618 u32 32) u96 96),Z1378,Z1378⟩,⟨Z2261,Z7049,Z2261,Z2261⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3647,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z780,Z5005,Z780,Z780⟩,⟨(R u65 Z1701 65),Z5879,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2502⟩,⟨⟨(R u7 Z315 7),Z3861,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1023,(R Z5307 u120 120),Z1023,Z1023⟩,⟨Z1945,Z6350,Z1945,Z1945⟩,Z2831⟩,⟨⟨Z472,(R (R Z4436 u32 32) u96 96),Z472,Z472⟩,⟨Z1182,(R Z5479 u124 124),Z1182,Z1182⟩,⟨(R u42 Z2145 42),Z6731,(R u42 Z2145 42),(R u42 Z2145 42)⟩,(R u62 Z3182 62)⟩,⟨⟨(R Z598 u92 92),(R (R Z4831 u32 32) u96 96),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R (R (R Z5641 u32 32) u96 96) u114 114) u124 124),(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,⟨(R u62 (R u42 Z2360 42) 62),Z7259,(R u62 (R u42 Z2360 42) 62),(R u62 (R u42 Z2360 42) 62)⟩,Z3413⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3710,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z814 1),(R (R Z5049 u115 115) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1788 u36 36),Z5986,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R Z2584 u52 52) u58 58)⟩,⟨⟨(R u71 Z332 71),Z3884,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1072,(R (R Z5345 u32 32) u96 96),Z1072,Z1072⟩,⟨Z1976,Z6434,Z1976,Z1976⟩,(R (R Z2899 u52 52) u64 64)⟩,⟨⟨Z512,(R (R Z4468 u32 32) u96 96),Z512,Z512⟩,⟨(R u121 Z1274 121),(R (R Z5514 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2204,Z6869,Z2204,Z2204⟩,(R u126 (R Z3210 u125 125) 126)⟩,⟨⟨Z653,Z4875,Z653,Z653⟩,⟨(R Z1498 u125 125),(R Z5736 u124 124),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2420,Z7535,Z2420,Z2420⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3545,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z702,Z4937,Z702,Z702⟩,⟨(R Z1575 u32 32),(R Z5807 u115 115),(R Z1575 u32 32),(R Z1575 u32 32)⟩,⟨Z2444,Z7787,Z2444,Z2444⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3780,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z891 84),Z5234,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1859 100),Z6071,(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2761⟩,⟨⟨(R u71 Z368 71),(R (R Z4202 u32 32) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1123,(R (R Z5405 u114 114) u120 120),Z1123,Z1123⟩,⟨(R u71 Z2022 71),Z6578,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2956 121)⟩,⟨⟨Z551,(R (R Z4771 u32 32) u96 96),Z551,Z551⟩,⟨(R Z1337 u92 92),Z5583,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2240,Z6912,Z2240,Z2240⟩,(R u126 Z3293 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3596,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z739 71),(R Z4976 u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1605,(R (R Z5858 u114 114) u124 124),Z1605,Z1605⟩,Z2487⟩,⟨⟨Z294,Z3828,Z294,Z294⟩,⟨(R u84 Z945 84),(R Z5280 u115 115),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u109 Z1908 109),Z6266,(R u109 Z1908 109),(R u109 Z1908 109)⟩,(R u62 Z2790 62)⟩,⟨⟨(R u65 Z431 65),(R (R Z4319 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1149 7),(R (R (R Z5437 u32 32) u96 96) u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,Z6662,Z2083,Z2083⟩,(R u57 Z3033 57)⟩,⟨⟨Z574,(R Z4807 u114 114),Z574,Z574⟩,⟨Z1386,(R (R (R Z5622 u32 32) u96 96) u120 120),Z1386,Z1386⟩,⟨(R u100 Z2277 100),Z7144,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3663,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z791,(R Z5010 u124 124),Z791,Z791⟩,⟨Z1712,Z5911,Z1712,Z1712⟩,Z2506⟩,⟨⟨(R u71 Z319 71),Z3868,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1046,Z5313,Z1046,Z1046⟩,⟨Z1951,Z6370,Z1951,Z1951⟩,Z2839⟩,⟨⟨Z483,(R (R (R Z4448 u32 32) u96 96) u114 114),Z483,Z483⟩,⟨(R u84 Z1209 84),(R Z5495 u114 114),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u42 Z2154 42),Z6749,(R u42 Z2154 42),(R u42 Z2154 42)⟩,(R u62 Z3193 62)⟩,⟨⟨(R Z624 u45 45),(R (R (R Z4835 u32 32) u96 96) u120 120),(R Z624 u45 45),(R Z624 u45 45)⟩,⟨Z1458,(R (R (R Z5646 u32 32) u96 96) u115 115),Z1458,Z1458⟩,⟨(R u62 (R u42 Z2367 42) 62),Z7267,(R u62 (R u42 Z2367 42) 62),(R u62 (R u42 Z2367 42) 62)⟩,Z3425⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3716,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u65 Z843 65),(R Z5056 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1792 100),Z6006,(R u100 Z1792 100),(R u100 Z1792 100)⟩,Z2632⟩,⟨⟨(R u7 Z336 7),Z3976,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1076,(R (R (R Z5349 u32 32) u96 96) u120 120),Z1076,Z1076⟩,⟨(R u7 Z1986 7),Z6466,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2938 57)⟩,⟨⟨Z518,Z4596,Z518,Z518⟩,⟨(R u121 Z1280 121),(R (R (R Z5518 u32 32) u96 96) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2213,Z6885,Z2213,Z2213⟩,(R Z3233 u64 64)⟩,⟨⟨Z663,(R Z4887 u124 124),Z663,Z663⟩,⟨(R u62 Z1509 62),(R Z5742 u114 114),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2426,Z7601,Z2426,Z2426⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3564,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z707 7),(R Z4950 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1590,Z5813,Z1590,Z1590⟩,⟨Z2455,Z7793,Z2455,Z2455⟩⟩,⟨⟨Z267,Z3786,Z267,Z267⟩,⟨(R u84 Z902 84),(R (R (R Z5241 u32 32) u96 96) u114 114),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6090,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,(R Z2769 u125 125)⟩,⟨⟨Z387,Z4260,Z387,Z387⟩,⟨Z1127,(R (R Z5409 u115 115) u120 120),Z1127,Z1127⟩,⟨Z2050,Z6602,Z2050,Z2050⟩,(R u121 Z2963 121)⟩,⟨⟨Z555,Z4783,Z555,Z555⟩,⟨Z1341,(R (R Z5599 u32 32) u96 96),Z1341,Z1341⟩,⟨(R u42 Z2245 42),Z6978,(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3611,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z746 71),(R (R Z4982 u32 32) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),(R (R Z5864 u115 115) u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2491⟩,⟨⟨Z298,Z3835,Z298,Z298⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5294,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1920,Z6306,Z1920,Z1920⟩,(R u126 Z2818 126)⟩,⟨⟨(R u42 Z450 42),(R (R Z4372 u32 32) u96 96),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u71 Z1165 71),(R (R (R Z5441 u32 32) u96 96) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2123 121),Z6698,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3060 121)⟩,⟨⟨Z581,Z4812,Z581,Z581⟩,⟨(R Z1390 u92 92),(R (R (R Z5633 u32 32) u96 96) u115 115),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u109 Z2334 109),Z7193,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3672,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z802,(R Z5036 u114 114),Z802,Z802⟩,⟨(R Z1735 u36 36),Z5954,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u57 Z2518 57)⟩,⟨⟨(R u71 Z324 71),Z3876,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1054,(R Z5324 u120 120),Z1054,Z1054⟩,⟨Z1960,Z6390,Z1960,Z1960⟩,(R (R Z2872 u115 115) u120 120)⟩,⟨⟨(R Z490 u106 106),(R (R Z4456 u32 32) u96 96),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u57 Z1239 57),(R (R Z5500 u115 115) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R u42 Z2161 42) u58 58),Z6760,(R (R u42 Z2161 42) u58 58),(R (R u42 Z2161 42) u58 58)⟩,(R u126 Z3202 126)⟩,⟨⟨Z631,(R Z4853 u114 114),Z631,Z631⟩,⟨Z1470,(R (R (R (R Z5650 u32 32) u96 96) u120 120) u124 124),Z1470,Z1470⟩,⟨(R u126 (R u109 Z2384 109) 126),Z7366,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3441⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3732,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u65 Z851 65),Z5207,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1846 100),Z6018,(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z2719⟩,⟨⟨(R u7 Z340 7),(R (R Z4000 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1081,(R Z5371 u124 124),Z1081,Z1081⟩,⟨(R u7 Z1993 7),Z6490,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2942 57)⟩,⟨⟨Z523,Z4620,Z523,Z523⟩,⟨(R u28 Z1290 28),(R Z5540 u124 124),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2224,Z6889,Z2224,Z2224⟩,Z3245⟩,⟨⟨Z678,(R (R Z4892 u114 114) u124 124),Z678,Z678⟩,⟨(R u62 Z1520 62),(R Z5748 u124 124),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u109 Z2430 109),Z7659,(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3570,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z716 7),Z4959,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1595,(R (R Z5841 u114 114) u124 124),Z1595,Z1595⟩,Z2465⟩,⟨⟨Z285,Z3803,Z285,Z285⟩,⟨Z917,(R (R (R Z5245 u32 32) u96 96) u124 124),Z917,Z917⟩,⟨Z1894,Z6138,Z1894,Z1894⟩,(R u62 Z2774 62)⟩,⟨⟨(R u65 Z415 65),(R (R Z4264 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1135 7),(R (R Z5415 u120 120) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2057 100),Z6626,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u28 Z560 28),(R Z4793 u114 114),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1346 28),(R (R Z5604 u32 32) u96 96),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2252,Z7005,Z2252,Z2252⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z758,(R (R Z4987 u32 32) u96 96),Z758,Z758⟩,⟨(R u65 Z1694 65),(R (R Z5869 u120 120) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2498⟩,⟨⟨(R u7 Z308 7),Z3854,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5299 u114 114),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1931,Z6326,Z1931,Z1931⟩,Z2827⟩,⟨⟨(R u42 Z460 42),(R (R Z4428 u32 32) u96 96),(R u42 Z460 42),(R u42 Z460 42)⟩,⟨(R u71 Z1172 71),(R Z5461 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u42 Z2137 42),Z6723,(R u42 Z2137 42),(R u42 Z2137 42)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z594,(R Z4824 u124 124),Z594,Z594⟩,⟨(R u28 Z1397 28),(R (R Z5637 u32 32) u96 96),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R (R u109 Z2345 109) u125 125),Z7221,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3691,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z808 u96 96),(R Z5040 u124 124),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1765,Z5970,Z1765,Z1765⟩,Z2570⟩,⟨⟨(R u71 Z328 71),Z3880,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1062,(R Z5337 u120 120),Z1062,Z1062⟩,⟨Z1972,Z6418,Z1972,Z1972⟩,(R (R Z2876 u115 115) u120 120)⟩,⟨⟨Z499,(R (R (R Z4462 u32 32) u96 96) u124 124),Z499,Z499⟩,⟨(R u121 Z1265 121),(R (R Z5506 u120 120) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2194,Z6855,Z2194,Z2194⟩,(R u126 Z3206 126)⟩,⟨⟨(R u109 Z641 109),(R Z4870 u114 114),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1487,(R Z5732 u114 114),Z1487,Z1487⟩,⟨Z2401,Z7458,Z2401,Z2401⟩,Z3447⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3757,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z859,(R Z5219 u120 120),Z859,Z859⟩,⟨(R u100 Z1851 100),Z6042,(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2741⟩,⟨⟨(R u7 Z344 7),(R Z4042 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1101,(R Z5387 u120 120),Z1101,Z1101⟩,⟨(R u71 Z2007 71),Z6510,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2946 57)⟩,⟨⟨Z535,(R Z4696 u115 115),Z535,Z535⟩,⟨(R u28 Z1302 28),(R Z5570 u124 124),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2232,Z6894,Z2232,Z2232⟩,Z3255⟩,⟨⟨Z685,(R (R Z4901 u120 120) u124 124),Z685,Z685⟩,⟨(R u126 Z1544 126),(R Z5796 u114 114),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2434,Z7714,Z2434,Z2434⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3528,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z699,Z4933,Z699,Z699⟩,⟨Z1566,(R (R Z5802 u114 114) u115 115),Z1566,Z1566⟩,⟨(R u109 Z2440 109),Z7781,(R u109 Z2440 109),(R u109 Z2440 109)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3775,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z884,Z5231,Z884,Z884⟩,⟨(R u116 (R u100 Z1856 100) 116),Z6066,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,Z2751⟩,⟨⟨(R u71 Z365 71),Z4088,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1112,Z5402,Z1112,Z1112⟩,⟨(R u71 Z2018 71),Z6530,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2952 121)⟩,⟨⟨Z545,Z4744,Z545,Z545⟩,⟨Z1322,(R Z5577 u115 115),Z1322,Z1322⟩,⟨Z2237,Z6900,Z2237,Z2237⟩,(R Z3260 u125 125)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3591,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z725 7),(R Z4973 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1602 u96 96),(R (R (R Z5855 u114 114) u115 115) u124 124),(R Z1602 u96 96),(R Z1602 u96 96)⟩,(R Z2480 u64 64)⟩,⟨⟨Z291,Z3824,Z291,Z291⟩,⟨(R Z942 u20 20),(R Z5266 u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u109 Z1902 109),Z6218,(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R u62 Z2786 62)⟩,⟨⟨(R u65 Z427 65),(R Z4308 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1145 7),(R (R Z5432 u32 32) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2071,Z6650,Z2071,Z2071⟩,(R u57 Z3030 57)⟩,⟨⟨(R u28 Z565 28),(R (R Z4800 u32 32) u96 96),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1381,(R (R (R Z5619 u32 32) u96 96) u114 114),Z1381,Z1381⟩,⟨(R Z2267 u36 36),Z7059,(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3649,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z783 u32 32),(R Z5006 u114 114),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u65 Z1703 65),Z5883,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2503⟩,⟨⟨(R u7 Z316 7),Z3862,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1025,(R Z5308 u124 124),Z1025,Z1025⟩,⟨Z1948,Z6354,Z1948,Z1948⟩,Z2832⟩,⟨⟨Z477,(R (R Z4444 u32 32) u96 96),Z477,Z477⟩,⟨(R (R Z1203 u20 20) u32 32),Z5480,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u42 Z2147 42),Z6733,(R u42 Z2147 42),(R u42 Z2147 42)⟩,(R u62 Z3183 62)⟩,⟨⟨Z599,(R (R (R Z4832 u32 32) u96 96) u114 114),Z599,Z599⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R (R Z5642 u32 32) u96 96) u114 114),(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨(R u62 Z2362 62),Z7261,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3415⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3712,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z817 1),(R Z5050 u115 115),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1789 u36 36),Z5994,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R Z2585 u58 58)⟩,⟨⟨(R u71 Z333 71),Z3885,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1073,(R (R (R Z5346 u32 32) u96 96) u114 114),Z1073,Z1073⟩,⟨Z1977,Z6438,Z1977,Z1977⟩,(R (R Z2900 u52 52) u64 64)⟩,⟨⟨Z514,(R Z4532 u114 114),Z514,Z514⟩,⟨(R u121 Z1276 121),(R (R (R Z5515 u32 32) u96 96) u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,Z6870,Z2207,Z2207⟩,Z3211⟩,⟨⟨Z654,(R Z4883 u114 114),Z654,Z654⟩,⟨(R Z1499 u125 125),Z5737,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2422 u45 45),Z7538,(R Z2422 u45 45),(R Z2422 u45 45)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3546,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z703,(R (R Z4939 u32 32) u96 96),Z703,Z703⟩,⟨(R Z1576 u32 32),(R (R Z5808 u115 115) u120 120),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨Z2446,Z7788,Z2446,Z2446⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3782,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z892 84),(R (R Z5236 u32 32) u96 96),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6074,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,Z2764⟩,⟨⟨(R u71 Z369 71),(R (R Z4204 u32 32) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1124,(R (R Z5406 u114 114) u124 124),Z1124,Z1124⟩,⟨(R u71 Z2023 71),Z6586,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u28 Z552 28),Z4775,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1338 u92 92),(R (R Z5584 u120 120) u124 124),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2241,Z6923,Z2241,Z2241⟩,(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3606,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z740 71),(R Z4977 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1659,(R (R (R Z5860 u114 114) u120 120) u124 124),Z1659,Z1659⟩,Z2488⟩,⟨⟨Z295,Z3829,Z295,Z295⟩,⟨(R u84 Z948 84),(R Z5282 u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1909,Z6274,Z1909,Z1909⟩,(R u62 Z2792 62)⟩,⟨⟨Z436,(R (R Z4320 u32 32) u96 96),Z436,Z436⟩,⟨(R u71 Z1158 71),(R (R (R Z5438 u32 32) u96 96) u115 115),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6670,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R u57 Z3034 57)⟩,⟨⟨Z576,(R Z4808 u115 115),Z576,Z576⟩,⟨Z1387,(R (R (R Z5623 u32 32) u96 96) u124 124),Z1387,Z1387⟩,⟨(R u100 Z2286 100),Z7158,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3665,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z795,Z5011,Z795,Z795⟩,⟨(R u42 Z1720 42),Z5923,(R u42 Z1720 42),(R u42 Z1720 42)⟩,Z2507⟩,⟨⟨(R u71 Z320 71),Z3873,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1049,(R (R Z5314 u32 32) u96 96),Z1049,Z1049⟩,⟨Z1953,Z6374,Z1953,Z1953⟩,Z2851⟩,⟨⟨Z487,(R (R (R Z4450 u32 32) u96 96) u115 115),Z487,Z487⟩,⟨(R u84 Z1220 84),(R (R Z5496 u114 114) u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R u42 Z2157 42) u58 58),Z6751,(R (R u42 Z2157 42) u58 58),(R (R u42 Z2157 42) u58 58)⟩,(R (R u62 (R Z3194 u58 58) 62) u64 64)⟩,⟨⟨(R Z625 u45 45),(R (R (R Z4836 u32 32) u96 96) u124 124),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1461,(R (R (R Z5647 u32 32) u96 96) u120 120),Z1461,Z1461⟩,⟨(R u62 Z2368 62),Z7278,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3427⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3722,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u65 Z845 65),(R (R Z5195 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1793 100),Z6010,(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2633⟩,⟨⟨(R u7 Z337 7),Z3986,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1077,(R (R (R Z5350 u32 32) u96 96) u124 124),Z1077,Z1077⟩,⟨(R u7 Z1987 7),Z6475,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2939 57)⟩,⟨⟨Z519,(R Z4604 u115 115),Z519,Z519⟩,⟨Z1282,(R (R (R Z5519 u32 32) u96 96) u124 124),Z1282,Z1282⟩,⟨Z2220,Z6886,Z2220,Z2220⟩,(R Z3234 u64 64)⟩,⟨⟨Z664,Z4888,Z664,Z664⟩,⟨(R u62 Z1510 62),(R Z5743 u115 115),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2427 u45 45),Z7604,(R Z2427 u45 45),(R Z2427 u45 45)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3566,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z710 7),Z4952,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1591,(R (R Z5814 u120 120) u124 124),Z1591,Z1591⟩,⟨Z2459,Z7823,Z2459,Z2459⟩⟩,⟨⟨Z268,Z3787,Z268,Z268⟩,⟨(R u84 Z904 84),(R (R (R Z5242 u32 32) u96 96) u115 115),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u100 Z1866 100),Z6098,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R Z2770 u125 125)⟩,⟨⟨(R u1 Z389 1),(R (R Z4261 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1128,(R (R Z5410 u115 115) u124 124),Z1128,Z1128⟩,⟨(R Z2052 u36 36),Z6606,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u28 Z556 28),(R (R Z4786 u32 32) u96 96),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u28 Z1342 28),(R (R Z5601 u32 32) u96 96),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R u42 Z2246 42),Z6987,(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z748 71),(R (R Z4984 u32 32) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1674 1),(R Z5865 u115 115),(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2493⟩,⟨⟨(R u7 Z304 7),Z3837,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5295 u120 120),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1924,Z6315,Z1924,Z1924⟩,(R (R Z2821 u114 114) u120 120)⟩,⟨⟨(R u42 Z453 42),(R Z4416 u124 124),(R u42 Z453 42),(R u42 Z453 42)⟩,⟨(R u71 Z1167 71),(R (R Z5442 u32 32) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2125 121),Z6706,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3069 u115 115) u124 124)⟩,⟨⟨Z583,(R (R Z4813 u32 32) u96 96),Z583,Z583⟩,⟨(R Z1391 u92 92),(R (R Z5634 u32 32) u96 96),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u109 Z2336 109),Z7198,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3675,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z805 u96 96),(R Z5037 u115 115),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u100 Z1739 100),Z5958,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u121 Z2550 121)⟩,⟨⟨(R u71 Z325 71),Z3877,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1056,(R Z5325 u124 124),Z1056,Z1056⟩,⟨Z1963,Z6398,Z1963,Z1963⟩,(R (R Z2873 u115 115) u120 120)⟩,⟨⟨(R Z491 u106 106),(R (R (R Z4458 u32 32) u96 96) u120 120),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u57 Z1242 57),(R (R Z5501 u115 115) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R u42 Z2162 42) u58 58),Z6784,(R (R u42 Z2162 42) u58 58),(R (R u42 Z2162 42) u58 58)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u109 Z632 109),(R Z4856 u120 120),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1472,(R (R (R Z5651 u32 32) u96 96) u120 120),Z1472,Z1472⟩,⟨(R u126 Z2388 126),Z7369,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3443⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3750,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u65 Z853 65),(R (R Z5209 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6026,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,Z2729⟩,⟨⟨(R u7 Z341 7),Z4014,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1082,Z5372,Z1082,Z1082⟩,⟨(R u7 Z1995 7),Z6498,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2943 57)⟩,⟨⟨Z525,(R Z4668 u124 124),Z525,Z525⟩,⟨(R u28 Z1291 28),Z5541,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2226,Z6890,Z2226,Z2226⟩,Z3246⟩,⟨⟨Z679,(R (R Z4895 u115 115) u120 120),Z679,Z679⟩,⟨(R u126 Z1533 126),(R (R Z5750 u120 120) u124 124),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u109 Z2431 109),Z7674,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3581,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z719 7),(R Z4960 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1597,(R (R Z5845 u115 115) u124 124),Z1597,Z1597⟩,Z2472⟩,⟨⟨Z287,Z3805,Z287,Z287⟩,⟨Z935,(R (R Z5246 u32 32) u96 96),Z935,Z935⟩,⟨(R Z1895 u45 45),Z6155,(R Z1895 u45 45),(R Z1895 u45 45)⟩,(R u62 Z2777 62)⟩,⟨⟨(R u65 Z418 65),Z4288,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1137 7),(R Z5417 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2058,Z6630,Z2058,Z2058⟩,(R u57 Z3020 57)⟩,⟨⟨Z561,(R Z4794 u115 115),Z561,Z561⟩,⟨(R u28 Z1347 28),(R (R (R Z5605 u32 32) u96 96) u120 120),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u42 Z2254 42),Z7008,(R u42 Z2254 42),(R u42 Z2254 42)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3642,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z771,(R (R (R Z4988 u32 32) u96 96) u120 120),Z771,Z771⟩,⟨(R u65 Z1695 65),(R Z5871 u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2499⟩,⟨⟨(R u7 Z309 7),Z3858,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5301 u114 114) u124 124),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1934,Z6334,Z1934,Z1934⟩,Z2828⟩,⟨⟨Z461,(R (R Z4433 u32 32) u96 96),Z461,Z461⟩,⟨(R u71 Z1174 71),(R Z5462 u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u42 Z2138 42),Z6725,(R u42 Z2138 42),(R u42 Z2138 42)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R Z595 u92 92),Z4825,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u28 Z1398 28),(R (R (R (R Z5638 u32 32) u96 96) u114 114) u115 115),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R u109 Z2346 109) u125 125),Z7223,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3696,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z809 u96 96),(R (R Z5045 u114 114) u124 124),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1779,Z5974,Z1779,Z1779⟩,Z2579⟩,⟨⟨(R u71 Z329 71),Z3881,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1064,(R Z5338 u124 124),Z1064,Z1064⟩,⟨Z1973,Z6422,Z1973,Z1973⟩,(R Z2877 u115 115)⟩,⟨⟨Z500,(R (R (R Z4463 u32 32) u96 96) u124 124),Z500,Z500⟩,⟨(R u121 Z1268 121),(R Z5508 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2196,Z6857,Z2196,Z2196⟩,(R u126 Z3207 126)⟩,⟨⟨(R u109 Z644 109),(R Z4871 u115 115),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1495 u125 125),(R Z5733 u115 115),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2407,Z7460,Z2407,Z2407⟩,Z3449⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3759,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z864,(R Z5220 u124 124),Z864,Z864⟩,⟨(R u116 (R u100 Z1852 100) 116),Z6043,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,Z2744⟩,⟨⟨(R u71 Z361 71),Z4058,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1103,(R Z5388 u124 124),Z1103,Z1103⟩,⟨(R u71 Z2010 71),Z6514,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2947 57)⟩,⟨⟨Z540,(R Z4732 u124 124),Z540,Z540⟩,⟨Z1305,Z5571,Z1305,Z1305⟩,⟨Z2233,Z6895,Z2233,Z2233⟩,Z3256⟩,⟨⟨Z689,(R Z4903 u124 124),Z689,Z689⟩,⟨(R u126 Z1545 126),Z5798,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2435,Z7771,Z2435,Z2435⟩,Z3506⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38095 ok38095)
