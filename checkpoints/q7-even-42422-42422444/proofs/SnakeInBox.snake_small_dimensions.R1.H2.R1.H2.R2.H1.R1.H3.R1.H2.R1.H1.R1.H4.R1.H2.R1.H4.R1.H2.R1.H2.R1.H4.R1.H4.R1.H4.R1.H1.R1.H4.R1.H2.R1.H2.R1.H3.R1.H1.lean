import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s40065 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440925) (lf 6494019613846566944800) (lf 57349)) (node (lf 10805813401) (lf 9150620972045170425880) (lf 10805813401) (lf 10805813401)) (node (lf 1432179870104207406) (lf 8634112159970596012096) (lf 1432179870104207406) (lf 1432179870104207406)) (node (lf 48933972287513) (lf 720650714149552136) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 42334217805837) (lf 3244363) (lf 792726998811541546) (lf 42334217805837)) (node (lf 11879620745) (lf 9150620974244193681436) (lf 11879620745) (lf 11879620745)) (node (lf 117111747322053) (lf 9150621006130030886998) (lf 117111747322053) (lf 117111747322053)) (node (lf 1099008066820260036) (lf 6789077436038792790028) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 117108525670533) (lf 3408249) (lf 117108525670533) (lf 117108525670533)) (node (lf 11215908654132681342992) (lf 7896071253637961613364) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 110514207752328) (lf 1103478675795738646) (lf 110514207752328) (lf 110514207752328)) (node (lf 1648378493358686254) (lf 891789699013197836) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1269787) (lf 6641602569237720039448) (lf 1269787) (lf 1269787)) (node (lf 7010591510958326464662) (lf 126456051843126) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12396576851988690042896) (lf 134702523285560) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 136905708437688) (lf 720658410730946582) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 1335443) (lf 3195179) (lf 8191183119025716002848) (lf 1335443)) (node (lf 15235080355) (lf 9150395794262824747036) (lf 15235080355) (lf 15235080355)) (node (lf 35738356162593) (lf 9150548940839411433544) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610245066955) (lf 792708308187611144) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 647185) (lf 3359063) (lf 855780692129726512) (lf 647185)) (node (lf 90068884478223274941366282) (lf 7527136367765052981292) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1630279) (lf 9150639029324633423974) (lf 1630279) (lf 1630279)) (node (lf 131407143526567) (lf 693631315408535564) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 100615582834835) (lf 837764092583575563) (lf 100615582834835) (lf 100615582834835)) (node (lf 12550856883) (lf 116560312827956) (lf 12550856883) (lf 12550856883)) (node (lf 128656552321218) (lf 134700509888538) (lf 128656552321218) (lf 128656552321218)) (node (lf 974899) (lf 7010456383720266088468) (lf 974899) (lf 974899))) (node (node (lf 981886983818403986) (lf 9150395792063801491480) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 66524816023577) (lf 116560715481146) (lf 66524816023577) (lf 66524816023577)) (node (lf 14698602707) (lf 134704133767248) (lf 14698602707) (lf 14698602707)) (node (lf 135255903944894) (lf 7305739397988488773654) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 11074084997) (lf 3522869) (lf 765702102512386084) (lf 11074084997)) (node (lf 15369281699) (lf 8412580074508629049372) (lf 15369281699) (lf 15369281699)) (node (lf 4765294659) (lf 9150548943038434689100) (lf 4765294659) (lf 4765294659)) (node (lf 52232909938767) (lf 882780299661443080) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1543675923) (lf 3342687) (lf 909828286778523704) (lf 1543675923)) (node (lf 1351106279510458404) (lf 116559775957036) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 126458200129735) (lf 134699301928968) (lf 126458200129735) (lf 126458200129735)) (node (lf 1621361843598311496) (lf 738667310608580620) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 31338296188951) (lf 981886979388424203) (lf 31338296188951) (lf 31338296188951)) (node (lf 103915996995749) (lf 9150620987438333214772) (lf 103915996995749) (lf 103915996995749)) (node (lf 114912724082829) (lf 1103490771363348516) (lf 114912724082829) (lf 114912724082829)) (node (lf 2040053) (lf 6494019607249497178132) (lf 2040053) (lf 2040053))) (node (node (lf 121506572230797) (lf 8486367048604578218008) (lf 121506572230797) (lf 121506572230797)) (node (lf 136902151184537) (lf 7896107289032050409536) (lf 136902151184537) (lf 136902151184537)) (node (lf 1098999269653364932) (lf 630578720528236552) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3326217) (lf 7305631313796454940698) (lf 3326217) (lf 3326217)))) (node (node (node (lf 79791760533807327459983364) (lf 3547567) (lf 7010591501604692099110) (lf 79791760533807327459983364)) (node (lf 10846928735012479320070) (lf 8486457122796149047324) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 46734412161093) (lf 125358553464916) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772475619) (lf 6272559594774731063308) (lf 15772475619) (lf 15772475619))) (node (node (lf 46732801187861) (lf 3391851) (lf 107759119564868) (lf 46732801187861)) (node (lf 8707709976289488486540) (lf 8634112148975479734316) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57730333745221) (lf 134699570495500) (lf 57730333745221) (lf 57730333745221)) (node (lf 1071986469458690218) (lf 8781415867995595816972) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 84628054252196339615170568) (lf 15301640203) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 34638307680279) (lf 8486403093894271664182) (lf 34638307680279) (lf 34638307680279)) (node (lf 8707854109071898132620) (lf 1103490771766001706) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023639) (lf 891794095985967124) (lf 2023639) (lf 2023639))) (node (node (lf 1564833) (lf 116558433779736) (lf 1564833) (lf 1564833)) (node (lf 12953559227) (lf 9150539929242110165056) (lf 12953559227) (lf 12953559227)) (node (lf 118211661586583) (lf 7231799291609604079624) (lf 118211661586583) (lf 118211661586583)) (node (lf 3277077) (lf 7674674281662374150170) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548869) (lf 3244321) (lf 765699904562872352) (lf 548869)) (node (lf 105563922071704) (lf 7084324429206577840156) (lf 105563922071704) (lf 105563922071704)) (node (lf 12953575611) (lf 112163608428616) (lf 12953575611) (lf 12953575611)) (node (lf 103972048106303450790821912) (lf 738665111585325064) (lf 103972048106303450790821912) (lf 103972048106303450790821912))) (node (node (lf 81000834017453136398098442) (lf 3490125) (lf 7453340383171314171946) (lf 81000834017453136398098442)) (node (lf 101166882275492) (lf 8486313016404165951532) (lf 101166882275492) (lf 101166882275492)) (node (lf 117111478853765) (lf 128657491050586) (lf 117111478853765) (lf 117111478853765)) (node (lf 1099008066820014244) (lf 675616915825278988) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 7822122132367603810436) (lf 3506553) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1450157) (lf 9150449850652492824628) (lf 1450157) (lf 1450157)) (node (lf 50033081294923) (lf 1103490770423824406) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943847) (lf 8781559983183671934988) (lf 16040943847) (lf 16040943847))) (node (node (lf 10404368996933625331722) (lf 94568200896536) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 9076653869361651826838) (lf 9150611981338590085174) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14027423944) (lf 134702925938750) (lf 14027423944) (lf 14027423944)) (node (lf 1941725) (lf 738672808166719510) (lf 1941725) (lf 1941725)))) (node (node (node (lf 872488965) (lf 3457325) (lf 855771897110446112) (lf 872488965)) (node (lf 1351717) (lf 100066027552796) (lf 1351717) (lf 1351717)) (node (lf 4362543137) (lf 125357748158536) (lf 4362543137) (lf 4362543137)) (node (lf 999920078253867162) (lf 7453313342881852227592) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 9961593105863934033926) (lf 3211609) (lf 7231979461982978293816) (lf 9961593105863934033926)) (node (lf 129205167038635) (lf 8486367059599694495788) (lf 129205167038635) (lf 129205167038635)) (node (lf 98530627489893313900199942) (lf 1103466580228128776) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108016365720846534) (lf 6493974566855176880140) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 118209782161559) (lf 819754091852234763) (lf 118209782161559) (lf 118209782161559)) (node (lf 12550824083) (lf 117659824472116) (lf 12550824083) (lf 12550824083)) (node (lf 1679437) (lf 1103478676466827296) (lf 1679437) (lf 1679437)) (node (lf 1666396739890462770) (lf 6125039689778361270292) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 15944730714125) (lf 8486322012608304431128) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416639157) (lf 8634040099078023069754) (lf 12416639157) (lf 12416639157)) (node (lf 14698569875) (lf 134705073422430) (lf 14698569875) (lf 14698569875)) (node (lf 3195139) (lf 7453340372176197894166) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221601413) (lf 3309881) (lf 792723700276658212) (lf 13221601413)) (node (lf 11611185285) (lf 7822320292945868685340) (lf 11611185285) (lf 11611185285)) (node (lf 13624713411) (lf 128656551526476) (lf 13624713411) (lf 13624713411)) (node (lf 14967070935) (lf 891787499989942280) (lf 14967070935) (lf 14967070935))) (node (node (lf 10403094675) (lf 3424613) (lf 101162049798200) (lf 10403094675)) (node (lf 97318390292645) (lf 9150539918246993887276) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933166964805) (lf 1103463281961631756) (lf 48933166964805) (lf 48933166964805)) (node (lf 1630363545429098570) (lf 7305658327697637818380) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 48932092846103) (lf 12885426187) (lf 48932092846103) (lf 48932092846103)) (node (lf 103916265447573) (lf 9150422830154240180278) (lf 103916265447573) (lf 103916265447573)) (node (lf 121509793849485) (lf 1103478676869480486) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023543) (lf 6789194534027151147028) (lf 2023543) (lf 2023543))) (node (node (lf 103914654638221) (lf 7896107267041817853976) (lf 103914654638221) (lf 103914654638221)) (node (lf 34638576050203) (lf 7822338327135587500096) (lf 34638576050203) (lf 34638576050203)) (node (lf 1098999269653250196) (lf 5903624711100845686792) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3260685) (lf 7231862351899992031258) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10268778629) (lf 3260741) (lf 7674674288259443916838) (lf 10268778629)) (node (lf 88859811120685952352403462) (lf 117658213859356) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 55531042086981) (lf 8486529211176512684116) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772442787) (lf 7231790286609372577804) (lf 15772442787) (lf 15772442787))) (node (node (lf 99516071190675) (lf 3539307) (lf 936857581124190278) (lf 99516071190675)) (node (lf 3288719399) (lf 7822239241346715402292) (lf 3288719399) (lf 3288719399)) (node (lf 48933703852041) (lf 1103475377126588436) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726117) (lf 7231952416195958210572) (lf 15906726117) (lf 15906726117))) (node (node (lf 88520954929289) (lf 1053967664244621323) (lf 88520954929289) (lf 88520954929289)) (node (lf 65424633159703) (lf 9150503894947532996662) (lf 65424633159703) (lf 65424633159703)) (node (lf 5436465223) (lf 1103486374122078256) (lf 5436465223) (lf 5436465223)) (node (lf 16577650871) (lf 936830092259754004) (lf 16577650871) (lf 16577650871))) (node (node (lf 1826971) (lf 117657945423896) (lf 1826971) (lf 1826971)) (node (lf 12953559221) (lf 8634040102376557953088) (lf 12953559221) (lf 12953559221)) (node (lf 999917328870719638) (lf 5903651732698609958920) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3227927) (lf 855768598575562778) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548875) (lf 3227941) (lf 792721501253402656) (lf 548875)) (node (lf 2886000675) (lf 94568469331996) (lf 2886000675) (lf 2886000675)) (node (lf 12819325111) (lf 116561655005256) (lf 12819325111) (lf 12819325111)) (node (lf 52232909840411) (lf 747672311913824264) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 112711552966797) (lf 3260753) (lf 7453376411968333201450) (lf 112711552966797)) (node (lf 101166882259080) (lf 7896026213243641315372) (lf 101166882259080) (lf 101166882259080)) (node (lf 125907840311429) (lf 126459138850916) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029942616103) (lf 6125012663782550487052) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 7822230220957885309060) (lf 3416479) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3691421747) (lf 109963242962996) (lf 3691421747) (lf 3691421747)) (node (lf 99739700883462732043010058) (lf 134700241584150) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906513073) (lf 5903633724897170210836) (lf 15906513073) (lf 15906513073))) (node (node (lf 14698127515) (lf 7379508360984463310872) (lf 14698127515) (lf 14698127515)) (node (lf 31339772813337) (lf 105565599039546) (lf 31339772813337) (lf 31339772813337)) (node (lf 6107619411) (lf 1103503967650562116) (lf 6107619411) (lf 6107619411)) (node (lf 16577847519) (lf 6494019608349008805910) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 1409392645) (lf 3244337) (lf 909815091565248544) (lf 1409392645)) (node (lf 29140078338053) (lf 102265050841116) (lf 29140078338053) (lf 29140078338053)) (node (lf 106115691323553) (lf 9150611991234194735176) (lf 106115691323553) (lf 106115691323553)) (node (lf 14832853205) (lf 828737105206640648) (lf 14832853205) (lf 14832853205))) (node (node (lf 5435957261) (lf 3391835) (lf 882806687940509752) (lf 5435957261)) (node (lf 128655344107691) (lf 7896107278036934131756) (lf 128655344107691) (lf 128655344107691)) (node (lf 98531217821735768159698950) (lf 1103475376321282056) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108016365720617126) (lf 7305631306099873546252) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 14429905047) (lf 981883680853491723) (lf 14429905047) (lf 14429905047)) (node (lf 29140480991253) (lf 9150566944242804670516) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535388872717) (lf 134700912541728) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007219) (lf 7010483405318030360596) (lf 2007219) (lf 2007219))) (node (node (lf 1279038238836817932) (lf 9150422813661565763608) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12416639129) (lf 125356808634426) (lf 12416639129) (lf 12416639129)) (node (lf 46734814781461) (lf 5682227753418909384712) (lf 46734814781461) (lf 46734814781461)) (node (lf 3350935) (lf 936831192845123606) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7231862348606289805445) (lf 3473723) (lf 828752498369429540) (lf 7231862348606289805445)) (node (lf 15369281669) (lf 8486403079600620503068) (lf 15369281669) (lf 15369281669)) (node (lf 14161600707) (lf 9150621000632472748108) (lf 14161600707) (lf 14161600707)) (node (lf 6913040483) (lf 999873890375893000) (lf 6913040483) (lf 6913040483))) (node (node (lf 12013723795) (lf 3359079) (lf 891817186803892286) (lf 12013723795)) (node (lf 103915460059277) (lf 119858310889516) (lf 103915460059277) (lf 103915460059277)) (node (lf 57729796874311) (lf 1103475376589717516) (lf 57729796874311) (lf 57729796874311)) (node (lf 13355938164155175485482) (lf 8781397853597086302220) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 31337759285257) (lf 13422362631) (lf 31337759285257) (lf 31337759285257)) (node (lf 9002857885867424759956) (lf 105565330604086) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 114912724033677) (lf 1103496269055787046) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986798679) (lf 7453313349478921994260) (lf 7986798679) (lf 7986798679))) (node (node (lf 6936696433977169445004) (lf 8633977029991542095896) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 105016045559979) (lf 8633995066380284166208) (lf 105016045559979) (lf 105016045559979)) (node (lf 52232775721031) (lf 6789068426640514777096) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211535) (lf 7453250302382673575962) (lf 3211535) (lf 3211535)))) (node (node (node (lf 109961364447364) (lf 3227975) (lf 8781478932684030279718) (lf 109961364447364)) (node (lf 126456052375714) (lf 125354795368476) (lf 126456052375714) (lf 126456052375714)) (node (lf 97926681115941660810297348) (lf 9150639019429028773972) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731139264549) (lf 666609716570521612) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 117110136283283) (lf 3359091) (lf 1071967769371410506) (lf 117110136283283)) (node (lf 4228243499) (lf 8486322028001467220020) (lf 4228243499) (lf 4228243499)) (node (lf 99135754527523827993837576) (lf 1103489670777962516) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1941709) (lf 828739304229896204) (lf 1941709) (lf 1941709))) (node (node (lf 101715094446217) (lf 7379400274593406222360) (lf 101715094446217) (lf 101715094446217)) (node (lf 93696104703966975552176150) (lf 9150539923744552026166) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6375989323) (lf 1103503966308384816) (lf 6375989323) (lf 6375989323)) (node (lf 8121032793) (lf 6051252714582900473878) (lf 8121032793) (lf 8121032793))) (node (node (lf 999903581619568790) (lf 9150548914451132366872) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 12685058205) (lf 9150566950839874437184) (lf 12685058205) (lf 12685058205)) (node (lf 9076798001593970114710) (lf 6051252706886319079432) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3522841) (lf 936833391868379162) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260711) (lf 7305739403486046912544) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 7822230220953321111580) (lf 12013838499) (lf 12013838499)) (node (lf 1581121) (lf 117661166649416) (lf 1581121) (lf 1581121)) (node (lf 1558295504352788506) (lf 7453250292487068925960) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 112161730035853) (lf 3424597) (lf 7010591507102250238000) (lf 112161730035853)) (node (lf 58827831877675) (lf 7822257251347178405932) (lf 58827831877675) (lf 58827831877675)) (node (lf 8412634141899923931268) (lf 136354877866086) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563847118798918) (lf 7231817308207136849932) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10256777027746147745798) (lf 864774695634010123) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12282405043) (lf 112162266251316) (lf 12282405043) (lf 12282405043)) (node (lf 129206375243971) (lf 1103483074110750746) (lf 129206375243971) (lf 129206375243971)) (node (lf 15973613744) (lf 675621314945531924) (lf 15973613744) (lf 15973613744))) (node (node (lf 12550627475) (lf 98966247473176) (lf 12550627475) (lf 12550627475)) (node (lf 66524279136281) (lf 7896107285733515526202) (lf 66524279136281) (lf 66524279136281)) (node (lf 14430150867) (lf 1103503967784779846) (lf 14430150867) (lf 14430150867)) (node (lf 16510730462) (lf 792716003695263766) (lf 16510730462) (lf 16510730462)))) (node (node (node (lf 4630683653) (lf 3391797) (lf 6789167521225479897124) (lf 4630683653)) (node (lf 10773348923200854310916) (lf 7527136358968959959068) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 869299194305052832) (lf 116561923440716) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 14832803997) (lf 855758701897170952) (lf 14832803997) (lf 14832803997))) (node (node (lf 3288604689) (lf 3162463) (lf 891813888269008952) (lf 3288604689)) (node (lf 26941055131685) (lf 112161729380396) (lf 26941055131685) (lf 26941055131685)) (node (lf 127008023044291) (lf 1103489669972656136) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500755017) (lf 720652913172807692) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 13745439023113) (lf 1053941275965161483) (lf 13745439023113) (lf 13745439023113)) (node (lf 1387137825643986964) (lf 136351522422836) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1495239061920055308) (lf 1103475378200330276) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1859795) (lf 6272631656766815633428) (lf 1859795) (lf 1859795))) (node (node (lf 121506840682651) (lf 7896071238244798824472) (lf 121506840682651) (lf 121506840682651)) (node (lf 12416622745) (lf 9150611983537613340730) (lf 12416622745) (lf 12416622745)) (node (lf 1531270608053633044) (lf 6493884492663606050824) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3211529) (lf 6493974574551758274586) (lf 3211529) (lf 3211529)))) (node (node (node (lf 581639) (lf 3211583) (lf 6789167522324991524902) (lf 581639)) (node (lf 125906229436549) (lf 7896161312436369653788) (lf 125906229436549) (lf 125906229436549)) (node (lf 8338874188302428700867) (lf 8634040113371674230868) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504023779) (lf 5682263784414951669772) (lf 15504023779) (lf 15504023779))) (node (node (lf 1220629) (lf 3228009) (lf 891820484265033796) (lf 1220629)) (node (lf 130303739076749) (lf 128654404042796) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259986953) (lf 1103489670241091596) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407411962027) (lf 7453250294686092181516) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 48930482233353) (lf 1117004865827602439) (lf 48930482233353) (lf 48930482233353)) (node (lf 1499191) (lf 9150449851752004452406) (lf 1499191) (lf 1499191)) (node (lf 130305886822541) (lf 1103512761730449446) (lf 130305886822541) (lf 130305886822541)) (node (lf 16712130791) (lf 828743702276407316) (lf 16712130791) (lf 16712130791))) (node (node (lf 8117414155484147122316) (lf 8412634115505134338072) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 855787295844221082) (lf 116561118134336) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 103367511432038939215151174) (lf 6272568599774962565128) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326223) (lf 792718203792261146) (lf 3326223) (lf 3326223)))) (node (node (node (lf 614411) (lf 3457353) (lf 909818391173873702) (lf 614411)) (node (lf 12416589991) (lf 8486529180390187106332) (lf 12416589991) (lf 12416589991)) (node (lf 125907571876035) (lf 126458199326806) (lf 125907571876035) (lf 125907571876035)) (node (lf 1603336999258325028) (lf 5903633720499123699724) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 99516071190661) (lf 3506547) (lf 99516071190661) (lf 99516071190661)) (node (lf 7449600047) (lf 9150422829054728552500) (lf 7449600047) (lf 7449600047)) (node (lf 114912455598217) (lf 1103466581167652886) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906480301) (lf 7453367388276404027404) (lf 15906480301) (lf 15906480301))) (node (node (lf 828750302635278484) (lf 85772107743256) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 105015642841255) (lf 9150548930943806783542) (lf 105015642841255) (lf 105015642841255)) (node (lf 7449862223) (lf 1103490772705525816) (lf 7449862223) (lf 7449862223)) (node (lf 13872496543862660726840) (lf 7231844335302459260950) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 35736342700049) (lf 126454038577176) (lf 35736342700049) (lf 35736342700049)) (node (lf 35738356244535) (lf 136352327729216) (lf 35738356244535) (lf 35738356244535)) (node (lf 66526426882121) (lf 7010483398720960593928) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277083) (lf 7010501426313609642016) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 90117) (lf 3490077) (lf 6789167519026456641568) (lf 90117)) (node (lf 12953329821) (lf 9150638986443679940632) (lf 12953329821) (lf 12953329821)) (node (lf 1432179320012849198) (lf 9150620994035402981440) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 66526426865689) (lf 6272631650169745866760) (lf 66526426865689) (lf 66526426865689))) (node (node (lf 80999653353768227677749252) (lf 3375437) (lf 792726999885283370) (lf 80999653353768227677749252)) (node (lf 12416491657) (lf 9150638988642703196188) (lf 12416491657) (lf 12416491657)) (node (lf 125907840344261) (lf 9150639020528540401750) (lf 125907840344261) (lf 125907840344261)) (node (lf 1099008066820260004) (lf 7231799293808627335180) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 117110136348821) (lf 3424633) (lf 117110136348821) (lf 117110136348821)) (node (lf 1369129474381430800) (lf 105565196386356) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 114362699792520) (lf 1103483073842315286) (lf 114362699792520) (lf 114362699792520)) (node (lf 16040943847) (lf 8781541968785162420236) (lf 16040943847) (lf 16040943847))) (node (node (lf 32437539397651) (lf 7527046284777389129752) (lf 32437539397651) (lf 32437539397651)) (node (lf 9076653869361651925158) (lf 128655075131446) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1513254010252525584) (lf 1103489673596534846) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2007277) (lf 6272631657866327261206) (lf 2007277) (lf 2007277)))) (node (node (node (lf 1597587) (lf 3309867) (lf 828750299346173984) (lf 1597587)) (node (lf 12013887651) (lf 7084369465202851627036) (lf 12013887651) (lf 12013887651)) (node (lf 4362592305) (lf 119860189937736) (lf 4362592305) (lf 4362592305)) (node (lf 122610245001371) (lf 7010591485112017682440) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 385035) (lf 3408215) (lf 882802289893998640) (lf 385035)) (node (lf 90068884532267569981440010) (lf 7822284272944942678060) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 56630687899719) (lf 1103458883646619656) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726941383) (lf 6051252709085342334988) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 118207768879251) (lf 864785690750451723) (lf 118207768879251) (lf 118207768879251)) (node (lf 12282388643) (lf 8412670159695316156468) (lf 12282388643) (lf 12282388643)) (node (lf 128657491853515) (lf 1103503964831989786) (lf 128657491853515) (lf 128657491853515)) (node (lf 811091) (lf 7305604288900155785236) (lf 811091) (lf 811091))) (node (node (lf 1286173) (lf 7084369463003828371480) (lf 1286173) (lf 1286173)) (node (lf 11511056563710617616408) (lf 8634031091878768312378) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 14430134467) (lf 134704133898320) (lf 14430134467) (lf 14430134467)) (node (lf 991297) (lf 7453313350578433622038) (lf 991297) (lf 991297)))) (node (node (node (lf 13221568645) (lf 3359031) (lf 765702103586127908) (lf 13221568645)) (node (lf 125905692565667) (lf 8486367050803601473564) (lf 125905692565667) (lf 125905692565667)) (node (lf 5033730115) (lf 9150566957436944203852) (lf 5033730115) (lf 5033730115)) (node (lf 1576312102422495310) (lf 882780300735184904) (lf 1576312102422495310) (lf 1576312102422495310))) (node (node (lf 1812111379) (lf 3514795) (lf 8191291218610912624696) (lf 1812111379)) (node (lf 1351106279510458380) (lf 8412670155297269645356) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 126458200121538) (lf 1103503963624030216) (lf 126458200121538) (lf 126458200121538)) (node (lf 1621361843598295112) (lf 738667311682322444) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 48930482233367) (lf 1026922976333217803) (lf 48930482233367) (lf 48930482233367)) (node (lf 103915996995733) (lf 9150639001836842729524) (lf 103915996995733) (lf 103915996995733)) (node (lf 121509793849541) (lf 134701180977188) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007269) (lf 6789167512429386874900) (lf 2007269) (lf 2007269))) (node (node (lf 88521223348365) (lf 8633941001194523066392) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711622809) (lf 109964048269376) (lf 16711622809) (lf 16711622809)) (node (lf 1098999269653364884) (lf 630578721601978376) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3178765) (lf 7453205266386399789082) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9740205138888510980100) (lf 3178821) (lf 7231952430489609371686) (lf 9740205138888510980100)) (node (lf 10847144907794593103878) (lf 8634031075386093895708) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 55530505183301) (lf 126458065109076) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007363) (lf 6493920523659648335884) (lf 15504007363) (lf 15504007363))) (node (node (lf 83418980732527781374738436) (lf 3441003) (lf 909835983359918150) (lf 83418980732527781374738436)) (node (lf 8707709974640019669132) (lf 9150620983040286703660) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933166948361) (lf 1103464382010146836) (lf 48933166948361) (lf 48933166948361)) (node (lf 1071986469458493610) (lf 7453277316283856453644) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 88520954929301) (lf 15435874315) (lf 88520954929301) (lf 88520954929301)) (node (lf 30239992635415) (lf 9150485880549023481910) (lf 30239992635415) (lf 30239992635415)) (node (lf 8707854107422429315212) (lf 134701583630378) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023607) (lf 891794097059708948) (lf 2023607) (lf 2023607))) (node (node (lf 1826977) (lf 8412670144302153367576) (lf 1826977) (lf 1826977)) (node (lf 12685107381) (lf 8043744292016778559552) (lf 12685107381) (lf 12685107381)) (node (lf 135804653068487) (lf 7453160220494521352200) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326229) (lf 828746999737548826) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 155655) (lf 3277089) (lf 7010555469509138186272) (lf 155655)) (node (lf 1335331) (lf 7527046286976412385308) (lf 1335331) (lf 1335331)) (node (lf 12953575607) (lf 9150503904843137646664) (lf 12953575607) (lf 12953575607)) (node (lf 12691900403601495359512) (lf 738665112659066888) (lf 12691900403601495359512) (lf 12691900403601495359512))) (node (node (lf 95118293049477) (lf 3178833) (lf 7305793452179133595690) (lf 95118293049477)) (node (lf 96768164659336) (lf 8633886968994110799916) (lf 96768164659336) (lf 96768164659336)) (node (lf 125907571875973) (lf 136354072559706) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892455) (lf 675616916899020812) (lf 1892455) (lf 1892455))) (node (node (lf 7822230220957885309074) (lf 3539321) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953460909) (lf 7527172400960118521908) (lf 12953460909) (lf 12953460909)) (node (lf 58829979623499) (lf 1103492969447112726) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040960209) (lf 936825695286984716) (lf 16040960209) (lf 16040960209))) (node (node (lf 10404369013426299748362) (lf 9150359763266782461976) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 9076653868811560468630) (lf 9150620988537844842550) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728595) (lf 1103490773510832196) (lf 1728595) (lf 1728595)) (node (lf 1941693) (lf 738672809240461334) (lf 1941693) (lf 1941693)))) (node (node (node (lf 1409359877) (lf 3522861) (lf 7453367399271520305184) (lf 1409359877)) (node (lf 29140078338083) (lf 8633895967397272535068) (lf 29140078338083) (lf 29140078338083)) (node (lf 4362477601) (lf 126457259802696) (lf 4362477601) (lf 4362477601)) (node (lf 999920078253801626) (lf 7674674271766769500168) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 1140957193) (lf 3277145) (lf 855785090176237624) (lf 1140957193)) (node (lf 129205167022243) (lf 8633941012189639344172) (lf 129205167022243) (lf 129205167022243)) (node (lf 98531217785703672605851654) (lf 1103469878763061256) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720846502) (lf 6789122472035066576908) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 12282159251) (lf 837768490630152203) (lf 12282159251) (lf 12282159251)) (node (lf 6863008549520194945170) (lf 8486466143189543338036) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 44535388921925) (lf 1103483074513403936) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023669) (lf 6272613642368306118676) (lf 2023669) (lf 2023669))) (node (node (lf 18143888187405) (lf 9150404799263056248856) (lf 18143888187405) (lf 18143888187405)) (node (lf 101717107974297) (lf 9150548933142830039098) (lf 101717107974297) (lf 101717107974297)) (node (lf 8043744303020015894674) (lf 134706147213416) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3260675) (lf 855766398478565398) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074183301) (lf 3359035) (lf 792723701350400036) (lf 11074183301)) (node (lf 15369347237) (lf 8043681221830785957916) (lf 15369347237) (lf 15369347237)) (node (lf 14161584323) (lf 136353133035596) (lf 14161584323) (lf 14161584323)) (node (lf 1827035) (lf 8781541966586139164680) (lf 1827035) (lf 1827035))) (node (node (lf 12013707411) (lf 3457381) (lf 1071957873766760504) (lf 12013707411)) (node (lf 103915728511147) (lf 117659287601196) (lf 103915728511147) (lf 103915728511147)) (node (lf 57729259987013) (lf 1103466580496564236) (lf 57729259987013) (lf 57729259987013)) (node (lf 1630363545429098538) (lf 7453232280287582666764) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 18143619751945) (lf 1026926274868150283) (lf 18143619751945) (lf 18143619751945)) (node (lf 101716973625493) (lf 7527136373262611120182) (lf 101716973625493) (lf 101716973625493)) (node (lf 130305886871693) (lf 1103483074916057126) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121147495) (lf 7010555462912068419604) (lf 8121147495) (lf 8121147495))) (node (node (lf 121506840682637) (lf 109961363914776) (lf 121506840682637) (lf 121506840682637)) (node (lf 1414164371814629418) (lf 7896125303430559924288) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1761367) (lf 6051198663690790535176) (lf 1761367) (lf 1761367)) (node (lf 3293453) (lf 6789149501329412243482) (lf 3293453) (lf 3293453)))) (node (node (node (lf 110511187370117) (lf 3342661) (lf 828753596807315494) (lf 110511187370117)) (node (lf 12282290339) (lf 8634040082585348653084) (lf 12282290339) (lf 12282290339)) (node (lf 97926681115943860034904130) (lf 8634103163766457532500) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8634112179769926238370) (lf 7305577262904345001996) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 117108257235091) (lf 3285391) (lf 108858631192646) (lf 117108257235091)) (node (lf 4228259887) (lf 7896026217641687826484) (lf 4228259887) (lf 4228259887)) (node (lf 57729796874249) (lf 1103478675661520916) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726093) (lf 7305739392490930634764) (lf 15906726093) (lf 15906726093))) (node (node (lf 101715094462601) (lf 6346382606463792283672) (lf 101715094462601) (lf 101715094462601)) (node (lf 93694038668630720082395158) (lf 116560447045686) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6376005711) (lf 1103489672657010736) (lf 6376005711) (lf 6376005711)) (node (lf 2039929) (lf 81370840498196) (lf 2039929) (lf 2039929))) (node (node (lf 1564823) (lf 8412679151501408124952) (lf 1564823) (lf 1564823)) (node (lf 12953559213) (lf 9150548936441364922432) (lf 12953559213) (lf 12953559213)) (node (lf 1108007568553951382) (lf 6789095448238279049224) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3277079) (lf 7674728324857902694426) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 286739) (lf 3162407) (lf 792721502327144480) (lf 286739)) (node (lf 3422871587) (lf 8486276978811053899804) (lf 3422871587) (lf 3422871587)) (node (lf 12819325111) (lf 8412670170690432434248) (lf 12819325111) (lf 12819325111)) (node (lf 1558297154224275530) (lf 8781397851398063046664) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 94568470126724) (lf 3342673) (lf 891806191687614506) (lf 94568470126724)) (node (lf 1400875) (lf 100067101294636) (lf 1400875) (lf 1400875)) (node (lf 125908377182341) (lf 128658162139236) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731273252903) (lf 6272586616372495335436) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1237015) (lf 3383707) (lf 1237015) (lf 1237015)) (node (lf 3959857203) (lf 8412616116499787612212) (lf 3959857203) (lf 3959857203)) (node (lf 99740291179273090748661770) (lf 1103469879971020826) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15973843152) (lf 6493929535256949604372) (lf 15973843152) (lf 15973843152))) (node (node (lf 102814874558611) (lf 7527082313574408159256) (lf 102814874558611) (lf 102814874558611)) (node (lf 66524279136309) (lf 8486367067296275890234) (lf 66524279136309) (lf 66524279136309)) (node (lf 5839151171) (lf 134703328591940) (lf 5839151171) (lf 5839151171)) (node (lf 16577847487) (lf 6789167513528898502678) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 2483134469) (lf 3260721) (lf 936836690403262496) (lf 2483134469)) (node (lf 55528894341157) (lf 8412553052910864777244) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557171361) (lf 8634112164368642523208) (lf 106115557171361) (lf 106115557171361)) (node (lf 14832853197) (lf 8781478916191355863048) (lf 14832853197) (lf 14832853197))) (node (node (lf 2214731785) (lf 3440987) (lf 882806689014251576) (lf 2214731785)) (node (lf 1053944578930204834) (lf 109962706092076) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 118210990497987) (lf 1103478674856214536) (lf 118210990497987) (lf 118210990497987)) (node (lf 9076870067985174806694) (lf 7453205258689818394636) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 963870386017198226) (lf 12080021511) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 31339638464533) (lf 125356405981236) (lf 31339638464533) (lf 31339638464533)) (node (lf 1495239061920104516) (lf 1103503965234642976) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2023651) (lf 7305631310497920057364) (lf 2023651) (lf 2023651))) (node (node (lf 1279039888305586188) (lf 7379562404179991855128) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 16711622839) (lf 126456320278586) (lf 16711622839) (lf 16711622839)) (node (lf 48933972254741) (lf 5903588682303826657288) (lf 48933972254741) (lf 48933972254741)) (node (lf 3514795) (lf 82470352125974) (lf 3514795) (lf 3514795)))) (node (node (node (lf 73735) (lf 3506491) (lf 7453367401470543560740) (lf 73735)) (node (lf 99517413499013) (lf 9150485866255372320796) (lf 99517413499013) (lf 99517413499013)) (node (lf 15235342531) (lf 9150639015030982262860) (lf 15235342531) (lf 15235342531)) (node (lf 7181475939) (lf 74773770731528) (lf 7181475939) (lf 7181475939))) (node (node (lf 14161207443) (lf 3408231) (lf 936853183077679166) (lf 14161207443)) (node (lf 97318390243469) (lf 9150566939844758159404) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535120453641) (lf 1103478675124649996) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407546245323) (lf 6789167508031340363788) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 48929945329673) (lf 1026930672914726923) (lf 48929945329673) (lf 48929945329673)) (node (lf 9002839869819446395028) (lf 8412580088802280210486) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510062301325) (lf 134701315194918) (lf 121510062301325) (lf 121510062301325)) (node (lf 7986798647) (lf 7674674278363839266836) (lf 7986798647) (lf 7986798647))) (node (node (lf 8117288054694580748428) (lf 9150485864056349065240) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 105015911276715) (lf 9150503900445091135552) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232775720983) (lf 666607517547266056) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244303) (lf 765696606027989018) (lf 3244303) (lf 3244303)))) (node (node (node (lf 106507) (lf 3260743) (lf 882796792335859750) (lf 106507)) (node (lf 11879637157) (lf 126454307012636) (lf 11879637157) (lf 11879637157)) (node (lf 97926681115943860034904068) (lf 119861129461846) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 57731139018789) (lf 8191020978444014092300) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 86321931657349) (lf 3391859) (lf 114356189331536) (lf 86321931657349)) (node (lf 7449468971) (lf 9150404814656219037748) (lf 7449468971) (lf 7449468971)) (node (lf 114912455614661) (lf 1103490770289606676) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941677) (lf 7453340366678639755276) (lf 1941677) (lf 1941677))) (node (node (lf 101715631349897) (lf 7526974227183351070744) (lf 101715631349897) (lf 101715631349897)) (node (lf 93696104730989123407757334) (lf 117659958689846) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7449731147) (lf 134701986414640) (lf 7449731147) (lf 7449731147)) (node (lf 8121032761) (lf 6493974572352735019030) (lf 8121032761) (lf 8121032761))) (node (node (lf 1318945) (lf 119856968712216) (lf 1318945) (lf 1318945)) (node (lf 12684992669) (lf 125357211287616) (lf 12684992669) (lf 12684992669)) (node (lf 48934106603593) (lf 6272613635771236352008) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162395) (lf 84669375381530) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 7453313356075991760928) (lf 1204357)) (node (lf 15235063971) (lf 98966515908636) (lf 15235063971) (lf 15235063971)) (node (lf 35738356228145) (lf 8412679177889687191624) (lf 35738356228145) (lf 35738356228145)) (node (lf 122610379350219) (lf 765686710423339016) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 918828892453707908) (lf 3473749) (lf 828759094365454384) (lf 918828892453707908)) (node (lf 58827831894059) (lf 102266124582956) (lf 58827831894059) (lf 58827831894059)) (node (lf 8412670170696942895236) (lf 136355146301546) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108203214782563847118798886) (lf 7305604284502109274124) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10256777044238889312262) (lf 1026906483658555403) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12550840499) (lf 8633995059783214399540) (lf 12550840499) (lf 12550840499)) (node (lf 129207314784459) (lf 1103486372645683226) (lf 129207314784459) (lf 129207314784459)) (node (lf 15839396016) (lf 6051225691885624573972) (lf 15839396016) (lf 15839396016))) (node (node (lf 14698111123) (lf 8412526029114077249560) (lf 14698111123) (lf 14698111123)) (node (lf 35737953542169) (lf 109963645616186) (lf 35737953542169) (lf 35737953542169)) (node (lf 14698586323) (lf 134703462809670) (lf 14698586323) (lf 14698586323)) (node (lf 16510730430) (lf 792716004769005590) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 4630814725) (lf 3424565) (lf 7231889378995314442276) (lf 4630814725)) (node (lf 10773348927598900822020) (lf 7822284264148849655836) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 869299194036617376) (lf 8634031101774372962380) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 14832738461) (lf 7305793433487435923464) (lf 14832738461) (lf 14832738461))) (node (node (lf 5436088337) (lf 3211615) (lf 8781541992974418231352) (lf 5436088337)) (node (lf 26941055131661) (lf 9150503889449974857772) (lf 26941055131661) (lf 26941055131661)) (node (lf 117661167575234) (lf 1103490769484300296) (lf 117661167575234) (lf 117661167575234)) (node (lf 66527500738633) (lf 6272631652368769122316) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 31337759301653) (lf 837769590141796363) (lf 31337759301653) (lf 31337759301653)) (node (lf 1387139475112755220) (lf 8634103146174271488052) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 114912724082885) (lf 1103478676735262756) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859763) (lf 6493992585651732906004) (lf 1859763) (lf 1859763))) (node (node (lf 86322065875085) (lf 8043645190834743672856) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711622837) (lf 8634112156672061128762) (lf 16711622837) (lf 16711622837)) (node (lf 1531272257522401300) (lf 6789032397843495747592) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3227913) (lf 6789122479731647971354) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1122313) (lf 3277119) (lf 7453250308979743342630) (lf 1122313)) (node (lf 8412526040113556504708) (lf 8043735265026314502172) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 9150548947436481200212) (lf 1613893) (lf 1613893)) (node (lf 15772459235) (lf 5903624713299868942348) (lf 15772459235) (lf 15772459235))) (node (node (lf 29139004497941) (lf 3309929) (lf 891820485338775620) (lf 29139004497941)) (node (lf 6936768500368374268044) (lf 136350985551916) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933703852101) (lf 1103490769752735756) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407411765419) (lf 7674611223571009454092) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 48932092911641) (lf 1026937269984591883) (lf 48932092911641) (lf 48932092911641)) (node (lf 34638441930791) (lf 7896107283534492270646) (lf 34638441930791) (lf 34638441930791)) (node (lf 8707854109071898132676) (lf 1103478677137915946) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16712130775) (lf 7453367392674450538516) (lf 16712130775) (lf 16712130775))) (node (node (lf 8117414157133615890572) (lf 8633995044390051610648) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 855787295844155546) (lf 8412670166292385923136) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 103367511432038939215151126) (lf 6493929528659879837704) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178773) (lf 7010591495007622332442) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1155085) (lf 3490121) (lf 8781559997477323096102) (lf 1155085)) (node (lf 11879637129) (lf 8634103132980131954716) (lf 11879637129) (lf 11879637129)) (node (lf 117111747289283) (lf 128657222615126) (lf 117111747289283) (lf 117111747289283)) (node (lf 1603338648727093284) (lf 6051207673089068548108) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 117108257235077) (lf 3539315) (lf 117108257235077) (lf 117108257235077)) (node (lf 1450033) (lf 7379562419573154644020) (lf 1450033) (lf 1450033)) (node (lf 114362699792580) (lf 1103469879702585366) (lf 114362699792580) (lf 114362699792580)) (node (lf 1957999) (lf 882782498684698636) (lf 1957999) (lf 1957999))) (node (node (lf 828746454143238280) (lf 8412417942723020161048) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 100617327796375) (lf 119858981978166) (lf 100617327796375) (lf 100617327796375)) (node (lf 1712209) (lf 1103496270263746616) (lf 1712209) (lf 1712209)) (node (lf 16712122612) (lf 7453205264187376533526) (lf 16712122612) (lf 16712122612))) (node (node (lf 10625612834976674545680) (lf 128653061865496) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 35738356211759) (lf 8486529200181396406336) (lf 35738356211759) (lf 35738356211759)) (node (lf 48934106505241) (lf 7231844327605877866504) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293467) (lf 738678305724858400) (lf 3293467) (lf 3293467)))))) (node (node (node (node (node (lf 155653) (lf 3178785) (lf 7453250305681208459296) (lf 155653)) (node (lf 12953329817) (lf 6641602571436743295004) (lf 12953329817) (lf 12953329817)) (node (lf 106115691405495) (lf 9150639008433912496192) (lf 106115691405495) (lf 106115691405495)) (node (lf 66526426767385) (lf 6493992579054663139336) (lf 66526426767385) (lf 66526426767385))) (node (node (lf 81000833945388945089052676) (lf 3440973) (lf 828755795830571050) (lf 81000833945388945089052676)) (node (lf 12416589961) (lf 7822230229749414133804) (lf 12416589961) (lf 12416589961)) (node (lf 112713432342661) (lf 125358956118106) (lf 112713432342661) (lf 112713432342661)) (node (lf 1099004218327990436) (lf 7453160222693544607756) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 117110136283269) (lf 3449251) (lf 117110136283269) (lf 117110136283269)) (node (lf 1369129474381414416) (lf 8412580087702768582708) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 114362699776136) (lf 1103486372377247766) (lf 114362699776136) (lf 114362699776136)) (node (lf 1958123) (lf 909804096448970764) (lf 1958123) (lf 1958123))) (node (node (lf 50031738724379) (lf 7822194189957278826520) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653869361651925142) (lf 136351656640566) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1513254010252492816) (lf 1103490773108179006) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2007261) (lf 6493992586751244533782) (lf 2007261) (lf 2007261)))) (node (node (node (lf 1597603) (lf 3375405) (lf 7231979448788838760480) (lf 1597603)) (node (lf 15235113123) (lf 7527091322972686172188) (lf 15235113123) (lf 15235113123)) (node (lf 4362592289) (lf 8486484168583169130568) (lf 4362592289) (lf 4362592289)) (node (lf 120410684874907) (lf 7231952413996934955016) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 385031) (lf 3490135) (lf 909823888732012592) (lf 385031)) (node (lf 102815948431523) (lf 7896071249239915102252) (lf 102815948431523) (lf 102815948431523)) (node (lf 56630687883331) (lf 1103463281693196296) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805726941351) (lf 6125039685380314759180) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 12282175639) (lf 900814488306286603) (lf 12282175639) (lf 12282175639)) (node (lf 12282388627) (lf 8634031088580233429044) (lf 12282388627) (lf 12282388627)) (node (lf 1053962173263995074) (lf 1103472079396962336) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 811059) (lf 693635712381304852) (lf 811059) (lf 811059))) (node (node (lf 18143888236565) (lf 100065759117336) (lf 18143888236565) (lf 18143888236565)) (node (lf 11511308769138242404376) (lf 9150539925943575281722) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 14430134419) (lf 134705073340504) (lf 14430134419) (lf 14430134419)) (node (lf 3162371) (lf 7674674279463350894614) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000375941) (lf 3408183) (lf 7305703376888051138596) (lf 10000375941)) (node (lf 125906229436579) (lf 8633941003393546321948) (lf 125906229436579) (lf 125906229436579)) (node (lf 5033746499) (lf 125358016593996) (lf 5033746499) (lf 5033746499)) (node (lf 192420910907470) (lf 7674737322161552801800) (lf 192420910907470) (lf 192420910907470))) (node (node (lf 1812127763) (lf 3375461) (lf 936849884542795832) (lf 1812127763)) (node (lf 1351104630041640972) (lf 8486457131592242069548) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1646665) (lf 134699302060040) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 6272640659568023879692) (lf 1925227) (lf 1925227))) (node (node (lf 31337759301641) (lf 1053944574500093963) (lf 31337759301641) (lf 31337759301641)) (node (lf 99517816152213) (lf 102266795671606) (lf 99517816152213) (lf 99517816152213)) (node (lf 130305886871749) (lf 1103503965503078436) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007253) (lf 7453250299084138692628) (lf 2007253) (lf 2007253))) (node (node (lf 103914654638229) (lf 9150449835259330035736) (lf 103914654638229) (lf 103914654638229)) (node (lf 9150449853405433594008) (lf 8412616123096857378880) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1098995421161226388) (lf 5534689829625983565832) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195149) (lf 720660608680460314) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9740205143286557491204) (lf 3195205) (lf 7305739406784581795878) (lf 9740205143286557491204)) (node (lf 10847144912192639614982) (lf 9150539909450900865052) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 55531042054213) (lf 128657088397396) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007331) (lf 6789068428839538032652) (lf 15504007331) (lf 15504007331))) (node (node (lf 83418980840614172431630340) (lf 3457387) (lf 8781560015069509140550) (lf 83418980840614172431630340)) (node (lf 8707709976289488437388) (lf 7084369478396991160372) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729259970569) (lf 1103469879568367636) (lf 57729259970569) (lf 57729259970569)) (node (lf 1062978719843958954) (lf 792710506137124876) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 84122774184073) (lf 15704342539) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638307581975) (lf 7822338321638029361206) (lf 34638307581975) (lf 34638307581975)) (node (lf 8707854109071898083468) (lf 134701583761450) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577781975) (lf 7674755343157132083220) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269911) (lf 8634031073187070640152) (lf 1269911) (lf 1269911)) (node (lf 12685107373) (lf 117660629778496) (lf 12685107373) (lf 12685107373)) (node (lf 122609976533143) (lf 675614716802023432) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162391) (lf 828747000811290650) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 155659) (lf 3326241) (lf 7231916398394055458848) (lf 155659)) (node (lf 2617548835) (lf 7822194192156302082076) (lf 2617548835) (lf 2617548835)) (node (lf 12953575607) (lf 7896161336625625464904) (lf 12953575607) (lf 12953575607)) (node (lf 12691900403601361141784) (lf 6789149491433807593480) (lf 12691900403601361141784) (lf 12691900403601361141784))) (node (node (lf 112710479093893) (lf 3211601) (lf 7453367404769078444074) (lf 112710479093893)) (node (lf 101166211170440) (lf 9150395803058917769260) (lf 101166211170440) (lf 101166211170440)) (node (lf 125908377247941) (lf 9150612001129799385178) (lf 125908377247941) (lf 125908377247941)) (node (lf 65428391796839) (lf 5903651734897633214476) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 7822230218758660702340) (lf 3187075) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1581233) (lf 7822320306140008218676) (lf 1581233) (lf 1581233)) (node (lf 58829979639883) (lf 134700241453078) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040960177) (lf 76972793987084) (lf 16040960177) (lf 16040960177))) (node (node (lf 10537361555) (lf 6715425574329711493144) (lf 10537361555) (lf 10537361555)) (node (lf 1515577) (lf 9150639002936354357302) (lf 1515577) (lf 1515577)) (node (lf 5839167571) (lf 1103496271069052996) (lf 5839167571) (lf 5839167571)) (node (lf 1810621) (lf 6789149499130388987926) (lf 1810621) (lf 1810621)))) (node (node (node (lf 2483101701) (lf 3178801) (lf 882793493800976416) (lf 2483101701)) (node (lf 55528357404707) (lf 9150404801462079504412) (lf 55528357404707) (lf 55528357404707)) (node (lf 106115691421881) (lf 128656283091016) (lf 106115691421881) (lf 106115691421881)) (node (lf 990912328639266970) (lf 828737104132898824) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 2214731789) (lf 3342681) (lf 855785091249979448) (lf 2214731789)) (node (lf 102266125508770) (lf 9150449846254446313516) (lf 102266125508770) (lf 102266125508770)) (node (lf 98531217821732469624815622) (lf 1103472077786349576) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1071983720075411622) (lf 7010483400919983849484) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 14429642899) (lf 918833285130780683) (lf 14429642899) (lf 14429642899)) (node (lf 1482805) (lf 9150548929844295155764) (lf 1482805) (lf 1482805)) (node (lf 44535388921869) (lf 1103486373048336416) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007267) (lf 6493974571253223391252) (lf 2007267) (lf 2007267))) (node (node (lf 10477894764999764770828) (lf 7527109335172172431384) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12953526455) (lf 119859250413626) (lf 12953526455) (lf 12953526455)) (node (lf 1744981) (lf 5460866824533992112136) (lf 1744981) (lf 1744981)) (node (lf 3318163) (lf 7674728322658879438870) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221666949) (lf 3391803) (lf 7453313358275015016484) (lf 13221666949)) (node (lf 12148056197) (lf 109961632350236) (lf 12148056197) (lf 12148056197)) (node (lf 15235326147) (lf 8486529206778466173004) (lf 15235326147) (lf 15235326147)) (node (lf 1827031) (lf 936823495189987336) (lf 1827031) (lf 1827031))) (node (node (lf 14161191059) (lf 3506533) (lf 7453367415764194721854) (lf 14161191059)) (node (lf 97318390292621) (lf 8412679162496524402732) (lf 97318390292621) (lf 97318390292621)) (node (lf 40136939708425) (lf 1103469879031496716) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630363545428901930) (lf 747674509863337996) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 31338296188949) (lf 1116998268757737479) (lf 31338296188949) (lf 31338296188949)) (node (lf 103915996881045) (lf 7822284278442500816950) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510062301381) (lf 1103486373450989606) (lf 121510062301381) (lf 121510062301381)) (node (lf 8121147479) (lf 792714904183635988) (lf 8121147479) (lf 8121147479))) (node (node (lf 103914386137229) (lf 8412616101106624823320) (lf 103914386137229) (lf 103914386137229)) (node (lf 1414164371814629402) (lf 112163071557696) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 48934106587207) (lf 6272559592575707807752) (lf 48934106587207) (lf 48934106587207)) (node (lf 3326221) (lf 6789167515727921758234) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13490004101) (lf 3162439) (lf 8191183122324250886182) (lf 13490004101)) (node (lf 15503515811) (lf 9150548916650155622428) (lf 15503515811) (lf 15503515811)) (node (lf 97926090784102505085681668) (lf 9150611997831264501844) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 7453151215494289850380) (lf 1876069) (lf 1876069))) (node (node (lf 99516339626131) (lf 3309935) (lf 1071965570348023878) (lf 99516339626131)) (node (lf 7449485359) (lf 100067638165556) (lf 7449485359) (lf 7449485359)) (node (lf 57730333745161) (lf 1103483073708097556) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726061) (lf 7674674273965792755724) (lf 15906726061) (lf 15906726061))) (node (node (lf 88520954912905) (lf 6641530511643681980440) (lf 88520954912905) (lf 88520954912905)) (node (lf 93696104730989123407855654) (lf 8486457137089800208438) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7449747535) (lf 1103492971191943216) (lf 7449747535) (lf 7449747535)) (node (lf 8121147481) (lf 999880488116797460) (lf 8121147481) (lf 8121147481))) (node (node (lf 1826967) (lf 8486466127796380549144) (lf 1826967) (lf 1826967)) (node (lf 12953559197) (lf 119859653066816) (lf 12953559197) (lf 12953559197)) (node (lf 1108003719927611542) (lf 7231817306008113594376) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3293463) (lf 882790195266093082) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 548883) (lf 3211559) (lf 7010591498306157215776) (lf 548883)) (node (lf 11208532131) (lf 8633850931400998748188) (lf 11208532131) (lf 11208532131)) (node (lf 1564859) (lf 9150539933640156676168) (lf 1564859) (lf 1564859)) (node (lf 1558297154224275482) (lf 6494019600652427411464) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 112160656171140) (lf 3375445) (lf 909820590197129258) (lf 112160656171140)) (node (lf 58827026571307) (lf 9150404810258172526636) (lf 58827026571307) (lf 58827026571307)) (node (lf 8412670172896167502018) (lf 136354743648356) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61029808365607) (lf 6789095450437302304780) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 47832447000599) (lf 774702701744422923) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557187603) (lf 8486403092794760036404) (lf 3557187603) (lf 3557187603)) (node (lf 99740291233317385788735498) (lf 1103473178505953306) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15973843120) (lf 6789077440436839301140) (lf 15973843120) (lf 15973843120))) (node (node (lf 120407060603027) (lf 7822230218754297856024) (lf 120407060603027) (lf 120407060603027)) (node (lf 35737953558553) (lf 8633941019886220738618) (lf 35737953558553) (lf 35737953558553)) (node (lf 6107586627) (lf 1103496271203270726) (lf 6107586627) (lf 6107586627)) (node (lf 16577716415) (lf 7453250300183650320406) (lf 16577716415) (lf 16577716415)))) (node (node (node (lf 4630618117) (lf 3309873) (lf 87967910264864) (lf 4630618117)) (node (lf 55528894275589) (lf 8486340029205837201436) (lf 55528894275589) (lf 55528894275589)) (node (lf 869299194305118384) (lf 9150620998433449492552) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 14832853149) (lf 7231979435594699227144) (lf 14832853149) (lf 14832853149))) (node (node (lf 3288473609) (lf 3473755) (lf 7674737348549831868472) (lf 3288473609)) (node (lf 128655344099490) (lf 9150485875051465343020) (lf 128655344099490) (lf 128655344099490)) (node (lf 127007083520195) (lf 1103483072902791176) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500755045) (lf 7674566187574735667212) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1253401) (lf 12080021515) (lf 1253401) (lf 1253401)) (node (lf 1387139475112869924) (lf 126455917625396) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1495239061920104460) (lf 134700912672800) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023635) (lf 7453205263087864905748) (lf 2023635) (lf 2023635))) (node (node (lf 88521223397525) (lf 7527136356769936703512) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953526453) (lf 128655343566906) (lf 12953526453) (lf 12953526453)) (node (lf 1531272257522516036) (lf 6051162634893771505672) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3383707) (lf 6051252716781923729434) (lf 3383707) (lf 3383707)))) (node (node (node (lf 188423) (lf 3522875) (lf 882795692824231972) (lf 188423)) (node (lf 125906229502117) (lf 8633995046589074866204) (lf 125906229502117) (lf 125906229502117)) (node (lf 14161633475) (lf 8043744303011894837332) (lf 14161633475) (lf 14161633475)) (node (lf 6778806339) (lf 1071931485487693832) (lf 6778806339) (lf 6778806339))) (node (node (lf 12013756563) (lf 3424615) (lf 104460584681534) (lf 12013756563)) (node (lf 130304007577741) (lf 125355869110316) (lf 130304007577741) (lf 130304007577741)) (node (lf 57730333745223) (lf 1103483073171226636) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407546245291) (lf 7231889365801174908940) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 48932092846101) (lf 1026932871938015243) (lf 48932092846101) (lf 48932092846101)) (node (lf 9002857884217955877012) (lf 8486367065097252634678) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 130306155323533) (lf 1103503965637296166) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986667575) (lf 828743701202665492) (lf 7986667575) (lf 7986667575))) (node (node (lf 8117414157133615939732) (lf 8043699234030272217112) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 105015911211163) (lf 7896161332227578953792) (lf 105015911211163) (lf 105015911211163)) (node (lf 48934106488855) (lf 5903633718300100444168) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260687) (lf 6789194537325686030362) (lf 3260687) (lf 3260687)))) (node (node (node (lf 221195) (lf 3293511) (lf 7453376409769309945894) (lf 221195)) (node (lf 12416508069) (lf 128653330300956) (lf 12416508069) (lf 12416508069)) (node (lf 112713432342723) (lf 9150566962934502342742) (lf 112713432342723) (lf 112713432342723)) (node (lf 1603338648727339076) (lf 666609717644263436) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 99516339658901) (lf 3424627) (lf 122052770775128) (lf 99516339658901)) (node (lf 4228243495) (lf 102266661453876) (lf 4228243495) (lf 4228243495)) (node (lf 110514274869385) (lf 134700107235348) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676941) (lf 7674701295563557027852) (lf 15906676941) (lf 15906676941))) (node (node (lf 6789122479188201341064) (lf 7822122132363240767512) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101717107957927) (lf 8412679167994082541622) (lf 101717107957927) (lf 101717107957927)) (node (lf 6375989319) (lf 1103486374658949176) (lf 6375989319) (lf 6375989319)) (node (lf 8120901689) (lf 6789122477532624715798) (lf 8120901689) (lf 8120901689))) (node (node (lf 18143888220177) (lf 9150566928849641881624) (lf 18143888220177) (lf 18143888220177)) (node (lf 7084401006900703232156) (lf 126456722931776) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 66526426882133) (lf 6493974564656153624584) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195163) (lf 6272631663363885400096) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1335429) (lf 3326247) (lf 7674674284960909033504) (lf 1335429)) (node (lf 11476983971) (lf 8412526031313100505116) (lf 11476983971) (lf 11476983971)) (node (lf 35738356228129) (lf 8486466154184659615816) (lf 35738356228129) (lf 35738356228129)) (node (lf 121510733439179) (lf 7010555456314998652936) (lf 121510733439179) (lf 121510733439179))) (node (node (lf 139275) (lf 3490133) (lf 828759095439196208) (lf 139275)) (node (lf 58827831861283) (lf 8486340038001930223660) (lf 58827831861283) (lf 58827831861283)) (node (lf 8412670172895966150788) (lf 9150621013826612281444) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108203214755541699262988326) (lf 7453178237092054122508) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 10256777044238822162438) (lf 1116978477548142599) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12148170915) (lf 9150503893848021368884) (lf 12148170915) (lf 12148170915)) (node (lf 129207314768067) (lf 1103489671180615706) (lf 129207314768067) (lf 129207314768067)) (node (lf 974947) (lf 6125012668180596998164) (lf 974947) (lf 974947))) (node (node (lf 14698373275) (lf 8486313005409049673752) (lf 14698373275) (lf 14698373275)) (node (lf 66524816023605) (lf 112162668904506) (lf 66524816023605) (lf 66524816023605)) (node (lf 14295916739) (lf 1103512763877933126) (lf 14295916739) (lf 14295916739)) (node (lf 16510599358) (lf 7010591492808599076886) (lf 16510599358) (lf 16510599358)))) (node (node (node (lf 9463472261) (lf 3473717) (lf 7305676355290286866468) (lf 9463472261)) (node (lf 11611185315) (lf 7896071240443822080028) (lf 11611185315) (lf 11611185315)) (node (lf 869298094524989600) (lf 9150539935839179931724) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 995415378645057692) (lf 7453367386077380771848) (lf 995415378645057692) (lf 995415378645057692))) (node (node (lf 5436219409) (lf 3277151) (lf 7674755362948341383224) (lf 5436219409)) (node (lf 24741897609229) (lf 7896161321232462676012) (lf 24741897609229) (lf 24741897609229)) (node (lf 126457260597442) (lf 1103492968507588616) (lf 126457260597442) (lf 126457260597442)) (node (lf 1621353597059760200) (lf 7305649320498383061004) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 48929945346069) (lf 1026920777309929483) (lf 48929945346069) (lf 48929945346069)) (node (lf 101716973740197) (lf 9150611980239078457396) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510062301387) (lf 1103486373316771876) (lf 121510062301387) (lf 121510062301387)) (node (lf 1728691) (lf 6789140490831622602772) (lf 1728691) (lf 1728691))) (node (node (lf 103914386186389) (lf 105563317338136) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953526425) (lf 9150620990736868098106) (lf 12953526425) (lf 12953526425)) (node (lf 117112149942421) (lf 7231754255613330292744) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260681) (lf 7010483408616565243930) (lf 3260681) (lf 3260681)))) (node (node (node (lf 40133852209157) (lf 3309887) (lf 765703203097755686) (lf 40133852209157)) (node (lf 1368103) (lf 116558702215196) (lf 1368103) (lf 1368103)) (node (lf 55530236715075) (lf 119860995244116) (lf 55530236715075) (lf 55530236715075)) (node (lf 15369789635) (lf 6051198665889813790732) (lf 15369789635) (lf 15369789635))) (node (node (lf 46731190542357) (lf 3342697) (lf 936856480538820676) (lf 46731190542357)) (node (lf 8707709976289488486564) (lf 8486529189186280128556) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729796874309) (lf 1103496267310956556) (lf 57729796874309) (lf 57729796874309)) (node (lf 129207851638955) (lf 765688908372852748) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 48932092846089) (lf 1026940568519524363) (lf 48932092846089) (lf 48932092846089)) (node (lf 34638441930775) (lf 109963377180726) (lf 34638441930775) (lf 34638441930775)) (node (lf 8117504253868195217548) (lf 1103486373719425066) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16712130743) (lf 7674728321559367811092) (lf 16712130743) (lf 16712130743))) (node (node (lf 1319067) (lf 9150503878454858579992) (lf 1319067) (lf 1319067)) (node (lf 846779546229620890) (lf 8486457142587358347328) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 103367511405016791359471638) (lf 6789077433839769534472) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3195157) (lf 7305739400187512029210) (lf 3195157) (lf 3195157)))) (node (node (node (lf 42333143965709) (lf 3162443) (lf 91266445148198) (lf 42333143965709)) (node (lf 12416508041) (lf 9150611967044938924060) (lf 12416508041) (lf 12416508041)) (node (lf 125907840311491) (lf 136353804124246) (lf 125907840311491) (lf 125907840311491)) (node (lf 125909316706469) (lf 6272568601973985820684) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 117110136316053) (lf 3252619) (lf 117110136316053) (lf 117110136316053)) (node (lf 11215908654132681342992) (lf 7527136372163099492404) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 936859236700815496) (lf 1103472078725873686) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 61030076833871) (lf 882782499758440460) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 828750302635278472) (lf 8633778871607937433624) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 105015642742935) (lf 9150566945342316298294) (lf 105015642742935) (lf 105015642742935)) (node (lf 44535388905489) (lf 134702523154488) (lf 44535388905489) (lf 44535388905489)) (node (lf 136905708437688) (lf 7674566193072293806102) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1297054836503805968) (lf 136349643374616) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 34638576148527) (lf 8634103152771341254720) (lf 34638576148527) (lf 34638576148527)) (node (lf 66526426882073) (lf 7453205256490795139080) (lf 66526426882073) (lf 66526426882073)) (node (lf 3375389) (lf 738678306798600224) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 286725) (lf 3211553) (lf 765699903489130528) (lf 286725)) (node (lf 106113677893785) (lf 6715389547731715719196) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953575611) (lf 8043699260418551283784) (lf 12953575611) (lf 12953575611)) (node (lf 12691760790363645214744) (lf 6789140484234552836104) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 81000834017446539126980612) (lf 3457357) (lf 828755796904312874) (lf 81000834017446539126980612)) (node (lf 828759099600830600) (lf 98967589650476) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 125908377215173) (lf 126458467762266) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074083391570215076) (lf 7674521151578461880332) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 6641530511650192507012) (lf 3473785) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953460909) (lf 8486367063997741006900) (lf 12953460909) (lf 12953460909)) (node (lf 1663051) (lf 1103489670912180246) (lf 1663051) (lf 1663051)) (node (lf 1958119) (lf 909804097522712588) (lf 1958119) (lf 1958119))) (node (node (lf 10404224881745549475850) (lf 7895981166252251250712) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 9076626847213796245654) (lf 8486529194683838267446) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14027432137) (lf 134702925807678) (lf 14027432137) (lf 14027432137)) (node (lf 2007229) (lf 6789140491931134230550) (lf 2007229) (lf 2007229)))) (node (node (node (lf 106663500726404) (lf 3440941) (lf 855771896036704288) (lf 106663500726404)) (node (lf 8338730055520019054755) (lf 7822239228152575868956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 35737953509409) (lf 9150566955237920948296) (lf 35737953509409) (lf 35737953509409)) (node (lf 999920078253867210) (lf 7305739390291907379208) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 647215) (lf 3178841) (lf 96764003287088) (lf 647215)) (node (lf 129204227498147) (lf 105564659515436) (lf 129204227498147) (lf 129204227498147)) (node (lf 56630687948871) (lf 1103464381204840456) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407143297191) (lf 6272613637970259607564) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14429659287) (lf 918828887084204043) (lf 14429659287) (lf 14429659287)) (node (lf 12550824099) (lf 9150539922645040398388) (lf 12550824099) (lf 12550824099)) (node (lf 128657491845314) (lf 1103473178908606496) (lf 128657491845314) (lf 128657491845314)) (node (lf 679987) (lf 6051252713483388846100) (lf 679987) (lf 679987))) (node (node (lf 18143888236557) (lf 8412535036313332006936) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115288719541) (lf 117660227125306) (lf 106115288719541) (lf 106115288719541)) (node (lf 14698569923) (lf 16442523736) (lf 14698569923) (lf 14698569923)) (node (lf 3187075) (lf 828744800714293270) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074117765) (lf 3277113) (lf 7453277329477995986980) (lf 11074117765)) (node (lf 12148121765) (lf 9150449837458353291292) (lf 12148121765) (lf 12148121765)) (node (lf 13356277955) (lf 126457528238156) (lf 13356277955) (lf 13356277955)) (node (lf 14967070935) (lf 891787498916200456) (lf 14967070935) (lf 14967070935))) (node (node (lf 10134659219) (lf 3391845) (lf 999900278654959672) (lf 10134659219)) (node (lf 1351106279510409228) (lf 8634031084182186917932) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 44535120453701) (lf 1103512759717183496) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076604459) (lf 6789149493632830849036) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 48929945346057) (lf 12885426183) (lf 48929945346057) (lf 48929945346057)) (node (lf 103916265447589) (lf 8412553067204515938358) (lf 103916265447589) (lf 103916265447589)) (node (lf 112713566560397) (lf 134701181108260) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007221) (lf 765693306419363860) (lf 2007221) (lf 2007221))) (node (node (lf 121506840682645) (lf 7822320290746845429784) (lf 121506840682645) (lf 121506840682645)) (node (lf 1531963) (lf 8633977051981774651456) (lf 1531963) (lf 1531963)) (node (lf 9003002017000365523092) (lf 5682263782215928414216) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244301) (lf 720660609754202138) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740205143287027277830) (lf 3227973) (lf 7453313359374526644262) (lf 9740205143287027277830)) (node (lf 10847144912193109417990) (lf 8043744272225569259548) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 55530236715013) (lf 136353669906516) (lf 55530236715013) (lf 55530236715013)) (node (lf 15772442819) (lf 7010429357724455305228) (lf 15772442819) (lf 15772442819))) (node (node (lf 86321931657363) (lf 3506539) (lf 936857580050448454) (lf 86321931657363)) (node (lf 3288719403) (lf 7527091336166825705524) (lf 3288719403) (lf 3288719403)) (node (lf 57730333810761) (lf 1103472078591655956) (lf 57730333810761) (lf 57730333810761)) (node (lf 1941739) (lf 792710507210866700) (lf 1941739) (lf 1941739))) (node (node (lf 101715094462613) (lf 16643981323) (lf 101715094462613) (lf 101715094462613)) (node (lf 65425170161687) (lf 112162400469046) (lf 65425170161687) (lf 65425170161687)) (node (lf 5436465227) (lf 1103483075587145776) (lf 5436465227) (lf 5436465227)) (node (lf 16577781943) (lf 909808494495481876) (lf 16577781943) (lf 16577781943))) (node (node (lf 1564827) (lf 9150539907251877609496) (lf 1564827) (lf 1564827)) (node (lf 12685107357) (lf 8486466149786613104704) (lf 12685107357) (lf 12685107357)) (node (lf 1108007568553951430) (lf 675614717875765256) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3211543) (lf 7453340374375221149722) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 286731) (lf 3195173) (lf 7453277327278972731424) (lf 286731)) (node (lf 2885984291) (lf 7895981168451274506268) (lf 2885984291) (lf 2885984291)) (node (lf 1581247) (lf 8043735289215570313288) (lf 1581247) (lf 1581247)) (node (lf 1794139) (lf 7305658325498614562824) (lf 1794139) (lf 1794139))) (node (node (lf 112711552835717) (lf 3244369) (lf 882798991359115306) (lf 112711552835717)) (node (lf 101166882275464) (lf 6863008545114027376684) (lf 101166882275464) (lf 101166882275464)) (node (lf 117111747289221) (lf 9150621008329054142554) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029942616135) (lf 6051225687487578062860) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7822230220957683957892) (lf 3219847) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466419) (lf 7896107282434980642868) (lf 1466419) (lf 1466419)) (node (lf 58829979607107) (lf 1103503964563554326) (lf 58829979607107) (lf 58829979607107)) (node (lf 16040730801) (lf 1071933684510949388) (lf 16040730801) (lf 16040730801))) (node (node (lf 12550643867) (lf 7084360455804573614104) (lf 12550643867) (lf 12550643867)) (node (lf 35737953558581) (lf 7896071256936496496698) (lf 35737953558581) (lf 35737953558581)) (node (lf 6107603027) (lf 134703328460868) (lf 6107603027) (lf 6107603027)) (node (lf 134156258083004) (lf 747680007421476886) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 4630585349) (lf 3211569) (lf 891800693055733792) (lf 4630585349)) (node (lf 55528894275619) (lf 7084387479601361141788) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115691389089) (lf 136352864600136) (lf 106115691389089) (lf 106115691389089)) (node (lf 999919527894007962) (lf 8191183105831576469512) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 3288473613) (lf 3359067) (lf 7453367412465659838520) (lf 3288473613)) (node (lf 128654404575394) (lf 7822320301741961707564) (lf 128654404575394) (lf 128654404575394)) (node (lf 98531217821735768226848774) (lf 1103473177297993736) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108012517094375590) (lf 7231844329804901122060) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 118209782145171) (lf 954862082686615563) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339638579221) (lf 119858847760436) (lf 31339638579221) (lf 31339638579221)) (node (lf 42336231399437) (lf 1103489671583268896) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007251) (lf 6789122476433113088020) (lf 2007251) (lf 2007251))) (node (node (lf 1279039888305635348) (lf 102264782405656) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115288719513) (lf 9150566947541339553850) (lf 106115288719513) (lf 106115288719513)) (node (lf 48933972369477) (lf 5534653800828964536328) (lf 48933972369477) (lf 48933972369477)) (node (lf 3326211) (lf 891795195497594902) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221798021) (lf 3440955) (lf 828752497295687716) (lf 13221798021)) (node (lf 15369412773) (lf 8412616103305648078876) (lf 15369412773) (lf 15369412773)) (node (lf 13624729795) (lf 9150611993433217990732) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 936823496263729160) (lf 1859683) (lf 1859683))) (node (node (lf 10403111059) (lf 3539301) (lf 891817185730150462) (lf 10403111059)) (node (lf 103915460059301) (lf 9150548925446248644652) (lf 103915460059301) (lf 103915460059301)) (node (lf 48933703852103) (lf 1103472078054785036) (lf 48933703852103) (lf 48933703852103)) (node (lf 1630361895557480490) (lf 747674510937079820) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 48930482233365) (lf 954873077803057159) (lf 48930482233365) (lf 48930482233365)) (node (lf 9002857885867424759972) (lf 7896071254737473241142) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 130306155323589) (lf 1103490771497566246) (lf 130306155323589) (lf 130306155323589)) (node (lf 8121147447) (lf 7231952420594004721684) (lf 8121147447) (lf 8121147447))) (node (node (lf 121506572181645) (lf 8486403077401597247512) (lf 121506572181645) (lf 121506572181645)) (node (lf 1414162721943142426) (lf 8486421113790339317824) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 48934106587159) (lf 6493920521460625080328) (lf 48934106587159) (lf 48934106587159)) (node (lf 3162383) (lf 7231889373497756303386) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13490135177) (lf 3211591) (lf 828753597881057318) (lf 13490135177)) (node (lf 15503646887) (lf 9150566931048665137180) (lf 15503646887) (lf 15503646887)) (node (lf 97926681079912863791333380) (lf 9150621005030519259220) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139264581) (lf 7674512144379207122956) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 117108525670547) (lf 3482023) (lf 111057654448202) (lf 117108525670547)) (node (lf 3154468903) (lf 8412535051706494795828) (lf 3154468903) (lf 3154468903)) (node (lf 99135754527527676485877828) (lf 1103486372243030036) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1941733) (lf 828739303156154380) (lf 1941733) (lf 1941733))) (node (node (lf 101715631349909) (lf 7084252369413516525592) (lf 101715631349909) (lf 101715631349909)) (node (lf 93696104730989123407855638) (lf 8634031089679745056822) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5302214727) (lf 134701986283568) (lf 5302214727) (lf 5302214727)) (node (lf 8121147449) (lf 7453178242589612261398) (lf 8121147449) (lf 8121147449))) (node (node (lf 1827007) (lf 8634040080386325397528) (lf 1827007) (lf 1827007)) (node (lf 12685058221) (lf 8634058116775067467840) (lf 12685058221) (lf 12685058221)) (node (lf 1108007568553853078) (lf 7453178234893030866952) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3326231) (lf 909811794104107034) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548899) (lf 3227943) (lf 7231952427191074488352) (lf 548899)) (node (lf 11476967587) (lf 9150359765465805717532) (lf 11476967587) (lf 11476967587)) (node (lf 1564855) (lf 8043744296414825070664) (lf 1564855) (lf 1564855)) (node (lf 1558297154224209946) (lf 6789167505832317108232) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 112161729912964) (lf 3391829) (lf 93465468403754) (lf 112161729912964)) (node (lf 58826892337187) (lf 7084387488397454164012) (lf 58826892337187) (lf 58826892337187)) (node (lf 7822338331541218279556) (lf 128658296356966) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029808136231) (lf 7010456379322219577356) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10256632912558071889926) (lf 864774695634010119) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 3959873587) (lf 9150485879449511854132) (lf 3959873587) (lf 3959873587)) (node (lf 120410282221763) (lf 1103478676064174106) (lf 120410282221763) (lf 120410282221763)) (node (lf 130857723101360) (lf 675621313871790100) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 120409073885339) (lf 7896017195049270280216) (lf 120409073885339) (lf 120409073885339)) (node (lf 66524816023607) (lf 9150449853951027707962) (lf 66524816023607) (lf 66524816023607)) (node (lf 6107586579) (lf 134703462678598) (lf 6107586579) (lf 6107586579)) (node (lf 16040845503) (lf 765694407004733462) (lf 16040845503) (lf 16040845503)))) (node (node (node (lf 2483200005) (lf 3375413) (lf 6789149506826970382372) (lf 2483200005)) (node (lf 10773132750418740527108) (lf 9150422815860589019164) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 869299194305118368) (lf 9150639012831959007304) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 14832804045) (lf 7453340364479616499720) (lf 14832804045) (lf 14832804045))) (node (node (lf 5435957257) (lf 3490139) (lf 891813887195267128) (lf 5435957257)) (node (lf 1417261) (lf 7822338316140471222316) (lf 1417261) (lf 1417261)) (node (lf 127008023060679) (lf 1103486371437723656) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273498697) (lf 720652912099065868) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 18143619768341) (lf 1026919677798285323) (lf 18143619768341) (lf 18143619768341)) (node (lf 1387139475112869908) (lf 128654940913716) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1495237412451287052) (lf 1103473179177041956) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023603) (lf 720657310145576980) (lf 2023603) (lf 2023603))) (node (node (lf 88521223397517) (lf 7822284261949826400280) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115288703129) (lf 136351925076026) (lf 106115288703129) (lf 106115288703129)) (node (lf 1531272257522515988) (lf 6272523563778688778248) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3178761) (lf 6125039693076896153626) (lf 3178761) (lf 3178761)))) (node (node (node (lf 319495) (lf 3162431) (lf 90166933520420) (lf 319495)) (node (lf 125905692565637) (lf 9150503880653881835548) (lf 125905692565637) (lf 125905692565637)) (node (lf 15235375299) (lf 117661971955796) (lf 15235375299) (lf 15235375299)) (node (lf 7181492323) (lf 5534689831825006821388) (lf 7181492323) (lf 7181492323))) (node (node (lf 7748434236364146507923) (lf 3457383) (lf 7674737355146901635140) (lf 7748434236364146507923)) (node (lf 103915460010125) (lf 126455380754476) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933166964745) (lf 1103486371706159116) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407411962059) (lf 7305676342096147333132) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 31338296188937) (lf 1053954470104891403) (lf 31338296188937) (lf 31338296188937)) (node (lf 9002857885867424645268) (lf 8633941017687197483062) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121509793800333) (lf 134701315325990) (lf 121509793800333) (lf 121509793800333)) (node (lf 2040055) (lf 8191183112428646236180) (lf 2040055) (lf 2040055))) (node (node (lf 8117414157133615939724) (lf 112160387203096) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 855787295844221098) (lf 8043735284817523802176) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 52232641372183) (lf 6051207670890045292552) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293455) (lf 7010555466210603302938) (lf 3293455) (lf 3293455)))) (node (node (node (lf 352267) (lf 3342663) (lf 891803991590617126) (lf 352267)) (node (lf 11208532105) (lf 136349911810076) (lf 11208532105) (lf 11208532105)) (node (lf 117111478853827) (lf 125358687682646) (lf 117111478853827) (lf 117111478853827)) (node (lf 1603338648727339044) (lf 8781316788803793485836) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 117108525703317) (lf 3473779) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468967) (lf 8486340042399976734772) (lf 7449468967) (lf 7449468967)) (node (lf 114912455614601) (lf 134700107366420) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676909) (lf 855760900920426508) (lf 15906676909) (lf 15906676909))) (node (node (lf 720660063086346376) (lf 8043483061248158040088) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 101717107859607) (lf 8486466144289054965814) (lf 101717107859607) (lf 101717107859607)) (node (lf 7449731143) (lf 1103489673193881656) (lf 7449731143) (lf 7449731143)) (node (lf 66527500640313) (lf 7010483406417541988374) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 35736342732825) (lf 125354526933016) (lf 35736342732825) (lf 35736342732825)) (node (lf 1564735) (lf 128655746220096) (lf 1564735) (lf 1564735)) (node (lf 48934106603545) (lf 6789122469836043321352) (lf 48934106603545) (lf 48934106603545)) (node (lf 3244315) (lf 6493992592248802672672) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1597573) (lf 3162411) (lf 828750298272432160) (lf 1597573)) (node (lf 12013854883) (lf 8633886960198017777692) (lf 12013854883) (lf 12013854883)) (node (lf 4362592313) (lf 8634040106774604464200) (lf 4362592313) (lf 4362592313)) (node (lf 121510733373595) (lf 792708307113869320) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 385041) (lf 3539285) (lf 7453340386469849055280) (lf 385041)) (node (lf 90067113590792198824411146) (lf 9150422824656682041388) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8412670172896167501956) (lf 9150639028225121796196) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407143526599) (lf 693631314334793740) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10268893331) (lf 810742494416699403) (lf 10268893331) (lf 10268893331)) (node (lf 12148170899) (lf 7896161325630509187124) (lf 12148170899) (lf 12148170899)) (node (lf 119860459299010) (lf 1103490770692259866) (lf 119860459299010) (lf 119860459299010)) (node (lf 974931) (lf 6789095454835348815892) (lf 974931) (lf 974931))) (node (node (lf 120409073868947) (lf 8633886957998994522136) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524279119897) (lf 9150503897146556252218) (lf 66524279119897) (lf 66524279119897)) (node (lf 14295916691) (lf 134703731114058) (lf 14295916691) (lf 14295916691)) (node (lf 15973728446) (lf 7231952421693516349462) (lf 15973728446) (lf 15973728446)))) (node (node (node (lf 10000343173) (lf 3506485) (lf 7453250307880231714852) (lf 10000343173)) (node (lf 12148056227) (lf 105563585773596) (lf 12148056227) (lf 12148056227)) (node (lf 1597507) (lf 117661435084876) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 7674728314962298044424) (lf 1826911) (lf 1826911))) (node (node (lf 1204243) (lf 3318163) (lf 909828285704781880) (lf 1204243)) (node (lf 26941055082509) (lf 8043735273822407524396) (lf 26941055082509) (lf 26941055082509)) (node (lf 1035945575462789314) (lf 1103496267042521096) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 13282196222757368004680) (lf 7453223273088327909388) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 18143619768329) (lf 954865381221548043) (lf 18143619768329) (lf 18143619768329)) (node (lf 101716973740181) (lf 8634112153373526245428) (lf 101716973740181) (lf 101716973740181)) (node (lf 130306155323595) (lf 1103489671851704356) (lf 130306155323595) (lf 130306155323595)) (node (lf 1108019663920054450) (lf 6789149498030877360148) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 121506572230805) (lf 8412580072309605793816) (lf 121506572230805) (lf 121506572230805)) (node (lf 16711688377) (lf 9150639005135377612858) (lf 16711688377) (lf 16711688377)) (node (lf 121510330671253) (lf 7453115184498247565320) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293449) (lf 7231844337501482516506) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9739988966106397196292) (lf 3350935) (lf 6789194543922755797030) (lf 9739988966106397196292)) (node (lf 56628540203047) (lf 8412670146501176623132) (lf 56628540203047) (lf 56628540203047)) (node (lf 55530505150531) (lf 9150566961834990714964) (lf 55530505150531) (lf 55530505150531)) (node (lf 15369789603) (lf 6124985642184786214924) (lf 15369789603) (lf 15369789603))) (node (node (lf 46732801155093) (lf 3359083) (lf 936856481612562500) (lf 46732801155093)) (node (lf 8707655931444491223180) (lf 9150611975841031946284) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535120437257) (lf 134699570364428) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071986469458690250) (lf 765688909446594572) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 84628054252200188107210772) (lf 15301640199) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 31339772698647) (lf 8412616117599299239990) (lf 31339772698647) (lf 31339772698647)) (node (lf 8707800064226900869260) (lf 1103489672254357546) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023655) (lf 882786896731209748) (lf 2023655) (lf 2023655))) (node (node (lf 1319063) (lf 7896161310237346398232) (lf 1319063) (lf 1319063)) (node (lf 855786745484361882) (lf 8634031095177303195712) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 103367511432038939215052822) (lf 7010438362724686807048) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3227925) (lf 7453313352777456877594) (lf 3227925) (lf 3227925)))) (node (node (node (lf 42333143932933) (lf 3195211) (lf 6789194546121779052586) (lf 42333143932933)) (node (lf 12416589989) (lf 8634112140179386712092) (lf 12416589989) (lf 12416589989)) (node (lf 125908377182403) (lf 9150611998930776129622) (lf 125908377182403) (lf 125908377182403)) (node (lf 130307497435301) (lf 6493929530858903093260) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 99516339626117) (lf 3375481) (lf 99516339626117) (lf 99516339626117)) (node (lf 1369121227842879504) (lf 7822284277342989189172) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 936859236700815496) (lf 1103473178237517846) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 61030076833839) (lf 7453376395475658784780) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 828750302635262088) (lf 9150287705672744402968) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 135801968320663) (lf 125356540198966) (lf 135801968320663) (lf 135801968320663)) (node (lf 12396576851988690042896) (lf 1103503966845255736) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 136905708437688) (lf 720658409657204758) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1297071879269580816) (lf 9150611964845915668504) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 11732417495893935570990) (lf 9150611986836148224064) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 66526426865737) (lf 720650713075810312) (lf 66526426865737) (lf 66526426865737)) (node (lf 3391773) (lf 6789149504627947126816) (lf 3391773) (lf 3391773)))))))
set_option maxRecDepth 524288 in
private def p40065 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7f2908d21100bd019e2748066a4b3199c0134857921a215c2005257907a20a64778828a4ab196c37252538dce1c6a904c3eb05b9074e37a878e83a3074c3c681d0a3bb1be416e477b8eb61dea79acf35034e06947364f359d6606a479a430185d602e41804821a3ba20820fdd20903f5483602b836524190c062108300a4a31c143cf524fa3c2217645f885c903702d40a2881aa49b1e3421a524b8b0e156a3f9c90d0fe5492603980af057e00cc0415247818204dc08b5245804612728d7c0250939446e021911a815346bc054426380ae098a3eac7d50151475e02b836523ad474e8e980868fc323ac3f0524380a64742920c42103f548fe43687b6a47b0ec41c1523b91e6234a91cd20903fd475e8eb80a8a36b0bbc8da51d990de21fe487887e8f9f014c05487cf121a1edc0318007236d21c605491d902311f4e05487cf0fa6243447e87b710e2018400484a8a46f137c2bf406780ce47ec0ff523380ea48ca91ac365103548ce062836523f148c601480868fb31f64054522f81521f3c48687b700c548b6029813f023148ae1fc81faa4531eec44752278f9e02a254bc3c9152d46be8d78302a44b0c3421c51b7a36e098a479c91111e61ca290dc0532435488e3dd8830a44304fc90fc0b3243b014c033521b805a017a90cc13f01660ba440d521780a600bc2728060a38b1084181481b80a6478445f881b04c2004c00391c4a3c3014c3df87ed23c1475e8eb826690b723ac42d52158fd21fda8e4c019015247243d44823917e208a433c8fd10cd21de42f8876a427217445f87faa33f467c8fe51d3a3a602a23e8c7d1015148468fd81faa41f1eec3e3520d818a045a14fc3c9053d482e03b829e909b244442652098fd22022903c89310be1f32592c823117e1f2a50fc2d323e11eb63d68892933f481c4cf8b2501ba287a903d20701b6037c531520793ca03844be47b38f662272458c9111161240e48289028faf1f5c05448979222225a902c313066d480e18983cca4030eb421a51ff84e60e0a8fec31306691f763ee890f0f7147d618991f4903f243440f481791fa205a8fdc8090f7723f43dd51f980aa02a48ec811ca3ef20b418151f5866a465c1e6484b9226212a89cc03f22711f1648787c4a36346c417f51f38cee46ee39491bb118947c60238092a3df243c41051d7a3ae205a8f1c05723c547b6054808523a71f3c48687c2902700f404947b1807a00fc0ec47ad81521ec43ec47a79026206c3d387ad0f6e21d48e951eb8fa602a28e9d1d300c547a605484ab0fa6479e47e8870a3cb206c45f8874a3c7084413151e180be001408b51df81060bf43e291dd921e20ba8edd1d9015147568ea80a88fd323f43f451b38172109c8d951d98fd2475e47e87d2a3ab1f5489a8116906b1eb441a51d3801212aa3f2c90d0fc9474602f91ad815246b43db47f991d61fe28e7c86d100947068e08812a39b109c17e51cb921a204a3fac90f0fe921b6486886ca393243c3e851c7900a07f23f5c7eb11d620628e2c11700be470e3f291c1921a1eda8dfc807237b243c3ee51bb922623c28dcc7ad1035238648888e0a36f206c05487ad0fad46d61088260a3670bf48d8c0a9235f20b48d6c90d0f9d46ae0228092a297093c8a551a98e0e1e6a8d3c745090218dc2e05197a32e212a8d2c21f04421cfa3d9c7b31211468e0948386a34306140d7519f920220e64888838a33b1d1c18c8350a337086c01348439226210a8ccc7450b3218e407b85c2a32f244c41b51958e8a0c6c07e8350a327163c2db5191822a0dba3bfc7410efd463e3a087570ef523d647a87289003200444cc905113146363ab879a8efb1d043be477f877e1dfa457c3bf224d1ed63da88af0c25462e30a83cd231322dc4618852a30f22548c2c913115d460e0c283cea3031d043bd517f8c2a45f639488b3120a23d28bdc5d9112a228648988a0a2f30f641ed8327055d45de8b7873ea2eb0cdc8b9c8011077241441d51718b2218528b7c021004619aa8b6c225055d443e396910ea2d70fb43c751698e661cb43bd51678e861a043c485c0a2cb17cc8b1c58d0b69458600d8023092d457e10c821707b945761ee915b842e0aba8acc217059e0ab28abc40907b145563c6820922a7078421a5151868a032c08340018ad200028a7c44f0a3d45362278526a2971d1c1da83e9069d45260638106a28f451c72684d11c8d451e89e8e4f09aa39128a2c3e507b9450e3b085eca283243442b513f87d61e3a89ec4e7099e392289dc4bd0eca12ea89cc16d00e144de439913591d61faa899c3e306360d3a10dc21904361cfa898c7330e7217aa000c0090002134425485ef8bde16023c0c7590f0144be3b08c7ca25b159c2c1512b8ad6160c322888b1173243445c512982c6031c08451278e821d5c3bf45ef90da243444545e98bde1cd42f451258e8e093c34451238bd617a43b29120a233112488c512189e6447e22384bca23b13dc25e4f5b889e111c7ad511b89f201c288cc53b0a3d445e27b84baa22b09641228026a2271be439791118c760fcc3c7510f87da443631d878e8dab1b54158510b843a0ab2884c901118f244446351078e7a1cd40f281e7070944162858618a2071a9c87e51018b3a167c01350ff862e0fe41e550fd843a09c287dcbe50bf22f0a87ccb730bf22d7287bc4a309dd) (ReplayFast.packedGroup 6 0x12f29c3c1ef086d4e1633a93839192238a24fc6ef0e35125624a801f093d4e06024854726ff112424b537d90820cd29bdc73b0d0d4de6318859b0b854dde3928674a6eb225c46386750e4616d29b9c59b0b8d4dc612a8354a6df065c0ec536d849e0d4a9b5c76907094da61868714a6cf16642e253658e721a0c340804f0896125a9b1c5990b854d861f4878ea6bf0c641a9535d87d20d42412c8dd10494d6e2468686a6b3465c90253578ed204a41c253558cb61b7a9a9c6330a36189a9a8c63526954d3e0378504a69b1da409485eaa697065c3145349890e459a9a3c65f004d4d1645988990b6d4d0e186843ca2ab197c8aa53418b36189a99fc3e50f1d4cf60c88628a6771d8499cc1e70f394cde0818354a66b03dc2e1533381c206c2998c30b08714cbe42587fca65b0aa4370532b90960f3a994c30b0e2d4c9e382931ea64b0c4c1e7532380f201dc98d5321860e10d298fc799263b07bc3cd531b8ca61b3a98cc1030b854c5e2c78618a62b015c43a91e7237247ac0078262a62701e42b9887ca62318cc316523ba4761a6a987c04901294c361e48402a6171f144375309888a1364983c4ab247e018a923c03100aa02b498392470fca1f0a983c1ab01054c1601780b509ca018a981c6610dbd4c0617584210fae21741ff490f8a5e00d448752ffa47e018297ed2fd1bfa02ac75952fd816602b46df52fb807a025297cc6f90ac54bde3b0879aa5eb0d7408b52f388424842978c365022d4bbe22385e5097549563749254a5db1edc03152eb8ba6047292cc66924b11a8e01180cb019a130c34f86a30e7d22962c888a50bb94ba6335873ea5cf1e2c38952e58c721e3a971c45308a21cfa970c3f1069d4b7e26c869300ca47068e08262a41b0d9490687eb04c14b7694283caa5b7154c0e580948393072c0e492bca5b3477c24b52738b32170216ac2d524e54b5e46c88b30c254b5620e9210a5a7083490d91c104c14b4618c834ea59f00a426f8531259b0184965d20f01094b2602580c706964b1e0b38106a58b1bac37252c38cb61a02960c6e70e0a1b8a95fc4f700e14af6388878ea577194433c52b9815600a402f52b78c1e062a95ac3c9030d4ace084811101960d3a958c599234d4abe22084a8a55b07f404287c5100d4aae8ef849aa55300a40d39210a54f0d7c93152a58fbe1f1a951c6e70dc94a8690e929fa45215fa94ec4e9243a46d68fd81fc85bf0b7c8da529b8fe60622918c7bb0fbe1fa49188060a5330c4c1e552978a62021294ac6370b853bfe77f86931e0d1eae08c91350f554a4e0e7855301294a4633f878ea51f009424c528d8e821e3a945c78b0e354a263f287daa50f21f48e3528590aa1ca2941c5b301c54a0608c9215031149fe22384c2a4fb18dc3c7527b8436096a93cc7bb00c549de3a38741078949d63d78836a4e7155404b43a38ec21e6216fc819108e0e8a16dc2df0f160b6a938c0cd234d49be2c3871aa4db1bc43c7526b8af61c6a934c35f236a1fac93148a5914a23da92ec551012d48de223849aa4671bb4170523181c617cc08c5227a44e1efa3e5c0830f96489e41a82fea3cb07240e5878ea3bf1134225873e85b30b6492e51d380be470c93151c58ada16028dbc843106d455632e8026a27b04fc9314389906a0c0a1c0c3810e6e0e22489d1e50955215e42b882c874b1ddc1d2406780a6019a488c07323bd243e03991d2921b015c8db47a780b21e9a14fc077053d241605b923691fb15ac2c248fb85d6471247cc2f52465000605e800091eb18ec8aa48ef8c724552476d0fb17f123ae039923091cb13a489e406380a6018a02fc05300bd0196029806480c3014c030418780ea061a130c05704c1021e0398086854301dc150418980ea06220c5c075031512b602c84ac89570164255408380e6020a289c0790a2512a602c84a88963016425844af80b212ba132c05704c909a602b826884cf015c133411d80aa047208cc0550231046e02a811a8a2301e4288408580e60212044c07301110a8e03b82a28a2b01e428a477b8e821dea46cc90511e9235648288d49193241446447ff92221ffa461c8fd11b1204647e88108fbf23f43ef487d921a489a3d2c90d0f492186486887c90ab218442a484190c22102415c86110551fc643087f0916f230c45b48a59186229244ec8c311392226461888890f7230c43d48039186200a46fc8ef11c9235e47788d6910f23bc443487991de21e2465c8ef11951ebe48987ae91bb244c46f48d19226234242fc85f11b9230642f88c0915b217c456489390be224a435c85f10d522fe45f88ec91b722fc46d4849917e212245ec8eb117922ae47588aa908f23ac423480b91d6202a3d4c90f0f5121964878864901f243c407472991f61ca247bc8f90e5123c647b87288f5f23c439440198f5e00623d5c7ab00311ea63d480188f4b1e9400c52118166014c908526780a602d40a5802b034a4842932c409056946d602b91b4a4c7031408bc055022d46561f191948f031d043c0515180964542341c7430d050d4e3a3835286ab1d1c1aa45c38e8a170a340c7430d011a263a186888d0b1d0c34246878e861a1a2e4c7450b9117163a285c48b831d142e045c78e8a171a1a8c74706a10d5e3a38356869f1d1c1a752618eb24602899c7472265497e22784baa4bb0b5c3c7525b82b2)) (q (ReplayFast.packedGroup 6 0x6ac0568084a9cb00c40d480e2a9c71f7c3fb54e18a5e02127e0c031015a3f02a6fc68129bb1ce42e354db86ca4862a6cc2bf010d1eb63d68582a9af083413054d5853243faa69c89f10820ceaa68c4d509c238eaa67d4cf21b213b486d54cf89c6139487554cd899a136426b90e0a997135c26984d921e55326119833b298f4fec33d54c58f2e1c528f1c2ef23c5530e3849302a98302cc01491d2901f203c41754bf9c92132472154bd8de61e3aa5dccc109aa32eaa5cc3eb05c952de41c93f6a96b52d427484eb21d552d687384ed21d13da62698f68a9671de4a58c7af11fd1ece3d98778a95f196434154ad8e721ccc2f6510d8e8e4432a55c2f524691ac641c833a8d5b1ac439986aca95318dc9b154a78df244fa952c02923a13e7e7cf813f202d3f060d592a49d373a6c7e081a91d613a6e0d581a51d35176639387210bb14ffe3a193fe9e2f04fc78b54a58a361b7aa51c36505ea476a6f4c6f901221592288c4450a21371e6d88dc91b5a069c6e34db19b6236cc0d48de89b6306ac0d28db0a94308cc33d52a5810a4a940715307802e001c983549f8f2e0e2aa4ec02f00c2526e237949990ca1ee2a4bc6510ce94c2e9858084a92b1bdc3c7549381be16eaa48c13f205d523e93a8334a91b4df49cc43c38786449aa45cdd5029237daa44c1411b891fae09b8ddc82a305440ab813f02963c520a8c1511e5e05147884151827205447ba411d84d21fac08e54878e1e0a3aa42c839066d44361f8910ca90710241f08438a90318d43c7547f81be481441f889d20b551f69ef9204a8f71bdc12a937b069d51e632c86aea8ef1ef443984d30952002403046dd8db61b7435447a78f4e098aa3ac7390e7a089aa39c2b5055e0c84a38c3e507b151be22084c9095151b6106927985ee098a440c0ab0ae21844221852f0a2249e4440546b821a041ca34c6390b81519e93c888ea8cb00f40385463803e009488085c4a8c325fc4b7839d12d9517e2a3920b8892147a411c0c3035206223fdc7630f351fe61e482bb0ff2061c002801324151fe63fd87f910461f2414f80070105517620d8302a8b7024c04b945987ce4432201c2f90805482e173920a8faf01543eb5457818204ec97a545588ae1cfaa29c2cd28a308741575281818a069409b92808daf1cfc36b84570a41513e46f86c8a89b237c45a544b91ba20da9cdc3e12735287628386c88cdf20dc42087af121619bc3bc49e3943a278c4bd80df14bd278e06d80e113c528764cd8a1d01ba2c8a4d4c9a90d6a269a8bfc317030a45faa24c6530cae3132a0cc0812831511e1f0878ea88b1c1ca21c75f0f3151062cc87690e7d50fe261850087671d741d9877ca87b1194a1dc6530ce950e63b485eaa7c71c7c39093e2a86f0eac9ce54358ec610343ce54338b42189c9c485f0a863118c35d8674a85f11949ba542d8f161e240eb81d5008a025a8acd15924a950ae32c8680a8532224466537f8d061a04027937ea84f1da42f35377907623249bb8336a70b194c9c286c8a84b0c7c0788354a847194ca10c8c511ba1b22a0fc3f30df20244170541d88f2122c013541b877201bc0bd5419836620042dc524580364912a0bc049013550567069063099a4192a09c6530cee4df69be88cea823116c2e251c1a382018aa07c06f052150368438ef105764272a05c3f723531d7c8d44fad87ee1e6a743c3e9069d3a0e7d68e870a563a0a7d6c52d0a5e3eb2a04c4452391501e234940591ee500e44e85b4a803227447b53ff8dde1e3a78fcf2f1e3e069c73253fd8cee4fee465883ca7f30c4406d8336a7ef0c4419b53f58e0222fc3eb51f7a62647da9f9cf27034e39729f8c6530ced4fbe28586c8a7db1bec9f5c65327d30a6436551918a16184a844c7552321416e2c685f70b6d3e5614c850b21123e541b2905aa11b11a414c850b21194f9e329829927cb142c36753e38b6e4f8619b93df9082227a9eec63f0f394f6e14c83cf0d964f5646f8850a613232c33a4fd3853206147e94ead8ade4c2274bcead1d2d3ef629785b89d5b4f5479881a91d593a5e74b8fbca6c31d1c9b053d98052018490788eaa7af0fb410384369e431e3421e4e979e4206ac74b53d5834a069c73353d383523ada9e8c75b0ef94f3e2d086470c5d4f363b0879ca42f485c8e18116a797012404b42238446089439f53c98e7e08941ee4515812e0fcc04a44b18ade111425891d90a291e9602b820d0f4921c60628870a78f1484293863302214f1603c857110f94f0e17a91eaa7830b3404b53bf85924ef610b82aca7773bc40188f58a773010403845e38b46178c229873ea76f16849a553198b324c629dac6530cf14ece87e828aa76314b42958e68a75f226447152ffa5fe12a21b9ce71028e395a1b5c36b0e420dca905c2bb24154eb6025810ca417020c592920aa7571a9c13853a98dde1a02941c03925054e9e37586e08fbb138c2d987dd00c14e9606080c51cb11f763ee80e2a7471ea43dc487180aa21c290ac187242a04629d0c04f004d208617382fd1042482a9cfc5770d1e12aa8edd1db02354e7618c83f106a14e6e202832107ad4e663288676a72f234446251f38ca247ca9cac0f506a14e4e07e83b706a104462d086288217044400d810aa7231ce4340538f8b36469a9c6c59b0b814e2e373878e87830f043be5389889e) (q (ReplayFast.packedGroup 6 0xb2e10b86868223559416785070c660444314858b0e5e1cd4149878f0f3a1e6416583f70df61b3447188e91132215494c8ba7146203842db90050be62e6a167c5070c660444314872f0e6a1ce4ab282ceaabf11948b242cf852651143c7879d0f320b2c16783f70df6557c343845b090655a45949165162155a644d889511be212c36887250cae0f2c57b555f85261b3447188c911322cccaaf900516214b76a2095650c6618a40888b370e721cd4397858b25b9559e1c6877ca5bb18cc149878f0f3a1e6416783f70e0e1a0c63d8bb5192e324c18987510ca24b72ab2c6332ac718a4397933eaaa70e3c9fb54e7809e1592a72c39327ed536624882570d0d51b641d8336a8bb236447154418c6651740f3946d29b25334283829303020794a7d81e72aa6539c319879f0f3a1bec395875f0ec253943c782cb0e3614ec2c394412ac3319caaac7a317b15106aaa86cd11c623a4464889910aa5574a20955f88ca50f48b286b718f1557661787a31785556e35c8c90aab3326caabc7a317ed555653a8c93185a31ec07084650be63d7aaa9caf516662cdc32986cf11d221541e7830f062e2bb43b1838aa3b701548ed555181be03844bc554d90aa0f3aaa5c4652769551e8b9833aaa73534c2dd54e586165392a7dc21d0569539e0f394ce9e633cb420d8f30a9cb0fac9e954d9803a0ad2a36c7430f1e0b3ca3654cf8eae1e72a66c0c9021d51de251902ea8db1e743998682a8bb18cc1f283d5278551069928bb0a86f1d0c3c753d383ba10e29e1c78f276f1cac3ce47f985d61fe2440c02d11014a7605b929c80cf02dc0334911815e2442072c03901c94b560ab92d4a72b02dca3b539385d651729aac0572785496e059925a8c8b15ac32251cd81724732986c2f12619483617a920c90370ba440d534b8e7654e297fc74d27a54b3e06194e4a52f00cca6c5293a99a533a937c745288148560589296a2db031490a50058de249ba7e8c0b1259d0a7e178829e91fb02ec47e48fb817223ea4abc63112ad3d161f893949e1300c4a734de98c7637a2779c3e927253b8631a93b691d702ac4754edb87c2455a74ec31b25fd252e3749354925b03d4a1b4925808a4a4a36cc6d922d90276373809c8807011c12d409d813a249420149238e6a1e7236ac025055d100e03980790de601dc76c892d124601cc03b80791db21bcca2894fb00ea3a7436a8f091e0e1a44a3682b103ca079c40c83c71d0a3bcc42d83650805248e8ad8ebe8dab1bbc379807500e601e474e80771db21e2c38686d507aa077449149278a4614842cd84490b8d249604e807700e601d43c4892d124e14a44a586f3124a386474981910a45250e77189429c33148c290802508aa4d2c1594925813a24b44a589270a5201cc03b8e19124a1c2c7708edf0a42113c76b868f2886258a492c92d124e14a4aa5809d125a1bcc493852900e601dc76d80751d261bbc49687890a461484312802500461124227825b1daa3b5c75d84c7124a13fc0378edf020e19cc73085c713c524964a982331249386649686f3124e14a415780250a411e9e34b87a6813b24b4aa686f3124e14a404b8045007a02640d1809d000601d403c80772a8e3f4470c8f45036e40140a591b500bd553e40581fcaa9b24b449385290de6025caa5c01f0a4155160cb86290e7a0f72771c07500ee4c924a5d54512963b8aaa4c047012d3b8e03a807900ee07a47e8494b925a1bccaa295492a95248e03c80731de63b8c75984390842252c491554b80ea01cc03c81e91d39552649395478a52025c00e82aeaa8b24b449386f30a5201d403980770a42148c012801f0c460abc04b8e92929708cc4a555438e6e0f5aaa0c2330589255e0cb9520924f1bbc49386f112a9249e37886f300e601dc49386e70466255c1628825264554fe19083829273037c82d492d8dce24e437789372646239c444807900e61bc449685370de6247c03b88e9105654fc33982c4aa7f1bbc49b86e712724c8c47188c90ca61bc4496867511ce22dc3c4807500f2116c234892f0b82162c2cd8619126154f620687faaa770fdc3fd52ff87c60f5a072c5b301c91f4e3e9800300224bfaa9cc3d907be0f948b65537893652a424c55358cb61ba43415533827e52aaa98c73d070d54be8e18060a5e7052c01592f2aa5b0c6c1f183d8aa571104256530785720c023d3d3070f4d54a63b085a10c8e179aa93c647022153e6025810ea96b11a49da53d38bea16342ee497192ea25c42ff897e9f8b53e49e98fc4a28f52d48a34afbaa4e2bec1cf89b2aa4f0e741d0899091cb52d472788e51ca5532e5898c1301c2293aa5ad4cb296954963498265103244d408d41fb828203140d380ad03f5548e10682f504c154862cd8628aa3f1cfc8ef951d8cca009aa8dc4470975546636d93c6aa2f1d842f354e982ae53a2a8ac03b09ba19cc23741fb883a07ec97a547b87de51eaa89c6eb0cce146436f551197b217d45fc550f842a09c2a86c2cd0092024aa85c88f0afd54262fb85fd18cd49e634b9278aa0f18ec0ed55058c6e171aa81c1b7012954062c785b4a9ff08a433d4815902a0982a7ec7030d5953ee03980791d954a063089280a9f306ac0d28e9ea9ef1ce42e154f5a57a0a3aa79c5d7023153c629d911929df4de424b54ed84fe1a0aa75c4e51b1553a6059805ea9cf) (ReplayFast.packedGroup 6 0x28ae186900494475144a9f4a19a7c224e2507c7730ced281e35d943c8daf0af498d45358b0e1c4a1e9c3d30a0e5114ad886d7152257445038535141a298c5308a271476297c50c82330cae289441e88cb11be19dc36486b50df62994505c7570f3114d61e986d72ba2281cad885071416283c5638c3b16de31ac5ef82330102289441e8829110e0b1c9358534941f1b5cad88507141e2f6c5518bc9169a08cc0408311144620f419a838d0726449c5f04a0fab62141c3d18c61141e2b041198081144620f45b58a2586220e3c19a4a238ca6221c46f95630a69284e188838f04660cd2507c653156e2d945528c3c941757445908a0787a62a4436b95b1288a2a2c5508a0714aa285453f8a2b14f6291423482330ca20c441c7937d0cf1281e54886d72b62141c5118a071482291c5048a390ca61d5c1198799296a1beca104a078a0e56c436b8a91288a288cacf8a250ca6282c23495ef140e08cca5a88c511ba1b2437d87990e921d5c3b08a2d14da0c442c688f0940f284c5038753062223c4a94858d141d28965488a709417194c5058a2514ae2a961198311071e1d5c5a9833494471e8c5208a091472576c5114aa194362a4631a8e192a892a2e36b944507a6141c5458a9115422f445558bfd180211a411980810ca214dca1486789543141cad880e1192631242348ad9010214dc4428b831076554a548c3d31516038436b95b12b3e141c58d8b3b15222a8423495ef107a226c2dc87270b1a54a419c823315492a863298bd316962a843ab831104661e6419c86fb289e20f2548d5b12b3e141caf684692bde20f444d85b90e4e1634a94833706720e3c1198a90abdf194c44388df0a66558eab186c8abdb194c2838ab90466312c3a087570a421e6422a84570df61cfc364830f11c620ec19c4b3b8a0e0f4cad886d715162c6ca2295ed17fe2fec3ab86570f321bec36488e310762ceaaf6c507288a56c436b83d315162c6cae295e7882a533a5a9d5e710792cee0708b3b17fe2d4c9fb95eb871a449a59dd553231e2e2258dd4452b852a2ea2285072bd62a2a36bc3e10dad2a2e58d8a8b16762cfc23480810ca214dc44288c90cea1ad48c78b42abd7141c5998653163211a454380810a6e220c46e86c90df657a620a879eabcf237caf2c7990df61b22af1c537285250eaaf0c57b0df61c5aaefc047013557761868716abb708cc188839326fa52d2aecc31107260cd2aa2c63507ce5512a2ac45528a9575ea5786ad04e61c62aeacb89071e2ffaae9c5f518ed5746ae68520a4d70bec93555cf87c20c8420283d8ab9b115c2248680ab97011c04a55b7862256da1e9c3e507a61054ad355c994ee46de3d18a3e86db0db48db93f6ab8f4fec19c55c581c232645c286570ea60c441c793f7107a20dc46f87af0d92163437d912f0f31570e07087a316a22fd4188874f29ca195c41e883711be1ebc364858d0df60e8c5f255c1919a233c420889d2b7356e419c55bf86120b72addc30904960b72adcc7270b71558e37d857b0e254dde44e85ba87a704441f2937707a60f9436b9560a6ef04441f283d326ed4f0e22b866aa6ef0f949bb86d72ab14dde9bb81112786558c1f285070dae0a4cac795b121fa56ec53b80e12b7e32645c2865706220e3cadc86ceab7f300c5ac865706221b3c471883b27ee0ce41c6822906120a22addc7a317ea28fc5a8865701c25394a2586cea6ef0a4c088956307ca141ca2295b10dae5564ac793772b7656f60708a76ab772fe45c28c9506220e3c98d95b9a8960cda9bbc7a32b1e2fcc51f8b5117ea2f3498d846901c20e4c35a937711c556de1148334ab6b0a44ad9d2fb05c94f0e32c8681251b112429046d788124f0c3ce861f0c3b1cdc76d43d38e821d5ca67928d0f320f4c30e86d6ab63104cad7c7630f3956b6184871aab5711a48b155a98eca1aa2acfc44f0a41558e31a81972ac50446088841507ca0f5c398933f0a92567aad3d5430f3956962fa8a68ab470c8420883d6ab4317d463d559f86120b82998c3eb2661567631b853b0b8216742cd8526ab37077c2f455998ec21cfa5a3d205066e0c445a3559783ee27daac2c3eb2b095656614860513ed564622485c0aaf30eb41c0556991c62324a1d43d58bf231ea088c11107a91b3631d86cc87ab0f54abc5189a3120f3a1ead59107aa55a4ab0559187aa564414985072ad25114ac987490ec21d8caca87a316a22f945fb8bf50622163432b82ceab2b326c6458c99170a163c32b8311059d564e20a879cab2355a4ac7cb392b1b1e8c581558b8046007c0865589873a0e4c5a9558781b20cdaac2c30705c9560e2d18026ab03115c293557f913a2332abec2b52af7089410b8682aaf30ad40128526aaef120ca15557588b61a02ab9c1e5070955c64808839112e0cdc39385b6a75f4ebc2db556f84961a22ab6c411070955ae14782c9051955a63a0852708aa115cab451478b4a1cfa472d14711c9461e2c79317230e16d2ab4c7570e7e0f4c3ce46cd882a4f0a1eac3e506160f54366853d2acb0c2c38d46cda27e101c398947087ab0f549e941118d9a0442a20c4b72a511b360c886330d994b769929113a32e47f2366d1130c510446a2081110c6618a439a95650a0e0a4c3ce879907ee1bec6328b210d9a23a442a929917410446a20811125b90b3e46c88e30d9d)))) (q (q (ReplayFast.packedGroup 6 0x1e8cb2a8c6518722f64204967d23522dac6318b6d0622195c62e85912d0e315ab2cca3b0d020604327917d2209594e25b8502ac8f4f7430a55a98dde52ba9ebc6ef0d112426b0a965512125984590958f16322c445978b3708c2163c2859652a6cb1d84b114aa38c26591c30c49f3831e58a2484caa32c2a58fcb2a8909170a312c61796651916326c18884610a1627cca8096352cd642949eb86ef0ea6326432c9364a14b102485253d7970a0c4464d8adb18965954b1686ef14f6193c32b8c9926cb579ca578707009e56a49b284472cb129ee3d788d9106e220c47183350a6e0af436749f39896142c44a91850c2618fca228a7b193124263d1890918462dec5f685ff06221d3c1c984092352321c35c8779120220e419b80df13e642961de93d692131e8cb2a858f214a5a24188874f07262424b1a85ff0ec25a145e149098b1e1e8c484850b2cd2116c2308bc318ba579c32b8c2aacd30f9ca8091871136227c0c08887108259a429b8337066a01ec06c822903b21e243414909aab230b420484612352540464b889d0d7224243bc56898b1e597c5c18b5d16a2142c23096538b6a461c44a8181230a187431f8612a14b31246048bcd16ce17fc20483110e9e0e4c8d48c470d72195ca594c5d8a162364459965295475854b1f96551872319c5b58c1118ba31943d183110e9e0e4c2858bd908122a8c8d48c630d72195c85289010ef258d4b43c7612d0b1934b1150a5958220e447083350d9e0ae418690a4aca7594c882568381be274ab40cc4b2cca322c8828c9aacff025c0ec567d831e573ab3dc01d004a125ab3cc043051559deb34915d0d0559d612886889dc3191c770567388fa1a1a5a6c39d169959aeb3589fcace317fcb37c603139559b6581839715d92db63a7874b16d959ae3008c2eacd31cec32f95fcaccf0f9c1ec83272c855996645858f18cd598e2dc8c66acc32ce458885ff1641597e5b585ff16b92636b19898d131e0e5c4d04ae9964e2bfc1cb8ae8acbb5864b16565bac760f5ab1ad65d2c6a596ab2ecc5718ce17e460856358bea17fc60c5633ac6258d4b19565b985e17cc63e56598dde1d0ca5787650436590ab2bc24f06a959561f3863927fd594e30996478302591ab28c9990bfa2ca2b27c43704fe10e2b26cb2f1632441459b564b83c20752b24d63b07b1591e31f861cac8b1664acc564387ce58ec01381932bf95906b2085fd0c0a3062b20c9cb0bf227a2b1fc3e72c7b063caf9563b864e0ca401356398e9e1d345a7461d8c3a588ab1ac39d2c6958de2048436ac6b0e3c1cd89aaac672d641c889c4ac630e4c1cf839d134558be2938562ac5b2e141c78bf8ac5716445b95629881245e2b13c74d0e9e2dcab12c3d70db21cfab11c4090f395886246928cac3f0e4c1cf89a4ac2318e4b084e1981ee3862b0ec76704de196435555878b161c9cac385c6ac3706048824a3b8d0228ec344561987260e745a8561789761abaabbc6f52aed58563a186f528b1584e0c08618944710149cd8769075a288aaf9c32108260f62ad1c2932b45564640984fe822357cc29195f32b220442b08c0f70b91583e37d8714ac1b1bcc99f560ba7f64e62ac8c6370a4e1154ac85609822a39e29c6c631271929561198a54ac0f12342e04a3994722fe2b02c6571939580e2ce8526ac031d9c332873eabff51441eb55fd855e0f724d3c393073e269aafdc7450de218dca2355f980de13faafbc4e709c2135486b55f58bf231daaf9c1110b3618c40ce8628abe30c441c88334ab9b20ec46483392b9a19e28bac31101b60e448ba81b0a21344243bc55ef8c62166c2e093790892013424c55ed8dde08a434455e98cbe090434155e78dde50aaaedc45b0b8157461c78a9494ab29549da55cd88b603642e3551f8ece547aae2c6310b36570e02793298096171a5b2c7a317bd1b5637795cc8223579c36a811085970b2c1574aa38dde573429246cd8b222af21e9c6f32651044636683d316ca570c5f08aa10d9a56c4a2283d30a46044455155c38d9a1e8c633556386420f7aa27c30905c92d965b286cdabce1b32a10c311291d1b3636695590dab0f4c36a81110a45500e2c793aea6fb4df4a1d53e18b1a4ebe232943d26fb500c466537788d22b1a5b7c58f154b163463a4aa18dde2dba366d5e707a6453436687610a4e11542f346cda6fa0f4c9bb81110daa56c4a2285072bd21bec36693af14ee0384ae28aa1154a300a9d7d5c3236d1b3637883e70d994df69bb83d30222563c36ac3e10812569c36a852682231bc4088537787a6148a9bac7a30bea2f929a3cc9524d71e8c5f946d7910e237ca5a86d70a6d386610381da98d7037c2db42cb8cbe0b2a61dc04f09352f462349374979301bc2814b6fab9a149a354c72b0e5a1aa2551c7a315462f6c5ee8b4d04661ad4188839329192d9659387a315fd2d4e2eb8e7287a70f4c3c4892296770a4c98d4b1ba7c216ea43ac8db10e92b1e07095c127692ade9bb88cc95570c341de843c87a70f4c3198923833a10544918628954b0c4407086570ea61b24471883b11b253942c68bea95432d645aa8b4f0cae16342fa8aa094f7195c53d4aa1a75e1b22548c65715170c4453dc7530f5d298e344868309224d1a530c3110669297e186843494ab4fec19d4a418bfe293251dc73b22b928e65c28a1315b5) (q (ReplayFast.packedGroup 6 0x463cb2e8aa717da516411996852842142c8cc8523078a42fa826c8e70636463cb34958e92af28e436b83e7032e58a482689572b454136473831b07ce065cb14963c947359a48c7963f1916239c18d8b3915b608cc36b863906420c9c398873d037258b451c9511107a51648cc88cb1896148c1e293b50a16413422d932904b558fe8c788e706362ce456d86d707ce065cb148956ab8f08ccae393b4ac371b24a8ed44d0c2d2a8e2318c4a92af239c39e8639061e08cc190918f07ce065c3168aa301ee58cc4ab4aa38c72171c0ec8547124d255e31c96cd0669239eb0d918f2ab21b5c4ab88e70c721d148c783e70ca654743d18aa717da516411996850a1650842cc87612c7e4f24b2e8aa2a8431e8c5f6963f17ca1644a10551d8ca61b5c4ab88e70c721d148c783e715b608cc64594591896142ca8885990ec258fc9e4962d1547060455155119916194c63e963f0b225442925c7650e7e4576331951c9dc31bc4240924a8cdf1d3c33748e7a31e239cb0d955891cf1b5c31c87451dc2463c1f386532db21dc48ae958f08123b6ca2c83d70302065c58c8293165e142c36788e311ce232445b86752d865932b6cc6d70e8a3b848c783e722ba563c2048edb28b20f5c8d4819716320a4c59a8b2f0a164c6c35a874b11c6240c3bc838d14bd45761f3810306aa063c8ae56b388f6171a770d18f1dc22ce2b51c89310195a561d68a5e9547598c45988e31546185a53dc63f14f5598e464883b06760cd406c87252d46171ab1ed18f2b1d586e0c78eda92af065c1f383d90e8a166c4ab879527913b8636b83e702060d5431c824d047e3a7688085c2967708fc126802693e712dc27d46d78dae2cec1f389f3037249aa59dc6d70372463c64a46d787ce27cc36b4a23a3764e6236bc6d72b463a7451186d716763b848c783e72ab21e8cac7865317da08cc2c7963d28432d44b2e874f2841568e3d18aa69d3b288c36b8b3b1dc23a72903d2070afd3a7618d8747231e0f9caac87a30ca651645f696852d66163c23487712d1e19d406c88c506aa4614b0d915c94470f9c4f988b5a31e558236bcb3b1dc21d848c783e71936319c56d8c8b2cca1b5c45a96292c463a740c0863f1672288c30a8233170a22cc188883b066a0e34b6b48b5a31e326c32983e72cc62ce43cd879d0df618fc8bc81810c2a22cc45a883b11be28e4ad186caacc71d1ca9681810f36516437d96952d091b5e8c78c9b0ca62cec77096650812104c5c286d7167228e418888370f5e1d4cb128c988daf10248c78c9b0ca6319c59d8ee119162b6c1f3874728b25a1428584692cc6060498b88b3116a232436b56638636599464d83dd22ba0a4c1aa86cf01b2238c44c9662adaf078c21b557f88d252d4abf9500ac4b07bca225569aad25a8274ec31b0e8e58a4204962303021e6c74e863f0df65894149858b2d42513430a466f86220e4c3d794050cde23fc19a86730ef15b46119948f86220e4ca4756b78df61b2a59dd669231e2cecaac95612b1e194cb1f965d2d6e1e8cb138aa717ca2d44119858d28415ade63e858d2a232e14b5b8a389677463c1f3874706365b44aac94592d0a5584a8887a3191631f459d85f713fa0ee47a2551197ee2f94a8896b2adab180c2fa89e8ad53231c44b93f12d5216daa2cc6f128b15b4e1cb839513cd5b460cb84152a595b3e283931aad9b20f446595db27695b2e9ef85b8ad935a249da56c7abda20dab62c755062223dab61c58b2bb55b069fd93b4ad7f11a42328c08ad7b55fc9da47b58f6a2312b5dd4010b715a562859694abff0c84aff953ead7308cc18885910eaa49d451256b78eaa5ad61889274ad672fb459d8bccaa0f0234a8356b188ca5012b57c3110722037c19b55cd8b165732b56c3110eaa2362b55c18103a95aa606c822906a95a9e31c9272ad4b116c2b156a388b619e2b50c6530d954f269e495fcad3f20ac467569dab0e23cab4dc23328255a66329865717f55a5ea2a8526ad2b4c5cb49d44d0d915a4601285aaad1f16e4abf943aad1b1adc9cc45338a1614cab45c23314c1461e1dd91269677142c2349501230e226c0c088df16760f72b44d1851189595e38d828109fd595697184c2a6fb11a4a80957f0cf506fe234937c83730f9c8c781b906364ffcb2a81bf2cad5a1662596818f462f32b3fc1d503ae59f6022810cacef1d44b33c58d2809596625190eaacab1bbcb3b564381a604cab0cc5a32b3158568de886eabdb461430a546d81fe09641aa5165acfe429602481d896db50743404a1981be28620dcc1b90c6a0f9c9ff490988c245920dcc9090372563a551c63f2bc929ee37d879894770e644cc49099212322c1f387a313e62fb2484d615121229ec51d41b9881224240dc848b08f2063cb334a3bac7e59546338c4b2cca326c5c2850b062228ec8528aa313fa22cc1c880df28d928ee5c283112caa0f9cb1686ef147606040c99681116620ec19a82292bda1a0c32f941c94771bbcb3b8a3b064e0ca4a0e4a7bacd258643ba876d12123174b1f961516da163c3d183e716a22a9c5e686ef0622142cb2c845b091611e453d96430482193c341561998ba58fcb0a8b6d2cd258620dcc40907ce1bbc9ff8a3b0d1206e4b27566987ce27cab0cc58f0f460f9c5a89619179a1bbc188874f0a16596422d966898bb0f9c4f9955896db) (ReplayFast.packedGroup 6 0x7c28f4f13829604fc78957c58dda196c1258682af87196c37057c18e0a1c52bdfc7050dc154863189520af7b08a41454f89827e3e22bddc3f727b91a6e12f869a922715dc1068912af731b6c29057b7ac1a06e28b5c63922d55ed624393a8a5db0c4c3d747a5805a1e9497657b3861e1eba9d1d3a300c55ec646388e127325ebeb50822905260b72bd6c70512955eae379830b0e295ea604a82e4af4f1cec1c5532d8dda4cb2bd2c6ef2857121ca1553958ad24e5240dc35f10355e8e09b973aaf431b9c82456fd81225bf2b87c3f12e1d5a7e1f4969ea66b18e499a4ee18c6e3b82bcfc6ef2ce951b61f8946ca9b31be4a6c575b8dee55ba9adc6f526b54a5e0579296832b18d40ca573f8dee5d6aa92c3e32e7d48c609e9230a9471754a9251d580ae528a2afc05523a915762af87890ab94e4e1ad9522a4f320d49c949138d2e244c93c579d89be00bc030487180ea21c2bcdc04123355e66184824705215e5e33184baaf2b07dc4005793807e01c2bc8c8c70cf55e3e1f78247069d5896b1291a8af1b1a04af4941caf170384902578987de1e3abc3c04d092d5e168d0917324095e0e0f0879c9003163c06e85b710024682bc0c40f2eff5b5c3ce563787c258da5abc7a316ad5df6370910b0d655cce9498e412e66394a097c12f097a17b2bbdc6b9073e0e845835779870a09d41c5577782420e1a9b5c129269a1cf49b557758e6a1cdc06b44918dde1244b3a509185324242bb9c76704de585ab83c65d08fe1a02850d7072142109c81347f9815e1fe2bb8d65d2cd95dbeb30970b071e597ab60c6890d06197424b5633ad8258cc4c64b4d969a2ba2bb6c14b026e376abb5c6ef092659d2bb4c38104e61a0cbb3c73b0e660e12bb2c26b044d5d8e3fa87b8aec31a9439f575f8ece1ababaec12702f9597eb2f8b84aeb7197c1218682aeb31c0c15a575787e65d56377863b286d5d4e026810caea3197c8204193804e064cb24574f8246035aba6c2b505c54ad612c92b485830a64160574ba0a23bc415e90868fd705446fb87eb1ba15d26a2586caae8f03dc9bc51479082242c3bc508188fe16742e350498e061b82823c765228d40fe88597469d7f3afc82382bb207d41063778682a07341fc81c82bf1da53bbe842909b05763bba76ec1ef07b13b0676090811dca0af48244ec19d820ae415f8edc9d833b0415d9040ae8f1ab4b77925e832b0654b7a57458daa1482ba1c2990795413e8278eef057e426a90ac03524295d0610b82b2ae7f0c6c1a856bd98ea5af4641573d8892009ab97cb9b0bfe2e8278bd72f1e6e3c5c6e9573b81820462b97d62b1bca052c7bf562b826e04e46ff5267a05a39048518f5f24ce3fb2986d62b16f52d0e5a18a8c85431b1c150445588aa147a1c1c38703d60e0a22cc73d0e76116295ac3f12e5d484e06192b524264c3290cd0351ca6429c7d9921920f95ce62f49634ae6f07b406b57358dca085cb9557338996391ab98c6350b520654b6e4aa5934e2a9462f572fa22a5c940768350ae5b426c82782b921092d0e57c82991685389e26884eb1c4d5cae15686e4ae531a0c39d865d0cbe0d54b93c0ed004d5c9618e831f004d5c861919720a4bb012492e572383da05f254bcfe32e12421454b90aaadf71684b7d5721864a009ab8fc5890e3559beb378c10ae3b056494e566bacd6319ab8dd42506aa0c7401357199202225c2da95010b1a31cab79c10306ad5bb6b7696f2ae2f0634073820103a15c563b485a5064a1cfab89c6392202009c07785c2a3471da48d1571182520e02b87c0f506ad5c3639e8382ae172fe45ec85ff17855c26855909b0842407ab83c41b083a40423e9c0590fa55c160268497021a0c648ef56d3ada62dc2258c61109615c0e3cb81ed07015c0606580cd0e7d5bfe376878eadfb18ec97c56fb8c6a189ab7cc31306222d12b7bc0d10bd95bd62d48628ade75bcc5f056edadda17d4b768603137127964f285f50c0627bab76cbd50bfa26dab75d6ed2dd618042fb8c20ade72fac2fb89c4969b2d343b5839315d12af6037817693bf17fc30289de930f2af42fa8603130d2af655e85fd1309279662c85fd13c9315662a85ff0bea305a62acc550bf2303ab78c53f0f1d5bbe3b286aaaddb316c4f385fb18295bae4e985f313e15ba65648acf0bee262aa63d4c706695b9e08a8a94adcb17b40f685e6adc72d5c4e1811517d15b8622d943aa863194ca184ae583ca07524c6c76b131a0e841cc8ae4adb70a4cb6d56df8e6a1702b6ec5210c595b6e28386cea42f030490b445988b258eab6cc447097d5b06b1996c0ad9b194c36456c3851e4ee414456c1931a2c241ca8af2ad7b142c62056b592021de2b4fc3b5268559a6329866eac9b0c44b4d563f80de05fab16cb3b069d2f8e2c7858d17c54136234904caa235af4a80544d86225012163d69f058d50861f38415031e0f62826c465181531761199328947311a451c4aef8eaa5ad45094a3988ca301a366c58f0d99269e2c7859118b5266e31c85c28daf27dc2fe8c7683731b5c0dc918f192a59a49354957a89a4412473c9a715de0e644cd46d7a31e31744738329064e0c3c39e86d70c7228e44ab85c30b82036407b810108b64134ae38989004e181423b8ab292af59a44ab5329ad820cd24abca390f4641344ab86d70ca6239c190831b0e62))) (q (ReplayFast.packedGroup 6 0x67c28f58c1812a0b8a121c65f04864d6ac5fc3ef048e0b72c5ec647074562e6234943aa41f3314c5c8da291d7483c47558adb15a2c9ac5dc7830e3562e62698d9ab163077c0bd58ad88d22c72109c20d04260cd2a14c539285219ea9bad37518f962463928334b0ff21b44534d73b16261fc6b998ad01be62444f458b78e5662d60f5879cb16758944fc58b19ae661fcc5680df0c9a27a2c57d23f2fa562b63a0874716721d1c3018998b0ff1d146b98c5713c2053cc3f988d1a6962ae1849004b15346ec33a58a79822038452658a58aa21252c51d23f00c962864368862b13f1404281989d8aa24c3ac41c65115154c2e05897d30a5a4c2abcec7430e821d1c59e80e114f92d3605b979c95d32d345748b71071e2f82c3bc0e114a535cec3f98771ae561f653b80e118cd35ce3a287412c6a03643c3988d155634d4b85872b0e5e620c0938d730bd610840f78d88b0ef61fc09a84c500de331401580650f6e1f94c3b81df2e763442c3bc06f01b205dc093987d30ed626e3a387410e8a59843a18adb04663252c4cc5ff18c1620e0939883311a0a140bc5897808648dac4ac7430e8a48dac3fd87f31271934c48c72b0e5e17acc47c1eb30c16236395872f03c6077c2f5588b934208cc4ff58898c9a17aac43c60313f1621653280df1441620e395872f024e62062f581e302ed61fe3b8874118f961f6c2581e502ed61ee59680df13e161e650080df16815f2e01c97cab0ef1d143a38a691652038462b40bd8baa174c6cc40a9817a02a2b0dc50b2c3561d6189987385320f3ac38c3b514bd18760f181dd0c3941263309048a5cb1d141f992e4a6430fac2069320b0df102421a586da62261ae0f48626b0d30fdc1e54fad8df63eb2af2c6530a1650ec3da88c50c7e2374af2528f803a4a3ac33c045013561963d189bcb0c7092c37b8682ac0f18dcb0358618ec219343ce585f8dde1c4aa8fc289051601bc1e24edd83d23b725c9c75f0e121aaa59fd7212a3d2bde2d0845495132aa46008299172515663a191e50ab21bdc9e5480f95122bdc14c8b3e846f02d4173820f005a0ae417e880f046d61763c4878b03ad60eec1d921ab0b716648c6c769025217b2524c7450c621e3a505ca0b03de4632513c975144e29241d8963eb0b31e243c682e0b0af18e4bf75855807a025a963c59926c6170402692c6a69b16649a647b58b1e194c23486750a161ed2c29c04d0b8145ee8b1858d22f561262c89190af431984bd04f89b0923e240d48fbab0a31bd4344584f8c72171ac26c3a925a1612e3c3878503a961260d58f88ae1b06ac0d28e9082ab056c0aa8f30a9371084b7650f185ea099a872c9c513821ad49d489bea1c71cd4b86507b8db60aba3d3c5770f4d41e62ea97a29f4f00bc221852f29363e9a83ac2bd1f7f14bc55c4fa78156018a3ecc0bb0fb13e66207879c9e6718dc2e44d1388c619d2393c7270bb93336666907921c61a5c8784ccd999a41d4347907a999b1a4c34890e49997333468981ab199533360d481a519993ca679481a9034a3aba794ce9903563efa791cf231cd53c7678e8e5e9e4b39c479281a71e6d3c8e79981a71e453c7678e81a71e513e2675581a51d29387e01680609bbb387c6ee8143028238b26eece1f1bba056c6f24e1f82b2055c09f8fa69bb7376c0ac813f1f31376e70f8dda9c1338240ac8f889c3f050c70f4e099c12050c6eb584792ee25ac4be89730a163afac22c021020d610e0628118b0835c040834f6d87da075a7b1cf6d0bae3d8ac1fc2bb05ce0bf2c1ec223055960ee91182fcb0730ef40be583789e6546a963c0c7258d60d60148060aedb02044c55239803648e2a44c317079905360a694889e273c4cbb68dcea91307cc0a894890fd560ce027802708fe5ff2c18c37d06ee10ea403c7f5100d02a617680a89043083c15c8820b05f310408a8b68a473008c24c4117a472045ac16c13702823992c15c2e7060560a62a892fab04f103c21d47cd90d61f32c12c0bb03f9608e50f82cd044d452601f9148b0430ccc0a681ab12d9607e01f810ca62b113c261490da62a12ac008801712196076267857eb0371bbc9b457c38dd25f0ac0cc3eb2641605e35a869cb02b519414352098de64822c09c3eb30230ef452f580f8a364c42c06c167290b031c0994b4b81be5212573d80d16960e74573580d872e0e4c57e580b83d23f8ac04c0e127ed601e3189526b00b04a40be5227816a489c031580386220e4c50c5801840e0fb455546638cc65c848d157ff8ace1602bfec04f04b55fde1dc97f6aff75c9401380e906a15fe61f183548cc7198c25c86aeafef1bbc12795e9224a1a0c1a9844d009a03a401357f582064e72bf9c73d0e6e17aab74c9890c062b024c3c9872dd122ee32181890fea22eabf8c6370ac95fbe88085c0afdb1e342e157eb840a102c21d57e387d25f8abf4c5a50bd95f9e1f093d307b55f961d3919cafc70e9c96857af8ca6232c46f97af0ced5f86027973cadf7191cb7d57df8c223f2abeec6970d2242e2bedcb8b18060e3c5a0401990ee0062917c053245d5d8e01580c3034a02cc0c4976300c15f662959514afaf174cb9d57d58aea51babe9c56f088a12a2be8c4f325dd5f3e0618188a59b138c29792ccaf9b0ac415682250dbd1f7601587dcaf97110426497c98b6611b2be3c541012a) (q (ReplayFast.packedGroup 6 0xaf415c8e7e930339ec15d8f8492fb32cc2108cb692ef2f8452380e1161125d6b748ada92e7049c0bd47c38f8625cc50680df140925ce06d80dd15091f0e4c2896b01c22602229c1312871055e31a933c82831a9cc3084c308a64a8cc3086a70986009413884c10ec61e740f681e3028201bc1d8817c82ab1644a044141b0c21a9c261802504e21d8c3ce81e303d2055432581ed07660d642288453003e008c260927f02821f0c80280970a2a62fc16e827502ad1f0e3878309012e024c31d855a82af4ea438d9005087613dc04b809528d60a440d192e5027608a40ab89e5138607ee850970882af04ec21d81fb098a1f0c4da8157084e107484f8e1d1fae3d2c28597628f871f0c84c8e231fb63e7485480b5152d1f0e3e18f4929363d523e1c7c3242641fc9798e168f873f549798dea83f704ec21d81fb1e5e3eec8019213202907ee4da81571e62107c8058f77205240946fc80b5242d055e4df89bb136e5bb4872937c8283618435384c3004a09c43b1879d03c607a432581ed0766130493f84532752114400f8023028208a413a827304ee5de421d9005063251ac0e8813b0b8a055cb7689791d2e07ec1ba841b136a3aa4807852f20190dd67c48f2e83f710742108f891e91055e0e88f2512ea25f44b9897b2afe25da0a0d8610d4e130c01282710ec61e740f181e902aa07b41ac8451003e008c260927f130e050438d84f71d820a441ba83a925c651ac9238d3082831a9cc3084c3004a09c40f495630c96078c0f6876307660d64260927f08a64ea400f8023098a1bec387827906120c3413d855d070a0c3c18c89ad01b2041c0d1898303f6050401787c302ae05147be94671ef51f0e01787c3027e406ca33901c8f873e4c7408f8720ea3e8a0a0c1e903c607b44c989d9028238a43e18dea93b337f46f88db320ea37ca4c9cdd91bc6375c83a8dae83f7264c51a89d91bf638946de8de103f638d24eccf9f02ae05147bc4993a15e38f40ab902a930715740f481e303da13145138983132642bc82990cd1c7a40ac01692d4932728d474180c524c61f9c3fa81890a1655624c1c9db13b2264cae38982946b3f3c7e48ded1fd63a6401682bd31ed289e2ae81e903c607b42628a27146a1f0c7f08e951fa237aa51ac9b50a5614bc7858eb51dea107487249b593ba264c1ce89b48f871f0c7038e1720ea36ea3e1c1e303da00bca338eed1f4a1f0c80e4a27a5fa289c51a8e291f462a5e01791d2946b4bf451a8dfd1b7e378c0fd8e36946b00bc8e98fa925aa3dea513cdef1fbe3f9c7e1802f25a926b62ae81d1027625e474b8a27135a28d47948db1007201943db87e528ae3a0c79a8f6e946b275477c93b11eb927564ea8f650a5e39ba4eac5310a5639b24d6c9db289226b44ea98e11305289e7c48dd11ea63d3c7a8802f28cd261e35384c3004a09c4260927f130e1c3c13d8504930f0ecc1ac8451003e008c262871b05b613dc148837507524b8ca3587453096261c51a8d731996542451385f512fd28d66748f3b1991055635384c3004a09c4ab187630766130493f84532752114400f80230f061e243c586f30de21c34a169655012e10e41ba831904b60a4403781070b823d6c54b89872dda055474b8a33083a106c8008ea9057a3a92519cf8920723cec732415582aa5d2c81c8299146628d435a8a3682ab0554a304a979d822a5c79290a114113d6e4f28ec11e4a28524f2c9e519353be6011801f020e42bc77c90531eb6608481542a387920a8aa33c0b728ce5302c7dc13f023563e6012822120821272c7bc0b10a5a159c9038082a73f11049cf58f58baa046ac79c569099e1612923ccdf1a1a491c67a5895809e12729ecc0ab27b15ffe026810ea98314acbff51af8e861d1400e91aea68b0bdc3e7522b841a4832914c0b709d236762c2922900c135662ea85d11a1d353e6a786910d2636726a7cd590d1e353a907c1ed21a707a406b5033809262527f8d20f09a213ac65d4fb1802a12a2609d14503ce0f5a3f5c5530b11184e2c793450c251f263398c1282a34d841f6810a829b2cec1a9413b82a21fac0a68dc9027637523e1c13f2981061e06287c70f861f243f487f31016498c91581869e173fc486990c51f6240cc0fd8f0ab1e3137487345438a86186c90553ef8cae4fbac77c6fb0af6617ac76c4f30d0163ae1c6828eb1d356a4c73c2710515639618998e38cae63860c293daa91f1d3ca4758df87564d7a0d9c08101c206cac6ec58d0bea16da9d1c58f01ba16da7e2c05327453c967e28f24b1b7121c93956938612096aa04c50b2d26184a29ac6f10a693cee15e82bb1e75444637c9110a7e7020429c50ff8532212c87f52578cae16445454f239e5a3aa40d48fb89e374fcc78d4ea59d463ed40d48f269d3715bca044e4ba4ae0b020c1c183239138163498e4a9b7306a47524db79d363c8a6dacdb71c0a36d415c8db89c0b0aec15e8e04b1b339743398e68b1af104cab158d587c20f6a70ac84b240536de6db8e03057e3852c69c5a10c5d298e37a8a62b1a31e2cad658cf8b0e1e343c584830aca1a2450f9004b19b0094011832ab1971bd4340575984de0c24379828905160ec4a3282db0e2a5d6400e8070b193164428596ad11c61b22c63c639318b0fb49ff54dd8c6e1234a6e935ab0db169cc3658c380460aa41949255228a) (ReplayFast.packedGroup 6 0x7ac0f38e5b1bfe395a098c0b508360bacc1d83ff056e0ae4115411b86b2052413e827b0262395c0bc811a845739841e3910a823739940a48e5b1cc6109c73a82310b9608ac08d42319cca052472d8e63084e08c472c81e703d210ec7398dbb137108c60a48e5b084e498c115c7ed1092060e1d28e70826309dc13e935f04de0d6473281491cb609ec73184270172397466481eb03ca60c41bd837f026204947338e5903a2245c4c789b912de595448c89c105d639ac25384a523664c04115823103051c060f4879c8abf07b40f781e31cae268c72d43899ce20d746d681491cb6050c0ad8e571cca079413e82851cb2397c731807500ae02e46f0882d11f50d76738837302b2077c72d409f86ba07840f381ef1cb63964739809f00ea04fc1c48dac86bb399c17c855f029209ec13e8e5b1cc6399421080b906ba215c181455f9b5a157c03a8e5903ba396c09f89a31ce9157e6d68e6705f2157c0a2813f1cca396c13c827503c6398c73a8e5d1ce602d401685790fae48bc45f84d909ca13ac3808e6b1cd239bc34591208abf36b473382f910ba396c0ee81e31cb239cc2bc8e07005a3974139855f016a398a703c1e31ce615e40ee93a505f201548e880b51cc609e473a8e6525ea44d43de80651bdb13b4738409f83ce07bc72c8e7300ea027c1c4c57904f609f47318e6505da02e421383890fad027e0f78e730af2079c72c8dad0166027c43849a39346399c7038dad016637b472e802d23a6017c72c87b703d21f947398dbb31f537fe89e8e589347217473b8dad1cce398c17589a306b237fa4d1cdad1cce108417580b313463974016983b056e0ae4730821d220643f41578e6b0d161b6c7568e6c90bb36b40598e67013e21747318dff11f60d6441889a30f76486c72e485d9b5a027c733885d1c0f0d74703485d9cce02cc8f0885d08021074703c2791cc937fe0598421249e10026f6c9a306b236b40598e6704e609d47318e6524f247824d1c1f30226399c13982751cc610ec732817508420d744d1455f818a01d42af924306ba00b46f6409f9b5a027c17c82ed1cce398c0f081eb03ce07bc72d8e57274a39cc09f82731cba00b402f87b70fca37f66dd922c90e321c46ddc5d31ce12d4e6dd86a716a639aa6ddc5cb004a130c6dd8e6a9bdf1a9c2614ce98ace110c289426986ba395a0a4c1df19d2395c13487ed10921ddc0f08e671cea09f413d8e651cc60d7420d8e7102920e92134c77703c2399c0ee93a504d20d7413e8e648eef37bc72f46bf89c21ddc35f4dfb88865f626f7c1e11cce077c17a81e303ba395c7398365274a09a43f6885d2372535c72e82831cca0a046df8e6284d34bac738411d83c2399a007c05506ca003c8f591f9102e004c134400f801a003c08e4ded9cca09d472e4de3903244d408d811906ca4e940f38e669bc30bac43e44ab89b212ac91f921c9bb34b8c88b4dd7889e445a6e8d1df27412d4e0f78b529b7f106c2004dbd802609826ddc5d51ce136c605b80628d7b1af42554ce983c639ca43ac6db0a42148c012861f056a583415746bd90ea1af2609c1dd1cb52a5e0928384950b0a0472e4a358a764a32519c6232299289e34893450006003c8e04a0d9cae0dcc91a4a09a24e26d2502d359240527961f982ac93b71bc4a1649d98ec6104c1f1879b0e0a57fa4dbc9b71c82134c86e49b7898e133472649b5acd60dd6b3796710c0a27820a0c6a702820dd44da84c286eb26dc3bd8374936f050435384bd136b009420b8270910301b428243758282105c0a081ef03d61d841ba85990bd50dd6259814103ce07bc38293c7082a103c35393ab0442087c010801d2a1e07ac0f083750e8e56642d0888104f209ec0be92e102120d4a440c6a712f64eac110821f003a543c0a081e703de401482098f9012e220438d85050f1609f41a748818d4e543c26284f7136a0ee44db888115aa3b044ddcc9512db180c630488191023b044b686032ac125b65db95611936322c8468c4a910325d44b690e121de3fcc87a8f0d1ca6220482b49b7b0ca27f24bdc6f3061262fa1bac4b30282079c0f78705278e1d8420786a72756088400e950f03d607841ba806f02fa17ac13c858b0b42401482098f90a0a1c2c4bd80970a2a0b724bdc2db12d64d1c4bd87a317ee2fd45a88b030ca61d4cb68497b9936319c6458b391896142c119846920a525b656d86b515ad25ae55387a315b50dd6259814103ce07bc38293c70ec2103c35393ab0442008400e950f03d60784b1983c5021a0dd413d84f5223a40142f593a90e361684379942d30aa25ac51989751e4925ae1e2963312d625b450b87a3141125b6b969039136e260409e8f2e92d725ac4bd896d0466611a1bad3ab004200740868141081e0f14b1984b303ce07bc38293c70d4e172c0f581e1136a04ec386870f061257a41ba81a303a2025c29489bb13b237dc80e9021016e44aa4ecc9d9217a3f847d292812185276605d89d92256431a4ecc0bb253a44ac71749bb9ea63d546e8929d1e5d0dd61e296330966172c0498505093a14a44dd8f8906ea3d4c7ab80bb225526fe7c48f1e937704ec4b787a312fd26de0a781431e2926d6a87829082831a9c0a09861262926b64d68dff203e05147bf49ada916051c0ae8f7493271944c0b4987828e054c0ac8f1093070f9460949819302))))) (q (q (q (ReplayFast.packedGroup 6 0x1c6d680111cbe39940ad8e5703d6399c9c98a8482b739c40038dad0292396c732815b014e062c7318e750022397c089835f02f20a0472e820d04ca528c1188e6b003e4afa053c18b1cc6001c6d681491cb6004472f8819226a216c0538e57050a3994c1692a706be39640f38e6705ea107420040a7903a21dc0538e75000e36b40088e5f03d6399c73883730d161a4c1188e6b003e1304093807086e72064423881d0316398c73a80071b5a052472d80111cbe0dcc88d8285026a39941ad841d07490dce0038dad0316398c140885f1cea39a4c6c86bf043b0a1473240a79cea001c6d680111cbe131427b84f91ce239ac73486932a5617442ea80a71ce5062e73a80071b5a052472d80111cbe0ba405c821d098a13dc27c8e711cd639a43498441121a062c2ba881d1ce621dc0f684ad0baa395a182c3652a4508c6345869306ed08760038dad0292396c05c80111cbe0ba473a80570462397410e820d060a446c03898d927ae007c4a989cd06e620c4416881710fa098c0c5868b06ef447473543739cb602e40088e5f05d223ec1818e6703ee079c0e88a4e860b004472f80071b5a39d41188e5d041a0bec14481491cb602e41748057026a05ac7388e57060a20c447d8e6703ce07bc72c8e7300ea174c8f58de3031615c41318e6b1cda1a2c9c443058022397c17487e9102e098413183650d161a4c7338e6b03ce13049d285cb023108c60a48e5b0172004472f82e905064ee47328135084e0c0c419880b03fd087673a80071b5a087411895a91ce2448426a8e6a8463010c73884d51cd6546c2239536843b39d473484e11ce1029e0f68e56800f39d40088e5f014e02cc72d81df03ba078472b8e591cce0d941ae8231241a1fb489a800723721ef41bb868b21e1029e05380111cbe0874735869309b2243417a8e6705460dfc17ed1c3243908761ae821c854707840f58e5b027e395a10ec21d1cda01e40538e7104d3004472f81311ce613b490e87b70f761f949aa8e6703d6079c72b85d3274a046210ec0111cbe029c10e84c509e639a401782691cee0844174870f1cc508461ae80111cbe015c8e880751cb207940f3821084d30bdc513421d889e004472f813119924e2492f913b0d16046c734802f09ca018c3db91cb23c6398410e914d278e16840ce826784460ad210ec6610db61aaa053c0a1026239cc2b88e6d014e13142728e69023714ec2c440a7814e39dc05081311ce615d4735811b0f6e0d7490e41318022397c0f681ef03c6395c0988e66814f028405380111cbe15e473981ed03de08465068e668317029c0088e5f0d2615d41338e7303da07bc72b811d86ca399a08dd1cb0fe61f9405380111cbe046c34591e304c6099c730820b0026047472b83651cce07840f78e5b1bfa39ca08ec1e503da396473985711cda113c36d82b50a4e0f1c95b411b8fca207c05080111cbe0474733811b1ce607b40f18e57026354cc72d411d83c207ac0f381ef1cb6395c9d28e73245a15c42e593151cd9046e05080a70022397c31f85711cda113c98a8a0d03ca39649e395190d8a398410882a28023004408d8e5b0292077c1b98dac8237004408d8dad04fa39940ad8e7082370d74008c3050fca0044731827b04f236b40c58e650262399c3de880b0236396c059841d03fd046e0ef82690461004600880b9016a027e72d81491b59004618280111cca09f413a8dad1cea397402981310abe1efc73988350316399c17593c51cda027c72b81df1cb6108498383010306398415b8e77043a41ea04fc0111cca09f40c58e6705d636b409887bf106a39d42af8e730f76014c08d82751cba0c143f987e5013e268c73b8e5b03ba04749d282fd29e60ae473591031cc1062e18287e5023607ac0f3837f1cae4e94735809f023239dc5a993aa823b077c0ee81e10462395c72c93a51cce0fec1fc811900ea062c32091ea80230044213841b023a396a008c011106220cc3dd880b026236b40a481ff1cb500461c682fb02360dec0088e6b052208549d581831ced00461bd8dad02621eec02983050fca046c1bf8e6705d60ffca878e750d16157c739857523d6004425543ff871a0bec148437b860a1f9408d814904ee396c72e81831cee0dec730821d220639ac02c837f1cce0c0415b82af0db639b403c856f1bc10dfe0f581e703de395c9d294f31ce50c1608d87b7105a04c46d6814904fa09ec13b8e5b1cca398c72e830521fa39841bdc2e705724732182c27b1cc609f473281491cb6109c05c81831cee1a2c13686a70d4a39ac47d83053056399c15b8e6103d6079c0f782af0dba395c72c8e730d8a39b42eb84b083070bb418141319cea04c4731827304f23974732802d06ee53a40328e5b09b2077c7358e570d4e027c73b4131816a37b490e411b84de046c6d6813104e6398c73a80b506f61edc982921d1cd213ac26c81831cdd0dee08d81311b5a09cc73182751cca0d648a087e50456399c1758dbe8263046c6d6826f06b239740168e7506ee1edc3f2822b02610dde02f8065016e139426c8e6f1cd2060e8908e6a8263399c08d8e5d0262398c73a82791cca36b401683590fca08c472d841d29d21ef442381828463077c0ee8e5724c63962098c11b1b5a00b41ac80b500be1edc8a087e50456399c0988e6506ee39d472b91d31346304c72c422b83c2) (q (ReplayFast.packedGroup 6 0x399e0a792829ccb052cbb14e638e760c941918e61a83a4ea272fc81f0cd645bc00e81069cbb0c4ca634e5b881e618272cc48330a1395e35a948c9c7b61ac0d04e3780f626047c182bf1f2138d697184ba9c5f0074010810894c70084012967b14c6126a585cb13161611a45864e298aca18cc293855c9c4b1c14a9e4e238aea17442548dcfb0fe181a6e6d88f3019372e6e68dcf0572372a410c0b908420f244104e1d8ce60194a4c84709c2f138c703d25b23f600326ffc14f304a46fc94147dd81861f726fec04b008e07626f6c0791d35378e02982e923a1378606695829bbb170c0a6c73d0b3a167c0a64dbf8d964f541e54dbb87d636c63798a489b5b455412a83fa9993011404a4c13a5c612fa258c2550f121e34258937b06a9301e2d485a722292dee3a397250e7d2d4e38292f6967f5dc4b2e8b3895cb1baca524a85804a0ab2527c51b2581276e37989da944f0ee4b8742c7858e19da342d1550d0920b6416877884a703fc1294a0d8de60924a2749d58e0a1e6a4dcc5990b3a5dca4d6d78d2bd24554a0e967493470494190956c92df1bccab2495387de5c941aa49198d0a1a2439d878b06a9245e2348674921b123ca8248f98e0614d245fc3e92fc6012cbf243ab86320eac07c8352905b1d3c4168b7b2a7a21c63d18bec90bf16649b1985b0b8203ec07584b9167d2176341878b25a1216e856908707923f9242bc3ef26e120b6383882c90930fbc123984c908f0fa418c97e3074e47fc21a48338aca1584224852684a7094c108482d8e96321a40fc023003e041a3f6d5090fda180c62b481db10e318a12fc25f1dce3b0c15c8ede90331e2c21a47edaa1231f23ebc9fd2daa27823eac7350e7a0e123e7c74329291dde4db84df1c8d1b7603982e7057646c235fcddd13591a96189823330ea0a64aa081a906711a862cc96068abf0384a3e85ba896311fc24985bf2e3512b61f7831f01da4dc2255c633094b1d1cbc4441b89023cca1ffc4870b8a1ce49d443fb8dee1a1a1d2c3b92f310e26399873526910dfe1f8933686f71f7c0714377a0fa0d947d943738bea56aa1aec181264905d6572817485fb0c2438a42c98d7619ea151c6ed05521b92150c253020a0d52134c027220211ecc2742658dee092ca57426187da10e212fc25f21060af4825425f857e0aec821422b87d25f9210ec5410131084618d97f883ff00bc26f8db08317196c34341498db6149a098c2fd0231045e1b28260819f149c29086330c51029e15a9471055d028e19280cf06fa004204fc6a12ec10046a38945107bd003e3cc87330dbd0036059815900c1001e17982a08007004472f80071cde027c08b8dad0292396c0018e7303da07bc0f48e571cce4e941b2800d000639cc0f68e57022e36b40a4800f1cb5000e08b8dad000613140038e6f014604d403880431cd2137473a40a3800e39bc08b8dad0292396c2b5809f0022397c02b80a31cae07ac0f28e671cb20bd403a87d51016097c0ff40a3800e39bc2b58003098a027c0538e6b0022397c09881e71cce0bd41b280a30d1613049c485cb1cda01e48ed4131822e36b40088e5f02620ba4731821d0022397c00184c5022e36b409882e91cc60a0472e820d1cb2001c737856b014e39ac1af92a70fda1fbc8dc88c104ca1a2c26093890b9639b43088642826339640038e6f0ad6027c43841178006001c73784e91ce1000e0038e6f013e000c2b58e73022e04c46d641179ce2004472f80071cde000c2b58e7303de399c0f68e5706ca078c72d81e9274a027c0a1800d84be045a001c0071cde084472d80031cce07ac0f381ef1cae4e94739800f1ce2174c08c822b0fdd000e0038e6f013e062c0018dad001a084472d80111cbe015c17a87d51016097c1c481fe84bf108420e821d1cc5028e0088e5f000e39bc04f800d05ea475a007c1431ce100360038e6f013e004472f8075014639640f281e703d2395c7338e731b76003a001c2111cb6001c737809f0022397c12f80750006003472c81e503ce395c733813f2a5e4bc212fc2111cb6001c737809f0316004472f81310f9e39cc17a8e67054648743e0822b912623f2108c0071cde027c0c580111cbe1ddc0ee81e11b5a3964733807505ea1f3a04fc0b70176027a0c5c68b014e39ac0088e5f042236b411584f51cea39a43488e770316029c73580071cde004472f805704be4c542e582690faa21f445e888b0afe14a48a7860f0c92190c7394269814e39ac22780111cbe0bd41778e671cc2079c0f7951884bf001c73780111cbe015c73689d5088615fc447888d1116219c43f887d2fb2144c17782e91cba1b147308e630463085c16482ae8457029c73580071cde004472f84bd09824e2400f844708a2172c736855d00e201e49d88135024e395c8ea8e6703ce07bc72c862f1ce6184460342118422004472f82f504be399c15182fd04550846738835d1cea09a40018210831701e403a8e6d1cb24c540adc1e730c1047626392ae814f001c7378569014e395c0f28e5900ea004472f805703be396c05d81eb1cce0bd43ea88bd03da39cc73885d10c89029e73880071cde15a40088e5f0baa029c72d877703ba07846d68e591cce02dc47c40a7800e39bc05d811d0fde224cc7940078316398c0038dad050a029a08ec1430022397cc7a837f0239029e053818b1cc6) (ReplayFast.packedGroup 6 0x46ea689c6b70ca2344a8a3d721054e19a4bb250e5854e089a7dec7350f3126de2cf81068ffb581c39c935a8e3f1d8c325879c8c2b1adc25187510f16231446688d110f63b9caf090f6883b0fcc53b41af87e606bc3bd8a77035e0fcc856877b228e3ef4b1283ef07ca0fac3c68787176e322c0c28615073659744fe876921ca319cb3280e1083a213c4298899100622dc2dc9333262e116c297807b0a0e4be4625441d830a480c1fb841d0f3a468431f95ed0ff918563c6871f136e036430a49b7991606149028837107e212c4019203084a468238fcc8b030a16b4070978b136e20dc5c2918510961da438f50e5876243941e65147835e0fac3bd8bf89f0f0c2412595351f0d45063b096e4a15f1944b585075a7be464a7dec77b229120ce3c6878b10653e1e1f9878b049655bc24f973f21e937ae3509660936f554c8cb90ae8e3f480c1fb8c8b2cca591a30ad36318cd06be1f983eb035e46da1e6c5991f7906be3d181af237245848a090ad07e60fbc1f283eb17da06141e686b90d762fd41328bf2879b2fb426283130ed61e343c38deb0c2a5c2c30289bd10be2cfc90288371096502c1e646158ec21dac3c687870c2a0e341cf965d137a09bc09489b72e223e1c1fb917324062f6442788992325185618992051fba20dc38f918510961854bdd83cc9bd72fd43a58deb073e18147ee4deb97ea1d2c3b589bd1bd63f741c6965d20ea3fca7eed147240937ae3b084c52e1616649b185c101d6068488f985b0bda2cfc96390151fba135c6f54fbd8b82447cc2d490f80de60120d7d16123720c4c8a0876b215a0fcc1f783eb0f1a0adc8e687a317862fb451f894731b606145ec858f1f7a2cfc5a89205035e20dc41f91851096200c44e93170c2a0f340d885b90ae20ff4056890e9f7b0fac8568bed0f1a636c5ec858f23720fcc51f818522c24504c678bcd23a2481441b883f230a200c44e93171f7a06c28e8c3eb22c21e2c1cf89bd30c655bcc68812909e652b28e6c3eb24d61e2c1f583f3215a46e48e6876b0f4646dc5e18bed030a0c24c558715179a1c14c3081e72ab2148c7f7c50b1fdd473635a91c1ac4a46fe3d18bf4a3730f941f591b38f462e428cdc4831f9d45ce2cc936330b6414c22385c0a2c31dac8a4c3ef07d6563a872c59926c649cc794847721ca414cb908221234541d683a81e726ad45061f583f307de45048db876b01c2563a8a0c3eb0f1a03643b593632ac144ae125911586124f5cb9f9535093e43d6c4e8eaca1e3050c6e2425784ae1a02872d71524de041c8729720a1cf12f4a5650e5888e616a0d7c1852f1645cc0d74257a2aa095c34450d7847a092401347f983521fe2866c1e130c1431ea3e91929c2b22541fb8e14a187430cc4280dd01b62c9a861c9e712fe03844d050bd816652aa857c3f929112db639d832516d942b63c69082a15309f41c550a1811e041a573cae7163a2f4c1c78b68a13f0bd41789058a1334484a56508da7be0ce2841c6472676549a83fc705317941ee39b87310e7a099a71ece3d0c5941d606a81a0a0a703ac07d80269c2f00bc70b411785ea045a825c14331e9410e05d98f2a053145cc365025815e60fa4c9c74b1325408605a921c8a2315bc2884ce98a5633a27b7c72d1edd04762b4811c89571be425542a187de0a8280ec6372d6540560b29148a01f0eb49904b938cc22e4a806c0ab3069400e18592089fd704f4beb4fe78ba25f527f0c1a52f9d3f7e37397be9fb70ebcbf54fd78de656127eac63126813f460e18cc89f9f1ba49614fc98dce530a7e1d1612e093ea61f897289f4b0304918419387ce064a7d1c6e72e553e7e379974c9f3b5624aea406782b2019a7c9c13d2c55271e4e396ea931b58c44c64f9187c258a2491c64b12453e2637b95ba9f0f0c8cb004f858dde575a7c1c44708a2171a7bfc4f30b11208e41194e3259d3df6025919a9ef7081421d4dbd8fd2205c6de92f093cb0f9c4f2444b808613e488d98290aa249741258499092a112c99a4e458db6456a3e5c0af0f9538ee265939e936f1cd4a9847778eee26dc26b84cf099238fa3bbc7771c76138c26d8e449c77435c2748e3a8eef1ddc86c4f6f8e661cec6094eed8ca21ad42fa8eec9ecb03f49b14f5d8c8e18c4a94959f26813d6e31a97b69eaf1bcc9724f53872a0fe478a475b8eb6191ca6781eb28653d4606e8f369e971c1ca9e4eed9dda458a79ac50524fe140a798c1810c593ca607d84890b893c7e18788f29e2b0c5c8444f1188ee1702785c7632be60c8420995729df30364b554ef58df24cfa776d30911353b9e32886b70d311e8635b84a321b51dde3bb90e6835f03840d7462b80e6014c05592a48c4f192c773862b0c4e079c39a87a09dcf1e2400746498c92055a75ac76307051996330866505693ab617282db07ca0ad274dc24707de0d5c1728925094939f61f58c0d94be277e0f093429393120c9d449c7938e17e44ef49c7938e17f43018c0c938f271c2fa89c89c6f18dc2e049819c6e260473e4e99822a0dc274ac31306713a0eb05833a9d0309c41434e7f830a07dc1fc91a1265e522209dc209027539ee28589570d9139de20496d72c45062e374818a9ceb0f84c374e73862e23ca738c6470b424d4a3e6c03508da1f340424e6f8466231c41c8e6db12219da735c13f02863702734c70d0f1d))) (q (ReplayFast.packedGroup 6 0x5f345274b0b98220ce4aae8b0b0ec2191c7cc4b0ba94a528caae8b9b2c6a30a4a4d8359081a273c8d48b0b062630d4b5f8c191dda283aa52d4a32aba125419c907f2c6a30a4a52809918125afc5268ab301023beaa52c7050b120f4a359d25f0d65528eaae83392886528cb7d959f2a51528e19c955d28862e6cb1a8c292936192ca1a549b985e5afc60c8c2d16ba589c2c68653062e5012a21c3ed0c6a4e2c39591d1881e27528b9c70524a21e6439a81e70c5130d66058c21186a294c3a8865122e53d8e20b879c9e330604a934c17853236fa589cf631e3127365e896b48cdf08a47eb4339a31e0ce21dbc58f01be42346354339982255748e88c230cde557460b8b9b076e2c4caae8c17173619bc1db89cd149a2acc19c8b10876f30bc4e78c29149a06142c78b5d062e1d3c55983b7185a194c14c90758f6a213c1e743b7830a163c61883b72326225442587af079e193c1498fde876f036406e935d076e272a618c73b063a2d7e1568fde962730c455a8b17288608cc83a49cd9626532c863838d073e0e4c4e68b5f0d1b0c34bf5466f98461a34aae8c17173630bc378863b07da1e3c395910d18522acc5888233062619bc5078b5d1cae10341c6977e8cdf163c3378651291358946154a0f98563d2c5ae4339846603848c9889b113e232c420833906761c945074c1798221a34aae91d1283e2e6c60b8c22a3a3396cb1a4c17985e30a42c792d107d647445268185185a2c44b3480e116ba431c3b1838d182d4b4618586f10e0a526c38b913f0a7a103ca4486dea3a3163c1f591d125a22934a518b5d185a272c18b874f0ca650049d154a3876e39f2a0fc30926b2507c10b82b52222526e3959326a92b51c44ea543987e60244b7e81d90a0e584a968c4a50e0a1bc4a45853d0e2541d683a8e949c2b037c1c890c6984b0a4c3704c179622629c8c98e152efd303e92f977c96c32d849f84b93881a0eb4bbf42e38df202441714b6384de2e4a5b0d2d1119d2946be6845530791a368c7868c94734b04a1c8fde8d1b1a3460449cf87d24742346cb9b2aba1a3444cc40f23511ed618b874f11b11a36614868d181e309c51c8c251dda396c60b468d98525264608858f113230dc61a86530f6a273c37d868d2a7a5eac5b18ab5062e51749f349cf8ca6142ca0496cd0c7e238ca1a8b63062e1d4c46c47b58ca6163c234943b0f6a23143a487630f5e0c5c5b148998b1e11a4a4a86b51866194c44c86fb2a7a2d8418b874f0ee2501244cc6530a16163c2348e7b2d9a06144718a5111326004a808603139d52562c78c2d037e1ed42fa87630ec2525460e54998dce1c149b4549588d219443a598a9062e2d7274dc3b51d3552362859384a9171b9c382800f0dbe07bca44c73313a951f63b187fb28e307bc3cc47b58a1611a43da8a7b27092c560109690961b1d44328928496172c5c5868b1516162c4c7768b0e87a318c43a283d12715519e04d9417008a171aa30c09b282e011c0c55457982a4134618536f87ce4dbaa24d2590e7d510ec3b8c14a6a303a4b16425384a64d42a1cc6670a3d50b637397c082a31e2c0a853df81fa4de29eac6470bd54d46aa29351054a169a9e3c70928854f160ee81daa4e311ec71b4b259fa2070c083927102150a7e01982bd041e020c592829ea76303fcb9353a5888211b29d0c6f1248d0dfe081837f0e7a613a9cfd38b03714e76186849ea6e718c49b950119bea3dcc0a39010a72715a4254537b8e7a171a9b8c103266d4d661f9809126af1be417251c3a386610a9aac10307e2613c39e8350a6930364c6e53458baa41aa252c6f309494d062438fcea14b013485246a5918a233c425882b10821a9273bc3e11ced3bce07e8ef30e7a170c1db830d24dd4cf618b831315d94cee37a848d0c6e537a99bc6390b914cbe06e98dca6131d14b8085bd1ef94c1e3b0911f0bd94c0632f82150d054bf620b9860a5f30c4c41c91fd11e608a43279040a5ef104c4ea52f5959617d45604f1b99260a645d84e8f9d1e3c6a752d4fb05b93a3e75281ab034a3a3a979c7452c6a369a054c56d01514bae77881ab20454b563c3843ca5a320ac16052c7808601c2961d2c326c652a43c494af09314b0e24d84970dea52ba95fc4cb31e14ade87090eb098e43ca310c62108a947a688085c68faf1fb43eb457780b215dc8f452a7a0a617125ebc59117ad11c62d9803908e14a9639f85a78b52169c01350cf894617cc86752a3819a53e294ed4f92ffe1a1a940c4a31b6d0c061b2830105d636f44184131828e04c2919c3e5055248ca93ec19f0b52035a93cc5d3308549be3c6924fa49a078421e519fa33e1de2923c74524f9490e20483e107ad48fe0f6838aa46b04447ea52318bfe2aca917c19b2a4d48b6021849c86fb0df4138521b8b4217aa7a6d0cb2fba41ba7a3c0031e8e0aec7a652178b3616a40844f3b9e76000a906ca95151a0e444c5520983c61e728ffc5d52fa547ee89b984280bf00ac059814b00bd476626691d8a3f30fbc1238356a3c7172c8f0d641185d476e1198e56a3b34abc01798a2a3af01dc0398ed6a3ab14448ec97d2a3a350d420683a72dad095e37b82572e7e50728e6c2a92f8546ee1d4939ca3731cf42ce859f16760dfa8d0c469156e245a8b9c0e10b1a11a4b5d51618b22061473d42fd8f160bf28a4cd130ca2) (q (ReplayFast.packedGroup 6 0x26725fdcbc924fe4d3a5e2cbfb0d722f12aadc6bb2ab55a4613b8500aae7598cab9926a943b14d477086fb143959ee382947caae71ad4ab99663237d502e9bc940b271959e623b9712aceb54840f2967183ba05f2b37d2452ffd59ae1f084052d2959a638793d2acc71034b31566584660b3ab31c3ad2cbb0c34b2dc43b03c650d270cc3ed1c311a361d7868cac97397cc2046498b421922b23c203086d56fe00e80212b7d1b8ebe686e2ac63166c318962b9c7a03243165629aea6607c28256278e8a166c39f561380d61224280560b8912141401f85c8ac030a9416e55ff8f161c52a1cc105287157b631b95cd2bc3170c2e0847b20a5573631b859d2202414c24785c8ab7f041c2e155ab8d5a5e5c355557fb0a6170a7bec7890e292c7e7be85c6932f013cb3c4995932e26542fe8b1e932f17d43018996aae7105c8d4524b8b36492aab6c0c90341531e19084052ae6573aa25d57f240950e60788026a81711dc82953c5864a5dda981c40d2ad9492e3a295c524f5478e8f18bf2a3eb031c1c3508d8b1a038484685b6875709341d551e3873a2cca8edc5a32495462e0648108a31344049384407880e596a8bad1b90b85444e8899298a21b1c0c9b450a587d261c2813d80113953eae37983f32b7d3cc6378910c9de718eca1c4e399f5638e409f90268d671acc9814e9f88122754b1181e303d24cc47c84e9b862e39a614c918898bb088c1594c19864207b40f48c1780220e2a528c7050dce2942525c3f9182d0b1e8c782c6941f2754928873703d20f62163c2c7185d0b3e14c865327ce142c47195cd059d2646329884f10a2232441488df0cf2550429786ce87a74cc40f192508673237cad542c7aaba0f4c19c95fb081246a44c88c29141e4e7c5268ab3181230ac58880810ca21ad411982c70cee0bec4678e7510560e341628e5705260c3c9214a0faaba531c1e949cf9dba49424c8d55d07a6211e204866f8c3a4cc21e9cc292aba0f4c1ac87631c4a103480788470cde29345cd8ab3141e2c4461686510d6a08cc352867687a70f4c614955d0672273c4c88a4b1735303e2838f3094972acc611933d16ba2c4474d82330b3618c41c981812cc63064c03862d11c6303c283955318592646aae83d31322068c19c83e92742308c2cd863126f257bc0788e3c939f0ce46dd8c22932355741e98c29067257844c88b5d173629343a2863907da4e2c18b8c231622166c1c98c5d08b651a24c8cdbb1eae292a1e9cc292aba2e6c1e983591c4a54f437d900f1322273c0c28ab3141e2c44616865106264f6a4c8d55d149a19bea9e840d06721d1431c83ed1cd248021e9cb9b18520f4c3378991030a2d7474dc31715662c441c982331832502c8fa4991949a55746148b9b0cde0f4c5ae980113220ce4aae83ed27421d1431c938b156630b46048b1127ce512cb454c19956630ac8ed8b1093a323749f3466f87a655745cd8c2906723d5c526818516ba19bc394c3eb040a2aaa337d62513220c5c4e58c2b162245d472b807b0cdd0f4eaae8b9b0c1e0ce41f48ef3214a0f4c5598b5d2bc206144e883392aba30a45cd8ef32bc257b40c283170e9e164439449d18dce491c04c8a3913a2306251cc7450ec21664c1e8a3893a3478c4e58c09022a020474481e51d3d0f4eaae83e917360ce43a286f3061612945ae83172bc23a6c4e8875f0e0e462c1e9858b0fd64f124e8d55d07d20ce437992471d362e6c5ae95e11de630a44e895ed9cb630624e8c185062e1d3c2c889d10ca6236460488b322093a6e18586f30e0a3a6c1e955e1867242945264c0f8dce1c143af8661181e3f22619c2330726395a4c8c39907262642394d18b13a2194c14c872893a3274461985fd0732194435a94b2abaf23fc3bc55d585320b3a4abc1850b22255aaddc3111cad45ae3a2916aa313142c2c88185231218629cfcf570e8a18e49cf518b830a51148d4863f07ee462a62ecab318ba30b2ad5d6cf1fa95536382871292af255c9f34729aa9a1ca2a38c7610c8e1e729cfc3e7273d2d4e3b0870528e22d4a852c7450c72040c1f8878f0de24292ac4c15b22c929465288a38ab070a6459b557f830a5b1aab6c763075e5dfaab2c64f0d95558e2c89882aaa70a6498d5545924e38f2a9bc1e10f3d54ce15a82e0a78b099c1704f718c724f12704ce092a663fec0a38f70aa6738246f8553186265a6a99cc1e92671475630891d4886310c490453c5a78a0762a97c3ed1725429631c85c30b92167424c90a500924f12a96c103237542968528498aa5708040bf42e387e60b8aa84c071051953a6963828c93731ce44dc54c183ce592a19cc3392982489620483e10c3a4892a6fd15b0515535e7178354a9a7080c1304b938ec62e4aa63c4092a5a0ed40ee9636a987020475b54c1a31e5572996c2a914714516382932d05521cec399914503d21e62a56c31b2841529649c839b29a5528e3339618a32f55ccaf94c3586360ee4bc74339a31e0ce2585d19714250ce66088339161618cc8418339161630d431386330de255749b08b9b185230bc60c8c2d162216343a686530626629c47b949b913a637261ac339186a191cb7d94451ac74e24a944c3586722c2c319955d0de20fb43c79443283e4d845cd9635185230b45598b11053208cc6b197411a85189e382851b0c4d293e37887050a36) (ReplayFast.packedGroup 6 0x101a5e7c7a316a12dde20491a8963f1ce4b154a43862e57522afc55f163e290c3b5824f20821cec8a5955c963f0b1c521d6250abe2c7c5218e150dde2d761278fa920821ceca364b1f82422aa61f786f312f6091c18490fd05ca0a2c14483b928c929e63a6874f16ed290e76b8a430abe385431b86f1091a4cec9eb80f1163d290e5ae86b90abe589453c86ef049e449482096c1282e1cec02697f722962f3c3d18bdd14862aa44e08bc58102445253ccb5d0d721aec2af962518d229e456e8c4d092a118404087a30ee62f141da80991dd13b5eb1291bf2ab52d7637886b90abe589470a84912bd21e8cb5a8bf5063e452a2afd02716ba157cb2e876b318e55725aecb5d225659725aed027185a5594b2e94890abe1bbcb8390272c4a04845268ab318120204bb595e916ba0ac413884bd01362e6c14c8ed70d263b12b2ed027058d52268139488aacb157c81382c727231bd49c84bcf8f462f3a813c55f1c2a5dac37795e92202409c8dfc6ef0d7258943d18bf5061a5c7a813d6070abd304609190e68abf30442af91bf07e60b1c9ff863b0de6409a8dfcc110abe0b1c895c6f32255443eb6882dca1eb038458d4c118abe30443798e150e864444813c3092e3d3856b12955a98235894aad855f0de61ae43d18bf5061625bc12590f48abf30442af82c716bb1bbcaf4876b16ba5572608c6b90abe5894aad86ef2bd21e8c5fa8b5d88120c344cbc2af2fcd157e3b8855f1622157c3b582c716ba265caae8c111736409c1f68e1527fe18d46114b5d8abe1dac1639625132e0e4c1888c2b2aba30b4c538ab31736195c19b8299107a237cb5b981a932f04845ae455fac4a1ae4b6b86b92c4a157caad8997166926761cc899c932f0484b1286b917020c4437795e904e21e8c6318bf507da60044cb93ff13f208a431a83b7190d265e82093d70dde0c3488789972d81157e35c9625166a5894aad86b902422e048df839330361bec6318c9717662b5c53982990abe0384a72845b107a4ea446f9564ab67124c23f8026aae70c5c14c9182a93758c49bc521387724652907c6f9248d3c16a0b850b1e0942d67c881e92c4538ae1278a269c4f389c71584d92169457682993629db3142c14c80811db1445606e8002a1570a647695085af160384a4d883e9ec7080c9984387a2ba1aaa090d5730e861d8c1c381210cb61ba47e7970709265c8439f95e922010486ab983870242121c3b18e6327ae105cbbc83ab83da1e72090c3872ae6048412586f71eae4452090d573070e5bac09087630e861bbcbb597072bd25c8401391012cc61cfcb8983ab0cfa1714b6a84172ef10eae37795e9055e1d8c9eb83ab241e3d8a1d5c5bf01924ffcc6b83f4870f59ec3b19573070e0ea418c824f2ee60eac1a992e10f1644940268afb8212031cbc449b387e61f3a1c3c4172ae60e1c3b1879d2d7655cc09083872c4a598c125915b2b6626cc13f978c93671d8c3ce92fd0ed61f5cab995b304a2092c3a183592cba5aec4d981a315f642148558f552426602a57dcafb2e061ae4b4a89c093671dac3eb8209013626cab5dce6303da5de24d9c9b32e063d54b5d87c305023bbab81d77b15f559769d69701018e5d9aad9c24104a21d8cb5a8417064a04acbbc50d3881a597260bd5b305150e1e20b95730dde410439d87392f3226b41c3812b0dde26b43b190d30f390e1eab993d72f32122c37789ad1cb241041c387630f3a5c0c97e873b0ed604843eb8c172ec255f413c97972f573e1c7c45797a7965e5abccc7630f3a5e640f6957320820e1c39d8763071609e4bc643878ec60e1c3ce57998ec61e74ab986ef20821cec39c95e909225ad4907957309221bbcaf496b520821d8c3ce97030e761ce497e876b02421f5c3a1810b182e5d84063941f0c7631741c293ff04f20734bcbcec12b455c0e1d6838783da5d9a090c3b12ae60e1cb81825104821d8c3778e632e4e0484bc4c41707095c0ebc49572870f55cc1d887632f1209441c3915502424f14bb3827703c205f21c3d78904a21bbca3e95e907621d8c3a183872d6a5e5c20b97030f390e1e1928386af2f09ccbc6c589093d5e261d8876320821cec54bc417152d495628f9254a8f31964a3c84472c2d50ce3238631286504be2d2812eaefb1234c6556eb849e1ff4b75485d890e01bca1f865d0b3a459a1d5c3ab0762093cc6f885d01d24552a9cc39f01be180ca9c57778f1626b2abac64f2ae95dce127984cadd75bac3c5984caee309441208026aea70334ba957638cba197ca1c57618e761ccc8aa80c707155b1e00d8493163e5b1a60bc0c70192305a58fd7070e861a0439c8733163d43d6b9f86892a6a43d2ba6c0ef309d5cb603783b105215cae2fa8c3eae532a9c0408bccae4f50748aa8680ae37121cb0856cf890e5b3ab8ac12508220e02b88c3af08165c260928380ae0b2f942fa8bd8870f04841c382772e0205eaad2d5a514b95baeaf483a90632093c892868306a61974a1c9786825f1da409756e994e607dc4fc56d78bfe318ab6ac0c7020e012cb6356d1ab960b82b67d7070d021ce432f92a6ad8f1a24341849322a926ce4d986b90f4627024d9c7a313655afe3a191551ba24ea2b5dce2d1eaa052c80f5391891a4e44b0356b5804e4554b59c47d2751439e32e90e6a813195ca0456aba2de5c02b4ac3a1073a)))) (q (q (ReplayFast.packedGroup 6 0x28365068b6aa17f4bec9d950a18bea2ca27dfc637227d2dd63a6874f16e93ede24086370df2469c20d938f0b3a167c850962e9f2b53e40bc4f89890e4f5a788c2e9244d1456747951f21fa0b6c138801d0a29322635686ab306e5b7a2afc489009617221dad101076a041c013847723d10ed62e18f1120a50bf618486f3190e547c17e826d0d4e3ab404a92fb2c260f14148419dac4a157c0ce8c890de604841848247011625ecb4f90fd05120ed4b754f678de656b27b1cf9f039e3c7639c873b0e66035c777c1ed31693a9632683a28abf067464483f30abe04843b58ea506121bcc132824b2ade3e2474790fd12de13e41454ea5833a32244ce840f1ec52e1e3a7874b170d3a3ea8f8db9a1fa0b72506c5f516e5022e1f9808b141932260ce86f30abe0c24c558c8907d6101e20784070d7a4cc430e82b4982f0c2437983ef182e25ea644c19d22562672643cea52a3d305e87e8247182d1af600e823d2f51101e1f586f32da2400a0ccc3e50046006c0cc964883e30ca42d2812d0332035a0cec4070abe06740f896b71339101e0ce81f1059f1af48b541f1833a58942af81210ed62d540f884070dde5ed4b8384872ed65b3c39c93d7224a0b2c04d898d078a0b3ca1f82810f461dc47778aa6981b1664167d8610ec20b3a4ced6252dd5101eb1281f12dd50b3e0f5988883e3157cb12819d16aa048418690a503e25d1437797b52e0e26b4af4976b30361ce4327873b0e661b6472d840f04e2101c37d8f9914f236dc0f181e903da10ec06b838d01b20b3c59b8af5150e2c645978f9515d90b3eb7c8337107a20dc46f87af261a0b3c4ce859118f630fc7ca8aca933b32249f48ad0859f2e745da8bad31922e9a0f8c30d03e21e2cb6b96252d7604842af9625214a4cf40ce965d03e21e241678a790f160c345aa840f0872078c0ee879f2a421bec74786b5166a2b5c6238c872cca325a167c7450ec216649b1957f2c9507c6186871b26d2103c16781f0924f1ad44f542cf9f220f84b3441f1824258942af93690df6103c852965d133a0c340ce96bb267a07c43c6863108723a3c0f986b514e62cd464389f901b65e120f8c1210abe589485296bb267a396c53c93690df606745aa8099081e0c34b2e87450f1e303421981f1124e36dc2e1859f03423a3c35a8db9166a2b5c6238c87192e08a41674e8f94e22b546498c8531c63242743c65727b536e635a8a73166a2b5c1198e8e9b6f192c7ea41f18e8a207c72f94850a4258c4ab681f10f225c04083801d00da012cc734c0d881e0c3438d95d5087613e40f185c113b71cd47cc46bd881e080c4ed826103d21c343cf419d8abe3034377866d2c4a1314090876b033a36e44d695e90036008c138969f1d0e148404b8db72e2e1f5c261898d078a41ac85f90b7088a1a4c2b786bc9b6f3034377855f135a16943b08db69d0f161c72c8483200a0a042824db98abe30343778e29135a008c29095e9055e04840ce876b180e16a431e93ff07ea093c82087390e6636dc3d191b72ab22f945c88bcd16a22a9c74d8bec9b6f04b4c444c07865210540cc83de8b5316a4325819b0c5d10de6db86931e3a5c346dc8fb6833b103c0ce83e9861a534a12cc657048b142c521419d8abe303437787431c5209147c89447033a18f2122cc0d0abe1bbc71480990242396c3b5974d0fae1dcc1229745021657a418682b304b24cf41f489e11582297459080db1e8d0fa61f48a1b150e266406e8f4687d355440018f671e8e3efc58d425995ea26bc5d08ba72df22862122c6ef1c5246449b083e90c7a192c7cc873320824ea412c8245069611e4b938521180d0fa63778e29081e46441f493611d0e4d74bbf84370c7a0964084873503ba008c9c34e298dde161c72c84831392401450f865d1c513036b1296eb2c4a5d84bae96d503720fb4bbd8c0d071a0ed4b5d89f718ee3184a3f8b32aef75894b6a975d2ec20fb40dc86b5181a0e341da96bb18c631e44fc947f16695d86b128e5b2dd55d76b1296eb2e9b157cb1281212cb9145e2c386f10aba38a427f851722995cde866975cadab5894b6a96eaaba7574c6305703882a6182b75c7a324d61ad45fa56d788125b5ab6ad6250242157c852830d2cba396c20796d507c25b5e30e8438adab2674b5d96d50d6a29c46308c77210a2ccab6aca73166a5b1e631908518f15aee5d886b5176529e63a58a7880d7007c261848500d613fab5bc6ef0c725ed424396c70e725d348aa569f849e3ea2ac8c9a50c062daa8c8c73b063a0c7c7304e158b1e464240ec81d0d6a25b24cec12111ce1ad44ce49a9ab3e28d4280499d93520e4c4ce4af1877238524d4c12111ce1ad44d4839f15e12d563788587256218dc2408ee10aca4c54ac84b0796aa0e4c1cb8b0696ab2d541ce8af0a4fb0ca493e569597ea0e5c5c0496d92da27dab2ec06f077a5752852d69f03c24292aeac30d2acb0a44a87828ea70f148431781e3270d3dc699b93cb1ee1556e08183f126aa0d44a6bc48908ee5c92a44c765096e1664b7251bfa762093411f91bea803168cb7253f58e7a5b923e5c0330f954ec61f892e106ae03fcb9251bf87e24ec4b928350a2971e8cb82511583de07ac2f44c07980e066cb9b862ea04f1634a004ed78af24fd270ac06f01fa31a6c58817e989b2e9c2fe89ae97bb0c74a6b440787c2) (q (ReplayFast.packedGroup 6 0x6743b5837f071a2cfc1f8935508be0d448ca91f92372459422d8bf3061e2e44553818128760a6499588c486ff067401b874f131a0dfc0ce8be517861d3c3bc890711ae21e431c93ff2c4a0fc45fa8b030cae561c253c45b094d28be2cd96dc86ff06743a787791202238441c88c7006e26345e18bf30ca650ec9f8943108b608a45e6837f2d7628ba4c6c76b131a24043bc838d2ab62cfa4c6d61108b6231ca1d971b17e500de3d18bf70f4626f43d1898d006e2a463018bd8931b61943d18a91006e18142fe898d0f6706745538bc317ca1ecc95886390c622f3451f8bed0102142cbda80992b023c1a548c7a3006e181416385fd0e8a26340ce8be50ec216649588bcd1eba2fb4291850b2e062a9c5c88c5d053242524c6d865006e180c3b595610f4600dc30285fd131a2a445f28bc325622d2eb128c1695ff16bca1d498db0ca00dc301876b2ac200dc30285fd0ed60f144c68a910f4606745f28bc31f6e2f347ae8bed0a46142c8604afd8c7245d2548c7a3137a00dc3018f5717b11ece5f298db17851c863a587788bb70cd4390877888bf4d5423f92b486e711fcb924297820203bc8aa425390720c44b4e422d96022bf41b98afe806f00dc5e741f5a2de566201bc0372aad00eeb558108806f1e8c11682530076093c9eb845b006e06743a7876b2ac246dcc3280dd07321ecc2dd4037ac4a117c12790410dde57a49eb976b2b2e026c7c4865d033a447cb108209236e61941578aa7179a02048aa94391d863ae476f8f071e0202fc001803703ea0a5414b8dec88bf117c554422d80761bbc5ae8252807749ac54885db007606743d1874f045a1de44e68901112e26f451f8bcd27462fb431990829523176c1298f3124d608b43a7819d139a5a02517cb032d162a9a2edc5db2aa9270e18486f32c1e5eba2edc2530f4608b42ed96250e9e00ec0ce89c3145e49ac0ce874f0ef2240442688c7058e46dc5539431179a18dc9d08a9107c62fb4ab98b9095231d84a1981e52a4d28be0ce874f0ef22404463937108b650ec93549c38ef22404463926b26324ac4a1d845b26ce041404d8f0d2e5246da2edd62500760fbc12389c3071a5e3c8fc8105131e176a4e1c74f24d606743bc8901118e00ecb12943b08b64dc455492b1182d263e39b93f509665c92129c98d0ed60f1412945db86121bccb6b4253833a432201dc98f16ae263c5488a2f04a60674b128a79131e176c3bc88ff1142240444b803b16ca1e8c12796252dc630044e192ff265e128c5228bc707e246449a4835495231e8c5f44253ac4a29e44c785db0076094c5b287a3033a176c3bc8901112e30044e18be917fa1944997858d148a39cc0dc8b948bb70e5c1cc89c284a728bc123962514f2263c01d819d0ef21e8c47f88a11202225c53c8bdf2dc630044e18be917fa1944997858d148a39cc2ed8b950c7e084412980d923262fba517c98f00762d5c59b898d033a1d3c188877912021e8c5a5498f8f46263a4e0c24f1cb1263e5a8822d2c4a2f940ce96390ef223fc01d876b131e5584480889722c6116c50e89c130c92876377912493835a6447f8901112e4cbc2c68e731382599493549c187e20f8c517498f8ed655842c6898f3006563a4c7c9c11522263a34dd46d1f51117e89584ad04ad00ee3b595590f4600ec5a8822d8732619201dc7a316a200ec0ce962514f21de448088390f461dac11686ef2e0e12fc22f44a7894643dcc77869888bf55745f2965917e908b63d184870dde3e2489282292bb22c0a01dc7a316a20674b128a790ef200ec47f88a11202231c3d1876b2aba49ac4de8be517ea50eca1881150946116c5e685dd0b1638da01dca790ef2241c46b890111c220e446387a314f21dac93589bd17ca25244a38bf527e2194ca1d8115094e1a6c01d8a1d08b62f3422f96f3236e08249fc958f2dbe2a9c116808101323ae474581f5026602fc8e456f38c724dc4ac38b029d1f0c2474756df943a305a253c6570dfa129c34c469b8cae1bfc34d56db84e25422b6bc2dd05ca43f4c0a5587920220e447f95871515565e9ad976329b90a861f794251b5a0fec39d82a0a44f29c4acb8bf29f4b02ac7d250e78636489a60cc65921cd10462088c18ada30854b6853b181764ec2b6ac5bd2ea54fe61c893f8a6df18d49b750298c6640a2b59c0232e61407632e96b290bf167480e47698e8a217a331c7690cc538760168e1c9bdb01646f646dd815e1b726f1c0b51bc54b3602197129f4b00d49664a6380563e923eec01d14c5054e0a987dcada30074c7c47a785ee1e9a9d8c56930392c1e58397daa46348c456d52b5a56a4ec25a5cbdf1696270ab5dc2e32db65bf2918d23115815a7e31d8174acd3013495956658ca61634bd996a8ac971bd4341563f8a4258c2b09d1df29ff013424e50898c6e171c80e9088a37346e480e91bea113422422d94ff06a556b60f19444aadf023402853e987e25bca8bac10322e9422618e9439121a5c9216fd09721920b7c83e4727822a1c9c8444bd797ae2f529b0c3b92e4a4d829d9c45b1de54c6631c931882eb0fb41de820702e94e1e1dc963ea6c70c5cc395361aff60084b16535d849e46441dc8353069e03a4bbb530d80de4c3278cc6351e310b4e1698096a6a34e349c7949b08ee1482986c1eb02f9173e2e7836ea44f0ee41f193512a49) (ReplayFast.packedGroup 6 0x26444388030cae2a2c0018ef1036616bc0b8853900ce370a28ac2530542067401b806b147e2a9c5e680811eba2fb4291850b0a2a03f49b394171e0d145601b806b04a606743b085990e8a172c51187b3098a145432f821b20811456b1285990a2a4d9c23f8493260e048c01345158dde0feeb83905285431e8c12981b9006e01ac8cc874f033a2a9c5ec8bcd17220c5c14c82a107f638ac5f943fb88d255a411686fb0b1e62f45f642a184a606e40ce803700d646645c88bcd17b22a9c3a78a232e8a5894b7d8bf517da195c122c58f0489094e3d1825300d606fc01b82a10ed60e961d2970a854300dc07e82a126f24d9c22d819d179a2fcc5f6948d0df63a92129c7a3037e1dd412983fb22562fca1fdc25300d606bc0ce876b2b1e1bcc188941304520c24b1282dd217e0b92129c7a3006e094c07a806b233206fc0ce876b2e160fec5f99561179a1d8425284690c6a57945f642538f4606fc01b806b233206bc3b5958f2c4a094c18886f30ed65c2c4e1806b035e06745f9941304523a3a0dfc7a3037d094e37b824b1d1e094a0dfc037037e129c48b81bf00d606743b5958f179a2cfc28a97451eba2fb428590ee922f06fc01b8e2b006e01ac8cc81bf0e9e06743b5958f2ac22cfcb12877917ea5d1447f865715165bec48b498d8dee1d0ca4049178b1e2fb2129c24b011506fe0358037131a094c935874f033a1dac3298a27236e2a9c5e68081147a558448b91a1139a06fc46280d9071a163c46e952517da2e449f698bc947b2f342cc80fd1eba17145f685231e09289e0ce876b0372466451393f12ac223145538bcd17224df4425831705322fb478c83ce944f08a45134253931a00dc0ce876b24d62f343298a3d2ac2468406c8252947b03f4129498d833a2634511c76b24d6563c5538b3f2c99270e3b58b3e931b01ac0d7874f033a1dac9358b3f0ef2270c483406b8f4601aa42bc3b926d90a8607e82a090a317e463c408b8dde022cb6045dda1422c8219ccbe317ad08b632998a880d700dc116806b0672129c0ce876b24d60b1cab084b194462f9219cc22d006e0ce4253d7f7049e0d6e39d9040867312c41c68037045a465407e806b21f61d3c0ce82c724d62f945c886532c4a47e418b8bf5154e128c14c84a71146234c34e835f06b617742ef83cb0b2218fc428833917d9129e07e88c7094e50c42c59089179912c6035822d006e067425844b588b636b2258c74f21f61de448388d70ed655745f2962517ea195c251869d0d320ee426097dc86ff12349b942a18962095415088572102124cb924253877247e2035c22d06fe00dc129935d006e06743b5877524d62f94b12806f074a5a5457895610b1a3bb40df845b179a161c03580930a2d0e9603783a484a708b401b935d045a0dfc3a7819d0ed649ac5f2865304a65c14ab087790b1a240447f8e732cca0f8c5c842538ca61d3c01b80fd27be106c5f68bcd0b22142c5a58aa71486094a253c6530e9e39cc129d213172108b63b584ad045a0dfc0ce874f21f61de448088390ed6094c22fd561236e6024ac7425384a606743a790fb0ef2241c46b8879120220e447f876b2b1e55749fb8be52c4a03645fa8657151616445f684a726e5094e0ce874f21f61de4480876b08be1dacac7819d0e9e43ec25a86370ef22404463926b0ca650ec22d8252896b1de448088c724d60b1ca188bcc845b1dac11684ad8726563a116c37f006e067411684b5095921762c38483269d12b63a797050ef22404377876b2b1e20e4b82874f0ed60c44ab084ad301228f228ac19d0e9e1de448088390ed646dcc049560896b5e9442e422d8e9e06743b5822d06e25c143bc890108bf117cac7874f06222fcc463876b0ca650ec47985b12ac1117ea5b8b0286e34e3c8d396031dc108b63a78037033a2d9411683712e0a1de4480889708be1d3c1888bf32e0a1de44808653131a23cc2c68bd886e31bcc3b5830917e62c0c188837102262af40f19445282608a428a43718e9e1dac18884b5108a0dc412e951f160b08a4a0944b58ca6231c479943b05fb162ca08422d8e9e067406c82fd2e0a1de44808839112e2c149fb822c854b0c9c152898285fb00dc07d80eb06fe2d943b584b50f1a0f9417e823d07690bf618486f305fa145225ac309006e01bc07d80eb0de60dfc0ce876b096a08f45ab8c86896b0364379874f076a009c2df8f7d0a021bec25084b517ea195c34c88d310725ec45824b65833a1dac935958f2c9a2a9a5abc0250612435c37983e52c012c169fb8b04944717e49f04909aee252ba256c8970b1a458caba88f286ff1d3c1bf84ad071a00dc0ce876b17b22f9459f858d01ea0fc41a883572c4a38ac187822917ea2fcc32b8a22895b0dfcb82874f033a1de44808b57095a2f645f2858d121206e45c88e730cae2d76b128bf492132f943a787791202225c5e189092eae2f32256cb5706fe5c145ec8be50b1a06743a787791202225c47f916331ba116c06c962527522fd43278a8b1ce62c0c5c881b907f7095425688570e760c74a0e83fa96af0dfc0ce874f2e0a1de448088e1118e2f645f28bf3139a1634329943b27e22f34739845b04522e44b5d81b8931b2f2c5e88bd488bf08b4582437f806e067407b837f21f64cd499b971b0b16116c3a7926b273e194c5c8831731510dfe31c803701ee))) (q (ReplayFast.packedGroup 6 0x589c9b9916f1ba111ee3c5847b28aa476e0498be6a3730f8c78547098e121d7c98e93c6a3432e842fa8ba680d7191c3b098b500d546462cd8631020658aa4e6d0a5075200dc4e690e121e743cc382874722ea4e8431b83490b861cd4a4a51758dce1c1452891658e6644967ef86df21ef0ab4012851ea1e71b9c524834926f143a63189082939b42941d4803707720e343b5874721c2589487489cd21df1d8483f8a50a1d342941d480370e0a1dac87083b90a6a26d49a391b3006e293cb12838d0f462d4c53c83392dd62d445fa8779062e1944a584e738ca239ca870c3e3082a283a5e6c27f285927363d18a790fae4d1cab096eb139a2f3286fc1f714ed4376af7949a9d173a2c53b43dd81ba285a112c3dd044a309a2f1d3891faa12f42f184c0a1b727147458a46986f1bc42c384812fe1309e15783dc981730dc605850b184d3dde5dc89ff17123c5463f4df981ba2b226efcdf902b2050c6ef4df99bf2051c7bb4881890a22021eec3d703ce0f7286ac9ff18da32345dc8a7d2f2a2ffa4b9c06f12e53d962f98a649c4f0d4c39d831d063e3d9401380691c4d3c7e9c484bd004a3c7a85dc2812e3d428612790410e760d4a844c353063a3882840d5e92db541d65a78bc6a07f0414bf74fa9a5563ea424a437389260dca81ad37b06a5405e0a685c69fe72ee414c8ade9f53126c3998f649c7f3ea45cf4df79bee38fc80b4fb7a24e1f5a7d4cbd316d22aeca6a8c529f1f194434c93970ced288e6388a2317493d9654285189e3f199c7d14f199852626464a4ef59e3257dc77a90df099e436a78cd2b7257e437426890d89deb136c26490e8987b30f477a8c6c9e0b30f4b4693b519413bd62308465189d30f6231846518793a3eb698be0819f033c3174e8b83ee2fe2735c3090de656d2727c1a7205939366218a569c8700dc4ab4e3f899a4062621cb9f16d2310c73f8bd29c575e843308fc90e0640fa28ec0230c62147471e4e27855a5e84710c2710519255e501897f13e227d44d889ff13ba255c4c544b38966500270dd6cd2c0a1b22709c2811e69146628c92c49c1f11dc25985009c0b4b8c2f64deda23e2392097c023025d37160f1959a9b8703140984dafa2aa1cfa62ed14d2dc92f2e62e8bcb09da13842738e3e95235ccc94994d115211fe68538ff3212e43547b587f91e1925c64b886010c0a29926d6cdd51b8a06ac6d74d63a08e476c0134c879c16388415c8e1a98bb2f2c62e84e309b6393a62ece4309d2437a61ac023093530067298fb3206a3c347f9813f25512ff60bc946497e73a247358eb697972f2c5f984dd09be394a5f9ce4d09ca43ca5f7d15520810dde86a837724312fa63758be68d671b9c38186b294874784b208a4297cf18dc2b1415d8c2231ca0a2c14520d6051c7c6414582ba05147c74be38dda56125efcbdf0d221a4c85d4bdfa0ca1a3c8384b6596ca383c3478e1297af1254b9e92c48dc349643704bd58eee0b1a5e8d0351ca604fc7d94bcba1c243742758e40978f013424d46a78d4e13025e1c54d25b12e5629e858896cb1a447024b57a06e3b1c15e9058969f008c00f810896974acc1ab42dfa1923ecc83e835f05bd2af6a1193f0956f00ac014800295234a4ca5f4a3d9c4e28f2521c9fd0bf631f251ece31218a134c85c4a2f822a2e22513c465156e50f2511c299159127ae32996b0938700a49084953a17641c434990ca84ab51ec12a966906ad245e6b196fa8487537424686370dea4204b17804723d2090c04948878c0a17e44f5485d8b3628bc224862c8f671d2c3a68be68b5f1d8c13787072b5514565e6846917b112d654889bc895b02547cf445fa9ba4d6c07580fb22a90e9632b92ec85430e745a74037806e2f3a129c4651dd906ce31b87451de901ae2d0876127a900deaab87a3006d019e8c9950101b24eca01bc067006e129c0d940678542094c01b806b00ce06cc0df8747074a2fcc25690ad08bd12b637884ac88bf1dac32991b72ac22a9c5c88bed062e0a6422f44adaaaa46dc9358aa71722194c18b82990f1e18cc5f6845f8b1e061483a43a5ae0601aa150c1b31e62019a129c03700d6019c0d981bf033a06bc1298255054203e40748dad08fa5c941a7838d09061d3c3b5970b0ef2240444b83a52aa90a8612a86f906aa0a8439d9672874b036407c80e9096a16ea150c25506aa254c39d94d884a700dc03580670366094c1c68c352f1e25ec18e82b484a706fc0d7874f033a1dacab0926b09562fb42c783a50ef224043298f1f2d5106fe31b8f648367019c0358037033a06fc35081b310ba1dacb858b3f0e9e1dac3bc89011072117a0d9c03700d6019c0df86a103661dac42e81b92e161924256874f033a1dac3bc89012ac2563c5f68b910b1e4be20dfc1b3033a288a0d9c06700d606bc0d99755225506ce0df806b00ce06cc3a7876b04a6270c8db95612b1e49ac5f680e106224fdc329858f24e9094e0df819d00d6019c0d981af0de21dac4e191b72ac2563c93598bd01c24fdc18486fb2f5e20f20dfc06b00ce06bc9d041b3ae06507a033c7a3033a00dc03581bf04a60a843a7876b0a2a28fc553970b17b22f3404080670366129c5f941b38ca662e423488c5119a234444485370a162fb4a9498bd2882128437d869917e9019e3ba8bcd01022c0c07098092c4a20f441b883f17ea) (q (ReplayFast.packedGroup 6 0xc244bd942d20f50f7606983dd140208fc12685a71b5d0f760698a0107ba2f340dc43dd877228040a683bb049e08a48528747192a0f743eb91751b66390e62584692ac136ce6459561182f5444aac4b958cf24ed43288ca094030eec0a680d307e20ea41dc821106aa0c3c39b873b063a0c7c0998afd0fae410464a8c311dee0acc5ca89e79356277450089f113ce2f763a986510b1a501a5cacf17050a615478943dd95fa034e06981f78752305a069c3b90e8e0f74069834b06920cfc72181f717ba2d3ca7f8b952bfa4afc8c54b958e0a1b9ca16948b27161c4c14293150a022e520fbc1f71c8618c449149cf84122ab45238b591e462f4a3d0c51f291507de85283b901a60d2c1a4833f1c860ea475c980d029a0eec1ee8099139e309c012852503ee27f474290df15b629dc6258ecd01023a5c0408db31d663adc73c84f52d7a175475841f7804a149416384bf251e07dc4c589dd140227fc4bf80810d6e118c77e41f79d0a1e846278a5718a260bc0fb86b71f011e8676684631d5e2a043d08a6c9d5f07dc8158eaf1ef25af404096e69d9b29f456f8a2f1d993ae60ee81e107b1273e20a89ce9c870ea4069980d06920d2c0a683bb07ba02641dc90a50e8e390c7a98b4f29fe3ae27a9c6312c624e2cb1f84491d7332544fe8c4b04123ae45568a4716b23c8e5f590db0102582275cca7721be2b6c0408e979d723abc3398ea29d1b2dbc23485b9112a210c7a981f72831390e852814d07520eec1dc809907ba034c06c956d0e8e45d46fcce430b522b4c6e3ce4d041229dc86f80811d1a322c0c28bb69b6707dc0408e791b66051c75b40d381a60f8c18d8211047e2f3461340d3829a0eec04c90a50772034c3eb820913fa310e5e28c4b14ee437c75b8f37010237e2211c0dd00062b4c0408c4281a705341dd83b913fa05341dd83a9013242941dc90f30412371c0f281ed03d604cc06995210b52437c53b8e971efa09fc2118f229efb5fb4a124dc7a14a05341d483bb077243cc04c8dc705064de410485a921be36b653b8f17130e37247c98dac9b8f42941dc82090776371c3c683550e7a1714a6b8f7c9b8f17240a683bb214a43cc53b83b904123df4a6b82b10912170c39a873922024ce41138f2504fa261c6e34f7d94864b1c78b45a9955a291c5ac8bd317d62e5c5f88e9b18090f761dc824f2a6a41049eb865d07ba0d2402693ff0b7e042429085a90c790f761d4824f20820ee439d864f2a6a02641dd814d214a08441aa878d1efa0f744c589ab138a28044f889e7140626c43a9858d062e4a14a6a43ddaa6a410432f82af178a1f5c10490df1e6e3adc7fd900714460af41ee4f7da9ee41025e2caad148e2f4c5e28be0945f28bc63f4f53945a29b47a98a369ee7007413844a5894a1bcc0e782e49d0b2ab45238b59180a2f4c5f58bf1010204542858e849e5b4a3c8ef866a9e273b0456d4ef783c65e0a744c1331d111c5e38287172f8e1b7a772cbb7170a3d4c63e4ad3955a2a7c4c58a95142e39fc5694ecd810207dc73c4e898fae3c5a6fac0271bc2031c2f5414d829a21248528037094a1c141848f7c9b5f192c0ab4afb8e6e4c9a23ecf131e5a37d409c8f72829b053450e814d049e3f4c1d4935f1d1236bc899831905622bec074847d009a4554bb2802695f7093c1d4935f009a0c643b1959725c22bea6d7c14d143a3f4c3b1814d049e0ea49af83190e8e01348ef8daf01fa4d7424b4daf9fa60c640a68763049e0ea49af804d25c22bec3a3804d01e216f46d74e89a07e05326e0ceb71dca37047668e8929b63bda81fc24f2a693f4e0a6824f214a3ce6a9a803693b30c5c8c149cd83ce1e7a23dcf3b1e710536b12814d08f627344ec447b829a4bf47e9814d139a11ec81f516f820a4624a1c447bafea1bc418c87631d6a491c135847b26be4844126910088f71d1c08280f108f52fee2c38bfaa07f40fc954814d02424294258503f9fa6053418c89cd0b0e4adc75a44b18ed61e8cab09559268e12c4163451780de145a7e9c14d0e8e273418c92a91d6a09ac3b182b1214a4b64bfa8121207e09346e891010e7e45bc0d08aa78f461dac8db955917222a9c7e98beca07f05344e683191d6a09ac3b192d926be61343c6903e896b1e8c25a52d9829a4bf485292c58ed61e8cab0934717ca1454960ceed17e9289eaac9561144e4d1a95fc03f0986140454882c6a56f401413d8f34a56b5cf42e052b38e1e0a42954d67b029b429401b90e1214a00dc93a814ca433484c11f87471509484e382874724260d349c593bd1fbe4b04399861b0f31484e6188351232b1e34909414d829a429401b86e70e0a27343a3913318620d4c970834f0f1a465408280f10dc2496488586df242643dc29a9508a32b00dc3828ea51c5e00dc382921324322a16528873316bd05368528037139a4aa4542919501fa053461897ed06a14aa68528b53006d2a1654290a5006e438493a529394a21ccc9de8fdea4eb1c149de8fdf0e665252542d0a5006e1b9c38289cd150a0084012831d0cd258b436f878d2426147c90cc535058e1dac3d19561268e2f941298bf4a427192c8b94a85a2661b9c382921306a603e407486e1150a009a909c73b16bd4846bf6919ca07f03c40828747004e477c81f51e1a15a1f5a23dc47b004d3746318859b2c4e37449e1962a9ba3) (ReplayFast.packedGroup 6 0x4104026844d2bd219346fa40ed81a6449c076815f01fa0cfc07c80d90e8e0df403784ad06321d8cb2a84a72c261402256c0ed02be036407c80fd067e0df403780d3095a169411f85a70c96559479a89a90e1e273431745a581da01bc19f815f01fa03e4069828d1c420094b6893610f1a130c29084ff2c56192c9598fbc895b03f403780d30e8e18f4256834d2aca4af479a44ad851a388401296d1287d0df60a690a52c6a0df4211c2c707774d1c2128a2686fb093c37796c0867f034c19f8afb2f1d0cfe1be80d3186249d419f437d81da057c07c80e90e8e294438286e70e661b7c87b86e086d70b1c6099635255630f412a837c82bf034c0af935f01da0c643b18417024a5de20afc0ed06d6057a1d5ce4304ab2e544669561113a458c63e415f82be09521aacff3193d057e076815f01a60d549ef82c7092a13042c48ef486fb327c5dc8adf18fe327414c84a321150d56127885706ae1cf439d831f0f161e34343928d1c7909560af90a501a647e4076814d230e428412a835506d74e1c0ef941a86ab0d542d48339058e41340fdc42503f50d566278c9f177229f45c48c8d15be3a6c63f4255829a057c06991f9230e429485080ed15e23254163825504522a8c0fd8b950d6e23145de8ca1191e31444e88ae284ab053406991f9214a0d4c1ab830f0f1a405c22d81fb0d6e2ef46508a811902323c6288e6915c507ee6258c8b2ab2142caf18adb010229da0afc0d301e347e4618927506a503b6069912703f61d1c076815f01e20c643b18355169e38bc852820901a605344fe852106d63ad401d803f04aa0df435f436b849e5dcc820878d163d0d56b1f94552c6107ee852815f01da03c4104876306322124069814d0e8e4d7c8ce823f049e577c6e88eb504e6449c8f08727082e07ea078c0d3224e0d54069814d214a03c43eb836b048e0fbc735436b84125214c3389fd1896273c56d8a7721be530a078c35502be03b42cd963f01e204143189631004a4ad21aac0d3224e429406991f902be053410493790fae0d5464a82591886204c04d801b1d110d5606990a082bf057c06983458632105c12ac76307560e120afc0ed01a6057c1a2912701b2053485287d706d655b406c80d3029a429412a98670b522b4c6e389fc868b057c07680d3224e041485280d3029a0d141aa824707de5e3c18e84ac86ab55b406c98671bf10d1608280f1049e2fba0afc0ed01a60d1489390a501a647e40a685a92142255c0af833901ba29da1a2c0d301da449c06991f9214a08240a685a915b60d544ab8a7721be312c04083452bbe5d047558ea7072a2e3414c8b4886ab034c127834586a60d5c39e97ec82bf057c4ab85a915a63934746833884ab0fbc12a40ed81da034c1aa8345068639ac61880ec86ab03b406991f9186103b606980ed2f1e484c07680d3067f46541a7422598fa436c25196e881db034cbc7874701da08947178a84844b034cbc78747252603b4078810524b2034cbc7834f0f161c1489241f78a3e1b920afcc7f13fe43542fb8c6c81db034cbc783532432034e069831b284203b2069c0d3140203b4069824707de057c1aa40ed83ee034e06987610e8e03b41f1831b044a191c2d0833f2792079490d433f81a641fc112c0ed06360f8c06983b90e8e0cfc1dd9421044a59141eece2f184d0eee076831b01a61d1ca5187a0867f03b418d83e3042208fc61380ed179a0842076c0d30e8e0eec211876101da623c19f83dd01fe0d2c2d287393111169687787610562584cacc96191bc251d413e85a50a02050475245a5858e168e25e8a90884703b406987610e8e43bcc478423067a07d459d85a31c0907d62d281f48847034cc4783bb07e21d841aa873d311103b61dd80d3049e108c07680ff17dd108e1f8891906aa1cec34187892b110f7657e83bb8752034c3b083b907760534852874701320f7434d90ef00d618f4211834b069238bc01d878f04e200fc145870d1d49108e21189fc8e4f2f144e24423aac2108c53b4103858e26d479281028d37303406944a58b32623cc4444258d6e32621eec3b901a6093ca9a904127ae1ce432e83dd084a0d2402693ff231618f432680ce884b034c3b0824f20824f5c99c87390dde1d8478e8eef135a4c1a1eec24f20821ce49eb87611f12058688f96e4820728b45408a3714ca29bc5418a7d12e21d4c18b858f13d5034e06983dd067e508406983dd06960fc4081815f86121292081c0d307ba040c06c83a907720eec0a690a50fae057c31a816106d7325412c81f916b2300c5f58be1172e36cc18b87530ca2409a12cc9a7135507e66258c6708d216ec44a88431dc905861f893fe82bf0eec06983dd02060ee43eb814d01b20ea41c690a50e8e05848ba815e82c3034c1ee833f06961bbc34d415f84b20ce45b785b71136225444f88cb11be210c42588a10fe238fc517815f084a3ddc0b0831713ce3c546418c7527ce2b3a0b0c9b1177a2eac5d78bbf03f2344c3a981150a161c9c0b0836b0f4e386a517cb4917122a545be93e71719057e0af89ff134f26c418b89e682bf057c5178115190631d456793e717550ce65b88c5f18b631bc6368ba51cf2269c18b8b0c84b32ab45ac8c0317a62e5c19c8bf1180a1d4c12c4e7996e231c456494d5174936ce5f5905b17c10f7606983f107ba091c10883551403)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34c07885350b0e1c1444080931066263c1a840f1a14a053406e803b214203a41048761267203c408188132112287cab240f196a60372074c0dd0ec2034c01d81bf27422d542cc80e9069a0412074c0dd2952034a06ec0d301ba2fec06e80f101b2053406980e9149e03fc8529635094e5584163934708ca16ecaac8a27112a1adc4258bbd18062e2ca6a8ae281e3034c07490290c66037401d80f100de422459d80f98c96066cb7a40f1a14a053407f80d301d2293c01d90a12ac24d1c3a386f10c661e3c81480dd2c6a0b1c0788465045208fc1269741068219ac24d92a5211e2e5451188cd113a557c89740f186a61cdcb9280691dee05fa074c0dd01a603c407c80e90a6a161c8d587050a2e20cc23a936081d303c406e80d9029a03fc852963501d2129c21140e981fe58d406e80f101f255b407480d9214a034c378814d0e8e1c1461892590dbe129c7d48507192a0b1c0498c8b2ac2184c232863f14ee3bec7f695371c9d03c607f80dd214a00ec069814d214203c41128161200a161c0379089047e093450f8517106611d4bfd4161829a429464a9635058e058423283530452305c645422586722f820b0c7371dee3bbc0bc40ff81ba034c01d80fd0c6e377206ec0d30076093c07f80dd149e40a40b082250b0e2204325918b242e033a112c2c720ea12fcbc98a9082c3037401d80d302c240142c38e130449058606980dd2052293c07f87d7214a053401d824f192a082416384bf02c23a3c2328259205a10a486d425995b60964aac82990fae126c00e801b00860acc74490070852271206ec0ff0076093c069814d214a037480285350b0e1c1479a888101260a044198b4a81ff00ec12780d30e8e4e845aa82c7067a0d0c07f91910bc64e3429d92c711c903fe19e948501b2034c5aa803b049e0b1c852814d01fe45bc01284bf063e322c53b8b851cfe27f219ec0d30c6e00ec6ee431f977a2d244d88bab04b204542518fa0849f034c378824f138212448404259972e2d241ca89b0820b1d1c12c81052a124694138425981a618dc81a835329d20c74138422581a640a431983530e7a0c7cb928e3d00da121402893150a8213f20b0c209138e30bc80f8225216d00ee06983a9007603d6c558aa880770ee41d480d3029a42943a3803b069608fc127824d04fe0d1c19e80f50ec205845e693a1200a4ce410480930205058673890290b4219acacc40f580760d1c13f824f07720ea4069814d214a1d1c37893a1200a1e3c31980dc8077034c3a382590de200ec076c633215a1e3a01dd0a5029a2fe4852814d01a60ee4076816104b21d84104874713fa437c07a89b5200a14d42c382850e0a2204c47803b012636b218cd327056103d607a89fd1916558453b9795176d09660768161214a0ee41d480d3029a1d1c3eb82090de2096416380dd0c6640a43c784bf06920c646018beb21b651da18cc7d713fa319c86f8f5114ed09668028587050a3cd206ec2090fae325416380ff13fa319c86f8a7708ca037481690751e6d0586069816127420d24a544255a58e0a2a0fcc6752ab223145db8adb21fe2e120b0c0d30c6e42941dc814d16aa4e841a48f330b86123c39a8eef0412290c4fe80711e2d03fe4e28beb0bf62ffc4e28b5918062fac5cb8bf10ea6194408a84a3062e2292076c0ff06b603b207fc0d313821d848208a1d0e72058207aca47138a2e5c86d8be110022fc2076c0d3138241047b7814d07722704acb8491075241043998eef143a4b1c32f98e90e721d1c99c8c2f17de239406b8bc306924af2069c0ed295a034c2d280d3224e03b41f880d30e8e03d418c87632ee646eca96984d2c2603fc97e87631d6a5954b4840ff81da0fc407a984d047e08a40a6952d237603fc2d380d306321d8c15887472ee6584c49690a502be26d41b5908f122e0d548df8de125c60df207ac0d303f242940a6824f04aa08a42d380f501da192412c82c70ec212cc8df4259a68e3c145fc88c51096237471f9559145e2edca6a8ada84ab16a407ac1f9049e08a407680d304aa03d412c806f2a5509660fc824f045205342d390a5067e07e412780ed01a608a412a8f450e7a03d44cd4255829a169c85280ed01a6325412a955b0fae0eaa12ac0ed029a42945218afd02be09520fcc5a701da0fc4069814d214a0d5c1a7970f27d2036407f81f90bee263c16389b5077507e60a680d301da4fa41f8834f061e0d5c06c970f214a1f5c2fb8c9504b207e45ac8c0317a62fac5ee8be08bef03b406983f106b60d3a2f8c50117a916a698c80ec8b4f03b41f880d30e8e1b9ca4085a518624a4c97045a594025e3a076c0d301da0c6cbc79133047e0f8c61390e101d90cfe0af963504aa4d1a0fdc4a31f1d07d662d8c6f094630520afcc3d28ad03b6069815f2f1e0c7407682b512f503b65a980ec82bf03b43b0874721de057c32385a10f3a079cc69959f03d617c20afc0ed25fa07d419f80ed029a1d1c877918702be1d8406990a503f60b1c22684ad80de5cda226c747007638bc126803f1c4107d607692fd03e90df616394271e0a18fc46291851896322cab08e152ab107d619f80ed029a1d1c877918702be034c85281fb058e1d843a3837d049a263c0fa8b3b25c650021bec353211201b44c741fba68e30f40fd433f981a03b20afc76101a6093c8508a1d0dde) (q (ReplayFast.packedGroup 6 0xdacb7c893513522b5c5498d13072644224d4c23301025284a1488cf0af6210492995d917061a945a24935945229cc6198a109267262401d82971632286c0548b3505870c3438395ff2b5a2aaa054c65100762a1c040893512660ef420c830d281e39d41638af508c6344c46288cd119e2374444882b27e615ec9298b3705321b2c05482c29313589418689a913560dacb0f8779120220e47378a1113124fe454949ab875a1034b2d49a980762a1c50d8b190102026478649a793ee29c49fc8b7e896f0a5c3798fd71cfa4bec1d683bd2b2a1b5cc4f84b7125926564fb839f1665264618683bd281d263e373910c931b0ef4186940f033a25ee373971e92e701bc1464971846602047614957860e0fac3768be30d7a4bec740492d860e0facac290bf05b92466a16819c922f037ca52490f8762243a28ec59b0a391c9e1b2872686370c9418d46678e8a59120a8c78d02a11466333851891d71674938438987124602452d6ef1911227e83f8a38910300eca8f485d807649ea42bc2f91dad212632c8c10900308cc4c847f1808a2c923d9c74125e51e9e1918b6c8e4f0bd46de471789ca3872372c47725991b861de8f7a8d9b1f5c86446bf8e9e2bb2343d42d0e0a0c2c207879b24a21cdc39581e90c963b6c8ba45f58bfe0ee228bc29915e9122e5c195bb192d11fe18b865107410eae11995ba874317d42c694b286a76334a2a4297ab52022a0c6c39f137904a61ce83a11331022e820873b01160e3428b835300761dacac7839f01d26192045c129052e022cba890410e76095ca9a83f327fe50840c68f62852f022c7c493d706a6022c24581290a2e00ec1a1876b20820a5c9e58bef2e2e4bf43eb42978dde1dacab0958f135a0eac06c818d1e39062e23f84932e425acc8aa9626811704a40c58f570115062e377812903161afc14b86868d7f062c09486ef2bd211fc2499712831700ec28b83530ec60d0c0c593d70ed626d43a18fc32ac26194ac780df1ed5062e9eb818b025206e41a982b10a2e1bbc1a195a32d820ec4024974a8c270ec4864418b82520d4c0c5865b0dd21d8c3a1837d0e0a275436f87990826150c31089b3307904a6094851706a600ec1a186ef0d7e54d43b18613267244acabe8aa68c2718c430946bf86a654d42fb469ba1f60e741a446138dde44ac1fa94368bef1d8c2f1c4112b610f561ea8c2c8b77067c42e45a98b324a9a2d3c26b21c912d62c692ec894f16449764129a25616a4094851700761dac25a84a7132a0e74b7644a7807604a49eb94172ea254d41a182af094d12d601d81290a2e0d0c25a85a682530d4c820873b025216861c680e88253145c09483532a6a5d4415793d7282e00ec1a185a725ea0ec4ba541298b760d4c09487630dde41049eb873b2262426424f87130b4209e4a4f45bb8a2e0d0c3b585a92c6a55743d18be517ea128c26090ea8b534bf41a945a78ed6563c8db83b92ac116963a6874b0f660e7459545a1825244c40f1890e852f1ce414b984e8a2f0d4c2068353075a145c1f68a5e8a2f0d4c20684b31f12145c25983530ed61684c3087d68a2f1694a9a835300760d0c18683ad0522206428b92fb2971169625983530b430c34b964517875a0a2404c9451094d13f6a4d9379271a1124b1f44ad875e03dc10384ad30aa05fa259c30d2f1912b631c8e1889575c0494e44a78216425c82b8f0d1ed60af43e1435586aa4dca226d11f2319108e323943487e30fb4a4043ef8e6a4ce20c9c48b08f2064a1f1c63531890f76543936315e90f4e18b83ce87770fcc4c643b981c20eae9f195710ef10ea63239364872b0384b65980886ff396c1a4437d8e0a5f0a1b5c74b0e9e2e021adc3e10812283a1abc40f0f3d0d5640f963e86a73ce41a993d720825d44186849f0cba63a402184f9092d0d4e79c93d70dde56a41868f892bd209c412a83bd05110d4620483e10dd2196cb1b94ed08710d3e47592b8869b1e341724349965217e458843478ec25bdcacc43458bfe54021a1d53503390c6e3b1831a8683163c645433fa3be096219ecb1523490ce6319926c863f2e7c2858bae863b1cfc113910082c3058456d431b882e04ac1c542d393ea142c4ee41d38c66074a12cc21b25d1093e02382d2849b2b0c55f8ac50d9a39ca123c603135d090e1218a590b22296a11fc23f12f1090e2c7858d14cd08fe2fe8a68844b103c1e9421184222de43a88b8a84231d4c3aa8c8083f30dfc12141bf959e0204620419bab4231920b0c9890bfa2b2a0a6cffd1f1604fc70541058e0a1b9c3714103a2aa398207fc51b22b103d67e7819c81e331ec2fe89fa81a7319c2348c4a807758948c3803b01a60ea48dc40d381a603d4069803b07c61d1c9d09459063603c407f8c2707ba009487340ff86360f8c108823f184d03c6870803a81db1684acc403b81a63cc401d40dd8946274a01dc0d300761bc406e824707de5e3c4bd830909561cec18e82b50e2e0b9206ec03b068a0372074c763152d037606986f100760534852874701ba03a40768b5301e2129c256810281e300ec06e874701a61bc407680f116a603a43b0824f089903c601d90a101d2429406e8761029a4ce407880ff12e6040e9a39561058e119464c86510d6e07e4b858c8b2806556207fc7610632034c3a38e271862528c7ef8b3b0e725d3a078c03b01ba) (ReplayFast.packedGroup 6 0x2a4a245c24d08fe24d416183a10cda2a6cb128a2b058e122c72d8acb11f217e4aeb448b8b3643a456585f90ef23f7448080d9118e5b84a82447f87420b0cafd86bf049a0e8432982c315da11fc57a84b7068b2cbc1a2884f0f6a164424544b788fe18dc2cd83dd12021de49c7908306910f7642688e107ba303c98d447f8a2e2a1a1d0c3a1108e093423f84b716d60c44b4d8ac0896f17f44d384b68bfb0b0c3b58a29077228acb2f447f96420b0c3b58aed0e9e11fc515966088ff1de4480942f14562c421d0c24d05861dac4c986f907d611fc4ce874f06220e84a098229134e2e8418382dd052662ac72d8c572c6a17f43bc89e11202604c4269868934f0c443a7865330120ee441e883711962bfc3d743a194ba0c443a786530742396c534499d88fe264c1618a2916d61dac1dc98ab2cbd264e12682c308fe12dc49a8ac10ed60ee45159230926b5be4b4d44b794520c44b4d8a108917396c594424d8586093437c848b0e8a3efa245c24d096e122c49a8c6514ea0ee4b81819a926b093425b848b18ca29d45da90851cb631ea25bc24d166e122e96882c2849b093424584b705861bc48e887050e6a1ccc36f95dd0a7638da47ccad715262b2cab18ad08d4b041c94a448b85860934afd8b370c4e474438287350e661d243b093a70526469c1a48779120221341a2ca1b15da2bd44ec8b2e849b09341a2835b15b208cc5bb848a868b0d6c59b424d868a11fc12684b795b208ccb12848a849b19b425b874f0d4a23e472d962525ea0ee43bc8a99049a240247cc3110e9e39bc11989011cae1de472d96252d8e4682352c627058512de72d8a0d07722daa23fcaed0e9e396cb128b2115ea2ca423f8b34868b286c5148311068a285411984b6868b286c51483110e9e0b0c52e8a11146224d411988f91482467a161c66d00760b0a17bc46506890b0e161968105860bdc35a819d131e311a17bc2f7058602a411486a506220e4c72b8c47131e504c62446a585862d9a1bfc6a527e10bde58c82c38f460b0a164c45b26cd0b0e161899d12660b0e3b582c3167e0b0c16480a904522d441888e5716b90b26ac682c385ee0dfc164838d1cfa0e4c1c6830d1cea587c161965d058e26a454942c985920e3473e42c9871a02a4114830d1cea264c161965d058e118c16488cd119e22244158a8715ea02049f9857b058a494cac1499394762bb21bfc2f701520dfc1148993134e0c44a0988990d0e325a4d3c8991701264e72b939906225be446783e108122104c08833b01b626924c4d28f2ff90dfe054837f12e3589459a437f95da1d3c114868b2732232c483877906fe59744c4487baafe096a2bec2c32cb913be2508f8e896f504c53a42f794360bdc1c98a2885ef02a41148a290622395cb128a7281530bdc054829724d50d560d783f485ef02a4b40803b0f46269c09a8355071a12dc09080a90ed61dd43b7958f236e4bf417b940f061202644b895a285ef02a45f284b7236e04841ac8297058e16bc2318bf5292e194425188c5119a234443d89930d3213c4277825d05ee016c2be828725a60c2404c84c12b46020475e49ab8b222fb24d3c03b0f4602a41aa818d831a2c0a2dcc4690b710d561aa80a92d010d5601d84b706aa1d8cad88411096e0eae209876313a90d563d189ab0e8a12dc3b183ab134e048405495570ca62e44189969b2b461bccb12830917ea1d2c1aa943b31522314467858b1082099c90282dd01b21e344d84355896e02a45c891b70ca60a5c22d8463058e1c54b9686fb06aa30345f6916117c926c6976858b0b8517f606d85fd0e9a3f724d5c7a30756269c25b812101521dac5c895590ed646dc28a956128764fecbc549a7acf612da4cac7450dce292452844b781521dac01d8b3f096d2636590938d165d12de0548037096e1e8c5a8962506222fd472b82332b46255e184942c913f1ccc99344b780760eae054958c85430eac1c982a087572c041cb8aea8153226425b868d096e0eac4ab83bd015200ec14b876b061a503c73a82c71e3217e486e8a7116662b545bf8bb118ee32141c98761113e061415893391e363f324abc297096e0eac1de80a9061a2634a07895687570fac1d5495780762e1c18683bd1cea29c45998ad516fe2ec4b7c83930ef20ee44808c61109a255c78d83cb07ee1b824abcc4514e22b540408c91058e3c7c44f80991dd6128c63b44b7896e1d8c1d68e77201e0a5c054803b061a3894158809915aa265478d9038896f02a414b89a7096e0a5c0548956934f255c4b686d7126602643438f5d0a4629c46228ad519263214040850b1e0d255e5c389330076239c496cb330ef2240441c89a687570ef418389571cea1bcc801836b8d7a0ad2054c899125a0dac3b8830d07563f6c1d580a906d60a5c1de830d281e0b1c2fc8e752df224d44d58233135226c462349a988c626a24d5ce5b159502a614b803b16322cd40548a1a87570c344d589b32c3e26f455c8c4707562d9a4dec9b3061a0dac04c8687137a0f8420489c1a7a63e424dec76b2df224d44b8897502c22b6454d90e90ec24ce42918ad1030a3fba4d9c36b0076262672d965086d758941b5892da01e1bcc496436b86d624ce343819c86d72624161893313120ef4186940f1cea0dac55c8c47173a08cc7ed83131363395c1c98b6686d70a5c1638fdb08c6))) (q (ReplayFast.packedGroup 6 0x546c2b140f38ec60632028c68d01e600ec1c6826900a203ec07583790b4e01bc1848663012a0ed4c2c812502fa07740f081e324a251ca1bcc38d0faa26ac1c6826901e6014421284b106f21d8c1d9899506f226c427e437981d603ec3a2844d0b3a1d8c4ea944906f224d225cc2233181113607580fb20a6435c8a34425871a12e4028c38d133a09a41c6842510be01444d94425871a09a43ba844d01e626c418484b1224e1d8c4bd842526e62652212c66d058e48e44d48425114126a6318859b2a891dd618486f30ece09bc9e2828921ae217cb8f426981e60e343ba87630c6e1d1401d926d07ea104c134953e8eeb03cc258838d13521dd24cec06f133926de13789348eeb1dd44d5c64d26991dd689389ab0ec61d143ba8993132b109433688a1058d1dd601d91270eea1d8c31889230cda0b1c62584632b1e166c31880d90e8a0fd44ca962b2c7e5564a2a830f2b8e2b6a4d5c775097316bc2af985b0972414a3bad1270076589422684250e8a19b4163877513261d8c450cc4b19162284aac49938ec64bdc52848a188c650eca4688c50df646143cc863f309231f23bac7630e8a4dcc94788a10642104c8ef87752c4d22869b992390b3618c41fa89952a8911362cc844d26cd03ce7ab80f309620e3445083b3266a26ac0378992935726e4212c425185d22861c6866d01ee22843b189ab136e1cf407449b78e8a243442e49ab81ee217c4d589b3ae4203a24d5c0f700d2123cab748a189620e348938adb09620e3489397470ec646643a2803b273e29446458c4b2b1e5564119850b27e22af446286fb230a23743cc93e70c7e61245d5477593aa19aa3b7d72b1871177e025825a8bb31934a1a44b1896216961c690d2895b07940ee983884d309acaf640f3895a57b401080f707da081c079826904d65c42258c03b096204a22d0c76306420f9c209919689634bf4258455f864609ac8d144b180761dac258958e89df1bec77344b18f461dbc2d2855f026a12c4090876b2ac2568c5f282332c4a16845fa955d1dda14d42c3845b0df613bcafc45a58abe0c6433682c7026a16bc2d0c7750f461dbc25881210ed6563cad18bf517ca08cc3b1865109464e647c788c50df6212c45088d10ff61e6434e83f7082618fc5c885df0bb2480c93483ca8abf157c33696252589157e01d84b10242157c2d280990b412676092817a8b4b03dc7b845a18eea3c34b4091b70102568a2afc5a5096219b41c6878d0b42157c037825b042a264cb8a83f4932703dc63445a181524cd439e85a08b4b12c43b5866d071a264c2d785a5133a1d8c16387a32d02563c9258bf517ca344c7858bed0ca223142538b90933b16bc25880a90c721d143b5866d0f465a04ac795a3058e4e2c9cf8bf517ca2fdc5c8823308c60ac42518299207a447c81d499389620e34b12899307ea1d8c4d149938b4a1dac33683e70f465a04ac782c717222fd45f283132292162c2c88daf17d912c601d84b08ccb1994a7d975e8963403c258485190a230aa331c26b047a0a22258c12909620e34137830905120924331838d096209bc184828f00de16ba028c24900a123e60f181e126d512c697e899311f204841c68957096201bc100c201024a05f24c9c8f9132662ac4ce499391f20e340548249082e049407495af064a078c087817891f30c2437989ab0d3619b41c682c7136223e43eac935024a105c3ea826b132526c61f28f0a91f316943b587a311f2563a028c06900a126ae1c689a980de04940be81e103c656ba4d3c1e302f926760908763264e12c633684b080a3023c07d848f00a1264e31b95e0926b105cb8448f9ad022fd45f28b9108c6194468986150626231452489ab0f5d0636209953e825304a40c648d3864609ac1c148a3acf2615a143c2dd29f60a1a3dad1a7136e106a2d3c481271a1be431b848100de106c2e088eb01d61ce439e95cd21ae09ac2d38287304658ba3b9c41702560e12245c253091602441af8037061248cca0f448b8076589424542c38e6a1ce4161448b86be122cad143dd907221341ee408d8c760234a7346a584060fb49a145fdaa62594225bc06f02f90aaea8993a70556009a079c0f32a0d0fa60f280c72cfd091e1238ba087bb481477c920286bf094c1a2c40f07d10c662c384b684a7003c3b9876b04a6003c01d8b3e85870c647ef42538076003c3ba800f11f20b0c12986370e8a003c2fe83930e9e19b4378913f0d4a2cdc3298a8715ea28ac14c82c7068a1bc4b128b3515ea1d1431b913f150e0a64329859b21060f7459488a311a6128c773869d0df60d7c2ef863f06ad1a96129874505861bc431b913f001e474439a87331fbe0ab400e80210f6a1a92129c00f0bfa0e4c161866d1cb6589451582c716422ca41298b3491f30e34423c61d2c6d17f62fe800f0f6b0e3435fc40f061a3dea2fec00f2c3e2bb2007c03b001d145e76786971e0112de240934e849b0a4c824400f849a00dc25b91450586093401b86270e0a2d4cb12851714f20b0c12680370dd65be43d18b9116a228fc5f68bf517ca0614328859111ee45fc45b863f0c32141c0074517849a563225bc24d2c4a568c126848b8ed6563c3d1823316a256ec5fa424d858609340ce86bb0cda11fe16383a18e0a14d2126c03b05860e843a28637294e0e8416195fb08fe093449a848b0e9e) (q (ReplayFast.packedGroup 6 0x88400e83bf00762d0487e827904ea274c4c09041139e1adc58b8a2b012d274e01d83bf077a26841d68af3022a396c59649c7938e04fc64349cf877e00ec4e78b3c93a33e5c11b8f9a939f0eb401d835f1665273614b808b0ee661443ee8270938f38047fe9013046e40224e2d3ab004a37ba489c4a1138a09ec1408bdf20a241bc48990ca938b38cc3478e30937b030c30888ba8cdf069c778459d8b3a2a322d3c3ed2ea90996132803b161d09964de8bc104ca598c5ad4265938a26f45e089b71836099460e87530cde2e642d38ab10dde271c610981b0df61c14abe8c1f033a195c14c86cb210e238c1de89032c821de24e3c9bd115e2f022d3c9b7183626f45e085a71842028e051912a8b4f26f45e0840f137a2f0418583eb0b4e10e2337c9bd1782102433789b7183626f44cb8bc093830f84204942d1381265e3778409061a57a4a16899681470c1c12580a2938b0e340288b5b0726449c61049bd8f46463c61049b985325d2490243d1a49e511a132c707137219843738fc92f42497c1638f852bce446429d937f130609941e88e2a9373498461089b718365874c0d8036936f19b416349b38cb2592c14b49ab89a626aa4d8cf691ec126ae55b80609353569453b49a3ab222e124c5d63b07bd261e9df871493075d149288fcf0c96482a4a5d3a90cba196c290447980b201e42b791ea87cf076c0eb80c9303d06560dc82b083270d7c01b408d842e0f9c0c986f10b0e02344bd89c90cb60aba0c9c19312f6012c02393bd1316261a0c9c3e7042e261c7e78479283a260c9de819303de065428f942d0e1e252a4cec143028e38024c1c9870dde5532201c0512c650f9e9de89870dce0f9c4c1840327fe196ca45863926fd100e4c389830076085c4bd85df0806262e00f898a932b0144583498ba6de1e824c1c3e7042e18ec4c1818f1bfa25ea4c3c1b92e81260e4f293fe92f7085c01d825a904b0a6416088252d4124466dc88808a33196c15494d90a3258ec4c1490f84664aea47cc693203122862b3852b1209226e3f2886d0bae15d47d894f28b5f14f4b7845a783c2078ca6745a19e2e261c2d08f93029e37522d0c98721e23722277cddf1c71113600d8c34840313bc25f40dd81ba0484b208051219103762d780dd224e5e4c2d341f58e1e282a06ec2012cc601448938a431eaa0e0c26090b701ba266c0fa426f903e041cb9091f48403014410081212c824322100c26f2cc601441d98a43098242dc06e85a104023d5ca0f844c84030ecc521826f00a208042d3c0511486130485b82c71c5a1364864420184f609dca3290c9209e080456f444d892a169a0fac1f5089a61e4251987a81bb290c104901f21b631f486f80dd2dd1203e02291da864b0c948bb408b9cb2022a3b9c7fd01151d9ea6e808a8d37622c4c543838e6a0e0a2d3c15f21611696010801b04b510a6832857520d9102e2838abc80a300ec02842db903e518a094d0d705b5028e9ac829680a3014409498630cbe5d6c37983091f0e092c17280490cba009ca9a838d05125eaca7d80a308265d9a028c3b300a204a42d39346873b1bdc3a1913e83171bbcb674129873a062c028838d0b4a04a48f18e6301d1062e0c595eb00a20e342058b3d162e1bbc73189ad0ec61dca205c38d073a1d8c20586ef1cc61dcc4d6440babd6014456f934700a2102ca1a864b19190e760c595eb071a434caae418ba5fa062c2d281290ec60e344d1818b0b4a0e74262805123c6589437787750d3657a448782af024243ac84b84a308510e76594839d17c910a6544839d101d107e37795e909225ad21bcc89b0cbe5df20c5d2fd2bd6014464a9625193231f4251876315b61bbc262838d21a657a45fc83790eea243c15784290316107a214c051192a589464c84c50dde1dd41c690d317f257a463e84a30ece107e63388a10852107c81781e1219d1d9e6458c9b2c4a1bbc3ba9707113617dc6258525176e142c84845bb8ece23e4af3418b8dde57a4318976b2e0e4e44524938d004e16ec0c583f4921f1d8c4ea837d08260ab247cc26f28f12336861810b1e8d228697e9634881701441c6966b2a7a102c7a58e2517721bec53e8c9d31ca327a44dd01d20a64cea22fc45f052d1f563a6874b18f11dd67b796d90d011d76b9e85608cf7570433d468d90961beca9d92988cc74dcc63345a7871a4c822cecac901c2285a27fc0031e760afc7a044ef903e3e0a258c2e91221123e50b80db131512160c28b3088eb0614901444dad062c5a028c5a500a1109645181010912613a205c3ed0816591a0fdc23303f50ed637d869887071cf41c1405180a21d74ab3439b8d6e04920fdc6b703f50146258803b00a20de21bfc8eb2e26123c08085c886f32fe44fe839b16710cbe119837e84032ad435b8ae2824b16342f993ae80a31a341c683b500a223e44874051876a0e34037805100760cbc184940f082e049407495af04020c940f18f94865f0e3402883b5136e1d8c0378379065e161c29a893501d2268c885814109fe11d42429720865f0ecc01d84b11c86563c64c865118fa2b6c2c68751046619e446288cd119e1ebc44e8841065e56e21dad2fd07660ed41bc84652ab90ed602883b32c6a12c433682690b5e1d8c1638c9918fa128c3a8916322f6226c31f88d709de1e621bcc05104d30eccab0418da4be) (ReplayFast.packedGroup 6 0x16241c385ad271a147c22a8523229e009421f84570b8241940a79063124a3b1c01a9065098a0004280829f1ffe02b4711906d03d207bc0f68fcb20c23e340d3916d030e020c1e382b716bd0a7e0b6829e870f006400085bd1efe41ac8328441098a13e423b83872232053c29f952103ca59d489189e88a7f3834835842f1f96078c0f68fff1f1a02cc6e14387a91600647bf844109f20e1a235d87f0c110e1ea438386888300642c44387a0de449c3568bdf0703067464c40199a9623ac1c090650032120402685bd0a9e123489098372276491c0d7885d051a446c07582890e1e0e1a00ccd4b20c638dc39a873d0b3238d46ec8e0d005e131439a85990e7a1ce483585290b5a3bdc7ff800d00321ee429f886520ce110c2364381a0d614a42d68001111a418c26484411c4641b40f781e903da0e047e58f8d018a175408c87e70fde2194456846b09161822452c4d70db92236246848120d60b1c43dc4d520dd215ec218fca8f9b135c2ea86ddb15e40322b6c265029f17542e88f8d029307b4836414593da249c4f84019898a41ac31b85290b5a352c017800d0f7221949d2846d20ca110cb2a9067114a567436d90488003053c7ff856d000241a409a911b029e3ffc0a48f3f2f2600fc27b803b20ca0a7c2c08019303e031c0a78fff03c641ac2f491270fd900660a78fff036a3f2c831844100b241ac0a28ec7006a01cc451820b03c6077c8368f8d1fce031400c45818216041c06685c0853f1e340e3820903c2297a11dc24f051905263e68f8d027a41aa000c001028b053c7ff81350b02519401d906b0fe23cfc09e801783be3e32000c7cd000205147064001829e3ffc0f0906103c641b40ee8fcb0f9a3e3402a8001002e418c76380b100e604d4021828100e241ac837803b206e131427a813d0ba6419411d8f3f2daa052408584812a42482c833852d23a9052601980b10346055c985829f20ce41642248148847741c45ef88568003417c00b90631d8e02c4039814f1ffe04d401d823b0b02010c83596c3051213d483280590ad21f347c6813d1e7e5b54000810702160084477848710f60adc8d882eb03c24182000c14f1ffe005c831906b027a3cfc27a90650baa15a402c813520de00ec7638d4b03461b7482c82170dca562c446922d0a520004351488d838e071494847cd829e1b4e0ef8ffe8d4702c490380848b03053c7ff856d9c1a077c0a2423b826a1314b614017802e07fe26e906e802f3b1c00b8e0d0a6202c40a78fff14164a7c0ff40179d8e005c020803f206e3cfc83786730a6200d411d886708e616cc835423b829e3ffc3e3921501bf06a4043c1dd1f95005e7638531006a02c48378087050240dc339801720e247144478867118611cc361860320d5005e0a78fff20de04d4038808714163b1c14090370ada19cc01d8531006a15ec6a581e30b02204443395151bf611cc21f80170882419c2d68239047641945ab80df2a323cfc35196288b0314c4058950a8adb053c2b2c1dd1ffd021e01d8ec70a6200d422d80b10af6417c14487cd1f9615942c0888d0f8a021c15b82bb20b2127c4bd45658af6053c7ff81350ada15a42b3856b20e24194833906d089e10bc51988f50da615923e6c5310162053c7ff81350f9a1604505c56b13cb078c83647cd8a6200d4058888f111a219c3e29215010e068c0d482b705763cfc82c810b12f616b43368472829f053c50543838a621f320a7c3831e7e053c835438383da04d44f28e0d007e01c401d80c7303e041c1c1906520da287cb6a906f20d6174437295170266234c1d98121225d287e063813513ca383401f803b020e607c31c96a703d604cc87185c0870718e427a85c12d4e0e0cb214a1d8076042a50ac03b021928467328fca941741ac0a18f8c940300ec08749ff8ace419a4fdc5d120d527d60d38fca93d713b483749e783d23f2a4f2c15920d5276667b878e93a7392c8fe49d18e0e58724e7c31304664fc414c8b612826231417d838d109661a421a435d86be08cc028941283b30764149835c939b5d5c89549c780a2184a4d8c58b0c5a2a921a7c139069d26864d88dd2930300dc6028b8d07f22efa3adc40f266119ee91193048c47278c24590c289ff37b45e5447d80a22ba223dc0e10cf50a8602882a1165a2de41c78bea885f188c28f43c9898a13021dfc6330eb505368b49040822b00ec08a963c826f00ecac7411584ea0eb408a835f139a273a08ac3ad21fa0efc1de827904fa09d401d814d085e2a3409b81150792077c4c043c9807609d413e8279077a0efc1d6814d085e04dc1018f730125045601d827504fa09e41de83bf075a0534217813715e6268408a90cd1659098627f847a846f0074c224137951a268487e841904c204dc11b813f138e36d211bca8d21fa0f247fb900120160af475491ab0376635411b8fb887932a3487e83c91fea0afc4e38ea687932a3487e82bb05723a8c7fc91ab037663547da823787922be209bc11308fa04dc09f81391e4e08dc7954137822611f46e581371be60ae46f84261951a2744138801d04c2024a4e8d0fd130209c401098610265271e13091aa885f0eb487e8275200505361df803b075a43f413a814d20062a320a6c3bd075a07ac21783bf0076268487e841904f209f413a89d3029a321c4e389d093a70adc1d6827103d6)))) (q (q (ReplayFast.packedGroup 6 0x13cc83284f91c1a41ac02684c500020524c4e81091d8e1b742e8972320d9052600c8009010e039c7ff84f320ca419c27c8e0d20d613140d181490ba2065492d40e7818e01340b18a14810f021c83681e3001200647ff80e70a0a11e47c641ad90da1f9425480150231039e8348fff010e41b40d69063009a00242628e0d01ce0d1c7639723053d0d1e05d800119920a56294854720ce159c95040e79ffe068c706906b2e3a41a2043d06b20d2006407381a3010e3e342828e0d052a5c747ff4295802e021e07381a320d241ac00484c50002174c14a8e0d068e1f9404381191ffe00147034295a0d6174c08980e7034641a431f81ad20c60024262800109ea41942f4829513d205b47ff40e7a0d241ac31f81ad20c6013400480190002039c7ff91291f1a174c04383471c1a13d40b685e913d10d1e2628001068d021e00087e524f2021a1a3c0b70f6e4872073c0090032039c50e81f3096d0a7e00c8001231627d44bc40e7835a418c00c80c701cd06b683590690012131400c8001088241b42b5829f1ffe0d1c7c685051c1a2d3470b87c10346224c0d68904868f15ac2e986450176000445e88c1112220342bf834703f90a7e043844120da41ac83481df1f1a174c2b5845b0012131400c800124f20a7c3f7913520ca22b446087bd0c16190c5a6860f0c223834833816d229a27a483789f31f9e2072220c44108ab078c7ff444188aa1102282c0c7007e059450a445580121154706847980de41ac8348019000200ec085981f034602fcc1288090fd2449c08c85cb0fad11560899069017607cc00c800100b62d340be87bd101607f40d18a1c868f068c0d6429fa3f6047214ac0bb1136471a0d6c5290a62332476340098012418c83581ad1c1a138c16380090032449c83589b52c6a4f5c37793a92f3e57a439d873310925afa0d6d06b0032449c4da9635001205940d68c19275106b61638009021f41ac044d0630107138483740098032002483591272c6900262e5808320ca41ac0448e0d09ae043c29481ad226a061c8348569052a02dc7ff85ef0a52020c832804d00320004be984a920ce00249c080611d8e1ee40ee87c51f960214c2181a322523e3214ac56909ae4ec444791e70f7612a4004800c830f00042a8853b1d8e2294833410f8106419426b801900025e1c2249067114a5f4c76388731fa24c3c4058fff034660942c49068811341ac2e58187010641940268019000244e403881651ffe00ec7c6810f03460224bc38589089241a483384cf304a06568e797d28113013400c81870076043c0d1906b010641940008529011241a49d896a3304902260268019030e00ec087863b0a52020c83280011a96154429d8ec720ce02b404498431f9606f493640898ade11140d187e70fd221fc3e284790a2602243628295056e065482c4187810600646a580cd018e11340c38c19068d06b63de800109ae4e5480690690aa23b1a0c3c0c71f1a020c832906b0baa21ec1324083809a00646a592370106039c065911f0cb2411cb8087592c6a41aa073c03b2ffd020e00c804d246e111c6a5808301ce19f489d970081cf039cbc9828c810700640269237088e125c37a89090979006606c80010b5a0064834906b028a061c832829f1f1a0e1c22a8e0d016e020c22389cb01fa03dc0be8b11149a07cc22b8607114e22ac3f287bd3086403470f95470359115e2e584ba81071154706801920d241ac0a2818720ca0e1c2d6906300022d343e088930f7a22ac30388a10b96020a22ac01920d241ac0a28387227200fc03880eb01ee115483784570502449c9458c2f2686048400780371f9e30a222bd06f20c640dc34286731851115600c906920d605140c39065070e00fc03880f701d616f4223906f08aa0a048938c2f0242003c1a18c2888ab352c144913b2f350a7e835801920d20a7c1c3c4e720dd0a7e0a2818720ca07b400089cb02ca0e1c706829f24bd0e1e833906d1faa308c0f297de853f41ac00c906909d2061c83285ad0002172c2f2906d0c0e229c45c8644830f0a7c0c385990942450a14fc1870b9641ac00c9069099e05142d680011396181c0b288ab272a38320c3d06b003241a4267856d028b051400c8bc9028a00649a7814501ee41bc240930f09ea3b1c2628e0d000240343de88ab20d616b43b8860c828b00640c3829f090e0e1c0a284f5029f589479a4145a0de41ac0009065029e449c4f8814529fa0672220c1ed1f190e1e00c8187053e11dc2df804d098a41ac2d685cb08aa0e1c832803b020e1104833922f0a3d0e1e9878ec70b96131400084f51c1a40341c387bc88ab4f4400c8187053e121c837800108aa594c4fb89f90d6a27f222ac5cb0032061c14f8477098a41ac2d684f520ca110483386490a3d11060008dcf2fa50e1e4558606853f41a40009063271a13ec8a790670a56275a0c3d06f20d600640008d4b0c6e469c95884812722582c39a910120c614143be803b0b0237a40b08187206e0a0410b905f20b20aec76381cd839a49b20c3c6730dae1a6a041d25f20cd006600c8589070e418c0419067088600642d68001098a41ac0c380fd01ee332476380350a5e11b4431886b10da1f048068e0d09ee405483291ff1f19061e1c3808320ce418c00c8001030e3b1c29789d6830f00640228cc91eae025a041d06b0032) (q (ReplayFast.packedGroup 6 0x3cfc0d192fb0a52151c83184db070615fc44787e91fd600221c1c15320d202ec2b241579c1a02dc0c3415381aa3b1c283854103d241b40a981a325f638340c380b30ac9054e0a9862501aa3b1c0f4854120d6055c0ee92fb313a3ffc7068e1720c5054e06a8ec703d241b42a0906b000a3cfc000945f229e147c8319065087e16cc2648e2281ab03547ff842f20da279c06a8fff085e41b40028f3f0356005483580df83da054a06ac50701aa0e0c4f240d5a0d6001479f8001095e113c06a90630b66037c88b81df0b963e340ee8fcb259e4a24c2140d5889e001479f8d4b08f213d40218085002a497c9c494a90a8a06a491b8fcb1212196401080d51ac512be832906b000a3cfc00080df08f2418c2d984af1f1a078c8368fe710de46f4967829e895f41940028f3f13ca3fac89b8fe681bf001479f80df002910be2838383000a3cfc018906b000202b40d592ad002a07f429484791012418c8f38fe720ca13dc2c443839c1a02ac0c3423b8a820e0c27b8e0d016a08ec82f43838a8216220c3d06b20ce001479f8e0d005600040c390690ad648a20e2c0051e7e077c0f28a111ffd061e31f906b000a3cfc706802b0002061c2c484c500c21edc43687e51fd63e340e28a351efe4194214906f0ba212bc0f58bdf0fa6418436d909e838b41ac0028f3f0002418c2d98fe720ca453c9bc81df02fe27820c3c0051e7e00ac00085290a8214ec763906309c607140d581a9030d0dee276906a816314a42c44085889253bc8a74015a0d202c40028f3f00620004835808520c6136c2d9921507061f1c00a837a810b41ac83480051e7e00c404290670a5a159c1c386a2810b10bc223906b20d2001479f80310002046c042906d0ad61a8c91485291c1a453c02184f529dd0216217811b000a078c7ff80851c1a010c27a80710ada05e2217d06b20d202c40028f3f006201ec0009065099e15a435185290a5a419c22485ef1ffe16142a1842f0c42482c7e585c30c1e1824706853f1355182622481e1130648b22c2d06920ca15a483584cf000241b42c2888b1136005a2f7c0b10002410c2eed54f112116f6267906a8237001408d906b1c1a11e41c390688237131483584e9023641a22b6c5e524bd14fe0028f3f0352030c94d87b68a63001479f97a30fce1f1478485290a5e418c25bc4f90b1112a6002805f1e7d11e6224804309f253c20a9c0051e7e030c7c684791c1a02cc53181530fee418c0c4860f223111e60f9800502f23e3479f80c30002446c83192830fb61f9483c984320ca172c6eb44418172490216ccfe72c2a4a0a14ac1ef20da001479f800103c23ffc0f380b91f96069430881fd100e3f820e3c5290a5a125c0248ec6837b001479f800103c607a47ff8fcb034a07f20dac1a513cd04260858109009644ca0d3c02f001905b600084c509ea383405b829481cf352c16c40a18a52151c043c9ff0afd02160558001236a403201ac60f241500660fe85d5035a2012004c1e51f1900160008d4b00320024262808701ce418c00281a7034605b429485411d8e00d40e28e0d09ee141483590651f1a175405080850f8e1fa4c218fcb037a16ba050c009010e000426281a7034605b429480050a823b1c0739063006a071470684f720ca41ac00c85051f1a175405080ad28de3ffc43981b5226a215a0e2d00d01564b2a0b6c087034e002400c84411ffe071c0e2906b224e11e427b816d1b8a1f5a23ccd4b29e9110683580e720c600640048087000a069c2208501224e141423c8af7228511e600c81c3001111060d184f720d6385c70643478bba2ce20d3c005010e069c2a08cc8834f069c7068019143a01bc00441c380de1f5a0d3c009098a3b1c000900d0f6e1f9402d800501ce070c010801b0046031c0648f8d1f96610c2e581a700760a3c1a3894b2d250d1e00484c50002016c073852927b20adc12d9577287d070e00c81a7007653e20d3c05b05190016835800503863b1a002d06f0032001428280e7001238348319067088613140008fa5015614bc0d1949d0ce640dc02591291ffe069c14fc1e51f95070e0739063003200142828e0d053e068c0e18e171ffd0a7e0228019000a031c50041878aca3f2a002d06701ce418c00484c520de41ac0028045007e012c7638e0d206e19cc7d340059f1a021c0048019000a172c2e985d520da419427b8187134e2d3c3eb87810985061e706906701ce418c00c800103463e9476381c302fa3eda002cf8d20ce039c831808700121314000818709ee4194be9886f10e61f1489a98431f9600140d181b503763ffc7638035015a5382002c0010012131404384f720ca5f4c439913530863f2c07390630032462c0b68fff209604641ac8005053e14a429792fb1d8d0a7e00484c52fa621cc455886f10ca039c8318443000211bc007860a830f3e3483380e720c600242628019000238340178187032a1edc3f298431f9659c48c541959c1a0004032418781ce418c0178009098a00040d18fa51d8e070c0dd8fff1f96470c00640e7810e002426280190002013427c84f320d6383483280e71f1a17540c390670dba5f4c7638873313a44d40dd8856830f3834832906b1f1a17540c38449093a260c89381e1222a05f43eb40e7810e013400c80e70a76112424e814983d6260a073d0670032002404380e7018e) (ReplayFast.packedGroup 6 0x2c0068053896e383200cc1f3000a3cfc005800d1c1a446c0bc801903ca074200cc4f9149900360158e068017001479f81a303566274763400783e6002483380051e7e41b483580070ade159c83290690032002c706802b001a1edc3f2805320c613cc97784471f1a115cbd1405383e641b40049067000e15bc832856720d2006483580051e7e002c706802b001a1ee443285b3088611b42848e6513cd002e0f9906d0012419c003856f20ca159c834800509ee002c83181ed0063001479f906b0b6607cc004906700023e340bc80c128ca046c7634019a0d6001426289eb1c1a0224005c0852235001e835906d03e6001c4f58e0d001641a400a80d51d8d002e835800713d6383483681f3000a002c831911b03da05e2005d06b0106001e835906d000a3cfc0038e0d005602cc00687bd101606f2003c00720e20394830906b20da07cc0049067000a3cfc018800b00a60bac82f828103d207b481b8fcb02f2030c0d28019223641bc83186730886399c238886b0fc500660028f3f20da001c838803103d23f2c0d280c303da3e3483581f3000241a400a8dff1d8e0064831811d20c9002e835906d03e6002483380051e7e015400580591f1a419405c9069002a3b1c08e90630b6614ac0a940b980b2419402a8f8d0bca41ac0028f3f2fa213dc25d906328c616cc4a74031817602e40184053a0da001c83880e520c2001479f81b50012419c03c887d100a000422098250063417c3879068800f0394830906b20da07cc004906700f2001479f80010df60be4003906302ae3b1c01880ad035600540e480531c1a446c0bc97d120ca016422285772626244c402844120bd014e02981868393001479f81571d8e06ac056800720c6039483082f920d641b4004906700f213140e48e0d00a6135c8f5906514c64bbc7c641c9898a055c7638015000a001c831906b20da07cc021807102f25f4443d906482af001c831906b20da07cc0ab84c50392383406a9069039715442c441c989d2135c83490650aa23dfa0abc0e520c20be4835800920ce01e40028f3f02ae3834029802b0166061e8d6800c82af001c83180e520c20be483681f3000a0474832805902ae41a42a884b682af00248338079000202ec3ec9287112602860d180a1261d047627a92ef17f9001e072906105f241ac004906700f2001479f800108b616cc0738e0d000e015400580591f1a419408d8ec7023a054c294852b25f641a499b84f7129d054e00490670886001479f8039000211b443487e101c6069414f411d810641aa08dc52f1f81001e83580830012419c03c906b01ca418417c80e71c1a001479f85b308b6001c05d80ad017241a4763905f007a0b54837811b10c621b471d906509ee0a043f590370d1217243e4411b8012419c22180051e7e16cc01c847108da19cc294824f206d001e004906700f20be40738e0d0886001479f85b3007200048f587d126261f7c43391ef100a11b4294852f1d8e00f497d985503460adc220928320be004c9e0800720b1039e02984e3016646b40d340e583de41b206fc0c31f9503568358005098a136c267946520c64194042d2ef02f100560028f3f03560052023c9b708dd00d6a7985d70fde21dc9574009800a035476380df007a00d400490630a8e13d40424009808e068c01a844f00123f2c0028f3f01860354763906b000200e42d992830fb61f8c3f9886b115a0624307851f229a14a42a0906909b6181c239860d0b96122c5b19314808f035476380df007a011c83680091f9641ac0028f3f000202542a085471e6641a483184db0b660394303860d0b96174c3b58f8d1352077c0d28ffe81cb001479f80c3000222a445391bd0fca4a0c7f581a50da63e3201ac0d51d8e037c01e804720da41ac0028f3f20ca174401a80950a5215042a3906920c60474c5097ca806b011c836906b20ca174421480051e7e00247e580c301aa3b1c00081a305b2418c2a380351175037e023906d01aa3b1c83585071a9638340c38157016a02cc834905f1ffe150411d824f20ca135c0e485d1000a3cfc000989d0152418c2d9846b1fcd011e08d80d51d8e001479f906b0a8e418c2d980390a8241a426d852900123f2c0618001008e40dc06f92830fc621ac837867308e5037e0028f3f034a1152023c11b01aa3b1c023854901cd011e0028f3f01aa3b1c08d854720c615048348f330a9614a40048fcb0186352c02380930346037c8f28ffe808f001479f906b0b6600e426d8001007a011c7069037169a1ee443291bd08e60394119898512e62aba08dc0051e7e00247e580c301aa3b1c83580010236418c0a98099012e068c00f92830a3e1f6c307929a82a7001479f811b20c600247e580d51d8e41ac0a9801f007a147c706860f09c6399422a41538236418c0028f3f00123f2c06180d51d8e41ac000809503464a0c3ed87f301be3ffc0e581530a46183c0c440df800a3cfc83580091f96030c6ff80df20d1054e1f98d4b2dfd046e06a8ec71a964f2c2a1928d261e0fccb7f4009801207a4836400982a641a406a8ec720d600040048383036e3ffc05d81fd101a224c2179063023623f2217c0bb000207f4406889309b623f21c1c00901aa3b1c283815320d2055c83580051e7e4bec2a390631e6616cc52e400981aa3b1c283815320d2055c835856b000a))) (q (ReplayFast.packedGroup 6 0x2e84b35835f132e3182003c03b16420c4c6328299078e00245ec82b7033a0d7463096630dde5894c0d8b6b18c61bec15895e90726195c00382711b7e41741fb83650f3a07b47cb4009883222d2003c0070ebe318a003c6c516d61d24399803b16420adc34586570ec21d5c62b8c6706be067463086ef27520c3482095e913821c6c1148ba1055a4484a478299233e17348494005801e5f744a94001800e3ffc00b8529002a418c005800d09e641a400490670a5a3b1c9878447009200040078e0d098a001479f802b016e01843dc91bd0346540c7e580c301c616b42ac849c802f00040078e0d001a13140028f3f0056002c00a906309e641a405b80610f82224c0048086802b003426280051e7e003c706802b000200543dc8064802b001479f906b0b6600040078e0d0012419c221800d005613148378717206e001c7ff8865237a11b4294852f1d8e572c0d181b701be4a0a006c015001a043a00ac0051e7e003c706802b032a00248338015001a418c22180051e7e003c706802b0f7221940234015802a02c483440158012419c00690630886003c7068001016e137c29589b729390036005844708ae003c706906f002a41a40068f8d03963b1c1bd80051e7e03040078e0d000240343db87e50231005683780051e7e003c706802b0012419c0008567016e13ac6ce400f8016003c27a84472c4a12f2007d06b001e41a40049067000a3cfc00090630072110c26d852b0b6611b4431886910c222ac67486c520de0674306400f801613dc0038fff000a352c00798372242010c88d844702d2005424b92370a9e3064af48d6303c65fca00ad4a90b11003e0038fff002e00540028f3f20d6418c2d9800920ce110c01c800b09ee001c7ff906f224e13840078ec70a5e11b443187e51fd62792007d2fb00763ccc60a819d02423f3c00794ca802b001479f906b20c616cc0049067088600e400584f7000e3ffc00081a3002a05a47c68589018214a407187e310d641bc270846c802b001499b906b001613dc504400d800e1b4a005c0071ffe077c8328f8d268a002c004906720ca00343f3887f0a22005483686111f96001c2b24015800e1152006cf8d000a3cfc000973a8017001479f8f8d0182002483390650ade001c7ff80010a52002c831852f1d8e0034a0a803513c900360028f3f01820024833856f00024bec0d1906b0992175494181ad0fb5002e7c6800b20d214a4832800d1d8e014c004906700021f34835400d9f1a002c834800920ce41942b780071ffe001479f80011a96003482f80151c1a00ac05a906b09ae175403081ad0f6d00562258288801b627402482d523c9002e294800920ce001c7ff852d0a563b1c8318049261e540c0d18fcb000a3cfc06080071ffe0024833800b0fce1fd40c4861113c9002e0028f3f20ca00049a2973a800f00040059069002a02ec763801920c6001c294930f034607f44048085001641a400a8ec70032418c0038529261e012404b83f3001a00248338447038e126431c87ce800f002c0069069000e41ac1c38950800f001c005906901760024833857100f21eb400580151d8e00648318049001a001c83480bb0012419c2b8863f000a00046a580311f1a0154042808320e20bb4179905f20b254340d185dd0b050216005906920ca16f40049067088a479c0059069010a4e4a041c447223e12ec3b2869f0bc22dec39f8453025a4b0cb1d821906550156005906901760024833888f225900c60028f3f0016001c83480bb0012419c2b88583111e1fa47f5906a80330034005800720d200248338571000a3cfc00084430a5607fc01d8039017615fc447889110ce202c23681fd01c22c42006c007001641a405d800920ce15c40028f3f098a00348318039088614ac2bf888f10ce5f24835400d80624194262800b002a3b1c83480051e7e13d48358e0d001a05b400c4031898a002c00a8ec7000e41a405d800920ce0004222803120c641ac2e8939310e6479c405888f01426092018c00920ce1114003800b20d202ec2b8852b0afe223c04291e7272500660d1930e8017006400490670016418c003857100f2001479f906b01ce383402a8fcb0062002483380790016418c00385710032039c70680051e7e16cc2218001098a13dc7119064806307940184055818606943088e6729c63f8200cc00b20c6001c31f800920ce001479f80550b9600647068083010a419425d845120d600c4a3191270b6607947e5862f0c22315462f408593f6001a041c4f7011100660038019010a020a044c9fb20c9021626280051e7e41ac7f580851f19020e005805b01050216004906703ca5f7c0e240839c1a418c0f98005000241ac0bf84e31395015602a8f8d0106417c387907105f20212041c2eb01090156052800920ce002c8318443000a3cfc01c80070ae201e400080c12f461eac3f3887f003238342988ec70106015482f4083807a082c0049067050240dc1079059059a4f0415785290d8a144a02ac00920ce0bac14a9060803344d43de84a88017001c0028f3f00163e3402a97a3226a1ef400c805f1c1900660058f8d000e015400c84c50012419c29881cb1d8d01562e585d700a9002e005800920ce001c2b880051e7e41ac04181e5137a3f2a042c1eb20c1020e2e585d100ab60dc8324019a0d600642a880051e7e) (q (ReplayFast.packedGroup 6 0x95c20787cf2f8a006e00d830b07d64cc40cc92db2a6506fe2fa8006836f06fc051cb392c7a06dc0518b33201e0d7a0dfc8af2c7906f60288b3e836f019c8c78b3880cf06dc0338b3304a61d8c0de85e3037d072620895ae837b06dc0338b3304a60eac0de406780ce5634382981a80cf1dacac781c9033a2cdc03381b71436589459a874b0ed62a1c7148997039624043bc8deb0691072e470884d0cae1d2c00c9663267a0a641e788f30d9e06040c2858b0a0e4c4459741c9950e2cdc0ce81b714361dac58c82972bbe0204ac7899700325d0414c8ede838f577c0e2c081077a071473a840907c239dc1189542838b0064ba090aa80cf58943b5838d00a206c4576966d16660e644cc81c500ce0a5c377830d2cba42ecab24067833a0144576839913321dac0d88b33072e59b41c686f500ce59741bc95e9056a5984138806103be0b7a0e2c7050ed606c45998051303659b20dbc76b036e071cac796630389071e3b5837d011a0a5c2d3958e836f1dac599958f2c4a0d7cb3581b6838b2a1c0dc801903262ccc5768037166e25c43a1874f0cae1bbc2d398c707e22c640038245165d06fe5998253037b1dacac78f4b036f006459a874b02421dac02881bd0ca206dca9e86fb201e2a1c7128b3727d6238c48188d50ef21a6451584c9162106f658c8b390242389459b953d1e961bec59a81b708b611a400382cf015208a455e850b131906de3288b390242525c46288dd1c4a54f459b86fb0d960a4c9cd8019201e0a6454341b180a20d7c59f407f8b32109203ec50b030a481441e8837107e237c8c2884b1006441430b932503621c8c2ca859705360a7403f807d0d9215e48e441a981b2038433140398466194c189829923fa4b74994883d106e00e441488df1096550416086cb0d9e4a6405781a90a5e0be42b991ec835b0a64028920513721a3441b411ba7d63eb4ba140fd860e0fac2029200803306b400c8bb1231e07145db4019835a2d140e4803b15ea5be407e8019176e072c0ec4019835a2d140e4803b15ea03f43a79625011656dc420890b0032062c9a0811b006e1de472d8c4c803306b45a2803b15ea072407e9625011656dc420890b04520064b2e91b28033001c0d68b450e9e00ec57a89af048e54e400c8778835b06b4b318b90835b1e8c0d6414d845202a2097c207220e075207ec1b701af035c02881c71689035e06b812f176e5cbc07e8007173658945d986b90e961de4480883900762bd41dc8a31029a2e441f68b932bb22d120a6c1bd025f04bc9308bb2825f22bc5c880fd01ae001c5cd868b00760ecc57a8b45144a5be441f889d078626bc3008917076e524c5d38bad08c20efc5ce40fd81fa08a40df812f176e0a5c3d185a7172104be0df8229029903f60db8229146203f45db80d7000e2e6c09785f30ef62e9a097c0d7000e28c4070822901fa2edc0df812f0d12116c58d83b32df104be37781be81fb035c00381bf2e5e00ec1a183b915e9035e8c78bb701ae06fc5cd803b15ea03f45a2874f072658945d986b90ef2240441c95b70ece0364a7240fd81fa27440df40fda31e2edc09080d7037e2e6c5d986ef01fa2e9c3ba965881fb06fc8c78bb70ee61bbcb83812f2ee1035e0ff8b9b0c0a17e44d78ba72c4a07f40df86a1052e035c12080fc81af16643a18023109203ac09180d70e6e12f4bf440d78046035c39f81e9227617a207ec59901fa56cc3a185a90cba586207ec32b01fa0dcc2e241fd84321e3498191b2837f2e6c5d881fd037e2edc0e2823b135e083cb9785f90c6e2e9c10cc7690799083e01d8bb115ea06fc5db81c517361aec10782192365083e54d81bf176e083c8d9423b837e2edc8d981bf176e2e6c302803b1762071435d8af50432403c54d421980a239bc4808f4b0ef21d2c5d9420f976206fc5db900f038906fe5d881fd076606fa0fec1fd03ff463c5db41fd97362ec45ce84630076071402881fd146202a43d18b91201e2a6caef898901020eb477441fd8f4654bc5c841d9878626ba0e5c3890ef6001c50c8ba6839300ec57a81c787260e3c5db88af172107161af91b2837f2d1401d8af5231e2edc1c9848a837b1e8c5db41b780762bd20dac30b2e3d06b61d98bb6834b145c7874195837e29b20c4ccc51b3613346c94187a186094c4f1416d80a248320abc0db14ed04b6028812c82a714a4054412d86be00c208ec0830a4d046e24380f48233519489c8f6c821f192c7cc40e79c4a0d7a072d66b06bd038e2c5822c81bf011c01840d58d121a0432e977081832a0c537850b14ad02ee1698a0281732a0c5368a2114de295cc648a2c816f3f94337902281630fd49ff40a58e664822050c9dd2eda25fa044c6e7130e5f0a043cbdf1e9902168c09738810718cc49140678dde0f843a1830d07a10186186982680ab00ec59c405380a227f4b0f803b133100d6028803500a657ac5c2405380a20e7c01d8aec808f01441af88e6806b01444d240318076100a015d46507cd007e2d382968033116c07a4017812658ba00aca6d0946294a007c7390cfa171a006c58f00cd002e31d83f3012207641714009804a007c12d4007801255840058c67000e2b041af80a318c1002eab08007201e2b02004c75700121dfc5ec400780122f640038e250e0a22bcc0d8c6706be3182003c00917b20adc4578c67000e) (ReplayFast.packedGroup 6 0x48a0b6c48515f104f60d7920f0129048e4df8a7681a31d142cc9599300e4bf43b0803b00fe06bcb1280d10c6e49b2068c11904120ab401881af0a46406c3798c0b018244ac7968e5f04b226fc971823880ff522472d877b02da121c9a38f5725621dec03f81f102da121c0d786f302464bf41568031091211dc2cc87450412046480f83490b7e3cbc111876116a6317413380bb318204f410d833f1eea034401342238de606bcb1d8761265a0964acc41f1835e36c203fd2b125fa094c01b807f0c9207c20b6c03b26ce166409196a7103e396c97e92730ef60ab4184948902da2494c2c90fd2ad644748a0416da4e60c243c4871a81770ab40188209006e02ec08c901a824701bc707812324e64ac42cc9199035e1e249b380eb1e521d142d490d702d907c601281f082472d4c09141f18dda19a415381f682db63043b0822282474664958816d0246166479481af0e8a1d8411186f3318105b623b915d024611dc2cc8f2923324ac40d787890b7e630413681f10569048e23b85991e521d141ae821b004e414c091816d31010d761ae812301d65dd40f485e903ba13d40bb435d88ee435a1a4c745035e52f2136d3670912009a12cc66b04b2007425c42618dda4b9211cd4651bed082e19a81b6838f0c24c5d416d89ea5fa208cce8b13f903365e8899d038d02c601d863d016100ce14480330521032e1af896c813f598c019c03304fa297c019827d13bd00ce066827107d60f8488583ed0f16027c13d827d007609dc4578419003a082c980807110261e2c08c800304c2032c79e8f491e863d6401990251062204411c86730e3613e47a741198f1a061c08c85c882a3123c54640cd84da027c3c6810d07d60f84885827b04fa00ec13b80cc821b17240218e9c819b1e2ca5783eb07da204c457818704c2032c4ba8f548197037c0b6409f84f609f401d803f0196033479092d5087a0fb40a882a3046e5b5488d8271013e4b9a066c03f007604340668203020d043613d810d0f1a05442e08119a2364a2a086c27b04fa454a065c03f04f609f401d873d043e032c086810728d604644519138823300fc065810d020e18e421d81e70dca046216ccacf06be2b3211fc5c9007e0a8a0e3cde702b23e02024c495093601249ab41c58836066e02287b482c3024c04a81af23b904b625f96d928c503de47296d9179503c6c4a943e81c7128c2fd83c91f5e52147b0407d9bca39442eb8e46802f1dac01d8017068e03c4071807c81e301441c98a0c81c7005c3b580e32c6a15f407840e381e20ebc00b819b033a1d8c9908e7705624bd48d08299210d01f68a5801780fa064c00b832b01e215f401b401780fa00dcc6380f101ee04b42fc801701c6062c52640178c6e23ac0fc848d0dea03ec9c68016825b01f40cc803681c703c407b829f0bf2577c071818b1565038e078818b01e201f407b80e3053e00ec0db83930bf200dc1ea81c5181103de03e8193006e00ec0788b73036e31dc63d8393053e08a40cc818b2c4a631c565885114d2195ca47858b2c0e071c61f40e385b243e203ec0f100a206743d1807d21f60ebc3b1840d286a606473b82b1003207a442d407d86e203c407180f70ed602a403e9559075e3f6c139893480fb00ec0db805101c6036407880f7015208a419d8837230a20f4465819d27e201f4096818b18ed01f6078803b036e014407180d901ee02a4114833b107a232c0ce93f102c220dc42584fd00323b8c0c5895f14e201f4642416183163112096c0a90f461dac0b0812d2d0a0f8498141618e8a166ca058763043504b6ad8966b0c7e61245f640e381e21dac9bc80e3025a1e8c209955921f62f945f687fb2b5e46a420d85910df618fc5fa812fa8125a12071c12f007606743b681b700320c4c0b0841b1e6607e494a83d508b6038c1954161825e006411f80f1007606dc1898161075e01440ce80a92e821d8c206933910b508fe078812f007606dc00c831302c20ebc9904161807606dc3d18051033a1dacaac90fb07fe106c9a38b05015104be02880f1266a04bc7ab803b033a1dac3d195592b1e568c00c90fb07fe0c4cb4d9346825f18e41d783ed025d04b620295cf075e531c0f284ad0e6a55e413d924d0b8503c601d80f10692590436b829f090e5ed41ff95e70e721ccc32e804b287e170413b82830f1a18e4bc0826f006d03c60788349047e3d5c11f876b025a06740dc8161189a00ec2fe423f8ed6064c0ce823f00761d8cb28835d02c20cbc2f18c4c86bb00ecb2896410ed604b41ae8c4d0626504c11498ab01510d761f295f303d256c21a4c76b0fad0caeafa82c685f3481400c42f3860e2b72176c04f10b90b8e64c805106be265216fcb8506be2f3a16cc2df0e6a4cd43ab8b8504a60b6216fc2df16a21e8c8c78b8485bf0f045c2835f05b3062c5bf42d59f6643240b38f6a85a72cdc0ce93f0859f0c441b642ad80760f12151c5810b910a7e3fe829685370d6c0dc411d823a148214ac63906fd096e0418a4e848f0144573424580a2587a11dc0511f39037e3b580de834f138c0d3408b9366022a118c6e72a9908661d8855e842329e4108420f889a2f5a0ffc0512edd07f6070858f030a512cbdd8a0483b3092c4e6829683971bbcaf482b52f5502260449534836b196c15197e10a32630a0ccc96f2e7e0fac37b89cd036a))))) (q (q (q (ReplayFast.packedGroup 6 0x454406c970100ea19fc243848d0496290c141910128ce09fc13a875f0ec64ffc10082ad0e2a10cc21684190f2230046e089330142065464c8c2f094601f4a4880e280eb19f4333407381825af49408c0a80470a243d1807312c20a240dd819d00460a744b2402380e60a244a480e50452008c4a4807500f201dcbf180e7013a24c4a9e94351c4a1bec31f8b372a3a5a82073c0730046252403a807900ee2574a9e94351c4a3d2c37d863f12d2258c32b951d0da1027611489492fc608cc1d6803312920c348078fdb122901ce011894905124e740ec809d00e6067409080f5131e4464890925d12c6543c11c407392924e7414481d9013a606c03c807300ee039caa48edf1c8a3c1a073c6ef2bd20a240ec802300f201dc80e81bb0a4e0abc84a409d851201e40398343052e4f5c29d925d1e0d008e04e894901ce1bbc3a183f100460a2403c807300ee07649ce95e9032e06ec1578edf043a42520ddd4991291065e9ce828903b21d0c0ce834301ea263ca87911f24ba258c11c851b0475039e144894901cb0d7c4b04023929228ac011409d85120484028809d129238947a58423002e1c844b140239292598c4a4828906be258414487430dde0a5c1f895cb03b24e74c0d8241135a008c072819d01ea196c4c781f71efe3e8ca87823a81cb01e403980771e0e5ee476f409d9292240414d80e70076213407287451b7618c40cb82a7013a511a0cbc84d05120d7c07981ba81cb21343ff819701ca0a241af884d11c24c8c712822a81cb0394144419780ea01cc49b82a712b64ccc48d809d032d039e48088b1051201d403c803b01ce0a8cb35835f04b22572073c901109a22c4470803b0512039c16f823f06bd0b7e03a807712ba0a9c4b495fb12aa441439193e4847f238442693232cd608aa073c9010076039c11488391c4a0a241af893d2bb224da073c8e111622134144823f054e4c8c073822a854f250c49b42a39162213403a807905460b7c77182a685bf22c4426893f1dc60a8a11fc28901ca0f84144807500f2257498b895b274208fc054429b85be0a240ec89968223186c08841f78cb60a6c3a186ef288e01d4039807728c20b8436a82f903ee187c74942f985c21b6cc0d42e185120a6ca3082970cb61bbc7e489632a1e3f3c11c939d31da447a16fc9012cc6213441c807500ee00ec16f8ee307a624a216fc03b051201e403b892b12761bbcaec822927ae4e74a9a8343052e55f429d9094854f4c5c4a042a380ea01e44979317126108ae59b8ee3128906ee3368051051201d4039807701ca2484771891f117e0e9cbf1822b12f63b4c7e681bb23550a769f8938326450a268c7896684db150404b4267ad2e63342934259a62e256a126c88910a508fe04e916a8477258c03a807300ee08fc11d8e911d8a3b2443a868f1da108fe4b1823900ea01cc03b8ea11dbe21d40d2423b80e61a443498f030db6475a11cc07900e63bfc7654197832e18d41f694470e62455a10bc1ad09160d7c3b587a3042e08e4ab085152c4a4b0211cc25306be03cc7ab95a2842f0d7c10b82238f462f9210bcb53032506c607995a2835b1dac01d81b081e700ec3b581b7036208cc079835f024239bc48082391c4a4bf400b40f3807606dc119876b036203cc16f83111cae4702079c03b036e08cc3b581b101e61d8c3d191b7035a275437383ab07ee00648fe8313106e395c4258bf5049a0f2a0d6c947129200ec0db82b703722fdc00c8653007206b2079c1a304a600ec0db823300a20484737890104720adc3b1822301e6085c19d883d11964fc49cc91c1081a27548d48c96842f068c1298763007606dc33680d901c2001c3a2924b1e664d9c4c9801681e7088c01d81b70466068c129812100a20adc336845b2ffa3974a64826b042e006406d80f327360ec4c3242238346094c01d81b7046601440908e6f120208e43d1876b0152088c22d8e5d08f6532400c800701b21204a54966b11d908e609080510ef2176c38e93fc8447068c054803b036e094c09080510446001c301823901c23a0a11cc05131660ec48284223807606dc09080511c6e3ccc2cc80d9002e0cec41e8b6311964e64b318bf480670c3473a803280ab19a4138403380aa389401941f1a2160502019c13500aa1a9401a9127131e0c3473e92532baa49bc88d88131f9e00cc11f93bd0216061c7a48f4300063d5415d897482db1d144da8d7c82a7061c7aa4055ac4a015486995d480ab0c3409a8153006a106418691271cfa0ac40b68a2b30aa0154036813504ee00042078a5f249a0fb49458e5b09ee13e415186cd0fda1a4c85b416d826a4ee409a830d02a7027c14440559932067484e8ef1210e50341739025153a2b84418882f053a205c3e28263000209dc82892972492068c0a94035806a0e441cc95eb00a900d609a803482b70be40db413da3c608ec59e412780620ab410490230232094c913404596a6463c97e8045006e06bc9078f5701521d142cc8307027a572c093413d8ec25a1c1334127835e1bcc17040459eae01143b08599024e6222022ce5b0089034630e948281771bcc185910e808b056c08c820925fa0ab4018803b0b32601c7dd80d1008a3cbc48697030a4602ec80d80c101b605b2022c01d035e012c02297031f3d03463b0803b0e8a034439d984125fa0ab40188209027a) (q (ReplayFast.packedGroup 6 0x57140a2863100764de49c6867f22d603e4083414588be05143188743288e19fc9c6414586f2117c0a284fd08be051428e845f0482414c9bc41458b361d0c1f8867f28d103365b280cc825b1d4425a412b8396048ec31873b0e66564c1f28edc80eb1d8c03a411f86d6443a080c58912dd03be1dd912a819f09a40778bdb042e033a077c0cf01ab07640448073006d033e8c78be081730224039803719322e140448073006e03bc05c8101026e2b6c06780892ab1033e04486ef08b61a241148a61106e4ea432e864f0e7203bc0398037151616c42c78c8b317a191c06a86fb019e26e40cf8bb682031bbc07780b908b64ea43278689045200ec0448073006e563c53088371516163463e40ef8062558205cc08900e600dc09b83110172556432b967718f902e60448073006e04dc18890f501721924aac83110ea6195c1a0940481730224039803714ed02de1c9919e816307a41ef408b8cae39ea039c3b300e501d620b923f2b5d01ce3b186ef082e56bc0f680732ed209e4bd394ec80e7105cad781ed00ea598c37780890ec60ac497e8073006258d438d971f203a1244b9097790d124974760896a80eb1d8c04485e280e701cc377831b135901ce97e80510112065cb318073002e06740458275219101ce01892fd00e61f5c04494510dde1d8c4fe87a7135a04ac20b95af2ef20e1432581e30d12396413c827d016213bc9e5823b1d8238245f981a305d61f2a039c6ef07621e9c07440318062052425240318dde052403980ef1f124e4404497070a421c546db95492f6a1b64153800f2d6e062c10480310df61bbca15970709865ed43278f89090e00ecbb589ad03f24ce478e8075287e09dc1378145006e02e464c811911f202da077c0730dde4e44b8f407382921bbcb8380732856121c7c484c32cae0266387931e80e7026403986ef272205242c487130e0e0a9c007955d01de5c1c829865f023d03bebc984fe81331bbc0a49707013204040779155023f410498486808133047c3779391024602640e84123849e4f2c344409980e60fbc4cd40738dde0a9c00797070976047c039803b037a022400793910dde5c1c0a485210b1202640969339024504b614b819d006e0a040288a3d217243147ac8ef1277643042b492eb0a5a1a8a08fc1491ded01ce0a482851dee1bbcb83800f27220a9cb1284bd0b1201cc3bb955c80e7124c13f80892722003c153807302ee410408f915480e71bbcb8382ad148616ec9bc812d04fe53b414285250d120a5c39c93cb193227f44cd85a1023207940399030854f05248c041f9980e45520a4c75f0112003c39997b50dde5df4b838683097a1d5c3b1803b037a00dc6178589054d003e0078487091a12ca052c4312e3d003e9c6840f0dde45ac0448aa1001e07e44078be6801f0b5490480890dde0b2cc0d814922d64e743878589014a10ec3448681230201d400742d58e664ea20a4d2430e6e3a7a044c0892f5a1b547e7848d0f425eb44c181e703de5482044c65b27521c1401d97ad0daa0df432d8089009a54d404697712546042ca66942d179a0b54063980f050205f40f0898281135eb436a87052f5a196ca9a93a930be0b5404497710a76052493e42d5a7524464c2f42cf807606da162d2fd0242014416287a317ca1d343bc967b002d0b1609080511c4a3d2c2ec80170faa1de210dc74504360bb42ef85c4849700ec593824b2c4a32641628a65011a0df463881b90cae2e9451183132ac2606c18686fb1b7e0fdca6942c5aac2589464c803b164e092c56482292cc6606c4cb8b710df61c145d28a23062231c432b86cb27b6238c4748185107620acaf88e9510460b12153c49f050209fc51e42898e8612aa01cc2891029008e01180388547008c6f1429d80463f1214dc0230f490a2601187a882a7054c6be425998a62aec14c8b9e84af1984359423fa17238c426b82d48477376c8084239836e444c00c421d807606dc63e8007211a29da0fdc75103f5080e11993fd144906ee1fc82ce8037006c8c78c8a819303243bf8c8a81931d5c645401b984621c410e801b07da169c14b840f0053080cb27401b90e208749ce8871043a606c438821d03761a1c72d80170036103c054915b2b9608a4b1281c900761c3c4e080291f3248240f6843b071a09d44168901107208ac9d4873b07160322115c4f906ed00a638787330ec64ea4a8784f920fa425c8538f0d1ca60aec0148f10814b06ec207878d0c7a10e405297b480371bbc1ce896f2e7e103c00d8256843b598c10e41c9839224ca10ec35f1909080651580a883ef1c1404441c9874206720ddd19b1c51065e2098763075607220cac195057a0afc6ad41959a720aec69d41539ae633b207ac787087249da073d67f0215017e0a5805e815b1a2c381819d0d81017e05681ab236a017a072d0c30242061a071c7d702a503367088e490d2e3952064c1b72df2082a050c13d08ca11f204ec30d1329020684187d680fb03640054079963a28840408a8c80eb092c1208075077a1bbc1fd80b080ef2cdc58e8a2116622be476c8a8c80eb0a0c1a5881f22a24b240258075021608dc88091670b021e3403b86590e661e24a1f85eb04fe078ca6282750716593c15640779f9e196439982830b46272c77b80cd033a30ba03ac34b021616fc33e82370096041c06487452592) (ReplayFast.packedGroup 6 0x3499340a5836e4a6400c40898bfe001a03fd5a301e649aa035c00f006d014e0079554801b1d8c0068217001e1d5c9a3800d0ec6003c0338036801b001c006807f00d60b3c04487350eae014c3b08c7d0b1a5b1444e85b701c236bc53b406b8c6601ac3ab875f193203c407c841e81131d5c3b18b8480ff1d5c3b18b850eae1d8463e80070ebe326439980a5192a4ea4044845b1936195c03f40a58eae1d8463e8007059e0c443af8c9900a61944069967680ff1634167831100a61d24a02400d8eae1d8c5c282cf001a1d5c3b08aa50ebe326402987490e66001c625807f0ca2195c64a8089193501fe188940508b611a49d48c94801b1d5c3b08aa5059e1d7c64c805300761d8c3a4807f019603c40528007170a32546458c9b016e0034188839b112a2b6c61789390b6e08cc57789fd01b208745fc806f2d3d02965528c5b16f231d463f80a506222a2c13288f7280a20dc44a88b708b631ac2db89fd01b203840378a6d0c7605d477982a12d162b3a078c6510cae327a065c07f0eae1d8455282cf0ebe326402987630e6641049d4824b08b616d444a80b798fa2e146459257193501fe399807f0113618c044407f800e1bac3ab8761154a0b3c3af8c9900a61d8c3a4873307421c147ef82c70dbe43f498a80a5094641dc8768b8500fe3252052cb7918fe0c44857407f8d2a1194a26400d970a5ab4b6288b3113a16dc00695bc80d71ccc39a8ae50f224d4a033c705011247340fb40538ec21d8c3998053002e085c7ef86e72ba641049d481f7011255ec0da4061801203c2029c7610eae00ec1a396350fae1d8c3af8733000e31f45c2858d00a6325437790412752272422d965d135a618c0de9549072a5c5c53b405380a6001c3ab876118fa16343b18b850ebe3264b1a803b068e15ec2c3804701a6194454588c51106225433c890f0a7216e41148adb00f60384379841d289d014e3b087572c6a1d7c0e18f34808f1dbc6254029867a09c200fc01914ee007cbc28c8a803f055c0db400f808e076472d801f00a6005c15880470052169c01d800f0102062a00fc053003e42d2029c089008d00a60238053001e00a2029c067008e0a5c02993bd003e1d0c01d86e90cb65cd492a966306a500a60ce8067005218f4023829704a20904aef801f00a64ce49de803b00e64ffc186939d2c4a543c040810b00c2040c2078f991cb6078c0f68f1d002e08ac9d44061808e0c3437780a500d610b40304029881e011c14b83ed005101ae1ba87f880a7011c00f962300a606e40f1835080a7011c14b801f2c461d0c1f08067007607a476d8f9122be0ca437494470c7a60cc7e7401f808e02243af87610e92011c033803b033a005c0a481b700d60064029919f00fe08a400f40538ed600d4040805280ff001c00b819d0ef20ee447f824314e60e9453a406b808e052400380670dde1d8400b819d0e921cdc4239243071a0b2c3bc845b2e31011e1a2806b1c4a02dc03587092cba00ec023835f00d602dc4c781c9170e396c36b892c80d7598c01d816500ce22640ce9225016e131400d835f170e032c03f8201007608a40358761020d01fe1af8899170e489405b803b00fd032e1af80470ed6032c0c38779120220e444b8b47020101fe1f5807f241e05340354165acc62264b2e80b680d7067400b806a8203464c59140499876012205bc1650eb6059418580d1201e0d7c73e838d1132246401d83eb0ed604048668205241e0cac05b86231ed50596186966306be2264163876b007624640c8819f1e320cac3b08599036e2dfc10d8393015238dca54911f260e03640898dcd02ca08fa0cfc1911232598c1af803b036e2dfc1c983bd2191064644c89192cc60d7c01d8b87008e565449641078b32086a077c03b04cd02de1af803b170e011c06c82c71cb6221c3bc89011072056a033c64b00cd01ae05b81b680cf019ca21943506be01ac03380ef007606dc5bf86270dce1c14928839301521e641fb82290e66309411c4067a86a0d7c035803b033a019c0db8b7f1b7651141c98007020e29c40df83b9058e59744b6410783220742033d43501de067c0e88181033a0d7c035803b00ce2dfc56a8c93003251141c9874f30ea041c42786fb12060e8c00b877883a318d44ed8628833f50d4077803b06be01ac0ce819f015208a400485a503a214849e78b75002e019c05bcb7f016e00620e8c1dd081e593c7cc85210f1a1cd471e419f8c6607440cf86fb06ad074601d943506be01ac0ce95212a4e005c0338a7116fe001c1c983b8833f5114a1a80ef06be01ac01d8181020f324456a8c9300324cf474340ef87c21024077835b0372041cad3915b010602a2083c0ef06b607a47c840ff89021572077c40907c203bc507819c81df1024c0983e117260ea4035803b1b76011c1af86d716ea1de44808839036e27dc00396af16fd01ae0358081877a1afa035c3e3020e03bc01d810b0102041c03589331ed503be08380ef01fd01ae3b5806b0fad03fe01d81d0810300ec083819f04521d0c3b58633294e1bd40e98081288e03fc0ce81d100ce001c00c824527c6467a0e8c0672aa2001a0c5c19d02163dac84b87c30316267a0cfc1070e861dac01d8343052e18cca5385a70dea0204085944727ae120ca9a87dd1ed6267c15987c3212e062e14c8018828b00d40294107853e))) (q (ReplayFast.packedGroup 6 0x1d043a38149098233146cd82851b020144081830705b2128c1718adc820700b403398930e821d1c08182a08293039c66282851b0200de028809d005a624c3958309061a095c01b80e080ff052c073802d00ce1d1403f827304f609e40a48cc5196a053402887dd1c4101fe0a5802d312613040a5809d005a019c3a1874100fe353c1848c990d762b7203fc07f050a052c04e87430e821d1c6cd8dab1aae360434b899505c60bca03fc0d50296039c01698930e823264260807e82971cb439586ab0d5205263c1872d312600b492f86df01ce1e143a187410e8a09ec1398cc7198a32b40ce8149031a12540af8cb8829306740739893005a497c65e87430e8240cca298cb9196219cc3638c9e81cf039c016878531261e0c0a4818d2066497c2ad807b061206220a4c7430e8a00b424a818681cf00b403380e71b36135c6d340e7805a019c27684d91b2d0276016806731261d0c396872b0e8a1d1c15b809d00120a0461d82732c2e12fc0ab409d856e624c073809d0292052cc1b8189197200b40338cc5031713846604189805a624c0a59837030f019c0b2c16502eb13b42718d9282cb363c0acc4e51b4d052e0a4802d00ce052c92e8157831205360a694eb1975053626584d91971052e6708cdb09b2328a0a4c72d0e5609ec14280f30d5e05240a58ce119aa1d043a3830d0e1e353c4ca414b807a09b20a4c72b0e5a1abc3a0878302921c3c6a786df07010526016806719c2366c92e814881e709ec01698930e5a1cac260870f0d55027607382b7005a624c3c2878301e6055c0a6827b050a61546bd814b1aa2368c396872b0e821d1c6ca86af0d2602720a6c15701ce03cc0168067029a32fc6ca84d71b41055e07380f3056e00b403381391fe205360169033005a2f2c0334139805a624c3c2878330aa04e40a5d25f2066156a09cc28504f600b403387430e5a1cac3a087470d5e04e46cd8d79061a265435b813c827300b403384d1099e369a081c4a3132903ce016806731261e143a187450f0633740798cd9092a06342b08cdb0892134c24d8043194503ce016806709ba3382073c7430e8a00b43c298930f0601ec15b80e70206052c0798107031a1254033813909c213746d041399b1a139c6c7410780ce1e143a187450f06365426e84eb1b16041c65d40f3805a019c09c80f31b1613846cb414b8206366c09cc02d312612ec92f84c1004a3f241574103805a019c08184d9099a134c26b8da101e6364a081c07b005a019c081813901e605266c984c91b4d04e601680670f0a1d0c3a287831b46331426381071b25040e03d802d00ce1e143a187450f06132c26881031b1a32fc083c495089a1f74021875c820700b403384d50996363c079c02d0e861cb43a28783092a1f7429d82af0e1e1b7a073c07b005a019cc4987850e861cb439587410e8a1e0c0738495089a0634079810309b21f74083827b00861abc107973d033a158464c870f1a9d041e65882bd1959039e03d802d00ce624c3c2878301ce041c0c680f30996040a083c02d0e861d043a280e88207351c15e8d6481e7350415e8d6081d3014c0af40e79a7e0af46af40e5aba63252059c053218500b63a187410e8a1d1c01680b302060a1407480e701e6042c0728ce5194a056467a40f3805a02cc081828501d2041c65580f303ca04e2079c103050a041c0598cab005a03a4c2580f30273329c0a18cc0820f00b405980e9020e04e40798cfb028e34c209cc7850f0e33940ea813903ca33ea083c02d016603a43c28787027e052c08381d503ca338a083c02d016603a40ac813f1a1a03ce3c287870e8a1d1c1f440e78f0a1e1c3a287830e8e34d466280f3029634444ec81e501cd03a63a2874101d1040e016810281cf031c07341038e820514c4987410e8a1f5c6be40e980a627f2059c72b1ded00b6398802d076203a2016c10300de04d426298930f0a1d043a2872f029a0e3413c827f020e07840f581ef03ce18a40168053003631f43a280530e8e1d0420a83f70f0a1cac3c381b7000e2e1400c96f90eaa07f453b94c107ba036442290c70ba60dba016c1ef0f0a1cbc0f38629098a34cc6878cc31b5235546a28d230166487c01680c50f6e1efc8e9829b0fca236c1b183693086164c06a801b0d861d0433892d70a0e143ca459558820f04d43a280530292624c39587310f0e1d043a28ef70f3a07b476e81e90c962a9400d8157020e32b467e8d25217a34da083c107194e32a49158cae820f624c01680650f6e472c0838d1119fe0bd4106952325be098c0b28d090d1619cc93f8d06820f00b403287b723961d1c3a083051a4e355c68a80b323a603141b3836102ca041c14e822f2b1d05963a1874117720fe45ff4157996e36246968d051a36353469e80b3243e031401687bf0536474c46d836306d21b0c083c7410ce24b5c2878107046255620a6c72b1dee01bc395930d2e461e720a4c72b27b9041e395870f0f35040e1de81018e561e1cbc040f98e8e00d43a1874101be27f2079c13f050a3312070c7410e8e2a34ae88aac81ab1d1402940d3809a48da03fccaf19761a5c6634067a31e01fc1638073185e01ac03382c680ff0b1c0cc955c80a71dac00780b72ab202dc06980530cda01ac1628901118e0674007876b140e62e4aae807f31565a02069c00f019749ac00780d4816f) (q (ReplayFast.packedGroup 6 0x1cac39887870e82078c0a08cab0872440c4be97790242041c5ff402f809a00b427998ba8027011c02684c5005a1e0c02f814b09e61c5405f87970026360c6b58d07016a051c90e87bf106a078c47d8d2e8027017c0a5804d09e602fc01680371a02051c02387830e2a1e5c6b4802f098a01943db87e5239601846a492f10026045a030c02d00be34043c18715008e078c0f481411a52345c8818359227900de0178047009a00b43c187150f2e131405a80630f7e20d43db87e5016a017c0a5804d09e602fc01b806105d602340a38d0480c3018417f408d805a1e0c38a805f008e0bac1738d051aba440c0f4835924c6346a030c02d0f061c5415b80470e621e1c76e81f0806f20d402380371a9a23ec0f18d26806f1cc4395838b106a02d4017804d0b0e13141748f110606106401b8061026a051c93b8d0280c302d40308d1129563622030c835016a236c01687830e2a01342628047015a018447d94ab03c633ea030c2b7009a161c01687430e8a1d1c14585a52a92018466b85cb057635cc6ae8cef011a53e205fc02d008e363c6b78da7260a1efc0f788351b0e23ec062405f83da011a026c02d31761cac02f87450e8258d4397804700ce02fc26b80e50bda13b402640e582de1d143a089b52c6a1d1c2f28cf30292059c0ff8d78817f017c3a087450e8e02fc653815702de32940a4816703fe32d205fc05f00ce044c05f8cb90e861d043a28f1901a7119400340bf80be1d0c39587410e8a1cbcb1a816f0bda034c652405f9982011c01687430e8a017c0728d6f1b1e1254819844725de14a466f8bc71876343467a80bf1a8503960ac8066818b078c698405f9b2e019c26c8da6808f1cac3a087450e5e058c023806700be179cb1a8d9709b21eca02fc163008e019c0b2804702c6052c01687430f0e1d1424a8551088e60dc5e38c3b009202f40448cdf19ea017cc468d30817b350c0b78ce6808f1cac023879c81571e0c38a4047818a011c22d8500808f0314262816303d607840f380471a1a36946988d97027e03949104047818a14040a585870f0a1cbc314920b0e861d14922872b0bce1314055838d02c615ec3c387410e8e05341a387ed008e05dc06c97ff0346075c03d8539110a20ec90280bd1a1e342c67c8d090c22356463940bd805a02f48b68d171a46347c81080e591361eda062c4c50156058c0a5802d09e662dc9db80e51a0e36446b58d8f0ba602d409881e7018a3472072c72b0e5e17ac2c387430e821d140ae8da71b52344407280470ba611a40298c5a82bb00b4395872f0bd6161c3c281e103ce18a48a7815f1ae234046b78d171ada174c0ae415f8b0e1e143978629229e00bc39585eb005a1e0c38a93050f6e1f940af8d0d1b4a34c46cf8d21027e15c489e82a306b227146a9415f8e8a161c3a1874101ca05340238469077a5582055c163029600b4055815f1ace04040ba8d2b02da35f40be84f31aee069c3df81eb106a23ec6ba417d8e8a001c6be8d7f0e561d043978d790bce17449ba416d80ce05d40af81630e861d043a28d7d09c6135c0b68d771af2034c0bf417583be02aa0afc10102bd05be3a087452c6a172c6b9415f80a203e4016815f281e0a3ca22950e82bf1d14055815f0e8605bc24a817482f717cc6b941758e821d143a381ff1b1d05be01687410e8a1d1c0ff8d6f0e8a1d043a3814b03fe058c055815f006a077c0b780c71b1e34c42a897ff084e337c0d189c282df02ac07c81df02fd057e016815f006e0284802806682bf00b40ef92d481571cac39785eb015502863a187410e8a1d1c05040bf857e0d3a055c0ab1b4a02ac6bf80f91a1e00b46b88163029605f40bd80bf1b3260dc0b78d90817f03e405a84d71ab202fc03340ab82c6052c3a187410e8a1d1c0558d03006a03e40af817d02f605d468484d71ab215d48ec80670542341c2c382072cdd05d668198371a0e05be27180670b0e040401b415f9a1a02ae0b1802d0f0602ac2e985d71afa01446b78d971036354c4e287148157058c0a587410e8a057c0a3814d2c6a05f40bd84c50b0e3f4405580bf19aa40343db87e524f2077468c40bf898a1d043a28747054204c41038991017e53e20afc7410e8e057c6be41638e561cbc66198b7194e33042f585d3029a1d0c3a0874501ca058c63e83b1042d058e3a08747196a057e08082a082af00b465987870e821d143c18747029a172c6b98ca5018e59f49d68ca305ca32b415f8974829b1d043a287d6829700b4c5d4149805a059c0b192d482731d0c3a087452f3a31b2079c7430e821d1c0798bfe820f32b43398cb8820700b40ca8cd3199e0ae4668409d82de1fc2044c0670e8a0224c4d404d8f0a1e1c3c1806702ea546c04e85cb009a35cc4ec40ab805a02d40558cd281e708cc58440e78d26326204ec7430e8a13cc91b407f816a19ec0c140378e861d043a28747027a11f42348246805b00b4c4980e7006e019c04e807f2a36062c65c403780fe03cc142802d00fe624c2608149020600dc6bd4103805a624c03f951b013a019c27384dd1b1d01fe0a4809d00fe039c016872d0e561abc184870f020632ec6ca82810272041a081c07f005a0274387830d01ce019c2688103197e0a146bd4149813a01fc073802d00ce624c353827b2975027604e80e704f6331204ec0e7013a00b403398930e86) (ReplayFast.packedGroup 6 0x3ee73682d281f3019c25e870f1de903d631d80bc81e716448b8875122f903be8d4879d0f36326431f86fb281103b620e86f3015903ae0d7806a81cf1e241a640e588ca17ccb33407da3fa4814114807c805301340294003800600a2070c0030671037e00185ae81ab000cb2a40c980060c92063c00307e1031600180ec817f000c18e40bd800649b205ac00314a102b600194808157000c7ad40a1800660f204ec00323c90236001960c8113000ca2d406580064692026c04d234e1cd48c040638eaa3a62026c03b186e0c640e28637090201342e4406181be0192026c3a10006120414a86370b8207340018735004a01349c78061090218dcb17806301de03fa031c78b0e6a3bdc031406b80061e3a026c00328b20132032c03513f9013600180610c6e013403586eb267e0184026806b090218dc2e087350e7a01945f484150f361e7436d80b080cb46ac20d404d91d6013431b848100ca17044fe8739083603ec07587050555019624086370b9204d461b803b0335018e00186370f1e15541f7985c80c359ec1b8404d823a3b82023c023137100f63828798806f000cae1885c805f000c888402d87ee48f200dd18f00362fb43d18c8a80575a34033401b801e0322009c4f52db1000e01b801300360a0c06a801b002600b4001827d005d000e001802b002601bc6b985cb029900b6015801309ee052a001c02b01aa006c009802d0f06000c13e802f09ee1c6a017cd531b4e1cb439587411b2e1abc07340038e821d14017803d00061f5c00987850f0e1d1c3a2810b311a0f9a001c783005a1e1c01e82e5005e1d043a2800312e900f63a080d5005e27f43a18745008e0134030803d19ce19cc4dd403d802600f4015801b0e561d043a287472b160274c0f85050042018c6fa87d680c3004c015801b0f0a1e1c3a287830e8e276404e85051a6a050c688404d802600ac00d87450e8e33c404e85051a5e050c6834047802600b43c1911b0e3500be017802b8036004c3c287870f06019c0158171009a33d44ec84d509c233cc0238cf0809b006c0328783005a1e1c03082e501aa02240b787450e821d0c636802d1a86369c339804c811300ac00d801300ca00b403083bd04fa0adc0b8816b026a028403380d50e821d143a3817b1a6235bc6868d530602361c0f3984b085625da032c28300250186009801b005605c403380d5005a1d0c3a0874500c2019456f8ac908ca02240bd804d9b1e0134c5d408999ce022467a40658142004c00d802b02e21e143c38061102607541de80d5017a03cc04481e700c90186009801b005605c40b580a100ce03543c287870e821d140ed8061000602346928ccf1a8606ac7b28d72811b1e1c009801b005605c4050878503b6035409c816b00c2019c3a087450e8e08cc1de8b2714422c2466581e702f60192001c02d19ce33ac15f800280c3019c00987430e561d043a287470e5e2b7c564859d08ca33d467885f3008648dc2f68ace8057028406a801b002600b43c287870e821d143a3828328ca00ac861806104fa095404640a181aa006c00987850f0e1d043a2874702e60a0c89c807128ca010c04690c303ba1ec2046c783005a1e1c17287850e861d044ec8ce719d633c40018673057e2b7a032c02d1b0e35bc2108d3080c7006c009802d0e561cc43cb90a901e9018600987450e8e05c4085404d8e861d14c52401b809a006c07c8013005a1cac3c387410e8a1d1c39780612c6a07fc21a92d503de05a42f54061803601443a187410e8e018410b81010279018600d80f90026013403480510e861d043a38063020204f4032806101c2350c119958e80cb019c3a187450142363c24a8551038d018e016801b01f2004c026806900ce1d0c396872b0f0e1d043a287830e8e337c03182e504ee369c08080a1027a363c35b92370d5e3262031c02d1ade013400d805100261d043a380611a860afc54680e106664b5489c8cf480c30134033801b0e861d143a380090936363c08080a0809b006c01780f88037006c009806f1afa004c016872b0e821d143a3872f0fae172c0a9981f018e17b427b98ba805f01bc009401b9b02019c0178067008e006c6bb404780261d0c3a29896805f35e426a8d7c803713846be401380c66184030804d00261cb4395802f0d5e1314023863f005a1e1439887870e821d14397814b0b0e018c1ec805313aa1e6c0328c9913621bec31681e300ea006c21c808d025e2602046c0630e561d04009872d005e1abc3a28053193236146a686931b1101960318047009a052c2c3872b13aa192c2914063808e00b43c194c480c307a4023405f8d260e0201bc02d015500be016802f1966011cb12803700a259ec20b8cb504d609d40f181e9196e32b46558ca928e6208465840378e8a014c016802f196601340a585870e5a1e1c3a0878304e243f400e8025042a46bc7ef8cb10a420b746568cb9197a025c15c8ca30a5e2aea017c745009a052c2c3802d0f0e1d043c1802f00a6589413890fd003a085416e809702062b6a017d2fd0e8a014c023802d0f061c543cb872b0e621d040f681e3070a0ec40a689fd1a1a04fc6984013805a004c65980470e561cc43a087450f061c5402f87971982329c65b802f195e0e2c1b289a3026a1c9c41888fb03c632aa017c013198a011c01687830e2a1e5c02f802f0e86)))) (q (q (ReplayFast.packedGroup 6 0x3034ab09625029219443b080d32d0a04e433c88c511ba039c074d327007d039e0738a7b27dd039ea5a96891c29034e114803b2b1e08cc4b59625035e1bcc97e830912210296262968508fe62ac802803f12d60bec160402b8ea2172c34582330cda0adc196802b01ce019c07484952c6a128c82a90d9001212fa015c75104660c4c015858d23e61adc0338a2b014900ae3a885cb0ca208cc189956101da2314069802a81db003415b884b11ba1ebc08d813104b600fa073c4c5014a08cc189800d01a6212c46e811b23a200fa069c68b0cda0cb441b91fd00a2597403040a58ca208cc33683132ac200342c6812d11e2236446288df109e19e408d813908fe00fa03dc1a32d0a3d5c09080ed001a558400d858f264e00fc28580ef07ee01ec095815680f700ec0de86f300d6563c00c83132d0a04e499482290612039c16e807b052614dc12680a4801722d42c784652d1e002cac740c9a6a2006a05dcabd0167142cb42409d8b3e032202ec139158e5582024c0bb02b60fac185819908321bcc394814d136a01240d1802f00d603a424a805d013a073c0e0946524cd017618590a3214a00cc0338419056e3f5c77d828304ea3904839805d096101260ad90a50e52053401980bb136a019c1f5830b03321bcc059810b00d6034c7af84950aae0124223854d1fae0a0c4d040d380ce034c0ab40bb82ba3d5c1f5830b0de6483c05d86bd0d0e49920aed3311eae0c2c37981dd02be57ecc6a82a902b9057e99881e31eae0fac18586f324a2483c08f415b82b6089401f415b86164014362815a82bb0fac30e811e82b70fac18586f3081e534c20341598206612406d400b801661f20abc00b192903be00580ee81db002c07640f1801603c200fc00b003d01de005807682a7002c12c4079801601e20a8c00b02a1053600589fc8297002c0d441198016046200ac00b0029030600580c08293002c64c414780162d0a0a1c00b119904fe00598ac827b002c18f41398016390a098c00b154904be0058e1a8243002c20e411780162472089c00b129904360058b78820f002c5d54103801631f2080c00b165903fe0058bf881fb002c5b440fb80162c7207ac00b188103ae0058bd281b7002c62540d780162562067c00b142d032e0058ac88187002c56d40bf80162e1205ec00b173d02a60058a9e8123002c5a4408f80162e9203ec00b152901c60058a4680b7002c51b405780162b3a029c00b1519010e0058a6c8083002c516403f8016326a007c3ed01e9002e007800b019500e653091fd151d00b62d180668053105c38f40178302634c00d400b835a014c005801701523d5c08040178452005c080805304c208a41298121058a240446386770e4a20e401d820a802f00ec0ce8193058a2404463883901f5002e02981010366002c08086f90072005c01f8029020600b42454017801618cc08086f901d60b3c01f80290016040c24581210202005c1dc8c591b76088a01fc029001618cc167832d09160b1448088e1118e048408086f90ca650ec9f8845b04525aec3d1806b07d60d545f2403987e602b2014c2cf0052035c24582c5120220e4167920501b200a403388972abe002c31981010df21e8c03583eb26f2033a005c103059e122c16289011162213441c88ff06b214a4080801b001601f401c80ff0b22194c32a87a3007e06148b893252406186432082f10802144c43f8858807f003c522403989164bf40078222805b4bf4535400b859e122c1628901005a036435882290206040497e800b0df21e8c01c8b8f075a03f201cc03f005a03642458053059e04841628901118e50ec22d86530d6200e471b403f859e122c1628901024200b406c86b104520404483810325fa00a403388d710722ea419b874d0e4a5d645dd804128f900b6080848b02420b1448089070206014c97e802900ce235c463885f005a00fc22d943b17521d34bac8bbb28fa1944020c4a3076900fe029885f005a040424581030c6e1be4a82962f0e6a1ce439e859f011e009c13580bf05a202f201cc58b059e0cb424582c5120220e447f874d0f5e0cc40ad402d8202122c09082c51202040c02986370df208a4bc8845b2c5e0b5c05e400b8206122c00592fd002e0484014803f138e01c2005c0530016008431b810c8017016c00d81030052019c24582c5120e21e448088c7024200e422d804328765e4402092fd002e13c41678229020600a4033848b0202002c5d484a32eb22eea005c26b064608a41628901109a20e447f800b240a015c113864f0e6603fc53580db030a27bc016920280af12841499325030a29ac251866514fd0106029885f004d00e624582c51202225c014806700360bdc08182cf1072231c0908101007208a4020823d27e247f40838ba280730404089809103420404245835902420b144808839059e00a4033810328ca0ec408b812f29f600041098131002e00e419b831500ad00e61d8800100ce0d648588fe3018600e2098c2190569015e858803980ae1174233803905d2426a097c48b005251940808091011e040c0908161002e184a08bc2cd04f6000482890b31eb23f948438057042608d422e80c305de00e2089c1130c6e014a089c10102061be4b17885f00a5041e31b91e881fb0c1c1f580fd050d040eb3d848a818f031c00d4101801e06c207fc74d094d) (q (ReplayFast.packedGroup 6 0x396c20787d729a6050c8f8989d27ad00ce040800680570c4c08d40238006001c05480cb010205340a2947f1cb6015a003c0bf003204dc00380032c4a05244b581570046044c016801700562f92016c15704661d4c1898657005a20ec46488d91d2a243c06c82fc805b008c11982990626209c42788e32a820b04ba196a12aa602bc1fe91f680472c2ca6a40078032000c01d958f006202fc4b5962502921d4c189800d0cae0a64ab0931f0df6292c6df86cb07ee238c46c858f0b1a006ca388be48007006401d86c50396055c02496250292195c3798309000e019c8028715000622041148023035e048408183f30df6563cb42937722c20324ab040238d8a01ec08f40078d8a072c0ab8049002e001cb1282110d8a072c0ab81490d6e0124379806b017e006418b8023229208b423296850c6e5582011c6f30092040c0ab962502921adc09285910036292445a4007ac4a084436281cb0206006405f803b0092563c0ab962502921adc32b8317024200ec024800715165ab41168837109e116c0de833701fe052c1fc84750035001e0ab9625029200ec1848049037a162c32b831701ca1e3407f800707f2576c35b8675118a185442185ce80430c4c1888090803f589487e80551fbd000e01d8003003e563c207830d2c4a045440c401f80061b9c01f86f1014a055c12e803b2c4a052400f802100320c4c14c802310025d0c05f83f901fd008e06b80fd01d6091c01187530375008600f8019083202940ab82330dce00fc3c5962521fa052401d83130532273c35b80672cba0534030803313a64ca419a827d04ea20f470188df00fe4faa00fc6f30185000e01d80a502ae589487e814904e2543c00e82211fbe00fc02680031f56007c17d830d04f6025cac7896b003208cc14c89d3104a3aec70180350dfe1bf4315401fac4a43f4a8780031f560134052827104423f7c01f8025003a052438a85210df6025c0a08043004200b40ab801f04662ae423480cb22d625aa00fc651008e2ae403e8039003e20da023c0711d7e016402380bd027a11a46db808e80430294b12950f009a010c138871521fa08840018fab0e3615ec37d81571fbe00fc0a48021005a08cc48788c5119e237442093eb14c20242021c03b071a0174030402d8076589408a829100ba027cac7402182ae00ec0298ab900fa007c4418533018e25aa00fc8dd31064fbc2c58daf0035000e026962504e20094010801d21fa000c18480950251000e02696250076007c006802d000618f40358e5b06a900b601d962521fa02940ab827104423f7c026801d0136007cb688043001a01942c5931f007e087c06282110059010e0a3813f00f23b52016c00d005a02f402d80a9011e08cc9bb402d8df658940a48651062623c446f93eb021e25aa00fc04d2c4a09c400e809b21fa08847ef803f043e052405281570ca200ec3338211003e589c2918065263e006c03b858b0df602b418988f111be5a849f78152803f58941388221043e199c01280210076007c1fa806b008609e413d80d3287e00b2069c5bf18d20534099813a810b140c9474043ac4a43f413882211fbe02940ab821f0cce00ec00f83f51492006c0a48651009a007404d80250a4a01dc021803f0e2a1bec04280ad817a0244c648106810b0c4c0c293db12d5017638d940f0b11007e39a962504e20884026801d013643f47ef802500760c349b485210f221e4c7ea807700ba1e34926843930220e340f9801f02990176186803b0dc256fa026d62504e2088410f80850cce017439a80ad014a055cb128149009a019c35b82112742194412e803b283e0fb4a34845b292e2314468869d0946040402b8be504060432056c05d0e6a02940ab96250292021402680670d6e09c401284bd0442087c33393a100420074a8790fd007602b41fa8093061a103c9b486e104be1e44099823702a22c4c02b40adac4a09c4012802121fa0c24094871b313a38da02ec0a502ae58940a48085009a019c35b82710442087c33382110ca200ec12e8065263e162c37d923b00ba06da042d62504e243f4052800d263e08847ef803f010a161c802827b0282140a042c00d00ca162c98f8157004a0084b12814900ce12f435b80ad081e1e5c0f58085275e22d2056c00d0f3a618432585aa814b589437795e904e101c681e8ebd0576411202ec313003101160ab8463036e030c0ac82332d91010e038804300825ae40674017814a019c01d87612b1e0174119896b008a55842328b53007e19349e694450f320fdc20a81490df6006435b9497270a2314283884b005e005c901405dae060172005c03b001501763b080e90032017400d803b2b1e02940338653015a05248d483f7005e213c41d88c91d2a552c33c80d905925582017c03b2b1e006418984752e8657244b5802f00f502b601d958f0626029403386b7037a504a02ec03b2b1e0294033907f317a191ca38803f0df61c1c02e83f702920064b4686b7118a2af44258507240606049e740a581a600ecac7962502921944052801b20fe62f43239471007e1bec1fb805d00320c4c6df829912d61bcc02281af2ac20384056968526ee572202ec03f0076563c0558083246a0174ae440a581a619b4073852901da23a441580a52e060062076c0e70a6a1bec80280ed007e5c0c00c93eb061225aa076c3a101cf) (ReplayFast.packedGroup 6 0x6401580cb03fa033a002c00702620004001800b007e00ec00d876300a2105c077800d001e0012006c03b157202f401580fa80130024005c0012cf6000a004c30d231e055c00b800100061d8c00580990011002e00080030ec6589404e803b04f60a1400580dd11a601b401388a308ee0b6a005c001126a000a003c0010052000a002c01912d600acac74001800200147b34001800e1d8400296250002002c07b80668017001c00287610002053a004d625001500060008009000a001c3ab9625029200ec3c48035001a1c64142884704f606f4043400d8de21e2c003800d00621d5c39b800504621e4c38683d7184e5144019928e8003002400282310372204c0038757007e0034018803b02ae58940a481970e261c6c37d8791246a006c008878d07c220cc01a845b050a09ec000806f00ce1adca4696848023001c3c98009000a08c400680310eae1cdc0cb81b92c4a00ec61383d727420094a288011251e01bc18682850001004627d80f88013001c3b08737000a08c4b128013006a1e3461380250985001e0cb8005046206e4b12803b00221cf439d83270652001c157801f0e36007477b800910260a14140877d2082564cb818eef0082192c31f878d003620cc2918021002613042e0806f02120184071402182ae00fc18781b900022f24034817900ce116406c958f008a116cae38ab880130014b1280092e063cd200fc0050462004419382af00410076002823121690046002823100220abcac984150161004600886ef2bd10046002801125163b74ac94011832e001411881b92c4a00ec18695930c9a0354008801d04f60a143be800100de019c9478ef48003018408c81270412000402f9018803b02142f84011ab26007400282310372024c0418833082a009400e81e92c91002e79a800989fe019a002c197000a589400f800904e20c9c20a8701002100260048005003e589487e800b00431e2c020400b800a007c3ab803f0076589487e873724860024006803102ae1d8439a81b904e2543c00e802501260474020878d082a00440f4879f0df61c3c00585870b86010c06c8237006a25aca07845b14aa0452005c0670b125a940234009800a58940048763054a09c2004c6f307ca0014b129327263e17dc38790fd2a1e0b72002d6252e061054002914507ca048c004942101564e7c0c7830f0e6e0c841ed879b05261bec8c0803f0292055c078821102625174b504009800a0f9420a800900161c3c04c879f0e6e3b72005c08d0c62006c1f286f3248e10548a281232e06589406887150df6002c3ce94cf0e6e052401f83d903025a1404585910205002e37d96250c7e1e448c08149007e03c4b4281550205002601d8415000a4514046802107ca1bccb819625001a1e6c3ce870f0c963b7431e8327200a154c2a68ead0982092422c4005a31e002c01c870b285a06e40688005082a5c0c01d803d0f1a01240f181e90f2207b49a580090062008c14481770fad0026b129703001600e420a800501a21c2c01e878d285a06e449180490f22104410881e903c618fc00d8149007e195c37d803b02ae5ef4145915b23e200241ef811d0986262c39e830f0096013c01b8563026202ec96b843701810126a16803f007656c43ce800d0062055cbde828f071a00d422d93b5119e563c4b588412d1602fa01ed42d29be010201cd42d082a1e7caff81e922f1002e20a97032c4a1c3c0fa931f0f3e052439b81e90c960f7c00d800b007e029c012811d0986333428580390b0e036a01cc7110e1e4c7c20a879f0e6e3b743c6800503d23b6c1ef800b22b60a343fd81f5055a00d422d803f0c96006cb819625014e00942618149023a33342868135019a0074044800d0062055c03386b7008e069437f862a80171054387879f263e1cdc76e878d0c9600e2002c4152c4a00ec005870f03ea4c7c3cf873703d2192c1ef8edd1db61e3414280050073522c88c8034800b05240538025223a06f4002400ba31e50b40dc881301a200ecb819625029200fc01c86f1200a020c38a806700361bec01e81570d6e011c22d896b2b1e002c119840b17cd011eb12814902ae1adc32b803b0cea563c4b588cf03f6065c4208be514260432020c41522f207a4ad3403d8de257a420f82af180d00e62c4942d082a00e43c6917903d200ccad340398b1213dc27c84151246148c01980350f3a07a41ef806d08b100d639a85c1001900ce068915b055e0c9c03a8880805b02cc00d4023ac4a463cc7580b88043044429e8522800f01941384003a31e000c01f80070042227c011864b24a1008e7ef86e70e0a1b7c12d80230f2a18840504023807a003431891728043001c001803f0e0a1b9c0109165016900860038003007e1c1437380212bba1b8c99391190e6a38dc0064021800600fc1188007000600fc082803b2232037c1fa8007000600fc1619469016d001e0018957007d000e01d81b70006030c00180230062055c003962502920084b2e980100ce1adc00c8157065e045c01680408043000c011803102ae08cc0108007007658940a4814d00c25a6c19a93290d6e20f441b80671052237c4218a2b00320a64015955327d655043b0852f0d2203d403180fc8047000c00386c5001a0ac40118033029a00d401c8157003200ae11991fd107a20dc46f884b005500e6186803b273a))) (q (ReplayFast.packedGroup 3 0xfdcad7863f000a403c005803f0012055cb128149000e006c3b1941f200a4bf499c81e300ce1adc00c8657062600440c295c880233f640798fc708422f92007c00902ae58940a48005000e006c0008003001e56bc97e81e90022507c802806709821adc8688fe9094600540c281068023001437987150df60004001900f001600fc004800700365894008812f11d221540174011800e0004001900f001600b401f400f8002105c00140098002000c0058008800b002c0008003000a00260958072800b000400183b30002000c97e830900120014006c03b01450016000800300a21d8c0058157007e001c00d800502ae) (q (ReplayFast.packedGroup 2 0xc1d9800b0002000c3b18051007e00240ab8005001a001c00c802b12d5001e00096630005001601d80010006403cac780050de61c5437d800b007e58940a48657000e006c0008003001e0fdcad7863f00224bf400c83130026047c090818501e6586c07a401380020044001900f00f500460008003001e) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40065 : (runProg 6 (evenMask 217) (s40065,get4 s40065 0) p40065).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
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
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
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
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h48 h64 h69 h79 h84 h108 h112 h116 h120 h127
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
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
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s40065 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3454,Z7423,(R u1 Z3 1)⟩,⟨(R u79 Z785 79),Z4896,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z1578 u15 15) u63 63),Z5643,(R (R Z1578 u15 15) u63 63),(R (R Z1578 u15 15) u63 63)⟩,⟨Z2257,(R Z6791 u116 116),Z2257,Z2257⟩⟩,⟨⟨Z267,Z3665,(R Z7639 u108 108),Z267⟩,⟨(R u84 Z1008 84),Z5049,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1749,Z5809,Z1749,Z1749⟩,⟨(R Z2607 u116 116),Z6907,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z484,Z3859,Z484,Z484⟩,⟨(R Z1206 u56 56),Z5343,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z1868 u108 108) u116 116),Z6190,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z7020 u116 116),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨Z599,Z4768,Z599,Z599⟩,⟨Z1388,(R (R Z5489 u48 48) u112 112),Z1388,Z1388⟩,⟨(R Z2053 u56 56),(R Z6562 u116 116),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7200 u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3519,Z7450,(R u65 Z31 65)⟩,⟨(R u65 Z853 65),Z4950,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1614,Z5678,Z1614,Z1614⟩,⟨Z2332,(R Z6837 u116 116),Z2332,Z2332⟩⟩,⟨⟨(R u7 Z306 7),Z3716,(R Z7701 u108 108),(R u7 Z306 7)⟩,⟨Z1046,Z5236,Z1046,Z1046⟩,⟨Z1765,Z5864,Z1765,Z1765⟩,⟨Z2652,(R Z6930 u116 116),Z2652,Z2652⟩⟩,⟨⟨Z522,Z4199,Z522,Z522⟩,⟨(R u121 Z1274 121),(R (R Z5375 u48 48) u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z1920 u69 69) u103 103),(R Z6278 u108 108),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u57 Z2941 57),Z7059,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z650 u69 69),Z4797,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1413,(R (R Z5544 u48 48) u112 112),Z1413,Z1413⟩,⟨(R u121 Z2121 121),(R Z6674 u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7250,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3570,(R Z7508 u108 108),(R u65 Z64 65)⟩,⟨(R u84 Z894 84),Z4985,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u1 Z1663 1),Z5723,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2412,(R Z6859 u108 108),Z2412,Z2412⟩⟩,⟨⟨(R u1 Z389 1),Z3757,(R Z7757 u116 116),(R u1 Z389 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5270 u48 48) u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1816 u67 67) u103 103),(R Z6014 u108 108),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R (R Z2691 u20 20) u56 56),(R Z6955 u108 108),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨Z552,Z4391,Z552,Z552⟩,⟨Z1319,Z5410,Z1319,Z1319⟩,⟨Z1954,Z6374,Z1954,Z1954⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7107,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z687,Z4833,Z687,Z687⟩,⟨Z1439,Z5589,Z1439,Z1439⟩,⟨(R Z2183 u108 108),(R Z6727 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3359,Z7300,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z163,Z3620,Z7588,Z163⟩,⟨(R Z938 u20 20),Z5016,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1723,(R (R Z5768 u48 48) u112 112),Z1723,Z1723⟩,⟨(R u121 Z2544 121),Z6889,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z459,Z3803,(R (R Z7813 u108 108) u116 116),Z459⟩,⟨Z1126,Z5303,Z1126,Z1126⟩,⟨Z1832,(R Z6094 u116 116),Z1832,Z1832⟩,⟨(R Z2767 u125 125),Z6981,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z570,(R (R Z4651 u48 48) u112 112),Z570,Z570⟩,⟨Z1353,Z5449,Z1353,Z1353⟩,⟨Z1974,Z6466,Z1974,Z1974⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7154 u108 108),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R (R Z4861 u48 48) u112 112),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u126 Z1530 126),Z5615,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2230,Z6756,Z2230,Z2230⟩,⟨Z3417,Z7357,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3471,(R Z7432 u116 116),(R u1 Z7 1)⟩,⟨(R (R Z810 u72 72) u112 112),Z4924,(R (R Z810 u72 72) u112 112),(R (R Z810 u72 72) u112 112)⟩,⟨(R u127 Z1583 127),(R (R Z5656 u48 48) u112 112),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2266,(R Z6802 u108 108),Z2266,Z2266⟩⟩,⟨⟨Z271,Z3677,Z7654,Z271⟩,⟨(R (R u84 Z1018 84) u116 116),Z5203,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1753,(R (R Z5819 u48 48) u112 112),Z1753,Z1753⟩,⟨(R Z2612 u116 116),(R Z6913 u108 108),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z488,Z3863,Z488,Z488⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5350,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z1873,Z6206,Z1873,Z1873⟩,⟨(R u127 Z2862 127),Z7026,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4777 u48 48) u112 112),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1392,Z5497,Z1392,Z1392⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),(R Z6594 u116 116),(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨(R u126 Z3207 126),(R Z7211 u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3531,(R Z7459 u116 116),(R u1 Z36 1)⟩,⟨Z864,(R (R Z4959 u48 48) u112 112),Z864,Z864⟩,⟨(R u64 Z1625 64),(R (R Z5687 u48 48) u112 112),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R Z2344 u125 125),Z6842,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z3726,Z7733,(R (R u7 Z317 7) u15 15)⟩,⟨Z1058,Z5242,Z1058,Z1058⟩,⟨Z1787,Z5966,Z1787,Z1787⟩,⟨(R Z2660 u116 116),Z6935,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z529,Z4255,Z529,Z529⟩,⟨(R u121 Z1280 121),(R (R Z5383 u48 48) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1924,Z6306,Z1924,Z1924⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7069,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z657,Z4808,Z657,Z657⟩,⟨(R u84 Z1422 84),Z5555,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2128 121),(R Z6702 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3319,Z7259,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3586,(R Z7518 u108 108),(R u65 Z68 65)⟩,⟨(R u84 Z902 84),Z4992,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1692 65),(R (R Z5734 u48 48) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u79 Z2440 79),(R Z6867 u116 116),(R u79 Z2440 79),(R u79 Z2440 79)⟩⟩,⟨⟨(R u65 Z418 65),Z3778,(R (R Z7764 u108 108) u116 116),(R u65 Z418 65)⟩,⟨Z1103,Z5275,Z1103,Z1103⟩,⟨Z1820,Z6030,Z1820,Z1820⟩,⟨(R (R Z2740 u54 54) u61 61),Z6964,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z556,(R (R Z4443 u48 48) u112 112),Z556,Z556⟩,⟨Z1326,Z5429,Z1326,Z1326⟩,⟨Z1959,Z6406,Z1959,Z1959⟩,⟨Z3018,Z7118,Z3018,Z3018⟩⟩,⟨⟨Z692,Z4840,Z692,Z692⟩,⟨Z1461,Z5598,Z1461,Z1461⟩,⟨(R Z2188 u108 108),Z6733,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3376,Z7312,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3637,Z7592,(R u84 Z181 84)⟩,⟨Z943,(R (R Z5022 u48 48) u112 112),Z943,Z943⟩,⟨Z1729,Z5774,Z1729,Z1729⟩,⟨(R u121 Z2551 121),Z6893,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z469,Z3809,(R Z7825 u116 116),Z469⟩,⟨(R u7 Z1135 7),Z5317,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1836,Z6122,Z1836,Z1836⟩,⟨(R u126 Z2803 126),Z6993,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z577,Z4679,Z577,Z577⟩,⟨Z1361,Z5462,Z1361,Z1361⟩,⟨(R u7 Z1984 7),Z6498,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3060 121),(R Z7163 u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R (R Z4869 u48 48) u112 112),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u126 Z1539 126),Z5621,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2237 u108 108),Z6764,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3425,(R Z7368 u116 116),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3491,(R Z7440 u108 108),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),(R (R Z4930 u48 48) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u79 Z1591 79),(R (R Z5665 u48 48) u112 112),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2310,(R Z6816 u116 116),Z2310,Z2310⟩⟩,⟨⟨Z293,Z3692,Z7667,Z293⟩,⟨(R (R u84 Z1022 84) u116 116),Z5213,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1757,(R (R Z5838 u48 48) u112 112),Z1757,Z1757⟩,⟨Z2620,Z6919,Z2620,Z2620⟩⟩,⟨⟨Z492,Z3875,Z492,Z492⟩,⟨(R u57 Z1239 57),(R (R Z5356 u48 48) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1893,(R Z6226 u116 116),Z1893,Z1893⟩,⟨(R u120 Z2920 120),Z7038,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u79 Z629 79),Z4787,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1397,(R (R Z5514 u48 48) u112 112),Z1397,Z1397⟩,⟨(R u57 Z2095 57),Z6618,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 Z3254 127),Z7227,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3547,(R Z7475 u108 108),(R u1 Z40 1)⟩,⟨Z881,(R (R Z4972 u48 48) u112 112),Z881,Z881⟩,⟨Z1640,Z5696,Z1640,Z1640⟩,⟨(R u126 Z2380 126),(R Z6846 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u7 Z338 7),Z3735,(R Z7744 u108 108),(R u7 Z338 7)⟩,⟨(R (R Z1073 u69 69) u87 87),Z5249,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z1791,Z5982,Z1791,Z1791⟩,⟨(R Z2664 u116 116),Z6939,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u79 Z538 79),Z4283,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1296,Z5395,Z1296,Z1296⟩,⟨Z1937,(R Z6334 u108 108),Z1937,Z1937⟩,⟨(R u121 Z2953 121),Z7073,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4824,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u84 Z1428 84),(R (R Z5566 u48 48) u112 112),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2145,Z6715,Z2145,Z2145⟩,⟨Z3328,(R Z7285 u116 116),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z87,Z3594,(R Z7529 u116 116),Z87⟩,⟨(R u84 Z906 84),Z4997,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1700 65),Z5745,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2509 57),(R Z6878 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u65 Z427 65),Z3784,(R Z7780 u116 116),(R u65 Z427 65)⟩,⟨Z1110,(R (R Z5285 u48 48) u112 112),Z1110,Z1110⟩,⟨Z1824,Z6054,Z1824,Z1824⟩,⟨(R Z2745 u61 61),Z6970,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z560,(R (R Z4485 u48 48) u112 112),Z560,Z560⟩,⟨Z1337,(R (R Z5436 u48 48) u112 112),Z1337,Z1337⟩,⟨Z1963,Z6430,Z1963,Z1963⟩,⟨(R u57 Z3032 57),Z7131,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z699,Z4845,Z699,Z699⟩,⟨Z1475,Z5604,Z1475,Z1475⟩,⟨Z2194,Z6738,Z2194,Z2194⟩,⟨Z3384,Z7337,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z3645,Z7596,(R (R Z189 u67 67) u72 72)⟩,⟨(R (R Z969 u67 67) u87 87),(R (R Z5036 u48 48) u112 112),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1736,Z5784,Z1736,Z1736⟩,⟨Z2564,(R Z6897 u108 108),Z2564,Z2564⟩⟩,⟨⟨Z476,Z3833,(R Z7842 u116 116),Z476⟩,⟨(R u7 Z1143 7),Z5322,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1842,Z6138,Z1842,Z1842⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6999 u116 116),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨Z586,Z4739,Z586,Z586⟩,⟨Z1365,Z5471,Z1365,Z1365⟩,⟨(R u7 Z1992 7),Z6522,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u64 Z3088 64),Z7188,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u79 Z754 79),Z4874,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u126 Z1545 126),Z5630,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2241,Z6779,Z2241,Z2241⟩,⟨Z3439,(R Z7390 u116 116),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3503,Z7446,(R u1 Z18 1)⟩,⟨(R u65 Z845 65),Z4942,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1606,(R (R Z5673 u48 48) u112 112),Z1606,Z1606⟩,⟨(R (R Z2320 u46 46) u61 61),Z6823,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3710,Z7688,(R (R Z297 u69 69) u72 72)⟩,⟨Z1032,Z5225,Z1032,Z1032⟩,⟨Z1761,(R (R Z5845 u48 48) u112 112),Z1761,Z1761⟩,⟨Z2634,Z6924,Z2634,Z2634⟩⟩,⟨⟨(R Z515 u15 15),Z3999,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u121 Z1265 121),(R (R Z5366 u48 48) u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1903,Z6254,Z1903,Z1903⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),(R Z7051 u116 116),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4792 u48 48) u112 112),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1404,Z5523,Z1404,Z1404⟩,⟨(R u121 Z2112 121),Z6642,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7244 u108 108),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3564,Z7502,(R u1 Z44 1)⟩,⟨(R Z887 u20 20),Z4980,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1656 u128 128),(R (R Z5710 u48 48) u112 112),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u126 Z2393 126),(R Z6852 u108 108),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u7 Z342 7),Z3750,(R Z7752 u116 116),(R u7 Z342 7)⟩,⟨Z1077,(R (R Z5261 u48 48) u112 112),Z1077,Z1077⟩,⟨Z1805,Z5998,Z1805,Z1805⟩,⟨Z2674,(R Z6944 u116 116),Z2674,Z2674⟩⟩,⟨⟨Z548,Z4299,Z548,Z548⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5401 u48 48) u112 112),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6354,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2961 121),Z7083,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z682,Z4829,Z682,Z682⟩,⟨(R u84 Z1434 84),Z5575,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6720,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3352,Z7296,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3608,Z7568,(R u7 (R u1 Z101 1) 7)⟩,⟨Z910,Z5012,Z910,Z910⟩,⟨Z1706,Z5757,Z1706,Z1706⟩,⟨(R u121 Z2535 121),Z6885,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z440,Z3795,(R Z7799 u108 108),Z440⟩,⟨Z1121,(R (R Z5294 u48 48) u112 112),Z1121,Z1121⟩,⟨Z1828,Z6070,Z1828,Z1828⟩,⟨Z2758,Z6976,Z2758,Z2758⟩⟩,⟨⟨Z564,Z4545,Z564,Z564⟩,⟨Z1341,Z5441,Z1341,Z1341⟩,⟨Z1969,Z6446,Z1969,Z1969⟩,⟨(R u121 Z3046 121),(R Z7135 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z703,Z4853,Z703,Z703⟩,⟨(R Z1496 u125 125),(R (R Z5610 u48 48) u112 112),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2210,Z6752,Z2210,Z2210⟩,⟨Z3390,(R Z7351 u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3656,(R Z7621 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1001 84),Z5042,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1741,(R (R Z5797 u48 48) u112 112),Z1741,Z1741⟩,⟨(R (R Z2585 u54 54) u58 58),Z6902,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z480,Z3840,Z480,Z480⟩,⟨(R u7 Z1149 7),Z5338,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1857,Z6170,Z1857,Z1857⟩,⟨(R u126 Z2818 126),Z7010,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z595 u108 108),(R (R Z4744 u48 48) u112 112),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1378,Z5479,Z1378,Z1378⟩,⟨(R u7 Z1997 7),Z6542,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3095 u58 58),Z7194,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z775,(R (R Z4884 u48 48) u112 112),Z775,Z775⟩,⟨Z1554,(R (R Z5636 u48 48) u112 112),Z1554,Z1554⟩,⟨Z2250,Z6784,Z2250,Z2250⟩,⟨Z3446,Z7402,Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3456,Z7424,(R u1 Z4 1)⟩,⟨(R u79 Z787 79),Z4899,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1579 u15 15) u63 63),Z5645,(R (R Z1579 u15 15) u63 63),(R (R Z1579 u15 15) u63 63)⟩,⟨Z2258,Z6794,Z2258,Z2258⟩⟩,⟨⟨Z268,Z3671,(R Z7641 u116 116),Z268⟩,⟨(R u84 Z1010 84),Z5052,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1750,Z5812,Z1750,Z1750⟩,⟨(R Z2608 u116 116),Z6909,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z485,Z3860,Z485,Z485⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z5345 u48 48) u112 112),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R (R Z1869 u108 108) u116 116),Z6194,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u120 Z2852 120),Z7021,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z605,Z4773,Z605,Z605⟩,⟨Z1389,(R (R Z5490 u48 48) u112 112),Z1389,Z1389⟩,⟨(R (R Z2054 u48 48) u56 56),Z6570,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u126 Z3204 126),Z7203,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3524,(R Z7451 u116 116),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),Z4953,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u64 Z1615 64),(R (R Z5680 u48 48) u112 112),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2336,Z6839,Z2336,Z2336⟩⟩,⟨⟨(R u7 Z309 7),Z3718,(R Z7708 u108 108),(R u7 Z309 7)⟩,⟨Z1049,Z5237,Z1049,Z1049⟩,⟨Z1773,Z5954,Z1773,Z1773⟩,⟨Z2656,Z6932,Z2656,Z2656⟩⟩,⟨⟨Z523,Z4203,Z523,Z523⟩,⟨(R u121 Z1276 121),Z5376,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z1921 u69 69) u103 103),Z6282,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u57 Z2945 57),Z7061,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z652,Z4800,Z652,Z652⟩,⟨(R Z1415 u20 20),Z5547,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u121 Z2123 121),(R Z6682 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7251,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3572,(R Z7510 u116 116),(R u65 Z65 65)⟩,⟨Z897,Z4986,Z897,Z897⟩,⟨(R u1 Z1666 1),Z5730,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2423 u15 15) u48 48),(R Z6861 u116 116),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩⟩,⟨⟨(R u1 Z392 1),Z3763,Z7760,(R u1 Z392 1)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5271,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1817 u67 67) u103 103),Z6018,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z6957 u116 116),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨Z553,Z4399,Z553,Z553⟩,⟨Z1320,Z5413,Z1320,Z1320⟩,⟨Z1955,(R Z6386 u108 108),Z1955,Z1955⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7108,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z689,Z4834,Z689,Z689⟩,⟨(R u84 Z1440 84),(R (R Z5591 u48 48) u112 112),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2185 u108 108),(R Z6729 u116 116),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3372,Z7301,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3632,Z7589,(R Z164 u20 20)⟩,⟨(R Z940 u20 20),Z5017,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1724,(R (R Z5769 u48 48) u112 112),Z1724,Z1724⟩,⟨(R u121 Z2547 121),Z6890,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z462,Z3805,(R Z7821 u116 116),Z462⟩,⟨Z1127,Z5305,Z1127,Z1127⟩,⟨Z1833,Z6102,Z1833,Z1833⟩,⟨(R Z2769 u125 125),Z6986,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z573,(R (R Z4655 u48 48) u112 112),Z573,Z573⟩,⟨Z1355,Z5452,Z1355,Z1355⟩,⟨Z1975,(R Z6478 u108 108),Z1975,Z1975⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7156 u116 116),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z4862,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u126 Z1533 126),Z5617,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2232,Z6758,Z2232,Z2232⟩,⟨Z3420,(R Z7358 u108 108),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3472,Z7435,(R u1 Z9 1)⟩,⟨Z811,Z4926,Z811,Z811⟩,⟨(R u79 Z1585 79),Z5661,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R Z2267 u48 48),(R Z6804 u116 116),(R Z2267 u48 48),(R Z2267 u48 48)⟩⟩,⟨⟨Z290,Z3689,Z7660,Z290⟩,⟨(R (R u84 Z1019 84) u116 116),Z5204,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1754,(R (R Z5821 u48 48) u112 112),Z1754,Z1754⟩,⟨Z2613,(R Z6915 u116 116),Z2613,Z2613⟩⟩,⟨⟨Z489,Z3864,Z489,Z489⟩,⟨(R u120 Z1223 120),Z5352,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z1879,Z6210,Z1879,Z1879⟩,⟨(R u120 Z2907 120),(R Z7029 u116 116),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R Z625 u15 15),Z4782,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1393,Z5501,Z1393,Z1393⟩,⟨Z2083,Z6602,Z2083,Z2083⟩,⟨(R u126 Z3208 126),(R Z7213 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3534,Z7462,(R u1 Z37 1)⟩,⟨Z869,Z4962,Z869,Z869⟩,⟨(R u64 Z1626 64),(R (R Z5688 u48 48) u112 112),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R Z2345 u125 125),Z6843,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u7 Z335 7),Z3729,(R Z7737 u108 108),(R u7 Z335 7)⟩,⟨Z1067,Z5243,Z1067,Z1067⟩,⟨Z1788,Z5970,Z1788,Z1788⟩,⟨(R Z2661 u116 116),Z6936,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u79 Z531 79),Z4259,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1282,Z5385,Z1282,Z1282⟩,⟨Z1925,Z6310,Z1925,Z1925⟩,⟨(R u121 Z2949 121),Z7070,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z663,Z4811,Z663,Z663⟩,⟨Z1423,Z5557,Z1423,Z1423⟩,⟨Z2131,(R Z6710 u116 116),Z2131,Z2131⟩,⟨Z3323,(R Z7261 u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3589,(R Z7520 u116 116),(R u65 Z69 65)⟩,⟨(R u84 Z903 84),Z4994,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1694 65),(R (R Z5736 u48 48) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6868,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R u65 Z421 65),Z3780,(R Z7768 u116 116),(R u65 Z421 65)⟩,⟨Z1104,(R (R Z5278 u48 48) u112 112),Z1104,Z1104⟩,⟨Z1821,Z6038,Z1821,Z1821⟩,⟨(R (R Z2741 u54 54) u61 61),Z6965,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z557,Z4447,Z557,Z557⟩,⟨Z1328,Z5432,Z1328,Z1328⟩,⟨Z1960,Z6410,Z1960,Z1960⟩,⟨(R u57 Z3020 57),Z7119,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z693,(R (R Z4842 u48 48) u112 112),Z693,Z693⟩,⟨(R (R Z1469 u30 30) u61 61),Z5599,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2189,Z6734,Z2189,Z2189⟩,⟨Z3378,Z7322,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z182,Z3641,(R Z7593 u108 108),Z182⟩,⟨(R u84 Z945 84),Z5025,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1733,Z5775,Z1733,Z1733⟩,⟨Z2556,Z6894,Z2556,Z2556⟩⟩,⟨⟨Z470,Z3823,(R (R Z7828 u108 108) u116 116),Z470⟩,⟨(R u7 Z1137 7),Z5318,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1837,Z6126,Z1837,Z1837⟩,⟨(R u126 Z2806 126),Z6994,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z580,Z4734,Z580,Z580⟩,⟨Z1362,(R (R Z5466 u48 48) u112 112),Z1362,Z1362⟩,⟨(R u7 Z1986 7),Z6502,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3071,(R (R Z7168 u108 108) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z4870,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u126 Z1541 126),Z5623,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2238 u108 108),Z6769,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3427,Z7372,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3498,(R Z7442 u116 116),(R u1 Z15 1)⟩,⟨(R u1 Z825 1),Z4932,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u127 Z1592 127),Z5666,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6817,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3696,(R Z7671 u116 116),(R (R Z294 u69 69) u72 72)⟩,⟨Z1023,(R (R Z5215 u48 48) u112 112),Z1023,Z1023⟩,⟨Z1758,(R (R Z5839 u48 48) u112 112),Z1758,Z1758⟩,⟨Z2623,Z6920,Z2623,Z2623⟩⟩,⟨⟨Z493,Z3881,Z493,Z493⟩,⟨(R u57 Z1242 57),Z5357,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1894,Z6234,Z1894,Z1894⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),Z7042,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩⟩,⟨⟨Z631,Z4788,Z631,Z631⟩,⟨Z1398,Z5516,Z1398,Z1398⟩,⟨(R u57 Z2097 57),(R Z6622 u116 116),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u127 Z3255 127),Z7228,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3548,(R Z7481 u116 116),(R u1 Z41 1)⟩,⟨Z882,Z4973,Z882,Z882⟩,⟨Z1644,Z5698,Z1644,Z1644⟩,⟨(R u126 Z2382 126),Z6847,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u7 Z339 7),Z3737,(R Z7746 u116 116),(R u7 Z339 7)⟩,⟨(R Z1074 u69 69),(R (R Z5251 u48 48) u112 112),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1793,Z5986,Z1793,Z1793⟩,⟨Z2665,Z6940,Z2665,Z2665⟩⟩,⟨⟨(R Z543 u67 67),(R (R Z4285 u48 48) u112 112),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1302,(R (R Z5397 u48 48) u112 112),Z1302,Z1302⟩,⟨(R (R Z1945 u46 46) u54 54),Z6338,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2955 121),Z7075,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4826,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u84 Z1429 84),(R (R Z5567 u48 48) u112 112),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2151,Z6716,Z2151,Z2151⟩,⟨Z3337,(R (R Z7288 u108 108) u116 116),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3595,Z7540,(R u7 (R u1 Z89 1) 7)⟩,⟨Z907,Z5000,Z907,Z907⟩,⟨(R u65 Z1701 65),Z5748,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2512 57),(R (R Z6879 u108 108) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u65 Z428 65),Z3786,(R Z7789 u116 116),(R u65 Z428 65)⟩,⟨Z1114,Z5290,Z1114,Z1114⟩,⟨Z1825,Z6058,Z1825,Z1825⟩,⟨Z2748,Z6972,Z2748,Z2748⟩⟩,⟨⟨Z561,Z4491,Z561,Z561⟩,⟨Z1338,Z5437,Z1338,Z1338⟩,⟨Z1965,(R Z6434 u108 108),Z1965,Z1965⟩,⟨(R u57 Z3033 57),Z7132,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z700,Z4847,Z700,Z700⟩,⟨Z1484,Z5606,Z1484,Z1484⟩,⟨Z2196,(R Z6744 u108 108),Z2196,Z2196⟩,⟨Z3385,(R Z7341 u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3647,(R Z7608 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z997 84),(R (R Z5037 u48 48) u112 112),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1738,(R (R Z5789 u48 48) u112 112),Z1738,Z1738⟩,⟨Z2576,Z6898,Z2576,Z2576⟩⟩,⟨⟨Z477,Z3835,(R (R Z7844 u108 108) u116 116),Z477⟩,⟨(R u7 Z1145 7),Z5325,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1845,Z6142,Z1845,Z1845⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7003,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z589,Z4740,Z589,Z589⟩,⟨Z1366,(R (R Z5474 u48 48) u112 112),Z1366,Z1366⟩,⟨(R u7 Z1993 7),(R Z6526 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u64 Z3089 64),Z7191,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z758,(R (R Z4876 u48 48) u112 112),Z758,Z758⟩,⟨(R u126 Z1546 126),(R (R Z5632 u48 48) u112 112),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2244,Z6781,Z2244,Z2244⟩,⟨Z3441,(R (R Z7393 u108 108) u116 116),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,Z7447,(R u65 Z21 65)⟩,⟨(R u65 Z847 65),(R (R Z4945 u48 48) u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1611,Z5674,Z1611,Z1611⟩,⟨Z2323,(R Z6827 u116 116),Z2323,Z2323⟩⟩,⟨⟨(R Z298 u69 69),Z3712,(R Z7693 u108 108),(R Z298 u69 69)⟩,⟨Z1038,(R (R Z5228 u48 48) u112 112),Z1038,Z1038⟩,⟨Z1762,(R (R Z5848 u48 48) u112 112),Z1762,Z1762⟩,⟨Z2635,Z6925,Z2635,Z2635⟩⟩,⟨⟨(R Z518 u15 15),Z4099,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u121 Z1268 121),Z5369,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1905,Z6258,Z1905,Z1905⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),Z7054,(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u79 Z638 79),Z4793,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1406,(R (R Z5525 u48 48) u112 112),Z1406,Z1406⟩,⟨(R u121 Z2115 121),(R Z6646 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7246 u116 116),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3566,Z7504,(R u1 Z45 1)⟩,⟨(R Z888 u20 20),Z4981,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1657 u128 128),Z5713,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u126 Z2394 126),Z6856,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u7 Z343 7),Z3752,Z7753,(R u7 Z343 7)⟩,⟨Z1079,Z5266,Z1079,Z1079⟩,⟨(R (R Z1813 u67 67) u103 103),Z6002,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨Z2680,Z6947,Z2680,Z2680⟩⟩,⟨⟨Z549,Z4315,Z549,Z549⟩,⟨(R (R Z1314 u30 30) u58 58),Z5404,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z1951,Z6358,Z1951,Z1951⟩,⟨(R u121 Z2962 121),Z7084,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z683,Z4830,Z683,Z683⟩,⟨(R u84 Z1435 84),Z5577,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6721,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3353,Z7297,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z141,Z3610,Z7572,Z141⟩,⟨Z915,Z5013,Z915,Z915⟩,⟨Z1712,Z5759,Z1712,Z1712⟩,⟨(R u121 Z2538 121),Z6886,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z452,Z3799,(R Z7801 u116 116),Z452⟩,⟨Z1123,(R (R Z5296 u48 48) u112 112),Z1123,Z1123⟩,⟨Z1829,Z6074,Z1829,Z1829⟩,⟨Z2761,Z6977,Z2761,Z2761⟩⟩,⟨⟨Z565,Z4567,Z565,Z565⟩,⟨Z1346,Z5445,Z1346,Z1346⟩,⟨Z1971,Z6450,Z1971,Z1971⟩,⟨(R u121 Z3047 121),Z7146,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z704,Z4855,Z704,Z704⟩,⟨(R Z1497 u125 125),Z5611,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2212,Z6753,Z2212,Z2212⟩,⟨Z3412,Z7353,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z247,Z3658,Z7622,Z247⟩,⟨(R u84 Z1002 84),Z5043,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1743,(R (R Z5798 u48 48) u112 112),Z1743,Z1743⟩,⟨(R (R Z2586 u54 54) u58 58),Z6903,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z481,Z3841,Z481,Z481⟩,⟨Z1182,Z5340,Z1182,Z1182⟩,⟨(R (R Z1865 u108 108) u116 116),Z6174,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2825,(R Z7012 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R Z596 u108 108),Z4745,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1381,(R (R Z5481 u48 48) u112 112),Z1381,Z1381⟩,⟨Z2030,Z6550,Z2030,Z2030⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),Z7196,(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R Z779 u15 15),(R (R Z4885 u48 48) u112 112),(R Z779 u15 15),(R Z779 u15 15)⟩,⟨Z1558,Z5638,Z1558,Z1558⟩,⟨Z2251,Z6785,Z2251,Z2251⟩,⟨Z3447,(R Z7407 u108 108),Z3447,Z3447⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3469,Z7428,(R u1 Z5 1)⟩,⟨(R u79 Z790 79),Z4921,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1580,Z5648,Z1580,Z1580⟩,⟨Z2262,Z6795,Z2262,Z2262⟩⟩,⟨⟨Z269,Z3674,(R Z7648 u108 108),Z269⟩,⟨(R u84 Z1013 84),Z5198,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1751,(R (R Z5817 u48 48) u112 112),Z1751,Z1751⟩,⟨(R Z2610 u116 116),Z6911,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z486,Z3861,Z486,Z486⟩,⟨(R (R Z1208 u20 20) u56 56),Z5346,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R (R Z1870 u108 108) u116 116),Z6198,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u127 (R u120 Z2853 120) 127),(R Z7023 u108 108),(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨Z609,Z4774,Z609,Z609⟩,⟨Z1390,(R (R Z5492 u48 48) u112 112),Z1390,Z1390⟩,⟨(R (R Z2055 u48 48) u56 56),Z6574,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u126 Z3205 126),Z7204,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3527,Z7453,(R u65 Z33 65)⟩,⟨(R u65 Z856 65),Z4955,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u64 Z1616 64),Z5682,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2339,Z6840,Z2339,Z2339⟩⟩,⟨⟨(R u7 Z312 7),Z3722,(R Z7721 u116 116),(R u7 Z312 7)⟩,⟨Z1054,Z5238,Z1054,Z1054⟩,⟨Z1779,Z5958,Z1779,Z1779⟩,⟨Z2657,Z6933,Z2657,Z2657⟩⟩,⟨⟨(R u79 Z525 79),Z4207,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u121 Z1277 121),Z5378,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z1922 u69 69),Z6294,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u57 Z2946 57),(R Z7064 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z653,(R (R Z4806 u48 48) u112 112),Z653,Z653⟩,⟨(R Z1419 u20 20),Z5549,(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u121 Z2125 121),(R Z6690 u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3317,Z7252,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3574,Z7515,(R u65 Z66 65)⟩,⟨Z899,Z4987,Z899,Z899⟩,⟨(R u1 Z1672 1),(R (R Z5732 u48 48) u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2426 u15 15) u48 48) u63 63),Z6864,(R (R (R Z2426 u15 15) u48 48) u63 63),(R (R (R Z2426 u15 15) u48 48) u63 63)⟩⟩,⟨⟨(R u1 Z398 1),Z3775,(R Z7761 u116 116),(R u1 Z398 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5272,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1818,(R Z6022 u116 116),Z1818,Z1818⟩,⟨Z2719,Z6959,Z2719,Z2719⟩⟩,⟨⟨Z554,Z4407,Z554,Z554⟩,⟨Z1322,(R (R Z5424 u48 48) u112 112),Z1322,Z1322⟩,⟨Z1956,Z6390,Z1956,Z1956⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7112,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z690,Z4836,Z690,Z690⟩,⟨Z1443,Z5592,Z1443,Z1443⟩,⟨(R Z2186 u108 108),Z6731,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3373,(R Z7303 u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3633,Z7590,(R Z165 u20 20)⟩,⟨(R Z941 u20 20),Z5019,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1726,(R (R Z5770 u48 48) u112 112),Z1726,Z1726⟩,⟨(R u121 Z2548 121),Z6891,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z464,Z3806,Z7822,Z464⟩,⟨Z1128,Z5314,Z1128,Z1128⟩,⟨Z1834,Z6110,Z1834,Z1834⟩,⟨(R Z2770 u125 125),(R Z6988 u108 108),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z574,(R (R Z4659 u48 48) u112 112),Z574,Z574⟩,⟨Z1358,Z5454,Z1358,Z1358⟩,⟨Z1976,(R Z6486 u116 116),Z1976,Z1976⟩,⟨(R u121 Z3058 121),Z7158,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z4864,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u126 Z1535 126),(R (R Z5618 u48 48) u112 112),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2233,(R Z6760 u108 108),Z2233,Z2233⟩,⟨Z3422,(R Z7360 u116 116),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3475,Z7436,(R u1 Z12 1)⟩,⟨(R u1 Z814 1),Z4927,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u127 Z1586 127),Z5663,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2268 u48 48),Z6808,(R Z2268 u48 48),(R Z2268 u48 48)⟩⟩,⟨⟨Z291,Z3690,Z7661,Z291⟩,⟨(R (R u84 Z1020 84) u116 116),Z5206,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1755,Z5826,Z1755,Z1755⟩,⟨Z2618,Z6917,Z2618,Z2618⟩⟩,⟨⟨Z490,Z3866,Z490,Z490⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5353,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z1885,(R Z6218 u108 108),Z1885,Z1885⟩,⟨(R u120 Z2908 120),(R (R Z7032 u108 108) u116 116),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u79 Z626 79),Z4784,(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z1394,Z5504,Z1394,Z1394⟩,⟨(R u57 Z2086 57),Z6610,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3209 126),Z7217,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3545,(R Z7464 u108 108),(R u1 Z38 1)⟩,⟨Z871,Z4964,Z871,Z871⟩,⟨Z1633,(R (R Z5689 u48 48) u112 112),Z1633,Z1633⟩,⟨(R Z2346 u125 125),(R Z6844 u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u7 Z336 7),Z3732,(R Z7739 u116 116),(R u7 Z336 7)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5245,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z1789,Z5974,Z1789,Z1789⟩,⟨(R Z2662 u116 116),Z6937,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u79 Z532 79),Z4271,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1288,Z5388,Z1288,Z1288⟩,⟨Z1928,Z6314,Z1928,Z1928⟩,⟨(R u121 Z2951 121),Z7071,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z673 u30 30),Z4815,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u84 Z1425 84),(R (R Z5559 u48 48) u112 112),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2136,Z6713,Z2136,Z2136⟩,⟨Z3326,Z7267,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3591,Z7525,(R u65 Z70 65)⟩,⟨(R u84 Z904 84),(R (R Z4995 u48 48) u112 112),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1695 65),Z5738,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6874 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R u65 Z422 65),Z3782,Z7770,(R u65 Z422 65)⟩,⟨Z1105,Z5279,Z1105,Z1105⟩,⟨Z1822,Z6042,Z1822,Z1822⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6967 u108 108),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z558,Z4461,Z558,Z558⟩,⟨Z1331,Z5433,Z1331,Z1331⟩,⟨Z1961,Z6414,Z1961,Z1961⟩,⟨(R u57 Z3021 57),(R Z7124 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z695,Z4843,Z695,Z695⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5601 u48 48) u112 112),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2191,Z6736,Z2191,Z2191⟩,⟨Z3380,Z7333,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3642,Z7594,(R u84 Z183 84)⟩,⟨(R u84 Z947 84),Z5027,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1734,Z5777,Z1734,Z1734⟩,⟨Z2560,Z6895,Z2560,Z2560⟩⟩,⟨⟨Z472,Z3824,(R Z7829 u108 108),Z472⟩,⟨(R u7 Z1139 7),(R (R Z5320 u48 48) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1838,Z6130,Z1838,Z1838⟩,⟨(R u126 Z2807 126),Z6996,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z583,Z4735,Z583,Z583⟩,⟨Z1363,Z5468,Z1363,Z1363⟩,⟨(R u7 Z1987 7),Z6510,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u64 Z3077 64),(R Z7170 u116 116),(R u64 Z3077 64),(R u64 Z3077 64)⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z4871,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u126 Z1542 126),(R (R Z5625 u48 48) u112 112),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2239 u108 108),Z6771,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3428,(R Z7373 u108 108),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3500,Z7444,(R u1 Z16 1)⟩,⟨(R u65 Z840 65),Z4933,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5670,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6818,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3707,(R Z7676 u116 116),(R (R Z295 u69 69) u72 72)⟩,⟨Z1027,Z5220,Z1027,Z1027⟩,⟨Z1759,(R (R Z5841 u48 48) u112 112),Z1759,Z1759⟩,⟨Z2626,Z6922,Z2626,Z2626⟩⟩,⟨⟨Z503,Z3983,Z503,Z503⟩,⟨(R u57 Z1245 57),Z5358,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1897,Z6242,Z1897,Z1897⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z7043,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨Z632,Z4789,Z632,Z632⟩,⟨Z1400,Z5517,Z1400,Z1400⟩,⟨(R u57 Z2100 57),Z6634,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u127 Z3256 127),Z7232,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3550,(R (R Z7484 u108 108) u116 116),(R u1 Z42 1)⟩,⟨Z884,Z4974,Z884,Z884⟩,⟨(R Z1654 u128 128),Z5700,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u126 Z2384 126),Z6848,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u7 Z340 7),Z3738,Z7749,(R u7 Z340 7)⟩,⟨(R (R Z1075 u69 69) u87 87),Z5256,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z1794,Z5990,Z1794,Z1794⟩,⟨Z2668,Z6941,Z2668,Z2668⟩⟩,⟨⟨Z546,(R (R Z4287 u48 48) u112 112),Z546,Z546⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5398 u48 48) u112 112),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6342 u116 116),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2956 121),Z7076,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z679,Z4827,Z679,Z679⟩,⟨(R u84 Z1431 84),(R (R Z5568 u48 48) u112 112),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6717,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3341,Z7293,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3596,(R Z7542 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z908,Z5008,Z908,Z908⟩,⟨(R u65 Z1703 65),Z5753,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2515 57),(R Z6883 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u65 Z430 65),Z3787,(R (R Z7792 u108 108) u116 116),(R u65 Z430 65)⟩,⟨Z1118,(R (R Z5292 u48 48) u112 112),Z1118,Z1118⟩,⟨Z1826,Z6062,Z1826,Z1826⟩,⟨Z2749,Z6974,Z2749,Z2749⟩⟩,⟨⟨Z562,Z4531,Z562,Z562⟩,⟨Z1339,Z5438,Z1339,Z1339⟩,⟨Z1966,Z6438,Z1966,Z1966⟩,⟨(R u57 Z3034 57),(R Z7133 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z701,Z4851,Z701,Z701⟩,⟨Z1487,Z5608,Z1487,Z1487⟩,⟨Z2198,Z6749,Z2198,Z2198⟩,⟨Z3386,Z7343,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3649,Z7612,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z998 84),(R (R Z5038 u48 48) u112 112),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1739,Z5794,Z1739,Z1739⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6899 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z478,Z3837,(R (R Z7849 u108 108) u116 116),Z478⟩,⟨(R u7 Z1146 7),(R (R Z5333 u48 48) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1848,(R Z6154 u108 108),Z1848,Z1848⟩,⟨(R u126 Z2815 126),Z7004,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z593,Z4741,Z593,Z593⟩,⟨Z1369,Z5475,Z1369,Z1369⟩,⟨(R u7 Z1995 7),Z6534,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u64 Z3090 64),Z7192,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z769,Z4881,Z769,Z769⟩,⟨Z1547,(R (R Z5633 u48 48) u112 112),Z1547,Z1547⟩,⟨Z2245,Z6782,Z2245,Z2245⟩,⟨Z3443,Z7399,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3506,Z7448,(R u65 Z22 65)⟩,⟨(R u65 Z849 65),Z4946,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1612,Z5675,Z1612,Z1612⟩,⟨Z2326,Z6830,Z2326,Z2326⟩⟩,⟨⟨(R u7 Z302 7),Z3713,(R Z7695 u116 116),(R u7 Z302 7)⟩,⟨Z1041,Z5230,Z1041,Z1041⟩,⟨Z1763,Z5855,Z1763,Z1763⟩,⟨Z2637,Z6926,Z2637,Z2637⟩⟩,⟨⟨(R Z519 u15 15),Z4113,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u121 Z1270 121),Z5371,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1914,Z6262,Z1914,Z1914⟩,⟨(R u57 Z2939 57),Z7055,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u79 Z641 79),Z4794,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1407,(R (R Z5535 u48 48) u112 112),Z1407,Z1407⟩,⟨(R u121 Z2117 121),Z6650,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7248,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3568,Z7505,(R u65 Z62 65)⟩,⟨(R u84 Z891 84),Z4982,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1658 u128 128),Z5715,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2396 u112 112),Z6857,(R Z2396 u112 112),(R Z2396 u112 112)⟩⟩,⟨⟨(R u7 Z344 7),Z3754,Z7754,(R u7 Z344 7)⟩,⟨Z1082,Z5268,Z1082,Z1082⟩,⟨(R (R Z1814 u67 67) u103 103),Z6006,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R (R Z2689 u20 20) u56 56),Z6952,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨Z550,Z4347,Z550,Z550⟩,⟨Z1316,Z5406,Z1316,Z1316⟩,⟨Z1952,Z6366,Z1952,Z1952⟩,⟨(R u121 Z2963 121),Z7085,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z684,(R (R Z4831 u48 48) u112 112),Z684,Z684⟩,⟨(R u84 Z1437 84),Z5579,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2171,Z6723,Z2171,Z2171⟩,⟨Z3355,Z7298,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z156,Z3611,(R Z7576 u116 116),Z156⟩,⟨Z917,(R (R Z5014 u48 48) u112 112),Z917,Z917⟩,⟨Z1715,(R (R Z5761 u48 48) u112 112),Z1715,Z1715⟩,⟨(R u121 Z2541 121),Z6887,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z453,Z3800,(R Z7808 u108 108),Z453⟩,⟨Z1124,Z5298,Z1124,Z1124⟩,⟨Z1830,Z6082,Z1830,Z1830⟩,⟨Z2764,(R Z6978 u108 108),Z2764,Z2764⟩⟩,⟨⟨Z566,Z4627,Z566,Z566⟩,⟨Z1347,(R (R Z5447 u48 48) u112 112),Z1347,Z1347⟩,⟨Z1972,Z6458,Z1972,Z1972⟩,⟨(R u121 Z3048 121),Z7147,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z4857,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R Z1498 u125 125),Z5612,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2213,Z6754,Z2213,Z2213⟩,⟨Z3413,Z7355,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z262,Z3661,(R (R Z7628 u108 108) u116 116),Z262⟩,⟨(R u84 Z1004 84),Z5045,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1744,(R (R Z5800 u48 48) u112 112),Z1744,Z1744⟩,⟨Z2596,Z6905,Z2596,Z2596⟩⟩,⟨⟨Z482,Z3854,Z482,Z482⟩,⟨(R Z1203 u20 20),Z5341,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z1866 u108 108),Z6178,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2837,(R Z7014 u116 116),Z2837,Z2837⟩⟩,⟨⟨(R Z597 u108 108),Z4747,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1384,Z5486,Z1384,Z1384⟩,⟨Z2043,(R Z6554 u108 108),Z2043,Z2043⟩,⟨(R (R Z3119 u116 116) u128 128),Z7197,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R (R Z4887 u48 48) u112 112),(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨Z1564,Z5639,Z1564,Z1564⟩,⟨Z2252,Z6787,Z2252,Z2252⟩,⟨Z3451,(R Z7409 u116 116),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3470,(R Z7430 u108 108),(R u1 Z6 1)⟩,⟨Z796,Z4922,Z796,Z796⟩,⟨(R u79 Z1582 79),Z5655,(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨(R Z2264 u48 48),Z6796,(R Z2264 u48 48),(R Z2264 u48 48)⟩⟩,⟨⟨Z270,Z3675,(R Z7650 u116 116),Z270⟩,⟨(R u84 Z1017 84),(R (R Z5201 u48 48) u112 112),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1752,(R (R Z5818 u48 48) u112 112),Z1752,Z1752⟩,⟨Z2611,Z6912,Z2611,Z2611⟩⟩,⟨⟨Z487,Z3862,Z487,Z487⟩,⟨(R u84 Z1219 84),Z5347,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1871,Z6202,Z1871,Z1871⟩,⟨(R u127 (R u120 Z2856 120) 127),(R Z7025 u116 116),(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R Z620 u15 15),Z4775,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1391,Z5494,Z1391,Z1391⟩,⟨(R u120 Z2068 120),(R Z6586 u108 108),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u126 Z3206 126),Z7205,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3530,(R Z7457 u108 108),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z859,Z4956,Z859,Z859⟩,⟨Z1623,Z5685,Z1623,Z1623⟩,⟨(R Z2342 u125 125),Z6841,(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨(R u7 Z316 7),Z3725,(R (R Z7728 u108 108) u116 116),(R u7 Z316 7)⟩,⟨Z1056,(R (R Z5240 u48 48) u112 112),Z1056,Z1056⟩,⟨Z1782,Z5962,Z1782,Z1782⟩,⟨Z2658,Z6934,Z2658,Z2658⟩⟩,⟨⟨(R u79 Z526 79),Z4211,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u121 Z1279 121),Z5380,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z1923 u69 69) u103 103),Z6298,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u57 Z2947 57),Z7068,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z654,Z4807,Z654,Z654⟩,⟨Z1421,(R (R Z5552 u48 48) u112 112),Z1421,Z1421⟩,⟨(R u121 Z2126 121),(R (R Z6694 u108 108) u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3318,(R Z7253 u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3585,Z7516,(R u65 Z67 65)⟩,⟨(R u84 Z901 84),Z4989,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1689 65),(R (R Z5733 u48 48) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u127 Z2439 127),(R Z6865 u108 108),(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u65 Z415 65),Z3776,(R Z7763 u108 108),(R u65 Z415 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5273,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1819,Z6026,Z1819,Z1819⟩,⟨Z2735,Z6961,Z2735,Z2735⟩⟩,⟨⟨Z555,(R (R Z4441 u48 48) u112 112),Z555,Z555⟩,⟨Z1325,Z5425,Z1325,Z1325⟩,⟨Z1957,(R Z6394 u116 116),Z1957,Z1957⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7114 u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z691,Z4839,Z691,Z691⟩,⟨Z1447,Z5594,Z1447,Z1447⟩,⟨Z2187,Z6732,Z2187,Z2187⟩,⟨Z3375,(R Z7305 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3635,Z7591,(R Z166 u20 20)⟩,⟨(R Z942 u20 20),Z5021,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1728,(R (R Z5772 u48 48) u112 112),Z1728,Z1728⟩,⟨(R u121 Z2550 121),Z6892,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z467,Z3808,(R Z7823 u108 108),Z467⟩,⟨(R u7 Z1132 7),Z5316,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1835,Z6114,Z1835,Z1835⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z6990 u116 116),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨Z575,(R (R Z4667 u48 48) u112 112),Z575,Z575⟩,⟨Z1360,(R (R Z5457 u48 48) u112 112),Z1360,Z1360⟩,⟨(R u7 Z1981 7),Z6494,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3059 121),(R Z7159 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z4866,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u126 Z1536 126),Z5620,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2236 u108 108),(R Z6762 u116 116),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3424,Z7364,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3489,Z7438,(R u1 Z13 1)⟩,⟨(R u1 Z817 1),Z4928,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5664,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2295,Z6811,Z2295,Z2295⟩⟩,⟨⟨Z292,Z3691,(R Z7663 u108 108),Z292⟩,⟨(R (R u84 Z1021 84) u116 116),Z5208,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1756,Z5830,Z1756,Z1756⟩,⟨Z2619,Z6918,Z2619,Z2619⟩⟩,⟨⟨Z491,Z3868,Z491,Z491⟩,⟨Z1235,Z5354,Z1235,Z1235⟩,⟨Z1888,Z6222,Z1888,Z1888⟩,⟨(R u120 Z2914 120),(R Z7036 u116 116),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u79 Z628 79),Z4786,(R u79 Z628 79),(R u79 Z628 79)⟩,⟨Z1395,Z5512,Z1395,Z1395⟩,⟨(R u57 Z2089 57),(R Z6614 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7223 u108 108),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3546,(R Z7470 u108 108),(R u1 Z39 1)⟩,⟨Z873,Z4966,Z873,Z873⟩,⟨Z1638,(R (R Z5691 u48 48) u112 112),Z1638,Z1638⟩,⟨(R Z2347 u125 125),Z6845,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u7 Z337 7),Z3733,Z7742,(R u7 Z337 7)⟩,⟨(R (R Z1072 u69 69) u87 87),Z5248,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z1790,Z5978,Z1790,Z1790⟩,⟨(R Z2663 u116 116),Z6938,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z535,Z4275,Z535,Z535⟩,⟨Z1291,(R (R Z5390 u48 48) u112 112),Z1291,Z1291⟩,⟨Z1931,Z6318,Z1931,Z1931⟩,⟨(R u121 Z2952 121),Z7072,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4819 u48 48) u112 112),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1426,Z5564,Z1426,Z1426⟩,⟨Z2138,Z6714,Z2138,Z2138⟩,⟨Z3327,(R Z7274 u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3593,(R Z7527 u108 108),(R u65 Z71 65)⟩,⟨(R u84 Z905 84),Z4996,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1698 65),Z5741,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,(R Z6876 u116 116),Z2507,Z2507⟩⟩,⟨⟨(R u65 Z424 65),Z3783,(R Z7778 u108 108),(R u65 Z424 65)⟩,⟨Z1107,Z5283,Z1107,Z1107⟩,⟨Z1823,Z6046,Z1823,Z1823⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6969 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z559,Z4473,Z559,Z559⟩,⟨Z1336,Z5434,Z1336,Z1336⟩,⟨Z1962,Z6422,Z1962,Z1962⟩,⟨(R u57 Z3022 57),Z7129,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z696,Z4844,Z696,Z696⟩,⟨(R (R Z1472 u30 30) u61 61),Z5603,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2193,Z6737,Z2193,Z2193⟩,⟨Z3382,Z7335,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3644,(R Z7595 u116 116),(R u84 Z187 84)⟩,⟨(R u84 Z952 84),Z5034,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1735,Z5781,Z1735,Z1735⟩,⟨Z2563,Z6896,Z2563,Z2563⟩⟩,⟨⟨Z473,Z3830,(R (R Z7838 u108 108) u116 116),Z473⟩,⟨(R u7 Z1141 7),Z5321,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1839,Z6134,Z1839,Z1839⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6997 u108 108),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z584,Z4738,Z584,Z584⟩,⟨Z1364,Z5469,Z1364,Z1364⟩,⟨(R u7 Z1990 7),(R Z6518 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u64 Z3078 64),Z7182,(R u64 Z3078 64),(R u64 Z3078 64)⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z4872,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u126 Z1544 126),Z5628,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2240 u108 108),Z6773,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3430,(R Z7386 u116 116),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3501,Z7445,(R u1 Z17 1)⟩,⟨(R u65 Z843 65),Z4935,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5672,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6819,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3708,(R (R Z7683 u108 108) u116 116),(R (R Z296 u69 69) u72 72)⟩,⟨Z1030,Z5222,Z1030,Z1030⟩,⟨Z1760,(R (R Z5843 u48 48) u112 112),Z1760,Z1760⟩,⟨Z2632,Z6923,Z2632,Z2632⟩⟩,⟨⟨(R Z514 u15 15),Z3997,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u57 Z1248 57),Z5361,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1902,Z6250,Z1902,Z1902⟩,⟨(R (R u120 Z2928 120) u128 128),(R Z7049 u108 108),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨Z635,Z4790,Z635,Z635⟩,⟨Z1401,Z5519,Z1401,Z1401⟩,⟨(R u57 Z2102 57),(R Z6638 u108 108),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u127 Z3257 127),(R Z7236 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3563,Z7491,(R u1 Z43 1)⟩,⟨(R Z885 u20 20),Z4977,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1655 u128 128),Z5703,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u126 Z2391 126),Z6850,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u7 Z341 7),Z3739,(R Z7750 u108 108),(R u7 Z341 7)⟩,⟨Z1076,Z5258,Z1076,Z1076⟩,⟨Z1799,Z5994,Z1799,Z1799⟩,⟨Z2669,(R Z6942 u108 108),Z2669,Z2669⟩⟩,⟨⟨Z547,Z4291,Z547,Z547⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5399 u48 48) u112 112),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6350,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2957 121),(R Z7078 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z680,Z4828,Z680,Z680⟩,⟨Z1432,(R (R Z5570 u48 48) u112 112),Z1432,Z1432⟩,⟨(R (R Z2159 u46 46) u58 58),Z6719,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3351,Z7294,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3606,(R (R Z7562 u108 108) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z909,Z5010,Z909,Z909⟩,⟨(R u65 Z1704 65),(R (R Z5754 u48 48) u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2518 57),Z6884,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z436,Z3789,Z7798,Z436⟩,⟨Z1119,(R (R Z5293 u48 48) u112 112),Z1119,Z1119⟩,⟨Z1827,Z6066,Z1827,Z1827⟩,⟨Z2757,Z6975,Z2757,Z2757⟩⟩,⟨⟨Z563,Z4539,Z563,Z563⟩,⟨Z1340,Z5439,Z1340,Z1340⟩,⟨Z1968,(R Z6442 u116 116),Z1968,Z1968⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7134,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z702,(R (R Z4852 u48 48) u112 112),Z702,Z702⟩,⟨(R Z1495 u125 125),Z5609,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2207,Z6750,Z2207,Z2207⟩,⟨Z3388,Z7344,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3651,(R Z7614 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z999 84),(R (R Z5040 u48 48) u112 112),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1740,(R (R Z5796 u48 48) u112 112),Z1740,Z1740⟩,⟨(R (R Z2582 u54 54) u58 58),Z6900,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z479,Z3839,Z479,Z479⟩,⟨(R u7 Z1148 7),Z5335,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1851,(R Z6162 u116 116),Z1851,Z1851⟩,⟨(R u126 Z2816 126),(R Z7005 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z594 u108 108),Z4743,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1375,Z5476,Z1375,Z1375⟩,⟨(R u7 Z1996 7),Z6538,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3091,Z7193,Z3091,Z3091⟩⟩,⟨⟨Z770,(R (R Z4883 u48 48) u112 112),Z770,Z770⟩,⟨Z1553,(R (R Z5634 u48 48) u112 112),Z1553,Z1553⟩,⟨Z2246,Z6783,Z2246,Z2246⟩,⟨Z3445,Z7400,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3517,(R Z7449 u108 108),(R u65 Z23 65)⟩,⟨(R u65 Z851 65),Z4948,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u64 Z1613 64),Z5676,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2330,(R Z6835 u108 108),Z2330,Z2330⟩⟩,⟨⟨(R u7 Z305 7),Z3715,Z7699,(R u7 Z305 7)⟩,⟨Z1044,Z5233,Z1044,Z1044⟩,⟨Z1764,Z5858,Z1764,Z1764⟩,⟨Z2651,(R Z6928 u108 108),Z2651,Z2651⟩⟩,⟨⟨(R u79 Z520 79),Z4191,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨(R u121 Z1271 121),Z5373,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z1919 u69 69) u103 103),Z6266,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u57 Z2940 57),Z7058,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z644,Z4795,Z644,Z644⟩,⟨Z1410,Z5540,Z1410,Z1410⟩,⟨(R u121 Z2119 121),(R Z6658 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7249,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3569,Z7506,(R u65 Z63 65)⟩,⟨(R u84 Z892 84),(R (R Z4984 u48 48) u112 112),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1659,(R (R Z5718 u48 48) u112 112),Z1659,Z1659⟩,⟨Z2401,Z6858,Z2401,Z2401⟩⟩,⟨⟨Z387,Z3756,(R Z7755 u108 108),Z387⟩,⟨Z1088,Z5269,Z1088,Z1088⟩,⟨(R Z1815 u67 67),Z6010,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R Z2690 u20 20),Z6953,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨Z551,Z4383,Z551,Z551⟩,⟨Z1317,Z5408,Z1317,Z1317⟩,⟨Z1953,Z6370,Z1953,Z1953⟩,⟨(R (R u121 Z2964 121) u125 125),Z7097,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z685,Z4832,Z685,Z685⟩,⟨(R u84 Z1438 84),Z5582,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2180,Z6725,Z2180,Z2180⟩,⟨Z3357,Z7299,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3613,Z7578,(R Z162 u20 20)⟩,⟨Z935,Z5015,Z935,Z935⟩,⟨Z1718,Z5766,Z1718,Z1718⟩,⟨(R u121 Z2542 121),Z6888,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z456,Z3801,(R Z7810 u116 116),Z456⟩,⟨Z1125,Z5301,Z1125,Z1125⟩,⟨Z1831,(R Z6086 u108 108),Z1831,Z1831⟩,⟨(R Z2766 u125 125),(R Z6980 u116 116),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z569,(R (R Z4649 u48 48) u112 112),Z569,Z569⟩,⟨Z1349,Z5448,Z1349,Z1349⟩,⟨Z1973,Z6462,Z1973,Z1973⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7148 u108 108),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z4859,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R Z1499 u125 125),Z5613,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2214,Z6755,Z2214,Z2214⟩,⟨Z3415,Z7356,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z265,Z3663,Z7633,Z265⟩,⟨(R u84 Z1007 84),Z5047,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1746,Z5805,Z1746,Z1746⟩,⟨Z2605,Z6906,Z2605,Z2605⟩⟩,⟨⟨Z483,Z3858,Z483,Z483⟩,⟨(R (R Z1205 u20 20) u56 56),Z5342,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z1867 u116 116),Z6182,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2838,Z7016,Z2838,Z2838⟩⟩,⟨⟨(R Z598 u108 108),Z4749,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1387,(R (R Z5488 u48 48) u112 112),Z1387,Z1387⟩,⟨(R Z2052 u48 48),Z6558,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z7198 u108 108),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R (R Z783 u15 15) u48 48),Z4892,(R (R Z783 u15 15) u48 48),(R (R Z783 u15 15) u48 48)⟩,⟨(R Z1574 u15 15),Z5641,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2256,(R Z6789 u108 108),Z2256,Z2256⟩,⟨Z3452,Z7413,Z3452,Z3452⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40065 ok40065)
