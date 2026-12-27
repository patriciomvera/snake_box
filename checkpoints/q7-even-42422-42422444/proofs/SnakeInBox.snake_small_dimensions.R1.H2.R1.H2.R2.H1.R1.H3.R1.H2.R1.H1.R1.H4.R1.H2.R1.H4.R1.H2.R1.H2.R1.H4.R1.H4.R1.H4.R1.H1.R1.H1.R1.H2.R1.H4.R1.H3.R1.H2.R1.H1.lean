import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s28571 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1671244) (lf 155653) (lf 155653)) (node (lf 11879702695) (lf 999903578733396030) (lf 11879702695) (lf 11879702695)) (node (lf 52232775721031) (lf 882809986475393086) (lf 52232775721031) (lf 52232775721031)) (lf 17114783927)) (node (node (lf 1140957193) (lf 139653681234026) (lf 1140957193) (lf 1140957193)) (node (lf 4228210715) (lf 6493920523659648335884) (lf 4228210715) (lf 4228210715)) (lf 105785658223678075989245982) (lf 3195163)) (node (node (lf 963870386419859607) (lf 8412634131997808754742) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1468229559387799623) (lf 738672808166719510) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 1892455) (lf 3391835)) (node (node (lf 1008894837821472912) (lf 9150593983432754987092) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 7449862223) (lf 747687704002871332) (lf 7449862223) (lf 7449862223)) (lf 132507192090855) (lf 100065759117336))) (node (node (node (lf 2483101701) (lf 126456051843126) (lf 2483101701) (lf 2483101701)) (node (lf 16107577518) (lf 7010438362724686807048) (lf 16107577518) (lf 16107577518)) (node (lf 1108003719927611542) (lf 1071965570348023878) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1720444884563640414)) (node (node (lf 14026940553) (lf 125358016593996) (lf 14026940553) (lf 14026940553)) (node (lf 1144019320927797406) (lf 891813890684928012) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 9371954918371161194702) (lf 3195179)) (node (node (lf 88520954929289) (lf 9150548930943806783542) (lf 88520954929289) (lf 88520954929289)) (node (lf 1663051) (lf 101165136805910) (lf 1663051) (lf 1663051)) (lf 131407143526567) (lf 3506533)) (node (node (lf 12013887651) (lf 8486511197877514797142) (lf 12013887651) (lf 12013887651)) (node (lf 12396716473473078755344) (lf 891813892429758502) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 8855513644349823500462) (lf 125354526933016))) (node (node (node (lf 13221666949) (lf 123159530176596) (lf 13221666949) (lf 13221666949)) (node (lf 1515685) (lf 738665111585325064) (lf 1515685) (lf 1515685)) (lf 12691900407449987498008) (lf 3449251)) (node (node (lf 14161207443) (lf 123159664394326) (lf 14161207443) (lf 14161207443)) (node (lf 14161584323) (lf 6493992585651732906004) (lf 14161584323) (lf 14161584323)) (lf 12986944728738600517664) (lf 3473729)) (node (node (lf 119857371898002) (lf 9372026953419035902006) (lf 119857371898002) (lf 119857371898002)) (node (lf 1053955576194228418) (lf 882806692369694746) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 61030211084387) (lf 3457393)) (node (node (lf 100067236438178) (lf 9150593986731289870426) (lf 100067236438178) (lf 100067236438178)) (node (lf 8855446076609906966672) (lf 999900284157935664) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 974931) (lf 8265060162915189489688))) (node (node (node (lf 13691388045) (lf 125359358771296) (lf 13691388045) (lf 13691388045)) (node (lf 105015642841239) (lf 936849886690279432) (lf 105015642841239) (lf 105015642841239)) (lf 6241869901) (lf 3244303)) (node (node (lf 47832447000599) (lf 139653010145376) (lf 47832447000599) (lf 47832447000599)) (node (lf 14295802051) (lf 8191291198819703324692) (lf 14295802051) (lf 14295802051)) (lf 15772475619) (lf 3342667)) (node (node (lf 10805829783) (lf 8855464088253328293964) (lf 10805829783) (lf 10805829783)) (node (lf 114912724033677) (lf 855785095008075808) (lf 114912724033677) (lf 114912724033677)) (lf 7584194637) (lf 3219847)) (node (node (lf 128654538793122) (lf 9150621013826612281444) (lf 128654538793122) (lf 128654538793122)) (node (lf 48933972369477) (lf 1071961177267748926) (lf 48933972369477) (lf 48933972369477)) (lf 8523817079) (lf 9150566928849641881624)))) (node (node (node (node (lf 548899) (lf 1835104) (lf 548899) (lf 548899)) (node (lf 12819226795) (lf 6051198663690790535176) (lf 12819226795) (lf 12819226795)) (node (lf 52232641372183) (lf 8191246185913173721150) (lf 52232641372183) (lf 52232641372183)) (lf 9372063017957162926262)) (node (node (lf 2214731785) (lf 112162400469046) (lf 2214731785) (lf 2214731785)) (node (lf 516151) (lf 7305577262904345001996) (lf 516151) (lf 516151)) (lf 123710025195679) (lf 3211553)) (node (node (lf 13745439023113) (lf 9150503894947532996662) (lf 13745439023113) (lf 13745439023113)) (node (lf 1035945575865442498) (lf 7674611229068567592982) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 13208400242012121219110) (lf 3277151)) (node (node (lf 123156108083344) (lf 9371972926716181774420) (lf 123156108083344) (lf 123156108083344)) (node (lf 16040730831) (lf 792723700276658212) (lf 16040730831) (lf 16040730831)) (lf 140203907735783) (lf 119856968712216))) (node (node (node (lf 4630618117) (lf 116561923440716) (lf 4630618117) (lf 4630618117)) (node (lf 1466419) (lf 7010456377123196321800) (lf 1466419) (lf 1466419)) (lf 66526426882133) (lf 140204310388959)) (node (node (lf 7674638256168252833928) (lf 136353133035596) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 21475344416) (lf 855760900920426508) (lf 21475344416) (lf 21475344416)) (lf 9371954918370892693662) (lf 3326251)) (node (node (lf 101715631349909) (lf 8855446061760190873654) (lf 101715631349909) (lf 101715631349909)) (node (lf 12175256455500821782594) (lf 7674701301061115166742) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 131407143297191) (lf 3457383)) (node (node (lf 15369281699) (lf 8486529212276024311894) (lf 15369281699) (lf 15369281699)) (node (lf 15101206735) (lf 999900283486847014) (lf 15101206735) (lf 15101206735)) (lf 1974385) (lf 136349643374616))) (node (node (node (lf 1140924421) (lf 131955623329876) (lf 1140924421) (lf 1140924421)) (node (lf 101167016476820) (lf 7305658325498614562824) (lf 101167016476820) (lf 101167016476820)) (lf 12765570287955625001034) (lf 3383707)) (node (node (lf 1220629) (lf 131955757547606) (lf 1220629) (lf 1220629)) (node (lf 15235342531) (lf 747678907909849108) (lf 15235342531) (lf 15235342531)) (lf 15101313184) (lf 3195205)) (node (node (lf 1302559) (lf 8412670172889455689804) (lf 1302559) (lf 1302559)) (node (lf 44535388921925) (lf 6493992592248802672672) (lf 44535388921925) (lf 44535388921925)) (lf 13355938164705535475754) (lf 3359091)) (node (node (lf 3288653861) (lf 9150621008329054142554) (lf 3288653861) (lf 3288653861)) (node (lf 6107619411) (lf 8191210149419573297200) (lf 6107619411) (lf 6107619411)) (lf 13651122103079349665842) (lf 8412670144302153367576))) (node (node (node (lf 647185) (lf 136354475212896) (lf 647185) (lf 647185)) (node (lf 135801968320663) (lf 7231979435594699227144) (lf 135801968320663) (lf 135801968320663)) (lf 1826911) (lf 3178773)) (node (node (lf 10256777044239291973655) (lf 136354743648356) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 14295867589) (lf 7674539171474529533974) (lf 14295867589) (lf 14295867589)) (lf 15772442787) (lf 3244369)) (node (node (lf 12819095707) (lf 9150621000632472748108) (lf 12819095707) (lf 12819095707)) (node (lf 112713499443340) (lf 999900283084193824) (lf 112713499443340) (lf 112713499443340)) (lf 69826572574827) (lf 3441021)) (node (node (lf 1433647) (lf 9150666049822886068324) (lf 1433647) (lf 1433647)) (node (lf 51132995510293) (lf 107764488273988) (lf 51132995510293) (lf 51132995510293)) (lf 8523800679) (lf 9150593950447406153752)))) (node (node (node (node (lf 1597573) (lf 1966192) (lf 1597573) (lf 1597573)) (node (lf 16040583343) (lf 7010429355525432049672) (lf 16040583343) (lf 16040583343)) (node (lf 118211661586583) (lf 999903577189843006) (lf 118211661586583) (lf 118211661586583)) (lf 1693419988264583256)) (node (node (lf 5436088337) (lf 126456051843126) (lf 5436088337) (lf 5436088337)) (node (lf 8523341879) (lf 8191020978444014092300) (lf 8523341879) (lf 8523341879)) (lf 140202833862863) (lf 3162407)) (node (node (lf 48929945346057) (lf 8486457137089800208438) (lf 48929945346057) (lf 48929945346057)) (node (lf 1712327) (lf 7305703369191469744150) (lf 1712327) (lf 1712327)) (lf 15504007335) (lf 3440993)) (node (node (lf 2886000675) (lf 9150639019429028773972) (lf 2886000675) (lf 2886000675)) (node (lf 14966972615) (lf 855774095059959844) (lf 14966972615) (lf 14966972615)) (lf 131407411994831) (lf 131951596797976))) (node (node (node (lf 9463472261) (lf 125358016593996) (lf 9463472261) (lf 9463472261)) (node (lf 1466515) (lf 828750301493461000) (lf 1466515) (lf 1466515)) (lf 66526426882073) (lf 140204243271870)) (node (node (lf 1812127763) (lf 123159530176596) (lf 1812127763) (lf 1812127763)) (node (lf 1597507) (lf 7010438369321756573716) (lf 1597507) (lf 1597507)) (lf 53332690051105) (lf 3473719)) (node (node (lf 720660063086346376) (lf 8855464076158700388406) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 120410416455883) (lf 8191291199919214952470) (lf 120410416455883) (lf 120410416455883)) (lf 1892581) (lf 3457387)) (node (node (lf 3691307043) (lf 9150621006130030886998) (lf 3691307043) (lf 3691307043)) (node (lf 14027432081) (lf 7231916403891613597738) (lf 14027432081) (lf 14027432081)) (lf 1657386792662171696) (lf 7896026202248525037592))) (node (node (node (lf 83572548509828) (lf 123159664394326) (lf 83572548509828) (lf 83572548509828)) (node (lf 11437512784544503578646) (lf 828755799051681800) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 122610245001371) (lf 3260681)) (node (node (lf 117108257235091) (lf 131956025983066) (lf 117108257235091) (lf 117108257235091)) (node (lf 1613893) (lf 936849887495585812) (lf 1613893) (lf 1613893)) (lf 1859683) (lf 3211591)) (node (node (lf 6375612447) (lf 8855401037858544992332) (lf 6375612447) (lf 6375612447)) (node (lf 44535388872717) (lf 7231871362397781671968) (lf 44535388872717) (lf 44535388872717)) (lf 130857656139978) (lf 3375481)) (node (node (lf 162730942447652) (lf 9371972933313251541088) (lf 162730942447652) (lf 162730942447652)) (node (lf 14295916691) (lf 8781541988576371720240) (lf 14295916691) (lf 14295916691)) (lf 1859795) (lf 9371900836136794882072))) (node (node (node (lf 1302673) (lf 136354743648356) (lf 1302673) (lf 1302673)) (node (lf 9076626847213796245654) (lf 8191210127429340741640) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 53332690001951) (lf 3326229)) (node (node (lf 118209782161559) (lf 136354877866086) (lf 118209782161559) (lf 118209782161559)) (node (lf 14295801989) (lf 7010483406417541988374) (lf 14295801989) (lf 14295801989)) (lf 13134604257418382426180) (lf 3424597)) (node (node (lf 14966841503) (lf 8855401042256591503444) (lf 14966841503) (lf 14966841503)) (node (lf 5436465223) (lf 8191210140623480274976) (lf 5436465223) (lf 5436465223)) (lf 69826438324327) (lf 3359103)) (node (node (lf 7449485359) (lf 9372063008604333998182) (lf 7449485359) (lf 7449485359)) (node (lf 102762974726246480931749908) (lf 936859785516154954) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 7986798647) (lf 9371972893730832941080)))) (node (node (node (node (lf 106663500726404) (lf 116560447045686) (lf 106663500726404) (lf 106663500726404)) (node (lf 401425) (lf 6051207670890045292552) (lf 401425) (lf 401425)) (node (lf 135804116066455) (lf 8781587035567761784900) (lf 135804116066455) (lf 135804116066455)) (lf 893021)) (node (node (lf 11879456909) (lf 116561923440716) (lf 11879456909) (lf 11879456909)) (node (lf 105015575691422) (lf 828753600296828940) (lf 105015575691422) (lf 105015575691422)) (lf 140202699612367) (lf 3375401)) (node (node (lf 48930482233353) (lf 8265105215404137693238) (lf 48930482233353) (lf 48930482233353)) (node (lf 14027366537) (lf 855785094336987158) (lf 14027366537) (lf 14027366537)) (lf 16577781959) (lf 3375461)) (node (node (lf 15235063971) (lf 8412697199984778100822) (lf 15235063971) (lf 15235063971)) (node (lf 62128917192781) (lf 7453277330577507614758) (lf 62128917192781) (lf 62128917192781)) (lf 140203773452495) (lf 112160387203096))) (node (node (node (lf 10000375941) (lf 136353133035596) (lf 10000375941) (lf 10000375941)) (node (lf 12416606373) (lf 828752500516749320) (lf 12416606373) (lf 12416606373)) (lf 66526963769369) (lf 3195139)) (node (node (lf 12013707411) (lf 131955623329876) (lf 12013707411) (lf 12013707411)) (node (lf 5570617411) (lf 7674566191972782178324) (lf 5570617411) (lf 5570617411)) (lf 53332555800657) (lf 3350935)) (node (node (lf 828750302635262088) (lf 8855473083357955145782) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 129206509461699) (lf 828753601236353050) (lf 129206509461699) (lf 129206509461699)) (lf 2040037) (lf 3309935)) (node (node (lf 10847144912193109418018) (lf 9372026971011221946454) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 16175079633) (lf 891813893100847152) (lf 16175079633) (lf 16175079633)) (lf 16174948529) (lf 8633895965198249279512))) (node (node (node (lf 147339658526733) (lf 123159932829786) (lf 147339658526733) (lf 147339658526733)) (node (lf 105015777091735) (lf 7453277314084833198088) (lf 105015777091735) (lf 105015777091735)) (lf 120410617757850) (lf 3244301)) (node (node (lf 14295441557) (lf 126458870415456) (lf 14295441557) (lf 14295441557)) (node (lf 11953940561512599404548) (lf 855765298966937620) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 15504023779) (lf 3342663)) (node (node (lf 4228112407) (lf 9371927886321861476428) (lf 4228112407) (lf 4228112407)) (node (lf 59928551661581) (lf 7231916398394055458848) (lf 59928551661581) (lf 59928551661581)) (lf 7584194667) (lf 3473785)) (node (node (lf 1400875) (lf 9150639026026098540640) (lf 1400875) (lf 1400875)) (node (lf 14698569923) (lf 909831590682116158) (lf 14698569923) (lf 14698569923)) (lf 991349) (lf 8855401009271242670104))) (node (node (node (lf 1695903) (lf 136354877866086) (lf 1695903) (lf 1695903)) (node (lf 16711622839) (lf 5903624713299868942348) (lf 16711622839) (lf 16711622839)) (lf 105785658228184424664186958) (lf 3277079)) (node (node (lf 118209782210711) (lf 139653681234026) (lf 118209782210711) (lf 118209782210711)) (node (lf 8412670172895966150788) (lf 720658409657204758) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15369789605) (lf 3227993)) (node (node (lf 10625756950164884619280) (lf 8412697198885266473044) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 6375989323) (lf 999887084515426336) (lf 6375989323) (lf 6375989323)) (lf 110620845065368920025317422) (lf 3473791)) (node (node (lf 4228243495) (lf 666609718516678668) (lf 4228243495) (lf 4228243495)) (node (lf 117112082825364) (lf 1071971072872398928) (lf 117112082825364) (lf 117112082825364)) (lf 16712130775) (lf 9150638986443679940632))))) (node (node (node (node (node (lf 548869) (lf 1736788) (lf 548869) (lf 548869)) (node (lf 12819243183) (lf 5460866824533992112136) (lf 12819243183) (lf 12819243183)) (node (lf 52232775720983) (lf 8191237178713918963774) (lf 52232775720983) (lf 52232775720983)) (lf 16577781975)) (node (node (lf 2214731789) (lf 136355548954736) (lf 2214731789) (lf 2214731789)) (node (lf 172627486720042) (lf 828743704692031500) (lf 172627486720042) (lf 172627486720042)) (lf 123710025195735) (lf 3244315)) (node (node (lf 963870386419851410) (lf 8486421108292781178934) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12027736550504854511682) (lf 6494001593950499291158) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 65428391780423) (lf 3473755)) (node (node (lf 123156108132504) (lf 8486529211176512684116) (lf 123156108132504) (lf 123156108132504)) (node (lf 14027448523) (lf 828759099465662500) (lf 14027448523) (lf 14027448523)) (lf 140203907735787) (lf 112160387203096))) (node (node (node (lf 4630585349) (lf 131953610063926) (lf 4630585349) (lf 4630585349)) (node (lf 131953275027600) (lf 675614716802023432) (lf 131953275027600) (lf 131953275027600)) (node (lf 1108007568553853078) (lf 1071971067906162768) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1720444884563640382)) (node (node (lf 11879587985) (lf 126457528238156) (lf 11879587985) (lf 11879587985)) (node (lf 1144019320927797406) (lf 909828289194442764) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 8265145767599913156766) (lf 3244331)) (node (node (lf 101715631349911) (lf 9371909859828724056118) (lf 101715631349911) (lf 101715631349911)) (node (lf 50033081294923) (lf 1071957876451164182) (lf 50033081294923) (lf 50033081294923)) (lf 127008828350631) (lf 3539301)) (node (node (lf 15235113123) (lf 8855446079352376918102) (lf 15235113123) (lf 15235113123)) (node (lf 14027448525) (lf 909828290939273254) (lf 14027448525) (lf 14027448525)) (lf 9372026984762365821102) (lf 126454038577176))) (node (node (node (lf 13221798021) (lf 125358553464916) (lf 13221798021) (lf 13221798021)) (node (lf 1515669) (lf 6494001586253917896712) (lf 1515669) (lf 1515669)) (lf 12691900407449987481624) (lf 3482023)) (node (node (lf 12013756563) (lf 125358687682646) (lf 12013756563) (lf 12013756563)) (node (lf 15235326147) (lf 7010501419716539875348) (lf 15235326147) (lf 15235326147)) (lf 12986944727638820388896) (lf 3522881)) (node (node (lf 14631026843) (lf 9372062982216054931510) (lf 14631026843) (lf 14631026843)) (node (lf 1053962173398221003) (lf 936849887898239002) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 59930565173291) (lf 3482023)) (node (node (lf 126455515504802) (lf 9371954915616207143002) (lf 126455515504802) (lf 126455515504802)) (node (lf 1728595) (lf 1071957878195994672) (lf 1728595) (lf 1728595)) (lf 811091) (lf 9150503878454858579992))) (node (node (node (lf 13691363460) (lf 126458870415456) (lf 13691363460) (lf 13691363460)) (node (lf 100617327796375) (lf 101164197281800) (lf 100617327796375) (lf 100617327796375)) (lf 6510321749) (lf 3260687)) (node (node (lf 10256632915856673923090) (lf 126459138850916) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 15369543875) (lf 8781587009179482718228) (lf 15369543875) (lf 15369543875)) (lf 15504007363) (lf 3490125)) (node (node (lf 12819112095) (lf 9150611993433217990732) (lf 12819112095) (lf 12819112095)) (node (lf 114362968260804) (lf 891813892027105312) (lf 114362968260804) (lf 114362968260804)) (lf 7315693645) (lf 3375485)) (node (node (lf 15704899755) (lf 8855491123045232099428) (lf 15704899755) (lf 15704899755)) (node (lf 51132995625029) (lf 891820490707484740) (lf 51132995625029) (lf 51132995625029)) (lf 8121147495) (lf 9371927857734559154200)))) (node (node (node (node (lf 1161964990027153412) (lf 1867876) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 16040452267) (lf 6124985639985762959368) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215151126) (lf 8781541996272953114686) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2039929)) (node (node (lf 3288473609) (lf 116560447045686) (lf 3288473609) (lf 3288473609)) (node (lf 1040447) (lf 7453151215494289850380) (lf 1040447) (lf 1040447)) (lf 123710025162959) (lf 3244321)) (node (node (lf 48929945346069) (lf 9371864823832450269238) (lf 48929945346069) (lf 48929945346069)) (node (lf 14027382981) (lf 828759098526138390) (lf 14027382981) (lf 14027382981)) (lf 13208400238163494748198) (lf 3318163)) (node (node (lf 1335331) (lf 8855473099850629562452) (lf 1335331) (lf 1335331)) (node (lf 13893198023) (lf 855785095276511268) (lf 13893198023) (lf 13893198023)) (lf 140203907735759) (lf 125354526933016))) (node (node (node (lf 2483200005) (lf 117661435084876) (lf 2483200005) (lf 2483200005)) (node (lf 450611) (lf 6051252706886319079432) (lf 450611) (lf 450611)) (lf 48934106603545) (lf 140204310388927)) (node (node (lf 1204243) (lf 139651667968076) (lf 1204243) (lf 1204243)) (node (lf 175926021586976) (lf 5903633724897170210836) (lf 175926021586976) (lf 175926021586976)) (lf 9371950412022486253726) (lf 3359031)) (node (node (lf 101715094446217) (lf 9371954895824997842998) (lf 101715094446217) (lf 101715094446217)) (node (lf 12175328513094859710530) (lf 855766398478565398) (lf 12175328513094859710530) (lf 12175328513094859710530)) (lf 135805189808295) (lf 3359083)) (node (node (lf 15369281669) (lf 8855464093750886432854) (lf 15369281669) (lf 15369281669)) (node (lf 16174948559) (lf 1071957877524906022) (lf 16174948559) (lf 16174948559)) (lf 62129856946225) (lf 139648178307096))) (node (node (node (lf 1188963496839159812) (lf 136353669906516) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 1499191) (lf 7453232278088559411208) (lf 1499191) (lf 1499191)) (lf 12765561280206010400794) (lf 3178761)) (node (node (lf 1243006692703223812) (lf 136353804124246) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 14161633475) (lf 7010555462912068419604) (lf 14161633475) (lf 14161633475)) (lf 123709957996704) (lf 3227973)) (node (node (lf 2214846491) (lf 9150539935839179931724) (lf 2214846491) (lf 2214846491)) (node (lf 44535388921869) (lf 828752502127362080) (lf 44535388921869) (lf 44535388921869)) (lf 131407411962059) (lf 3391859)) (node (node (lf 2617548809) (lf 9372063002007264231514) (lf 2617548809) (lf 2617548809)) (node (lf 14430150867) (lf 8781505959779352690736) (lf 14430150867) (lf 14430150867)) (lf 2023651) (lf 8486457120597125791768))) (node (node (node (lf 647199) (lf 139653010145376) (lf 647199) (lf 647199)) (node (lf 7010591510958326464662) (lf 7305766411889671651336) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 53332690034775) (lf 3195157)) (node (node (lf 10256777044239291965458) (lf 139653278580836) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 15369609413) (lf 8191048005539336503318) (lf 15369609413) (lf 15369609413)) (lf 8634112179769926238370) (lf 3260753)) (node (node (lf 14966579355) (lf 8265105231896812109908) (lf 14966579355) (lf 14966579355)) (node (lf 114362968211596) (lf 1071957877122252832) (lf 114362968211596) (lf 114362968211596)) (lf 69826572574823) (lf 3473789)) (node (node (lf 3288719403) (lf 9372026978707803340900) (lf 3288719403) (lf 3288719403)) (node (lf 102762974726248130400632900) (lf 999906881764573252) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8523800663) (lf 9371954879332323426328)))) (node (node (node (node (lf 1335443) (lf 2031736) (lf 1335443) (lf 1335443)) (node (lf 1450033) (lf 7231790284410349322248) (lf 1450033) (lf 1450033)) (node (lf 135804653068487) (lf 1071961172301512766) (lf 135804653068487) (lf 135804653068487)) (lf 206716307144792)) (node (node (lf 5436219409) (lf 131953610063926) (lf 5436219409) (lf 5436219409)) (node (lf 69823216672815) (lf 8781316788803793485836) (lf 69823216672815) (lf 69823216672815)) (lf 140202833862815) (lf 3227943)) (node (node (lf 18143619751945) (lf 8634031089679745056822) (lf 18143619751945) (lf 18143619751945)) (node (lf 14027382921) (lf 7674638250666331865110) (lf 14027382921) (lf 14027382921)) (lf 16577847527) (lf 3473761)) (node (node (lf 11208532131) (lf 9150666041026793046100) (lf 11208532131) (lf 11208532131)) (node (lf 16040714439) (lf 828755801064947750) (lf 16040714439) (lf 16040714439)) (lf 131407411994799) (lf 136349643374616))) (node (node (node (lf 10000343173) (lf 126457528238156) (lf 10000343173) (lf 10000343173)) (node (lf 12282388643) (lf 7010483398720960593928) (lf 12282388643) (lf 12282388643)) (lf 66526963769429) (lf 140204243140798)) (node (node (lf 5570256915) (lf 125358553464916) (lf 5570256915) (lf 5570256915)) (node (lf 4765294659) (lf 675621313871790100) (lf 4765294659) (lf 4765294659)) (lf 53332690018385) (lf 3522871)) (node (node (lf 828750302635278484) (lf 9150611981338590085174) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 129206509478091) (lf 999881586957287446) (lf 129206509478091) (lf 129206509478091)) (lf 1974503) (lf 3162479)) (node (node (lf 3691372583) (lf 9371981935014948159574) (lf 3691372583) (lf 3691372583)) (node (lf 132506252353741) (lf 936849888971980842) (lf 132506252353741) (lf 132506252353741)) (lf 1657386792527724592) (lf 8264961083723387158552))) (node (node (node (lf 147335631970308) (lf 125358687682646) (lf 147335631970308) (lf 147335631970308)) (node (lf 101717107957927) (lf 828759097586614280) (lf 101717107957927) (lf 101717107957927)) (lf 122060489244874) (lf 3326217)) (node (node (lf 14295408787) (lf 136354072559706) (lf 14295408787) (lf 14295408787)) (node (lf 55531042086981) (lf 101165002588180) (lf 55531042086981) (lf 55531042086981)) (lf 6913040483) (lf 3227975)) (node (node (lf 2080595991) (lf 8265123241897275113548) (lf 2080595991) (lf 2080595991)) (node (lf 51132727140365) (lf 7674593220167616217120) (lf 51132727140365) (lf 51132727140365)) (lf 130857656139946) (lf 3408249)) (node (node (lf 1333091880531165192) (lf 8855473106447699329120) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 14698602707) (lf 1071953475720118320) (lf 14698602707) (lf 14698602707)) (lf 1859763) (lf 8043744270026546003992))) (node (node (node (lf 1433745) (lf 139653278580836) (lf 1433745) (lf 1433745)) (node (lf 9076653869361651826838) (lf 8781505937789120135176) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 69825364451415) (lf 3162391)) (node (node (lf 100615985488019) (lf 139653412798566) (lf 100615985488019) (lf 100615985488019)) (node (lf 15369543813) (lf 7231844335302459260950) (lf 15369543813) (lf 15369543813)) (lf 13134604257418382426148) (lf 3490133)) (node (node (lf 1318945) (lf 9150548947436481200212) (lf 1318945) (lf 1318945)) (node (lf 6376005711) (lf 7674728328156437577760) (lf 6376005711) (lf 6376005711)) (lf 61030076833839) (lf 3383707)) (node (node (lf 3154468903) (lf 9150666053121420951658) (lf 3154468903) (lf 3154468903)) (node (lf 117112149942421) (lf 999910180299456586) (lf 117112149942421) (lf 117112149942421)) (lf 7986667575) (lf 8855473066865280729112)))) (node (node (node (node (lf 1089541) (lf 117659958689846) (lf 1089541) (lf 1089541)) (node (lf 925745) (lf 6124994647185017716744) (lf 925745) (lf 925745)) (node (lf 1108007568553951430) (lf 999906875724726340) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 208914994790492)) (node (node (lf 14026940557) (lf 117661435084876) (lf 14026940557) (lf 14026940557)) (node (lf 139650796011694) (lf 7231916387398939181068) (lf 139650796011694) (lf 139650796011694)) (lf 140202699612319) (lf 3457321)) (node (node (lf 88520954929301) (lf 8412679167994082541622) (lf 88520954929301) (lf 88520954929301)) (node (lf 1613961) (lf 882806692101259286) (lf 1613961) (lf 1613961)) (lf 16577781927) (lf 3391845)) (node (node (lf 11476983971) (lf 8486484176279750525014) (lf 11476983971) (lf 11476983971)) (node (lf 12396644407632502292496) (lf 792724799788285990) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 140203773452463) (lf 116558433779736))) (node (node (node (lf 11074117765) (lf 139651667968076) (lf 11074117765) (lf 11074117765)) (node (lf 1466533) (lf 7010501413119470108680) (lf 1466533) (lf 1466533)) (lf 12691900407449987498068) (lf 3227907)) (node (node (lf 14161191059) (lf 136353669906516) (lf 14161191059) (lf 14161191059)) (node (lf 6644359235) (lf 720657310145576980) (lf 6644359235) (lf 6644359235)) (lf 53332555800609) (lf 3375425)) (node (node (lf 1269787) (lf 9150620988537844842550) (lf 1269787) (lf 1269787)) (node (lf 129207314800843) (lf 7010555466210603302938) (lf 129207314800843) (lf 129207314800843)) (lf 2040049) (lf 3342703)) (node (node (lf 100617059360931) (lf 9372062999808240975958) (lf 100617059360931) (lf 100617059360931)) (node (lf 15101206673) (lf 909828291610361904) (lf 15101206673) (lf 15101206673)) (lf 132507124760752) (lf 8855256894083166552088))) (node (node (node (lf 112709673787525) (lf 125358956118106) (lf 112709673787525) (lf 112709673787525)) (node (lf 101717107859607) (lf 792708307113869320) (lf 101717107859607) (lf 101717107859607)) (lf 999919527894007962) (lf 3326221)) (node (node (lf 14295408773) (lf 128657893703776) (lf 14295408773) (lf 14295408773)) (node (lf 11953940565910645915652) (lf 8781505944386189901844) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 15772459235) (lf 3162443)) (node (node (lf 6375596055) (lf 8486511192379956658252) (lf 6375596055) (lf 6375596055)) (node (lf 100344827939107644646129676) (lf 7305703374689027883040) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7315742821) (lf 3506553)) (node (node (lf 1342130966160039970) (lf 9150666047623862812768) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 14698569875) (lf 936853188446388286) (lf 14698569875) (lf 14698569875)) (lf 958565) (lf 9150548914451132366872))) (node (node (node (lf 1695919) (lf 139653412798566) (lf 1695919) (lf 1695919)) (node (lf 136901614297241) (lf 6051198665889813790732) (lf 136901614297241) (lf 136901614297241)) (lf 105784551419033653416149022) (lf 3293463)) (node (node (lf 819742003801809042) (lf 136355548954736) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1630279) (lf 8781370837496880168982) (lf 1630279) (lf 1630279)) (lf 125909316706469) (lf 3277145)) (node (node (lf 123705863954585) (lf 9150566961834990714964) (lf 123705863954585) (lf 123705863954585)) (node (lf 7449731147) (lf 828753601907441700) (lf 7449731147) (lf 7449731147)) (lf 110621361578709332567638062) (lf 3506559)) (node (node (lf 7449468967) (lf 101166210785318) (lf 7449468967) (lf 7449468967)) (node (lf 117112082825364) (lf 122058139484248) (lf 117112082825364) (lf 117112082825364)) (lf 16712130743) (lf 9150666008041444212760))))) (node (node (node (node (node (lf 286739) (lf 1753174) (lf 286739) (lf 286739)) (node (lf 16040468655) (lf 5534689829625983565832) (lf 16040468655) (lf 16040468655)) (node (lf 48934106488855) (lf 8781532989073698357310) (lf 48934106488855) (lf 48934106488855)) (lf 16577781943)) (node (node (lf 3288473613) (lf 139654083887216) (lf 3288473613) (lf 3288473613)) (node (lf 172627486720026) (lf 7010429357724455305228) (lf 172627486720026) (lf 172627486720026)) (lf 123710025195727) (lf 3277083)) (node (node (lf 1253401) (lf 8633995060882726027318) (lf 1253401) (lf 1253401)) (node (lf 14430036163) (lf 828753600967917590) (lf 14430036163) (lf 14430036163)) (lf 61029808136231) (lf 3162463)) (node (node (lf 123156108132496) (lf 8855464092651374805076) (lf 123156108132496) (lf 123156108132496)) (node (lf 14027448519) (lf 7305703376888051138596) (lf 14027448519) (lf 14027448519)) (lf 132507192090831) (lf 116558433779736))) (node (node (node (lf 1409392645) (lf 136351656640566) (lf 1409392645) (lf 1409392645)) (node (lf 131953275027600) (lf 8781325793804024987656) (lf 131953275027600) (lf 131953275027600)) (lf 9076798001593970114710) (lf 1720444884563509310)) (node (node (lf 14027071633) (lf 128656551526476) (lf 14027071633) (lf 14027071633)) (node (lf 4228259873) (lf 936849886958714892) (lf 4228259873) (lf 4228259873)) (lf 9371954918371161194654) (lf 3260715)) (node (node (lf 101715094462601) (lf 8412724203990356328502) (lf 101715094462601) (lf 101715094462601)) (node (lf 58829174317131) (lf 7231979443291280621590) (lf 58829174317131) (lf 58829174317131)) (lf 135805726941383) (lf 3359079)) (node (node (lf 8338730055520019054755) (lf 9150593984532266614870) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 123709085573325) (lf 936849888703545382) (lf 123709085573325) (lf 123709085573325)) (lf 9372026984762097385646) (lf 128653061865496))) (node (node (node (lf 7231862348606289805445) (lf 126458065109076) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12416491669) (lf 828753600028393480) (lf 12416491669) (lf 12416491669)) (lf 1794139) (lf 3514795)) (node (node (lf 14161240211) (lf 126458199326806) (lf 14161240211) (lf 14161240211)) (node (lf 13624729795) (lf 6494001592850987663380) (lf 13624729795) (lf 13624729795)) (lf 123710025113761) (lf 3547567)) (node (node (lf 14631002258) (lf 8043735291414593568844) (lf 14631002258) (lf 14631002258)) (node (lf 1053962173398212802) (lf 8191210137324945391642) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 61030076604459) (lf 3506545)) (node (node (lf 126456052375714) (lf 8855464095949909688410) (lf 126456052375714) (lf 126456052375714)) (node (lf 5839167571) (lf 7231979457584931782704) (lf 5839167571) (lf 5839167571)) (lf 811059) (lf 7896161310237346398232))) (node (node (node (lf 253969) (lf 128657893703776) (lf 253969) (lf 253969)) (node (lf 105015642742935) (lf 999900281473581064) (lf 105015642742935) (lf 105015642742935)) (lf 6510321741) (lf 3293455)) (node (node (lf 10256777031044749778962) (lf 128658162139236) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 117111747289283) (lf 1071938082557329428) (lf 117111747289283) (lf 117111747289283)) (lf 15504007331) (lf 3178833)) (node (node (lf 14966595743) (lf 9371972922318135263308) (lf 14966595743) (lf 14966595743)) (node (lf 936861435992506508) (lf 936849888300892192) (lf 936861435992506508) (lf 936861435992506508)) (lf 1957999) (lf 3391869)) (node (node (lf 15704875170) (lf 9150639028225121796196) (lf 15704875170) (lf 15704875170)) (node (lf 51133264076821) (lf 909834889216999492) (lf 51133264076821) (lf 51133264076821)) (lf 8121147479) (lf 8412724187497681911832)))) (node (node (node (node (lf 1204357) (lf 1884262) (lf 1204357) (lf 1204357)) (node (lf 12819226791) (lf 6493920521460625080328) (lf 12819226791) (lf 12819226791)) (node (lf 122609976631495) (lf 936853182003937342) (lf 122609976631495) (lf 122609976631495)) (lf 1693419988264583256)) (node (node (lf 5435957257) (lf 123157516910646) (lf 5435957257) (lf 5435957257)) (node (lf 4228309039) (lf 7674512144379207122956) (lf 4228309039) (lf 4228309039)) (lf 140202833862871) (lf 3277089)) (node (node (lf 18143619768329) (lf 7896161326730020814902) (lf 18143619768329) (lf 18143619768329)) (node (lf 1630405) (lf 7010555464011580047382) (lf 1630405) (lf 1630405)) (lf 16040911075) (lf 3342687)) (node (node (lf 2617548835) (lf 9150621005030519259220) (lf 2617548835) (lf 2617548835)) (node (lf 14966972619) (lf 936849888569327652) (lf 14966972619) (lf 14966972619)) (lf 140203907735727) (lf 126454038577176))) (node (node (node (lf 4630683653) (lf 119860458373196) (lf 4630683653) (lf 4630683653)) (node (lf 1499315) (lf 6125039683181291503624) (lf 1499315) (lf 1499315)) (lf 66526963769431) (lf 140203773386943)) (node (node (lf 1543675923) (lf 117661971955796) (lf 1543675923) (lf 1543675923)) (node (lf 175926021586976) (lf 6124994653782087483412) (lf 175926021586976) (lf 175926021586976)) (lf 1843297) (lf 3408183)) (node (node (lf 101715631349897) (lf 8486529194683838267446) (lf 101715631349897) (lf 101715631349897)) (node (lf 12175328519692063694914) (lf 8191210135125922136086) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 9076870067985174806694) (lf 3391851)) (node (node (lf 125355399856260) (lf 9150611998930776129622) (lf 125355399856260) (lf 125355399856260)) (node (lf 15101206733) (lf 8191210143922015158310) (lf 15101206733) (lf 15101206733)) (lf 62129856716849) (lf 7527091320773662916632))) (node (node (node (lf 10268778629) (lf 139652204838996) (lf 10268778629) (lf 10268778629)) (node (lf 34638307581975) (lf 747672310840082440) (lf 34638307581975) (lf 34638307581975)) (lf 122610245066955) (lf 3211529)) (node (node (lf 10182981044251920580612) (lf 139652339056726) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 15235375299) (lf 792714904183635988) (lf 15235375299) (lf 15235375299)) (lf 123709957996704) (lf 3342661)) (node (node (lf 2214846487) (lf 8265105227498765598796) (lf 2214846487) (lf 2214846487)) (node (lf 42336231399437) (lf 6494001599448057430048) (lf 42336231399437) (lf 42336231399437)) (lf 131407411962027) (lf 3473779)) (node (node (lf 3288653833) (lf 8486529217773582450784) (lf 3288653833) (lf 3288653833)) (node (lf 14698586323) (lf 7674728336952530599984) (lf 14698586323) (lf 14698586323)) (lf 2023635) (lf 8855392002071987912728))) (node (node (node (lf 647215) (lf 126459138850916) (lf 647215) (lf 647215)) (node (lf 9076653869361651925158) (lf 7674701293364533772296) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 69825498701915) (lf 3227925)) (node (node (lf 100615582834835) (lf 128658296356966) (lf 100615582834835) (lf 100615582834835)) (node (lf 13758931077) (lf 6493974572352735019030) (lf 13758931077) (lf 13758931077)) (lf 1876069) (lf 3342673)) (node (node (lf 12819095703) (lf 8412679184486756958292) (lf 12819095703) (lf 12819095703)) (node (lf 1695823) (lf 7674701306558673305632) (lf 1695823) (lf 1695823)) (lf 62129856897071) (lf 3506557)) (node (node (lf 3288719399) (lf 9150639029324633423974) (lf 3288719399) (lf 3288719399)) (node (lf 102762974726248130400632852) (lf 108863999901766) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8523800631) (lf 8486529178191163850776)))) (node (node (node (node (lf 1597587) (lf 2080894) (lf 1597587) (lf 1597587)) (node (lf 401455) (lf 666607517547266056) (lf 401455) (lf 401455)) (node (lf 122609976533143) (lf 8781541999571487998020) (lf 122609976533143) (lf 122609976533143)) (lf 16712130745)) (node (node (lf 9731940489) (lf 136351656640566) (lf 9731940489) (lf 9731940489)) (node (lf 140200551833775) (lf 6493929530858903093260) (lf 140200551833775) (lf 140200551833775)) (lf 140202699612375) (lf 3260711)) (node (node (lf 48930482233365) (lf 9150539923744552026166) (lf 48930482233365) (lf 48930482233365)) (node (lf 1630345) (lf 792716003695263766) (lf 1630345) (lf 1630345)) (lf 16040911047) (lf 3490145)) (node (node (lf 11476967587) (lf 9372026969911710318676) (lf 11476967587) (lf 11476967587)) (node (lf 16040845519) (lf 828759099599880230) (lf 16040845519) (lf 16040845519)) (lf 140203773485263) (lf 139648178307096))) (node (node (node (lf 11074084997) (lf 128656551526476) (lf 11074084997) (lf 11074084997)) (node (lf 12282388627) (lf 7231844327605877866504) (lf 12282388627) (lf 12282388627)) (lf 53332287332377) (lf 140203706269886)) (node (node (lf 10134659219) (lf 126458065109076) (lf 10134659219) (lf 10134659219)) (node (lf 5033730115) (lf 6125039689778361270292) (lf 5033730115) (lf 5033730115)) (lf 53332690018337) (lf 3359035)) (node (node (lf 828746454143238280) (lf 9371972910223507357750) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 129206375243971) (lf 1071939182068957206) (lf 129206375243971) (lf 129206375243971)) (lf 2040039) (lf 3244399)) (node (node (lf 6912598055) (lf 9150639020528540401750) (lf 6912598055) (lf 6912598055)) (node (lf 123709085556881) (lf 8781541985277836836906) (lf 123709085556881) (lf 123709085556881)) (lf 16175194321) (lf 8412535036313332006936))) (node (node (node (lf 1207006482650996740) (lf 136353804124246) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 101717107957911) (lf 7010555456314998652936) (lf 101717107957911) (lf 101717107957911)) (lf 122060489244826) (lf 3178765)) (node (node (lf 10268876933) (lf 139652607492186) (lf 10268876933) (lf 10268876933)) (node (lf 11953940565911115702338) (lf 7231979442191768993812) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 7181475939) (lf 3260743)) (node (node (lf 4228112411) (lf 8412697194487219961932) (lf 4228112411) (lf 4228112411)) (node (lf 59928820162573) (lf 747685504979615776) (lf 59928820162573) (lf 59928820162573)) (lf 130857655943338) (lf 3424633)) (node (node (lf 162730271342600) (lf 9150621011627589025888) (lf 162730271342600) (lf 162730271342600)) (node (lf 14430134467) (lf 882809992917844030) (lf 14430134467) (lf 14430134467)) (lf 1728691) (lf 8265105198911463276568))) (node (node (node (lf 1695889) (lf 128658296356966) (lf 1695889) (lf 1695889)) (node (lf 9076653868811560468630) (lf 5534689831825006821388) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 69825364418639) (lf 3211543)) (node (node (lf 118208171532435) (lf 131957099724906) (lf 118208171532435) (lf 118208171532435)) (node (lf 125908377247941) (lf 7305631311597431685142) (lf 125908377247941) (lf 125908377247941)) (lf 13134604257418382180388) (lf 3490135)) (node (node (lf 6509830175) (lf 9371909876321398472788) (lf 6509830175) (lf 6509830175)) (node (lf 7449747535) (lf 882793493800976416) (lf 7449747535) (lf 7449747535)) (lf 69826438291535) (lf 3408255)) (node (node (lf 4228243499) (lf 9372063010803357253738) (lf 4228243499) (lf 4228243499)) (node (lf 14295908548) (lf 114361558040656) (lf 14295908548) (lf 14295908548)) (lf 17114800375) (lf 9150620972045170425880)))) (node (node (node (node (lf 872488965) (lf 123157516910646) (lf 872488965) (lf 872488965)) (node (lf 7583703057) (lf 6493929528659879837704) (lf 7583703057) (lf 7583703057)) (node (lf 999917328870719638) (lf 8781560015069509140550) (lf 999917328870719638) (lf 999917328870719638)) (lf 2089087)) (node (node (lf 10805715081) (lf 119860458373196) (lf 10805715081) (lf 10805715081)) (node (lf 139650796011678) (lf 855785093665898508) (lf 139650796011678) (lf 139650796011678)) (lf 140202699579599) (lf 3522857)) (node (node (lf 84122774184073) (lf 8486466144289054965814) (lf 84122774184073) (lf 84122774184073)) (node (lf 1712265) (lf 891813891356016662) (lf 1712265) (lf 1712265)) (lf 15503777959) (lf 3424613)) (node (node (lf 12013854883) (lf 9150566962934502342742) (lf 12013854883) (lf 12013854883)) (node (lf 12396716465226540220432) (lf 855785095410728998) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 9372026984762366017742) (lf 117657945423896))) (node (node (node (lf 13221601413) (lf 117661971955796) (lf 13221601413) (lf 13221601413)) (node (lf 1466517) (lf 7305649318299359805448) (lf 1466517) (lf 1466517)) (lf 12691792317210438565912) (lf 3318163)) (node (node (lf 10403111059) (lf 139652204838996) (lf 10403111059) (lf 10403111059)) (node (lf 13356277955) (lf 8191075026037589147668) (lf 13356277955) (lf 13356277955)) (lf 53332287299617) (lf 3408193)) (node (node (lf 1270064574955216914) (lf 9371981917422762115126) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 129207314768067) (lf 7231916395095520575514) (lf 129207314768067) (lf 129207314768067)) (lf 136355549855972) (lf 3408241)) (node (node (lf 127005875298467) (lf 8412724223781565628506) (lf 127005875298467) (lf 127005875298467)) (node (lf 16174948497) (lf 936849889374634032) (lf 16174948497) (lf 16174948497)) (lf 958563) (lf 9371765728147973521432))) (node (node (node (lf 9664831620) (lf 136354072559706) (lf 9664831620) (lf 9664831620)) (node (lf 135802102669479) (lf 855785093397463048) (lf 135802102669479) (lf 135802102669479)) (lf 6510321755) (lf 3162383)) (node (node (lf 954846693886673028) (lf 131956428636256) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11953940565911115702276) (lf 8781541973183208931348) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 15369789635) (lf 3195211)) (node (node (lf 6375858207) (lf 9371954907919625748556) (lf 6375858207) (lf 6375858207)) (node (lf 114912724082829) (lf 7674638256163890004000) (lf 114912724082829) (lf 114912724082829)) (lf 7315742797) (lf 3539321)) (node (node (lf 129204361715875) (lf 9372063005305799114848) (lf 129204361715875) (lf 129204361715875)) (node (lf 8043744303020015894674) (lf 104465953390654) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 958549) (lf 9371909843336049639448))) (node (node (node (lf 113261375897744) (lf 131957099724906) (lf 113261375897744) (lf 113261375897744)) (node (lf 16711622809) (lf 6124985642184786214924) (lf 16711622809) (lf 16711622809)) (lf 105785658228184424664121374) (lf 3326231)) (node (node (lf 963857191877664914) (lf 139654083887216) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1468220762757849154) (lf 6125057705276382412822) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 15369543845) (lf 3342681)) (node (node (lf 123705863905425) (lf 8412724220483030745172) (lf 123705863905425) (lf 123705863905425)) (node (lf 6375989319) (lf 7305658340891777351716) (lf 6375989319) (lf 6375989319)) (lf 110621361578709332299202606) (lf 3539327)) (node (node (lf 7449600047) (lf 855780694075883568) (lf 7449600047) (lf 7449600047)) (node (lf 14295793812) (lf 130854232637528) (lf 14295793812) (lf 14295793812)) (lf 17114783975) (lf 9372026936926361485336))))) (node (node (node (node (node (lf 548883) (lf 1785946) (lf 548883) (lf 548883)) (node (lf 11745452199) (lf 5903624711100845686792) (lf 11745452199) (lf 11745452199)) (node (lf 52232641470535) (lf 891817185730150462) (lf 52232641470535) (lf 52232641470535)) (lf 16577650871)) (node (node (lf 5435957261) (lf 139654620758136) (lf 5435957261) (lf 5435957261)) (node (lf 1564735) (lf 7231790286609372577804) (lf 1564735) (lf 1564735)) (lf 140202833862875) (lf 3326235)) (node (node (lf 18143619768341) (lf 8855355989767643299894) (lf 18143619768341) (lf 18143619768341)) (node (lf 15503909063) (lf 747680007421476886) (lf 15503909063) (lf 15503909063)) (lf 13208400242012121219142) (lf 3244383)) (node (node (lf 1008894837821472912) (lf 9150611997831264501844) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14966989007) (lf 7453277329477995986980) (lf 14966989007) (lf 14966989007)) (lf 132507192090799) (lf 117657945423896))) (node (node (node (lf 2483134469) (lf 139650191573046) (lf 2483134469) (lf 2483134469)) (node (lf 16107577488) (lf 828747002958528520) (lf 16107577488) (lf 16107577488)) (lf 53332287348821) (lf 1720444884026638398)) (node (node (lf 14027202705) (lf 131955086458956) (lf 14027202705) (lf 14027202705)) (node (lf 21475344432) (lf 101164465717260) (lf 21475344432) (lf 21475344432)) (lf 9371954918371161129118) (lf 3309867)) (node (node (lf 88520954912905) (lf 8486511180285328752694) (lf 88520954912905) (lf 88520954912905)) (node (lf 58829979623499) (lf 7305766419586253045782) (lf 58829979623499) (lf 58829979623499)) (lf 135805726941351) (lf 3424615)) (node (node (lf 1351717) (lf 9371954913417183887446) (lf 1351717) (lf 1351717)) (node (lf 132505178595533) (lf 101166210547750) (lf 132505178595533) (lf 132505178595533)) (lf 9372022478413690945710) (lf 131951596797976))) (node (node (node (lf 1122313) (lf 128657088397396) (lf 1122313) (lf 1122313)) (node (lf 1351829) (lf 7010510420318724866056) (lf 1351829) (lf 1351829)) (lf 52232909840411) (lf 3547567)) (node (node (lf 7748434236364146507923) (lf 128657222615126) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 14161600707) (lf 828753600833699860) (lf 14161600707) (lf 14161600707)) (lf 15101313232) (lf 3178821)) (node (node (lf 119857371898002) (lf 8265096220299510841420) (lf 119857371898002) (lf 119857371898002)) (node (lf 1679437) (lf 6125057710773940551712) (lf 1679437) (lf 1679437)) (lf 13355938164705535475786) (lf 3539313)) (node (node (lf 126456052433063) (lf 9371972930014716657754) (lf 126456052433063) (lf 126456052433063)) (node (lf 6107603027) (lf 7453340386469849055280) (lf 6107603027) (lf 6107603027)) (lf 679987) (lf 8265096191712208519192))) (node (node (node (lf 385041) (lf 131956428636256) (lf 385041) (lf 385041)) (node (lf 135802505322647) (lf 1071957875511640072) (lf 135802505322647) (lf 135802505322647)) (lf 6241820749) (lf 3326223)) (node (node (lf 10256777044238889312274) (lf 131956697071716) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 125908377182403) (lf 7010456384819777716246) (lf 125908377182403) (lf 125908377182403)) (lf 15772442819) (lf 3211601)) (node (node (lf 10671579287) (lf 8855473095452583051340) (lf 10671579287) (lf 10671579287)) (node (lf 114362968260748) (lf 101165807894560) (lf 114362968260748) (lf 114362968260748)) (lf 62129856929895) (lf 3416479)) (node (node (lf 128654538793122) (lf 9371999957110039068772) (lf 128654538793122) (lf 128654538793122)) (node (lf 48933972254741) (lf 936856486981271620) (lf 48933972254741) (lf 48933972254741)) (lf 8121147447) (lf 8486511163792654336024)))) (node (node (node (node (lf 1335429) (lf 1917034) (lf 1335429) (lf 1335429)) (node (lf 16040452263) (lf 828743704423596040) (lf 16040452263) (lf 16040452263)) (node (lf 122609976631447) (lf 8191291221909447508030) (lf 122609976631447) (lf 122609976631447)) (lf 206716307161204)) (node (node (lf 3288604689) (lf 125356540198966) (lf 3288604689) (lf 3288604689)) (node (lf 8523341879) (lf 666609716570521612) (lf 8523341879) (lf 8523341879)) (lf 123710025162911) (lf 3326241)) (node (node (lf 48930482233367) (lf 8265096208204882935862) (lf 48930482233367) (lf 48930482233367)) (node (lf 13356277897) (lf 7231916392896497319958) (lf 13356277897) (lf 13356277897)) (lf 15504007367) (lf 3375457)) (node (node (lf 2885984291) (lf 9371981933915436531796) (lf 2885984291) (lf 2885984291)) (node (lf 16040714443) (lf 101166076330020) (lf 16040714443) (lf 16040714443)) (lf 140203773485287) (lf 128653061865496))) (node (node (node (lf 4630814725) (lf 123158993305676) (lf 4630814725) (lf 4630814725)) (node (lf 1466531) (lf 6493974564656153624584) (lf 1466531) (lf 1466531)) (lf 53332287348761) (lf 140204243271902)) (node (node (lf 1812111379) (lf 119860995244116) (lf 1812111379) (lf 1812111379)) (node (lf 21475229728) (lf 828744804740546580) (lf 21475229728) (lf 21475229728)) (lf 53332690051161) (lf 3424567)) (node (node (lf 6789122479188201341064) (lf 8634103147273783115830) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 113813212455107) (lf 8781505945485701529622) (lf 113813212455107) (lf 113813212455107)) (lf 16175128805) (lf 3441003)) (node (node (lf 1368103) (lf 9371972927815693402198) (lf 1368103) (lf 1368103)) (node (lf 16174948557) (lf 828759099868315690) (lf 16174948557) (lf 16174948557)) (lf 1657386792662171728) (lf 7822239225953552613400))) (node (node (node (lf 10268844169) (lf 119861129461846) (lf 10268844169) (lf 10268844169)) (node (lf 11437512784544503578662) (lf 8781397851398063046664) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 122610245066907) (lf 3227913)) (node (node (lf 10268876947) (lf 128657491050586) (lf 10268876947) (lf 10268876947)) (node (lf 8338874188302428700867) (lf 855785094202769428) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15101198496) (lf 3162439)) (node (node (lf 4228128799) (lf 8412679180088710447180) (lf 4228128799) (lf 4228128799)) (node (lf 51132727140421) (lf 828753601639006240) (lf 51132727140421) (lf 51132727140421)) (lf 131407411765419) (lf 3252619)) (node (node (lf 3288637449) (lf 9150612004428334268512) (lf 3288637449) (lf 3288637449)) (node (lf 14295916739) (lf 8781532981377116962864) (lf 14295916739) (lf 14295916739)) (lf 2023603) (lf 9150539907251877609496))) (node (node (node (lf 1216014783430770704) (lf 131956697071716) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 9076653869361651925142) (lf 855758701897170952) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 69825498701911) (lf 3277077)) (node (node (lf 100615985504407) (lf 131956831289446) (lf 100615985504407) (lf 100615985504407)) (node (lf 15369674949) (lf 828750302432985110) (lf 15369674949) (lf 15369674949)) (lf 59930162274341) (lf 3391829)) (node (node (lf 14966579351) (lf 8486466160781729382484) (lf 14966579351) (lf 14966579351)) (node (lf 5436465227) (lf 855771896036704288) (lf 5436465227) (lf 5436465227)) (lf 69826572574767) (lf 3539325)) (node (node (lf 4228259887) (lf 9150666050922397696102) (lf 4228259887) (lf 4228259887)) (node (lf 102762974708232082422267924) (lf 999907981276201030) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 7986798679) (lf 8855464059666025971736)))) (node (node (node (node (lf 1597603) (lf 112162400469046) (lf 1597603) (lf 1597603)) (node (lf 7583703087) (lf 5903633718300100444168) (lf 7583703087) (lf 7583703087)) (node (lf 135804653068439) (lf 8191291225207982391364) (lf 135804653068439) (lf 135804653068439)) (lf 16712122552)) (node (node (lf 10805715085) (lf 139650191573046) (lf 10805715085) (lf 10805715085)) (node (lf 140200551833759) (lf 6493974566855176880140) (lf 140200551833759) (lf 140200551833759)) (lf 122610245099679) (lf 3309863)) (node (node (lf 48929945329673) (lf 9371900852629469298742) (lf 48929945329673) (lf 48929945329673)) (node (lf 1712325) (lf 8191147084731138834454) (lf 1712325) (lf 1712325)) (lf 16040911015) (lf 3514795)) (node (node (lf 12013838499) (lf 9372062998708729348180) (lf 12013838499) (lf 12013838499)) (node (lf 1712209) (lf 7305703377987562766374) (lf 1712209) (lf 1712209)) (lf 140203773485231) (lf 100065759117336))) (node (node (node (lf 13221568645) (lf 131955086458956) (lf 13221568645) (lf 13221568645)) (node (lf 1515699) (lf 720650713075810312) (lf 1515699) (lf 1515699)) (lf 66526426865689) (lf 1148553160883421374)) (node (node (lf 10403094675) (lf 128657088397396) (lf 10403094675) (lf 10403094675)) (node (lf 5033746499) (lf 7010483405318030360596) (lf 5033746499) (lf 5033746499)) (lf 53332689952801) (lf 3391803)) (node (node (lf 828750302635278472) (lf 8634112154473037873206) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 129207314784459) (lf 8781650060673777647638) (lf 129207314784459) (lf 129207314784459)) (lf 1974501) (lf 3285391)) (node (node (lf 6912663591) (lf 9150666042126304673878) (lf 6912663591) (lf 6912663591)) (node (lf 132505178579089) (lf 855785096081817648) (lf 132505178579089) (lf 132505178579089)) (lf 16175194289) (lf 8486322012608304431128))) (node (node (node (lf 1207006482650996740) (lf 139652339056726) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 105015777091751) (lf 7305703361494888349704) (lf 105015777091751) (lf 105015777091751)) (lf 122060489179290) (lf 3195149)) (node (node (lf 117108257235077) (lf 125359358771296) (lf 117108257235077) (lf 117108257235077)) (node (lf 11953868503918561476612) (lf 7674701299961603538964) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 7181492323) (lf 3293511)) (node (node (lf 6375596059) (lf 8486484170782192386124) (lf 6375596059) (lf 6375596059)) (node (lf 51132458639373) (lf 828759099197227040) (lf 51132458639373) (lf 51132458639373)) (lf 129207784521898) (lf 3449251)) (node (node (lf 162730942431240) (lf 9371981940512506298464) (lf 162730942431240) (lf 162730942431240)) (node (lf 14430134419) (lf 891817192172601406) (lf 14430134419) (lf 14430134419)) (lf 135255098540210) (lf 8634040080386325397528))) (node (node (node (lf 1433759) (lf 131956831289446) (lf 1433759) (lf 1433759)) (node (lf 12416639129) (lf 5682263784414951669772) (lf 12416639129) (lf 12416639129)) (lf 69825364418591) (lf 3227927)) (node (node (lf 118209782145171) (lf 136355146301546) (lf 118209782145171) (lf 118209782145171)) (node (lf 125908377182341) (lf 7674566193072293806102) (lf 125908377182341) (lf 125908377182341)) (lf 15369789637) (lf 3178841)) (node (node (lf 6509830169) (lf 8265123246295321624660) (lf 6509830169) (lf 6509830169)) (node (lf 5302214727) (lf 8191237162221244547104) (lf 5302214727) (lf 5302214727)) (lf 69826438291503) (lf 3441023)) (node (node (lf 7449468971) (lf 9372063014101892137072) (lf 7449468971) (lf 7449468971)) (node (lf 14295908500) (lf 999913478834339920) (lf 14295908500) (lf 14295908500)) (lf 16712130791) (lf 9371981900930087698456)))) (node (node (node (node (lf 1409359877) (lf 125356540198966) (lf 1409359877) (lf 1409359877)) (node (lf 11879694480) (lf 828744803935240200) (lf 11879694480) (lf 11879694480)) (node (lf 1108007568553951382) (lf 8781587036667273412678) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 69826438225983)) (node (node (lf 11879456905) (lf 123158993305676) (lf 11879456905) (lf 11879456905)) (node (lf 139650795946142) (lf 882806691430170636) (lf 139650795946142) (lf 139650795946142)) (lf 140202699579551) (lf 3162411)) (node (node (lf 101715094462613) (lf 8634040096878999814198) (lf 101715094462613) (lf 101715094462613)) (node (lf 114362498449544) (lf 936849887629803542) (lf 114362498449544) (lf 114362498449544)) (lf 131407143526599) (lf 3457381)) (node (node (lf 15235080355) (lf 8412724221582542372950) (lf 15235080355) (lf 15235080355)) (node (lf 12396716473473078771728) (lf 882806693175001126) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 9372026984762366017710) (lf 123155503644696))) (node (node (node (lf 11074183301) (lf 119860995244116) (lf 11074183301) (lf 11074183301)) (node (lf 12013838485) (lf 7453223270889304653832) (lf 12013838485) (lf 12013838485)) (lf 12691900403601495457816) (lf 3350935)) (node (node (lf 12013723795) (lf 119861129461846) (lf 12013723795) (lf 12013723795)) (node (lf 13624713411) (lf 6125057704176870785044) (lf 13624713411) (lf 13624713411)) (lf 12986944728738600517712) (lf 3440961)) (node (node (lf 10604470418) (lf 9150639002936354357302) (lf 10604470418) (lf 10604470418)) (node (lf 981897982156300482) (lf 855785094605422618) (lf 981897982156300482) (lf 981897982156300482)) (lf 1925227) (lf 3441009)) (node (node (lf 127005875364007) (lf 8486511200076538052698) (lf 127005875364007) (lf 127005875364007)) (node (lf 132506252353681) (lf 101166881636400) (lf 132506252353681) (lf 132506252353681)) (lf 974947) (lf 7896125281440327368728))) (node (node (node (lf 112159850864772) (lf 139652607492186) (lf 112159850864772) (lf 112159850864772)) (node (lf 135802102669463) (lf 909828288926007304) (lf 135802102669463) (lf 135802102669463)) (lf 6241869909) (lf 3211535)) (node (node (lf 1237015) (lf 136354475212896) (lf 1237015) (lf 1237015)) (node (lf 13758931139) (lf 7674755343157132083220) (lf 13758931139) (lf 13758931139)) (lf 15369789603) (lf 3244363)) (node (node (lf 10805829787) (lf 8486529206778466173004) (lf 10805829787) (lf 10805829787)) (node (lf 112713566560397) (lf 792721501253402656) (lf 112713566560397) (lf 112713566560397)) (lf 7584194661) (lf 3187075)) (node (node (lf 11678343330) (lf 8855473108646722584676) (lf 11678343330) (lf 11678343330)) (node (lf 1744981) (lf 999903583229689918) (lf 1744981) (lf 1744981)) (lf 2023543) (lf 8265123213309972791320))) (node (node (node (lf 1187857) (lf 136355146301546) (lf 1187857) (lf 1187857)) (node (lf 136351858475160) (lf 6272559594774731063308) (lf 136351858475160) (lf 136351858475160)) (lf 105785658228184424395685918) (lf 3162395)) (node (node (lf 963870386017198226) (lf 139654620758136) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1468229558850871362) (lf 6493992586751244533782) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 125909249589412) (lf 3359067)) (node (node (lf 88521290481808) (lf 8855446078252865290324) (lf 88521290481808) (lf 88521290481808)) (node (lf 7449731143) (lf 7453232293481722200100) (lf 7449731143) (lf 7449731143)) (lf 110621361574202983892762670) (lf 1245208)) (node (node (lf 11879702699) (lf 936845487368699952) (lf 11879702699) (lf 11879702699)) (node (lf 1761367) (lf 1071978769453793374) (lf 1761367) (lf 1761367)) (lf 17114783959) (lf 1490998))))))
set_option maxRecDepth 524288 in
private def p28571 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13ce2ed84f28e4f1d5c39346af8eae1aba38ec7570e391cce3b3876480171d3c00546f98e9e1be2336c74f0cd91c5e3af8d2e8db71d7c39946c58ebe1b6a361c6c50d851a76362869c8e2b1c5c38a46f38e2e1bca371c7170dc51cc63a187308e531d0c394471f8e861c7a31dc7730c751cae3b9872a8e4b1dcc39246b98d721cea386c6b90e191bf635c86fc8ddb1ae437646cd8d721b32385c70b0e711c2639b87088df71cdc37d468d8e6e1a3231cc7610c711b263b086c88c371dbc30d47698eda186a3b2c7650c351d8e3b1861a8e9b1dac30d47498ed2186a2e4c74d0b9118ee3a485c8801718ec00546398c72002a65cc0b11971360604a803100a135fe2fc86169afb08446784d7b823205e26bcc161024603ea6bbc16102361a526bac4e7003135ce0b0817e9ae3058409080fa98b7131462d4d6f807635b604b805c9ad7059425546a58b0618d2342c6a50d0935a623788be8dc31ae43704c73806a31ca6abc0331aad19fe3af867e9acf005417c4d6582d635726b1c1930359198e183842080df198c0374d61806a314a6afc0a7070a01f26aec0a71ab70e1c03e4d59824203f40068cf49aaf0474028466f8e6e19ba6aac5ad0739354e367864a9aa318fc69e4d4f8e8e1b1436182ae9a9b1b4436ec7610db933160ff807c8da7028c0c044818c3e1202330c06f198a039232ec06f0cba19843af874f0c961b4c6a5c04b00060bf26a4c2650545351e100807c9a8b05540588d43849a33926a0c075044934fe00e80569a7b0dbc69dc2b705fd34e6372839c8ccf199c0374d37848a09ba69ac10d01c934ce2a2832c989312dc6244d318c9e1ba2697c65d00dd1d2e3b3874b0b9134b613b826e9a57008c0254d29896e0e7a693c5a9044934962dc82228d0719dc34146a78e161a9a365c74f0d95348e2db8c4c8db31ae436c4d218b6e089232fc65f00dd3126037839f1892197268fc01f01123476025866b019532fe0c98cbe9a370204029804b1a33193c32c4d1788d6274268accfd1a27074434d875899fb176467e4d1185160a9a35bc7670d6d343e33b868a8d4b1cdc3524d0d8dda1ae432d4d0b8132087a684c09919b5341e37a86be9a0b183c681c61b0ea61d9c3b2469b8e861a6a657c06f195e012a680c0711995191632286f299ff08046544cfd8bc2183a380c7670e011d5610d82a68deb1d5c3aa46658cca01ba377c6f50e2e1dea35ac7670ddd192615386490d6933ee2f5846f0c4933e61158291050933de04b8cac8ee31dcc3b88c968cd719ac3b0864c99eb0274090805099e7234c23988ca99e30e2403e4cef812a3362676c071195933ae0b6825901f533a604e817e8d3f1d7c34f4ce7832214140dc46938e9e1a4a327c74f0c9d33960378cc501d5338e3b986b499c301e415146578ec2195a620c5c90c3631043a44cdf8c4a337630d8c410ee1336e01d805c8d431d843504cd98062017266bc56911dd18fe36c806f0c7e199a66ac66100dd334e1598cd180de0bfc3308ccf8e9e1b4a666c2b708120c0a665c03300a133261c1807c998f33140374cc3998601ba33bc74f0ced331633b874f0cc1330e3318c6701c519ce3af8672998301bc657ccaf0c9532fe1068257038132f639b8684997723d42b588ec9973054c07146918ebe1a42340c7610d01079e0ca81e68d9f1d7c3674cb780e2087a34ac0b501f519e633c87370d2932d6339875f0c951a5e3b0866a8c7b18f434b472d8ece1cb2659c20903c532c605e8146995f1d7c32e4cad80720172655c07100e60a8a654c1930381329e1068ca58326070a3a0c5b10c87190c3a04ca38bc2188c619cc330c19328617783f4993f0e5c1b14c35872212aa14ec5e118690a6e14e8077053532762c486308d670ba41fa46478c8e1aca64dc19d033e175a322c6450eb532660788270992f17843124c85990a1ad2320c7550c821afc1534c9580f612a2649c5fb04f2185a35dc1970031192632486ba9923086c4734c8f8bda1892646c6bb0d571dcc3554c8b81c20942378c7570de132262fa86308dff1dcc37f4c878dfe32163b987509907028c10f4c818c821abc1284c7f802600542754c7d8412077a63dc33706c51c4625f87550eae1c4263cc5ed051e093a63bc19503bd31d620a840d018d31ce04f805088470b142114c7187160b141a24c6f872205bc20a84a298db01d403c818098d7000c0008371080a0bf40728c698daa319e39b86788a33143c28c85d698cb176c27a81998c361c743ab8768832f065c0cc85d698c70e341a24c61813a0584090817e98bf0e5403e4c5d81760f7262dc38718b305942514c57847e175a62ac09d02c204840c04c53813a04b402847058ebe1c120c4c11b016a03720c1c18900e2060a628c5f50c2d313e03b8184989b028c1124c4b87361b3c624c75f0dc9129610285a488470e2c19f441d8846173420e44a1894a01e42504c4787060cfa35ec61b054e1d943b386bc988b06ac0d480189887112430d86ff18831dcc3b14c3f8416078a61ec19b03bd30ee2ec860f09e630e63a9871b8ece1c6a61bc3a9077601f261ac60f0c4630ce3a88c318ee61dc2617c27b0c2d0506062814092ff30bc4bf8429134530be216843312e118462ec85e70c2130b61e783d1003130ae1158289050530a622e846b184f0f242244c25836e0742306c5d90c19) (q (ReplayFast.packedGroup 6 0x178c3064f1b87963c6630385d69e2f13542784e6f89b6369c73785509e2b0cdc1b44f138c0e106a788c45d08da1122787c56709ae151a786c2e305e600626b3c00d1acd3c2e14782a89e1300f40314f0797262e8c2a28baa9e0b1c7439f4c9d8bfa3272620c4d30bb63102781ce9b09813c061d684ce9dff1bcc1f546638c06198a77ec5d905220a72682c5d91a093bee26a84f29df30c9c2244c8b8be6322a77bc3c508560fb2286c50d0bad3bd63a686430b5d1d063a0874c9de71d34778c71f09e13bbe12886470c1d3bb666e86229dd7179c7754c8199021dda775c2510c1a191e323875c9dd312342644ee7803a3752772c64507d93b8e321874c9c8339043a44ee19cca0faa76fc5d91c3d3b76103819b03853b6e1008ca49db306840d185d69daf07ac3324ed5895201c41e04ed385820f2c29882f886070dec15b850506053b4628283009d9f02c43304ecd9cee0d12765c3790e2d306e08880e896ef12cc23f4b7596ea12cc25e8b7696eb306c25b8b749d9314fc0f04ec78bd2188a762c0a31d87058c03e4ec18b72088275fc0a302ca01f275ec1ff18ed3aee0b1866a9d7300547448c2d01b9362604e8d889d6f157c73f47718ee21d4275ac4f51d6730e43074305860a0062758c34b06922a1a3b9c77304fd3abe2d88ead8c861d623b9c5f90ee53aae70982fc9d532a3c0888a749d4f1104752c6fd0ca53a8e052809715193a8600e834b00a93a7e22383288d531ae4354477382c60a643b98073030d3a7610682989d371c543b44d93805a364a74cc20900f93a5e2a98c709d2b0f9c21e40cd87ce03340254e938186051c24a829a9d2302b40588a768cd7080c14c40cd8cd60332747c16305313a3603982989d17010c00c477385320a6c10887729d13138c743c6050bad168e03a80730c5a168a742c1eb031e076a741c167017a040a663c14d198e03a2113c16904120a62110c22700e60882740c56b0b6139fe26984f29cfb0f1421383ec9cf7142439287189cf3130438a877a9cef0f4c22a4e7585d20ff2739c3cd0d6539c61e683f49cdf082c63b4e6d8486185a397c71d0e5d39ae2fc8e629cd31d34733c6430b65399637987689cc709f430b4e6188da11742604e5f879a0fda2e1c6b50e3613c42e183ea9cbb0f341fd4e558bc2136c19b84531caa1542212c6070849396e303826e9cb30bbc1fe4e578772133a72ac56508d21882729c3cb07ed394617a83fc9c9f08b41244e4d85ea13fa725c0b7027d39261d984ce9c8f181c078826e9c8b136c2a84e43866e114a720c6f107d938fe2f0860c9c7b1b243734e3b89be137400c4e3982d204fa71bc58d00f938d668382a89c670ecc2634e318772131a717c3971c5b05cc2654e2b84221682714c4291c3d389671284569c4f0b441b14e258b9a18cc711c1691bfd388618583f49c3f340c3064e1d8dea1cba70dc5ff0c6d386604b807c8b93142439485c8968b00f402f4aeb86860d1415f836a95cf2b9c0a98e1895cf2bac573815b16892bae0ac815502ba2baa6aac0a51aa938660ab8155165905060af81408e8710243a18c6901d5385e27085509c2b008c17f8e139aa6012a708c2031a49383e018805e9c1b059c05e813e8283113c0a0468980a61a240bc4e0b818604fa704c159049a038a703c4fd07ee0be2702c13901f5380e05b8e0182be04fa6d1c0870052368a6ffc13f028603142294d9d814636726fec161030d37ee05382249aeb13a46ba4df9802a02e405d83090a4b147c29285d69bef058c6f84df589d6175a6f9c1051be3028c0bf4def80ee05fa6f6c6010c5d37ae24684c69bd3028c0bf8077043d0b2616482c70bad379e1e583f49bcb162c3174de3878e112265bc077196d34960538d249bc30e441844ddf86e61c5a6eec01d0095376e26281869bb317fc24686329baf00741a88dd58096346668c80549b3b05846ce4dd38002012a6e8c16f01f5373e64682a69b9b16543174dcb801a01426e4c16d040636426e3c5830aa937161028d209b0b36141cf4dc38406320a6e0c1f719a936fe325804a9b7b00840254dbb82e20a626dcc20302e2357262fc17118bd36de1e586b29b6b12f41cd4db385660bf26d8c58500f936be05a81029afb05b46be4dad82f20154344c6570d1136ae00482fe9b4b0e546d24da984ce09842eb4c5f8422317a6d3c4db0aad36963168d949b3336640654da386a201526d0c4bd02f1367e28a83089b3b048c0bf4d9b832e06b2687c4b5080605e468780e49b3319cc3344d97881203aa69cc7171a71365610885a49b270f9c066468381ca1a0c09e4d9184b20a626c3cd870531363e316829a9b1b0af41844d8b87fe14041844d89806a01426c3c2110c5d361625681869b070acc17f4d55898a06126a8c5ff0c5d3516361861a9a6b1b941cd4d1b803a346a697c0251a53014c32c866d01950d8604d836100bd347e30d86c305510b0e16182c10bad33360ab8716997317fc3b9c48d0c5d1dbe04e876d824e332a3b5c10d197109ce04d805c84d709ac2e782728ecf025c0bf4765812635523b0c3771aa11d7e046839a8eaf0dcc6944481870212023a7c1f91a891d0e1bc8ccc8e7702bc68f4739829a34d239bc37105fd0fbe2ee83ee87e317741f843ed8bba0fb2307c5d90c1d184e2ec861287d717741f544f58bb613d2278c5db09e1) (ReplayFast.packedGroup 6 0x25664e1845d08ca25624e1c95d08c2270a82bc1bd0a594156239899ea0a70b44759505198721832827c6030bad401e2ad880a897720e42328868895f0a3c80384bb095e0aa43be8c8ea00f0a3c30890070ea212c46188c8ea09b21842328830a09721ac232883aa0930f34021803f07f5411e14786bc908320fc22e88408c8319043074eff8aca084c2dd4eb38ab63acc78b47219e2e3bfc3905045878e410e1e2899ca01b4034306495588be119c4aa4ee18ac60b4c770504188be118c42c503f8ae217a4310503d85a6170a4a9c45f08ce118c4a9503b912e233407087aaa07311bc310503788c6207261dc4d30bc630ea81ac60504e140ce1e98f129dc3177477050318766132a817c603060e106a816c5f50c5d40ae2f1860e8dc71b8c1a050298076018a799c2cb1e65409e2148433133d408e2ad90228dc701ec03a86e2a04b23942b188a4a047157445046e3843e40621adc7690dc60d6a810d02110521194420502188ce118c417501f8076017a80ec383098d406e09d8e76a0330e0c1c785ba939f158c79049ad939e109c4d65017858a0e2c1a050158ae23b1a809c4d50ab613ce0cc84f2a02308442dd4fc79f8e1072807c5ff0bad40363a987011851402e301852c9e0711ac78150098bd611cc66f4c87868a0e0c1b5444b990e112a4ccc46f13313f661448fd8a00f0a3c7ec4e1f8bca387a802c169053d400e2af8ff487630ec403e500187aa00627ffc0f108393ff62f6828f0c453fee166834487e30fc47fcc6f30e413c3e1c7820b1e1d3fde2fe852c9e1f078400b83449c3b178c70e8f0e9faf3fc47eb87769963059c6584ff58e661d4c3094ff389a6157c7794e659cca0fc27f8c5e90ad618827f7ceb70b6207242844bc18bf2106a5abcbbd16ae12dc5e04fed98ba175a7f5c3d70bad268623989a09fd311b47b74fe7812634e26a2cfbb026d0aae6a282aa9fcb01dc0c347718ee218327f1c3ad098d3f866188fd49fbf0bac27f4fdd8ad2328a7edc3b105da0daa7ecce350c213f5e37a8cfc9fab15ac7634c17841616ea5bac15f00f92dce399875319f927a62ac89e895c31d4c3064abd8bea18ca3e2c42d0f8926162ac855b130927964f9855f13c92ae655c84b3097a2dd41f38abc95732ae460b84b516e52ae61f38ae1096a2ae270fc42d1c3d381e0218e068d13020c3444e0582de3812687c1511a1d3f4e0468fa88a0f17a42834d4b811a352a6bdc0891af53b561c38ed496ef0dcc5bb4e9382e23a4a3a1c15b0e8537e61c98df89fa30dd43b24761811a1d827e0c02700ad3b461bf8ed09d8b080c7624dd7810e375a3abc0910ead34ce1bd8d32890305742404ce783ee339a39dc1130e750a762ec829c833b06747e04fa380863e8a7cbc36f1f2d3e560b58f949f9f05ac7b44f75804a3dd2691c2051a453cc60b08f308e6317fc3984fcd82da3522787c5591e1d3f2e1478c8e9cfb118c73e4d5582ca355269fc0811a7d30f61048c76970f081c61e4a59872a082c03e4a3f94b228fc0e68b8694b307240e58a589f930e6425f4fc79e2635da7e2c2871e753f0e10081c69f83094c0e24fbf8326071270ece1d0c193ef62ea82709f7704046d781389f73026c0304fb7871e082c2a785a09e5b06447964fb58bfe0f4c24a841a9f67125473b482d88be119c4164fb18bde17942f589f09f5f029c05184cc9f5b027c1124fab8c0e10541384c35881a30d2782cf050b613ea625e839e9c1f02547074fa7806602d408e80dc9f4b200440582d310053e8e27e8fa1832a06b27cfc3cd08a93e760b58e4a9f37175c1618f9989ca0062619c5e1186618827cbc2b506920ca27bbc4fd008606b26c8c169041236425becb7d039a3dda6f6c29f1bda0a627cac38d08a2129a7c9c0bd19d53e4627383350aa1167e0b682a08b3b167403d859e9f1f15ac31187770d5e1c9c12785c50a1139ee2698eb70ad639ea7c6c20103853e2e01e805c9f130d44014808706e20acc7c48db30da2333c36486e905ae10d41cd4f8986a200a4043842b085e0b5c71e839a9f0f10ac217843113013e1666782fc9f07158c2784f218bc6134c790860e9f0319043094e9b9d36130a7bfc3dd0bad3df62e685d504e93dee0ad8f79881203927bbc1cb170918e60c886389eeb020c02a4f738ba20fea716c4691c593dc623d870d0cf9141e2b585068c8b19143094f6f8ee233f27b6c4d50ab613ca7b5c5d10b9610827b4c451028d3d9e26984f09ecb17843104f63866e15427b0c28b192d3d7e15b83289d9f054c7674f5d88c613027adc62d04e938561e283ea95fb101457e4b97856638525becb7d039e2e5a7acc1c90396296a7abc1cd022e2b027aaca1d021628327a9c6c905ad2fbe5f7850517fd3d461478c8f1e9f0a9c3bec6c30ef92e0e0e681cb1705352e32886d51a953d3664682a89e9717442ea81a49e93214c21688609e8f004400b8f45985a0fe27a1c51d194935261068d488b4f01d4039862d0b4d3d061af8f3f857e0cfa79ec0af02793cee30086309e73326c0e04f3782a602c40754f3582b61992799c2cd0bad3cc608d80fc9e5f11442114f2d83e606e2795c0c10822040a794c15901d53c9e71a86129e4b175c791c38f0a960b341a04e219c1a107a398c48d098e0f2c710841a8e071cc43814f218ea61c6c27845898b123c7e2fe862e9e3b))) (q (q (ReplayFast.packedGroup 6 0x42ee21c84371161406685e90ba8b0b40642c28550a2cb1ca43bc5163867a114a7cdc56904363e6a7c7cc631f1d45860218a229cb709dc72d4e158852385471f4c818bda3204647515f82be38628aecc9b03891a0600f80af011204f4340804a833b06741849087002e09740e2515b82b6100c87c515986fa36ca8abc371080a36ca6adc0a102e2356a8aac09d099d454e103807ca2a30ddc15b82fca29f02bc0a5813c9bab0d346ea41a383c6077c0d185509af712d40a88d7aa29b02f47e740cd803e03326cbc15b1b2d452e159914987ce0b5a8a3c4db0aa545162c18552960304345805143843628728a0c5eb190233ea89fc4650e6544f65f0850517ad44ee1908550a273153c1a04fc988ca3f2289bc22b049d44d61cb831ea26706647c1513184560a241274e158ea61ad470a4fef89a6157c3ba87770ef21c6c39386431fdd3dce7b984fe995f008c657512f9db20782820c52921b939ee2f48e7a9a970dc46a545478ab6151a2a4c55b0a91210682088409e1f153c7874f178ab63c5a7e0c0851f813cc605a8f30985f17ec6174eb9802e3ae27abc1cb1ead3aae1f382da8e7304346a58c670e72001c0008eaaa25b00d435d512b88c21d22894c5f50c5e084455e459b8bfa166c3184ead9d5a183a893c21b0d7944962fa8e629d1f058c6c34e378c5e18cc1088e8e9c6b38d4307458b8b1638da891c2051d7d448624384ca94c72b4c53181091641447e2a98b870a592e3e5df8b8f03922e9a88ec379088e3d7a7f5d0df1fd5446e07682708d031a0432645278a4e175a88cc4690991445e0b8829ea0b30f341e881469fcb01cc7f249c182be051a4ced059133a270283ccb9d039629727d8c60720f126ce7d889b2a22b064c64c5113845a3a22888c587220616ea887c4831ced41ae83588dea21b0b9c7a3510b8b02154a878c1d921e1442686f8f18a20f0e1c254510583fe078a78cc3d31e3143ee03d90faa20707fc1028552a20307fc0ef50ff84fe2f7287ec16701f943ee03a821e9577059c05e80fa95670b2c1ee4a23857e006250aca23157628540868ab2a1f302b40724a23946e288c0898af8946f041c0848a36a1ef0b2c19f50f584e209b40b680fca10742a47f59082a1e7298c5df81cd174d42ae03890aaa1e315942a94e5b81e2326472d90ef841a070a876c4091d9d250e14489429feb17647fa50d385160aa2854c22d1e31410e854904312f52e0e8698ad894a7181486f85d69473294c51c8b8316f543ae13890e98182175a873c07300e20a7a872d0df04d93fae3038feaa1c7155c2c381dea1c308bc1188018a1bf08cc86f4361807a0d82763c16f026d294e7638a52a1bf08d400c50dd841e070a313c28b0c4d436e5ed84bd16c12676237899c9d8f073c0e48a449393189c76389c908da275264cc607193143662ea826ca1a7434c59550d797ba2efc1528b66a1ab2974567811316c1434e0848a6ea12342443ef84730fa91f8e3f1846b0fb9294e5ca8b8314a543463578776a19f02e405d85d6a19b059425450cb82c60a7a864c1b718f125061448940a18f086c7a850c5817e1082861c28b1fa926ce2f189b2a1830f641a04aeb82e6133a197c36715d60cbc6315053a0a60ff285fc5691df942f685e8429086e1e7285ec8ad08621e6a85dc8bb119610ac3d450b98842374420d50b78ede0c7a2a3c4d50a8d42d610182a0a1670a3c15350038bb6400a858c2d11e41102e2f5840b0c4142be3be8622a15b1b7437350ab80ea12aa66ec28f19ba3f52854c3c7079225ca853c3b5074a01f24b6c42d12d9387e2ec8e1e9f33138c7cc50a5a0ba0062377c5eb01c23f2c205c6ef08151dc62f08770a14710b421988ac9df7156c77d50a1820a09fa84fc55b11ed3b967728612a13b12743174c399872184a45bc55b116d3bee3068c3998723bea84dc43708521f5284cc5ed0be6269a84bc7230d3a309284ac06f0e1211ea782c55b04363c1477d4e798e3a3ada312ce790c49424e0848b1491cb23942ac855b11cd35a62368d68a12311b423787d28a9313542a44cd78ae2335a847c1991e2d1b0636085b29a9f353c2d9508d836e1422845c38d094542261c78f3306890ec61d183b08e071c0c2a35025802e0f72811d0232049421e1648308a027176c809508580ea12a2360c6430d81420e1ea8c44a10317f4318507f80f20f0283ec3d5201d327e1908c9e9d5b3ab42d9507b820e130283cc3d50bad389e1908e268e8b1c543a250778ad23ff283ac21b0b6138a62b38bc292ef0e341a049538bca38a24a2c95312891c46388860c928f22642ae88b6928b251c232845d1289251e4a3846112ed3a1e26c8e8691b7236c2ae889ea0e722dc2ac88b8a0e3179c2f189109f1f31c420d46458bda3e3a1f7c64507dd41be1db8366a0db17842f385e3127941ae3d4842f1195303e1e5900e981b01d42514b6d96da303c25e8b7096db12d42598b6c8faf2dbc60684b718211efe3eb83270f7d321e6438368a0d317942f38918a0cf23e42ae88aa91a323e42ac88fc914b22942ae8559114d233e4688559119d419647b855911f5418e47b855d115141862ac88dc9f373abc67e48f58bfa3e6a452c8f50ac22292472c8f50abe239282fc46b124526662368998a0bb181482dc4e50bad4166239846d1349415e434845d10b9270e2e885cd20ad) (ReplayFast.packedGroup 6 0xd453d81c914fa2a3c18e8db3151a1b4466785ad01261a84374839d073e0d1c56f84b3152205941c6897722a614fc7428a7e9a7b35e409081611a7a37c45404d3d95260dfc629809d02420c6c54382b305fa333c37481610b5a024c6c24c5387fe1d9453a81611ab11d962028a8e8e6b04b454146b998a62a0a1adc76514fa064c04986db0dca1cd4667870b06fe0e7c1ad85011dba329453f820d1dae2a140ac8a75038a11c612d8a8286b70dfc39b8d3d06020d6c54584710d722a42354c1f703b61aa42bc42cb871a0b2a7c9c0ef04dd3cae12b8a829c730adc15a8a89061e2a1a709c1c9039a29ec50187651af30c7454647658a0a0dfc04985ad039a280c5418d61151e29e47d486e9199e0bfc18082b706b6100454587651521356e1b88d5b1519352605e8e389a733e4c541452582063cac05f85248ecb05340a58a77229a29d235cc3711a721cd436d8ccf0dca0bfc3b282b105660d1c35c8a869a7307c42d6809306e215e42be853f0c3a34e417f8ccf0dd20e7c2568f9514ee05540a98a851f9a29d269cc1490562318c2288a7702aa054c5428d4914e91ae68d08451089a29dc703815502a629ec5428a750d72072453e46b9812609940248a8286b70adc54582b3150e0ac40f885ad01260dc433386651a721bb435c86a7068e0e7c1ad85790a02141453e8d79152246842268e0714f63a146c8cedd14fd35e604985ad073e12cc5474ce7940627e66528639839e29ea1adc465056e0acc4fc855d06b501260a4804914f235e409180bd020229dc0aa8773150901260a58151029e29dc5488a851d06103c20b804923b229f2024ce83082a364453f8a891576049450183ff020a01246c78a928093012476880031c2501261bf850503f60bfc0e681cb0da21b5c66786d9150229ec31e865319ce092c0248cd5249e04140918b97009629e4543801b029605440a78a7715222a1405e8e83082e103c0cb8e9305860062024c089009229e431c80ab1af1493e55d8a77029636766ce8a78a49b0494541450d8a261432925c07d0b1637941c385ba9393188c2f089c8a493158c4555247886e10e44be493d851224f249ac289126949161458289112d490e206841319354906144828b0f79250e1458942a47f134c285523d91fe238421988bca477044408b81191555459e85d9166a47310642eb40f981f248de303841e95bf48dc56f834d151948de1a88349151548d608680e8a0830e4c8208529002e0c22919c14d080a03a27d4c3711f5148c62488de49dcf0204773522f869245d42a2922d8dce1b741955175869245d2915c08d073e34c40255229881226a2913c6610c7e489600382fca44705ec266522182f6132290fc201043d245e1448916a43b0a24491521b85161af2827c3cb209d486613b8e4ea42f0e642615215878a10a41f64c858c223214615521385de379a908c0d91cb1483e06c8e52a41b16843174703864e15743818448a41707d4661520982122b3a8c7cccf05fd416e2fe905a88b311648c78452a0a3414478b52079096118c434520588c6210a901c331090a114a6a8c4951aa142be14590af21a51d062ec8740a4030b4c78b51ff8906131a8fec0ad01cd3ad62af8eb4a3f71b3c37b4d539aa645428fcc2fb08351b1e36786c6a3ef0dc46259150a3eb056487c51f389a63bca8f8c08d1a5547be0bd91ed891e1322847c55b211d38d62f38e34893b12746f251eb877e452a8f4c3bb229705f42675091805a452a3f1d0910fc61faa8f3c307201547962708552a11b17c484651e389c247862c78552a3bf02dc7e751dd82e2128a8edc2890d79431686290b8a3b3083479c51d7852e03f2165c2cb089a0d128eac3cd07ee474e22c8f9d08a5170e2e18ae0a3a300e403151cf85ea0fd27f5cfeb0031448e1ca9122893f17fc24f8632a39b0a442f391370c8e33f28e5c3d321ed44de0db9136a393022c0f5806ea38f0f2c30380f1084147162368f64a38700940418052a383394c02083f4a37f0a448dec22b05053be61e48ef8a377179c307510b89c2442a8dcc5b71f6d46de05b80bb08a946d61d98362a367160470b50d98b9a43628d8c14f0122199a8d7c59d0b420e543194f0b8be206dc898464998560a24324477d8efa3c2a8d6c4c7014a13228d5d1ab0232043458a51aba35a2872580d1ab02322c028d6c10f14b546ae520810f143146a60e381c304ba326a8d3c01d00a5469605880e49db33b640ef51a3871a114479f51a1871a3cfa8cfc19b233b145c0e1519b9db231f28ccc5110bad465e202843ca32b0adc1bb82fea3270304081519184560a128c7c16b027d36860b781008d9b1b3432d478d90c605dc3c64b6d812236823ebcb6d0fad463640e81b710c5462e0cd820703814626654803500e6014287ed15d038e030403b80fa93c302f487e4187813a061a4c1c9cd130610cc4f0518787160b141844f4f9faa086c7a7478788de05dc3c3479590d605dc3ca4d41840a35042525185857e25da8c1c3810afd460619b8458a2ff121c22a411f823e45f605a80fea2f7083c0e3517982da040280ec485203a114a8bbc0f1026d45d61b7839ca22b09dc11691151cb545ce2af91718bb63b7c2df84f2a2df03641fc516d8bc23b7a8b5c5d108aa11641668976a2d30e3419f50bba1761e7c219879aa2cf22ec46f84350f51)) (q (ReplayFast.packedGroup 6 0x330a946c403151d4a2e6959286a4f749d4546926701e629f40a486b902c2057c0b18a0314ea3a4454281f9049a49ec6615267811a024493352338e822a249198315140548ce91980f3036a29f2919c741151248cc943c30d150d48ce93d8149195d3de6025800305fd1d0693a8a8d06e21d0453a814901e629f40b08a79012205b454281f900de1c2466a8ccf02de2a4403c8077189216a4547840116ee0c04768861d0a0216945494741951e49d4546837101e629f4202874114f21ae40af8163140629dc542808d0e9d1d062029275151a0dc40798a7d0292024425e810f1ef219f433b86d90dda1bf4768839b1f5210f4220856108ce33540f687409ef3043c0798a7d24663de49435275a4ea4a2618e8a02a4eb03cc53e8077039a49d2943c24d15094a06047808b24cf29e435c8a029ef305240b6816902e229d47488f7915213dde7958a848dbf14740e1419d86fa3dda079c07100ee067453a926701e61b7c0e0800f24f3493402846df833a1b7a933c19d14ea01c403b810524f6280c028800f08e207020ced267033a280c93d80f2a4cf01c403b81c1001e499c082805124f6280a933c0f3062a01dc0e38517151203cc8c58a7f02922a4c1bf81f70d7229e418e8a8f151a10140489226833b067428086b914f2145c28e8a931512499c93bc10f151d499e18d8a8704961ae453c92671af149d66928a80a4cf0dfc159809124ee0bfc54286d502d205c46338e911b2e2a420cec07100ee070c0e3800f04960144082819c9bef0dfc549419d8d7229e418d8315063a2a3c5438a89151a48cc634915681e7052403b8a0301e632940e18edd038e29ec93c8a7f0496073c6fb8a9303ee2a0453a8a8304ae34940ce8a8d14f2499c046815f24e903ce50185010a2e147428d8a9315120dfc9408a7502da059c0b08a8514ee29e40448b97150e03cc942d18b25070a0453f40f3837a37dc13180f31a4229ea940c51715261474544837f250a4a04548817102ca4a0a942ca0300e201dc0e0819314f6073c10f8a80a507067453c528195121024280814904964a0293cca7b039e49e4540528181d219f436c8f76a4ff10048ac847f24fb1c2436a527b951e3aa408c816114f13dde2048300998f0894540419d94060224542814900ee06741258ca92316071c53d8a7f0a3a145c5448a9306fe43943278dbc833b280c0448a8500f201dc7bb8a7b039e2a045419279152607f493b8a890a3a070c0ce83ff24862a441c08cc6a4f301c46e25277829207f41bf8cc708122a440b592759d22330a7bbca03011201dc0c98f43194a2a24280851715260dfc5cb8f77150d49ce12581c0a4e32a3405381cf150149a63b28a749a470e4c18446d782da040a0c7c1ef03fa2a0454980a70712351a017c36f056a0caa005c02f056602441b886e90dda333c8ab8db305fe29d41ff84010a022a4476e816f14fe063c0fb800b0cce02ac93481028d730c5454486d715261ae46918a80840f14041038a7f21ca333c28e926f86022a22936c159049a33546728693000a06e279bc1e90402080c53e8a85032209340dc86791e6d49ae2d68fe6a4d305340a78a7504ca2a12874c0bf21d1149604f8a03014e2a34038836f06e20dcc1ba8a8b15122a445498415230e37dc2924cb5996a48d2933c36f06e20dcc5458a891522490c8c35265882a2a42624c3731891498e1888a8ca4c32a0c65f8a7aa4bf1c5c372525d862a168c544525b8a0216dc2d25259813e01f292bca7901de011c03f813904b6096453e9255950a07e40a78716a4a7029c54680a314f201fc03a8071150e3ac4695864b0ca61b143768f970736111425684b709462a42928c14f03de1c5a927c13f14ed43960fa8cd481df03bc9278e8b82462a0a077c1211d1603bc5464e8b824a03c41b8836f06ea2a245458a93058a461c74586050a520134872524f81e20db409c825f04aa03bc546837106ea2a2454991d98a2a421a077c0ef014e02845408a030272467e12d9153839a29f2077c0ef249a280c09c825b14fa454c1888a88a2a70db41bf8a9300fa08147e6c1cd15013a2e1b9837515222a4c0278c5e9bef072c6acca8304b629f2690c2c31d151b7e541825b14e9168e04882b706de34845408d5b1ab21b7c3748cd5029e05440a6814b150a2a4453a8a770b463ea454745a386de16a42d68a9318be168c29f832d088a32c2690c091056e0dbc04f831b1d6237dc5488d21029e05340a58a8514ea29dc5478c5f1b6a2a4c3748ccf22a20bfc1ff85051d06099453e4d2186362a1c04f8091056e0dbc69082ff199e1ba466a917503d2349a690c31b1d62027c5478091056e0dbc6da86e70dca1b7438b832b03d215cc6908a929daf05bc07e4df786363ac4048836f096e0e6c3748ccf22a236162008a8e9ab3333c8a883ff1ab205340a58a7514ee49344f04d599ab60dbc04887170dca02441b78a8f1ab236d26adc1e903d607b40f88a7f14fa467c5494d5986363ac269ec09d039e280a629c37515251cd61be8d5b15211ae635c8a7d150635840e48a7a8d731b5c549820f0a2e070c00786b88daf159469e8a750dae2a0439a8d588daf1cd418d8a8706fe314c6d986d70c7a0274639805114f6003c6c28201038614cc6264d8594fa07ec282818d037209346fb8a849ab30274028809d06362a1c629837f0022) (ReplayFast.packedGroup 6 0x2a2c5498157088e199c3708d331c72280c0e6870b95063724540457f831a2a142958a7d24ce0c0c5468a93070a2a247098e11150110660c68a8508322a0c240c259009110661b680750a5629f405e8a770a4e1994333870b0dc21064549848107162a242828e13150215fc29f8d270af115fe00981e0890302f453b852706da14ac53e86670dc2106400981e115162a4c1b685270cce1b8466a8ccf0a7e12042238a9107222a242828d3a89030db419682b7056a4a1c544441986da004c1c98395071e2a245488a8b088e0adc758418d817a29dc293801302aa0634181841906da0e4c1ca838f0cce2a245488a8b0dc2111c15b828109020cb220cc18d018202fc286818d017a29dc0098419151615fc6ce4419802a063420c8d8515120c0c05e8a770a4e055405f80c1000a01f41df86670dc2004c15b8d9d000a14fc19684451a72175c2a692829a7318a420b84aa8833063418180bd14ee149c0aa8015017e0304002807d077e199c3708013152234e45458447050229fc0f0854d0a7e175c19682b7151210646914d3994ee15fc4bbc455068915fe2a79282877f0efc548837d06f22a245458d231a7248e21dfc0051b0a2a241b88a8d077e0ddc54543bf8afe0edc1df89771e46160c2eb84170951361620a8d2298eb2a045bbc1cd140515fe2d085a50a9618a42eb4303800a01fc933807d07122a320c6c0bd14ee14ac53e80051526063403f926700fa2a341c2838707062a245488a8b088e361418144818a7e078453f4303860649f4240418d952602f453b81550a5629f4293857f18ea01bc66a8709199e06341ff8b771da22a225bbc3ff017a29dc0aa8005082a2a44547861f09022ddc2228447151a2a2c1d88422831b02f453b852702aa14ac53e8c750cce1b84332870b031a2a4476485051512461c1888a8b061a2a342238f97150d3b2630f8527230614fc766418d98ea00546f08a89150614ac53e8505017a29dc293815519aa193c667818d1b4204140928f79140506362958a7d0a0a02f453b852702aa199431e824b1e5a06e453f818d1c2629ec75e8a8098eb02fc05e838106fe0dec5488a89151631d48c3457f952602f40028ec90c0617f4766857f06da0e041ba8a91151a30dc254457f8a7e14045498a7702aa149c332870b051615fa766c0bd14ee004c6ce4ec9817a29dc06080bf0026175c2708d9d83c24a0a295c4711b39148e291852b0bad3ac6764832c9d2f004c0e14d9d80260702293cd9d03d2004c0e08d9d0a4e2a4c0fe8f768a4f36740f480132339148629085269b3b29f40fc8a8503e629fc0098c7c9b2318bc2e585509a730e3c2a58ecc995f280c259837324ce0c345438d2b0d22192c32987050dda11ec3af8445068e108a348c4b324ce056c0ab815102ba29d453b8a79150a02f469c8d2b0ca61bb4919838b1d8a2a0434883ff060e32ba69cc1051a7132be1c5802309660dcc9338d2b2456192c32985a90b5a1c143768a930ebe36541a3861d0846111423c4691800a3a2c07e450f89660dcc933800519aa1c5c32786e51a561d7c91981051d520d1c162838b0846111484a83ff06121a44080850f001a0f6c52946918966499c0028cd5212a193c2018d2b14ea041407e41f78d22490c548819f151e12cc549819b14fe07dc1ba9267061a0c545438a031b223a5c1e98c9b083229d4754815b195d36461ba839715162b7c9198545056a48b2348c0170612461c691836d07222a2c5498a910d2229f40cd8a7f0a8a0c541868a8f14062a1c75884b3056a48b43af469187222a441b68690989305446244691862a0c345478a03150e3ac425982b50ebe1b9c0e586dd14f60cac0ca854514fd08ce0c58013000a14046c8824b046641740de841114fa03f418a81fb0372041450186910c960c445469267251536460098005060e040a6afc37506fe2a346af8a8893f32a04107851713f11d060ac9267021a367489a864b0c9e1b3c339923501c60ffc00387411526410454483710e6e43942808d90a26b499c0254d9d82b2499c00180010042038c53d867d0cee3b6c36c85010e6e2a242948a930e830dd40fe8cd485ff2a140ac8a75029e3672005c4b702a22a241b882ff0a02141453e8edb151e29ec93f800b0ad61d5a17fc4b702a22a24159837105fe333c3748757151e49fc2b78740998b2a1c54482b306e2499c002838d24ea2a4c93d8a79226a027c92c8d47198a080c53e8a7f150a14140a7918f21c949ee1cb86b9063d49d61c68397000a081492c831ea467499c1cb8a8b15be0dbc1cd4cf1840a33c2045c08b14fa3b04748ce131501022e01182b306fe140417f86d90ca6333c6698a810116073c0258a7b1d5232fc12d8a8523160124687d0e514fd334e1008d24998f022408c804a8e83499c35c831b14f22a1c0a88cd28c7f18fc17e44978c7a3cb2079cd2b150d001654780f314fa49d4546800506e62a440b88a8502de29d40b28a7902d63a443a08a8906de2a2c16283751526499c25e810f1c1219f466386ed0b520e841a390170846160424b8d22800b49d4546926724f629e40028a8502da05a40b88a751d222a4493b8d0f151d001693a8a8d24ce48cc93d8a7901e629f40a481f9000a29d40b78a91189216a4663c07100ee0a94663400581e629f493a8a8d24ce05240fc8cd50d2609340dc800524ee)))) (q (q (q (ReplayFast.packedGroup 6 0x63453a80ab00ca499c9408a8d15020e7410281ff01d62a4c53f867b0a0a125a295c4190a4629f40c68a750a4e02ac1088a8502b2350a291c0f31512063453a87650a5614040c68a750a46080454092810a4e0834542815919aa333c079926e8a57063453a80f315121d94291820115024a040c68a75041a2a140ac85270156004c2bf4523883203cc544818d14ea02ac0098e970a020c0436a8c670382092c7948f76883303cc544818d24d10c0e002807f24ce01f41c38a8c840f004c1818a7d040e0834939830314fa081c106818d14ea056c0798a890812149c0558ce500261062103c30314fa004c54282070a464a0454082010833106428081c28a472a140798a890156063453a820702b610242938ce4840f0c0c53e86e115024a04125818d14ea056c0798a890812004c0e2820703810c0e0c68a75060609342958a848607148c54080f315120c0c54985050cca063453a815b0812149c055841919c914ae2958a790a462a040798a8906062a4c282866508d2063453a8527015600141258a83054240b431e807f24ce022403e8a8d14060eac7d6463d82b6102485086608a57148c54080f315120c0c54985050cca063453a80050c7a14ac20c466581e62a240c68a75015607fc1018a7f150a093433c8d968c7b03cc54485231502063453a815b0812149c05580051be61982181c5231502063453a815b01e62a24204852701560014102830319ca14ae125863c8a47063453a815b01e62a24204852701564a040e68a030d7229e40dcd2770cc1050629581b91526050453e818d14ea054c0798a890a4e02ac00282050606199403e92590146029c5018a79151a04341b890ed19862a4412585228ccb06e4549818d14ea054c0798a890a4e0db41c783950cce2a2c54886d9056e102417e452b831a29d40a08a7d0cca0934542824b0a5625da332ca810a56050453e80f31512199454287430e6a2dda3a1ca8125022b7a332c52b2502050453e818d14ea03cc54486650eca1d3a332c0f3151200141b6837100fa2a340508b768a5706e4549821104164a0c54241b9828229f40798a891d2206e40798a89028229f4282818d14ea07fc53f87651e6d06e60798a89028229f4282818d14ea00140dc852b083218f61268299150914ae0c68a75028229f4295824d150a06e44bb452b81e614ac54441b981e62a241bf814114fa14140c68a7502a6149c12584190cca199c31e86d91b5606e220cc0f31512063453a80ab000a01fc933807d151a0e1c1c18a910e862a2a0a0c013028210649408f8d150110660a08cd30026106456f4cd381e62a24002836d06fe0df41b88a9315222a341078d5d00fa02844fc8a028283004c0a0820d1e560702629c62d215505060a0926725022a346698a8082832a1428b814101e62a24549852b86fe14aa56fc0f3151214ae0c68a7502a602ac293876519c90506125928481e7063453a80f3028229f41268a85062a280c12580050a560a624bbc005053114ae1018fcc828314740a04523849a363c542439d831a29d4002839c82830504931439d9b72029c5428d47049a29f20a0c141031a29d41cb92670a462a4418a8a031d5214ac035814d02b2054c53c8a8514ee3b14540830d150e34ac32986ed12ee0e741a38f2f15bd25de2d485ad1b4a2a4a295c01502820c240c6831514063aa493383ff14ea02ac0728c670ca24a2a291d267031a29d40ad8373002a050418483ff031a29d429380ab0cc206342914141831a29d429380ab06da0e441c28a91151a056c93381410cc2148e2958a748283063453a8391251a2a42079c18d14ea149c05580f306da0e441c28a91151a056c933928d19c903ce0c6814118ce194418a8a0301e629f42918a811d5218ae940928a8a47004c0028523040225da079c315140605046338651039a03cc54080690a4503ce0c6830d1d5203ca0a0c18d14ea314c542862b00d605342918a7915021ae45019153041a0502315c18d14ea02ac3154c53831a29d405581590c57038c295c52b1d52280a295c6b924ee29e2291c18d14ea149c05580150a46080410181ff14fa2a1453f81590c5614ac66a46798cf23cb2291c18d14ea149c055800500fa496403f80a3140629e4086814d198505060c68a750026056c0a68153152229e453b81410186148c0e149779abe2a4c29481c28dc3080400992728c5719dc34980eb1b163cb22bfcce50833092c0e2418d801a0634039841915260814540820f14fa073493c8a028a57499c9314419817a29dc0c684191502080c54281ff2505106620c8a7d002602fc0608a8304b6071428d9198883307347098a03077f0c54544418d800a106403e807f031a2a142958a7d017a29dc29383bf15120c341888315150e2a345018a8f004607345418a8104b23b146558a790296331c287864b15221c5c3168c52877f0634542852b14fa0efc3708a92877f005405e80bf01821064002807d0a1a0efc03f818d150a29dc29380ab0c56175c693862d1522055c0378cbd0afe2a2c2a589769a4f0014151870b84b22a0a315c62b04ce0a8a2bfc157088e04f220cc18d150a14ac53e80bd14ee149c055836d0afe106454486e115260e541c78a911516055c223806f197a04f2370ce130e1510662958a7d0afe106453f836d031a2a1405e8a770a4e0e441c583931522) (ReplayFast.packedGroup 6 0x29ec010808b003629d40518a79021a029c546815900fe462c53f90e50c9e44d2075c00b1406454c0798049950a012453e824b003629d40ac808b00fe01cc0058a0319aa333c33b80eb036607dc5408a87039e29ec7a18ca51512140431540eb803629d4045800b140603ac0028ea314f21dac92741f78016280c07581b315022a0c129825d0c72064c69041b38116002c50180a30c7d0126125801b14ea2a140ac808b00fe002c501804902831c5c661864b1ba5012600d8a750116002c501810d14f2028c7e6401b8116002c5018141014629e400d8119151d006e0d98a7d0092006c0fb808b0282028c53c807f1506096492a401b811605040538a8d00360dc41b99265151106d625b847e836711c4024c1410036022c0058a03009229f42958603046501260458141014629e400d8049151210545488151014e2a341b98a8f097a3ebc0fb807f036a0c1c49381b30e2d06d60458141014629e40538a8d003601245448a8f082a2a440fb83ff00fe002c6578a8b036a081a024c1f70d9e022c0a080a314f2029c546801b07fe01fc0058a0301d60dc4768915106022a4c5458501237229fc0f9865d02a201242bf423383ee1b3c045814100360ffc039800b140614ac67f850114f63ce42088a890a4a0c020fbca8f0036022c0058a03028207dc53e852b0c06192c0518a7900fe03ac08c84971a5629ec5438cff0326098c69041f78c96022c0a080a314f2029c546801b07fe01fc0058a03039629ec5418a8f023234ac5438fa314fe0c340f98a8906e2197424082fe8283002c5018a8122a603ac002814108e203ea0a0c01b01e22a04079c08b00e6002c0798a02803703ac00281031ab2006c077c1411501006e07580050206006c3858a848037022c0518a7900362a240758005020603f40778105049601fc03a80730016280c0a781f714fa072c53d82330a02141454985b724b608e454392531a562a2c3278fb71a1d08e627e853d04f63142119c08b00fe002c50181cb14f6028c53c814f172e2a1c7d1866514fd07de075800508e2040a00dc0eb000a040c07e808b0016280c00d8a8d1d46029c09c919f1501006e0758005020603f404580750016006c54981f71502028c09c825f04aa476200dc01b03ee2a0200dc00b140603ac00280fd020a040c045807f00ea028c09c825f04aa495c84382c90c9608cc00c801b009507de005839701d6001407e808b04263a2c054408b8cc2022c53e814180162dda045c00b140619840a081e9039e29ec0c9808b151a03ac541839d15120d6c11c851b03ed0e760058a030a3a143c1008a9086b7002c04582fb063d022e0a0820f152619840058a03039e29ec5418311062e2a24543808b073908e60058a0301d6073c53d8a8303263efc12e81f7847234820a0c6612502002c501800503ee2a346648a8b06b62a241bb82b7039e050453d8a831526329465f8ca904b607c42808a8514ea0564668435ba4c607de330800b140600140fb8a8906e219e42808517152607c42d681cf14f62a0c1ad8cbf1952096c2be8a8514ea187c0ac8a910ec22a2c1c6807c8cf319840058ce683ef14740fb8005072601f2330c6611501199687286931e59198687d80051a8e29f40058a031506072c1208a7a8c7f149c53c450f861a2a1c547800b14061a44287463d9936070a2d1c03700a10efe0f88cd480170efc0058a811ab60c7454692670d7229e431e8a75151e08161b8814d021e1014913400b840a002c5494205863a2a3435c8a79000a0c541028a890b462a2a005c31b150e0c7454686b914f20c54544800b0b462a446628a8a8c7b35e431f86b914f203ac002863d02a2052c5488a77082a2a242d18f69151518f631f863d15020c6c33286611522105466246658d7229e492e8a8a8cc318f45408005040a2a4c18a863d15020c6c54386b9001629e2102c38f040a496231fc0eb000a493407e463d877e18f418d8a868c7b0acc1b88d5b24ce2a0c0758005024a03f41ff863e8c570dc46c141f783ee1b7a100c005072218ac100852b00f918ae1c88a810c7a0c241ff8415248629d4754862b0c9619cc0e281c3049608340748159150918f6933801705620af41628a8715160dbc76e90dd14fe2a4c2d6922e8a5714ac7e1457f9c0a2a42295c0a314f2029c54685279506092c12d825714ea1d04542452384ae0a6224bc021198e29e40e780a315010e761bf81f125020e745478cbf1f7e2a1412d8a751d52101420cc159244d0db626d84fe82830db40508a03060605021b6c30315020e24002836d14fa0734944436d841e01f2181c2051a49081e0a88eca8373029c678418d800a06341028d5c831b280c0a0ca81039a27e453e40f3995218e2075c01501e62a240a08a7701860314075836d06fe0df41bb837115262a445458a8d08a20d1419f854b0bae18a41d68f9481d7125c549852314fa081c54880eb14f21ae48918c7481d703ac1038a91060610640c68a750a4e02ac0a681b8892f081c54880eb060610640a08a7701e62a240c68a750a4e02ac006849715023594546852b14f2053439c8a03013e014408286608a5703ac1038a91092e2a0487d8ebe892f03cc5448523073b384c53e40eb8832148c53e80f31512063453a852701d614ac549850524da2a141018e9081d701ec20c852314fa081c54880f31512)) (q (ReplayFast.packedGroup 6 0xa2c49a4ce78b063542672c5cf0baa44ba66bc0bf0dad334e7ce8e010999272e8d98d230aa1248e2f385e11245035e4ce89ca81a3034406b801895bf052c56f4a2d8ac628b24fac0a513e9280e2f48a028d03052c340420581220812668c14d246933160488fa8998717ac81c4cbf88c23be265dc1651bb532d61bb8f5e805f0d24017436987760da235cc3711b65099613286b8995f00d46b14ca98102377264cc20321953236085915a98eb10048ac49b38c1626ca24ec5ff09392dde1e591c092a717744a94b73846a43aa390c55b0e4128de0858a36936717844d9405b80b63f6a5a6cf7121f12d262598bda968f025c5a2425388a2094a35dc03f0d752b7e04181789527054c8d24a91838a070c12581e919852a3e105854f03cd2a362e68fbc95170eb4544c2eb06c52a1e10681c68f1f05dc3c745c388ca0b4c21985c2950b119490b41b389a606cc7fc850e95071abc1274a8189323792292c5610a4929fe0bb84351eb929f60de81a48ef33f2c10d8e670ef129ee2b58fef1fe129e61158c8a94ef17747204a75a32636bc1fb4a6385c20fd2517ceaf0c1d28b6233903c94570c1c30183cb0835287e2ec8b72941f1b0c85949f789a642324fac38901151df63be8fca93e70f348248d9a93df133c18c81308ae3335c65d45698ad227bc2b889f28ad315a42b589ec93e327c44fb856713e9280e26b85710a1127e66ff84569383163c70b49a58c0209b48eb827093370cdc8e983db01ba010401c8f1492ef25d421b87dc915f155c2a8820b0b4922b686d8bdc9117108405a90b88f8f15ac7ea91650a1118f61378271041a18f23cdcb4f160a043452247978b9a39b2283cfe10e310f861169082855b25dc1568427086a0f842838e6b0a721e82283c539118512e6646824e87c310d423184b904fa09e43cb853507c21e8a25ccd7f0abe109c21a879d04fa14d462888c50f8e2332156c977043614e429a88b3116a176c2af8507117a3144445856519120a1c15685b3097212f415542ad8e8e1b0c13e879b02ee0ab2445c4d30abe16c439f8727211a09e4445450789a6157c2f4856b1fde16c481c8ff10e7e22b4234846d0e4e17e4457850707a647e24bbc8130866200a4b9c22b0e951f1e2b584630bba1f1a1f0c5f109a6157c2ee822b0ec63fcc1f0863a8f8f1ccc77a87750f8d25ae24a87cf87a6390a3e3c4b31fe11f1639f876b8e4e4232366c02905ae1b3402a418d831a17448c044b1851645b471f87710eba12c436190d28367109c0d94765851633ea39cc3710e711d860a681788d03044c340414189b606341b68f15032a00ec0a0474f8a2e45ea3a1c5fd092216643174305a46e3c4c07b83048e83003c00980dc8e6b01cc6f7470b86fa12d420082fd23f610f2370cd870c6501a6368864d05fa01a402546df8846311c18f46b982da3a72066c0af01991a4e1bc8e9e8d2301e403885b9078119ee0b18e8d030919e605d90008ccb08b488990a48cc302dc4e0465d812e18fe01c805e8c730f6c1ec8c448b0f160c2ff86308aff26744ee41e5802e077c0f2820b1f2115f619b8dc68a5710cc76f45298a5214ac51781cb169914ae0e781c9145914a65a48a2b039a2d1a293c013001a06b2292c3990b5d148e2c186308a3b183c10d8d128a37161c6d8450f85a63e0a252c22d04ee03541244497845a09dc723448187d606fc23fc22d04ee391c8f7829e88e300fc01a813487d708b413b8c98877f090c729439d86d60d9c15f834486d305f4266435b91f6237c1cc88a884f73e1c13d8437087225aa13dcf8704f6269217fc3ad06d509ee7c3843512e509ce58f8ad104bf04245304255933611bc4df423384661fa43e784270fb5094e0b5908a8473298c11c8aaf022e287a11cc1110216283a119c23321361f1a119c4330f8908062e685d504dd07de86e855283db48c48f5807c83c30f2c8e741b3878a0b4c23383ea831f05c4254418d866e155a0a0c05d00e6026c63d81e081e70d8c139836881df174c2e5826c81d70dcc0ae871681170844761406d816e051a035c08f077d01260488dde803716742d2838f0aad002e1998e16800b006c0028a7d03da07ec5408a930b6e0882002c04914f2006c036800b140600140a08a8503de063c5408a8d0a4e03ca024c08b01462a0400d81ef150a07b453e8d3d24c1006e077806b00920634544801b14ea022c03a80730016280c00280a70146357c5468a7915260dcc1b781b3021a2a445458a7d058a363c542824d0a2a16dc18484a5151e04c46ec84bd0f6501ae024818d151201ac00d8a75011601fc03a800b1406092c0758a7d03ee0dd41b78a9315160b1407780a314f2043428a830d06122a1c1ff8cb51a5503be02480eb01de29f20fbc08b0016280c54680a71f9903ae045800b140603ac53d927103670634544800b14060dcc1ba8a91152614a4100418d80160dc41bf837d151a2a4c0c68a9081d7064c045807303863d0c28b8df7151101260758a7d009205060458073000a148c54140eb803629d4045807f0016280c0e68a81014e028c5468a79021a053438b8cd50c96333c69580eb150e000c0008cc3036e1cdc1868a8881d7022c03f800b0096280a024c01b14ea022c03f800b14062a140ac80eb1502028c53c810d009229f41268140809303ac5408049150a03ce0058a0319fe) (ReplayFast.packedGroup 6 0x1a6c0ea45fb93c626ac4e28cbf12c114762ed85dd130d0fe62f2892286870dbc1a5839b1a1a015a167c21b137109ee7d88fea846709ec119426984d210242018c0684d330242028c1084c72b3c5ee8bd51a562f5c20283e712e109761f3870a825743bc86e8f3a824b049429b8cae824b064c59b81c300f604ac25680771f7e09a43008607095217ec12e85cb0b9a04940f490dd21de3b747c68d29062a0c7418d82cf1ce2098a167c53d228e12b425483f9002a0b3c0a3834315ce0d1c8e78b0d162e147457484b303822cd21fcc4ad07f2098e58b82630a3b2c4c2598b1487f303441fc4263895a098a134c12503262cdc8778fbf03a634a2131cb29163d074e1168d2c824b04ac0c98b37038601ec03b90dd21de3efc7c68d29063a0c6c01a81a7035e33d408e812504d2098c07680f1035a38ec00c85390a6e2cc47a38d010c6e1f5c25690d7157207cc28e828b132d04ae0c98b37038601ec03b90dd21de3b747df8f8d1a520c7418d8035034e06bc023812b035a14e48a384f90a6e2aac67a812504d2098c07680f1166200647a38d01099a18dc86b81f30436074c34c8c310a3a15fc4ee451d93661472557c5591f352aae6948b371f7e04ac555817318c12aae59b8035032604ac0d690dd09da3e3418a831d06362abc6b08af715da2aac57a8af915f62bcc049802d05660f9c64c8e3d05b52abe58f8b0b01262abc36586e919322c8a557cb1d16362c845778aae99d30f9c01682da95df00b41598eaa8257064c59b90ef1f1a34a43b7811d02562bbc58c82a516152cde01a8d1c9613100458e4ae995d20a045844b33985a45ba598c5d7165f0f6c6974b1796662cc458b8ce9166d2ca65918ce916412c365948b0d165633a45974d2f87b20062694c03500a201cc6528d1d8a62358a680c6310955254e4148839105620b44a94c1d86e20dd41b78c1c99d316b40f94c9986ea16b41cf4c7382b2482a630c27702652fe608e80b51a0203f2092c12504b646225decd5b083d2ece2678165098d2e361f98c5c8e07118426b85670e0527d672b83b9216d276e31984c913ea131a4dbc5fb0c2d25fe03c833e83e725fc4ed89b7084e264a0c8c19103e6076a5b2d20914b92d0e5c38cb304d92b461c7913894c30f6c063466f88062a4a335c36f0122081c69a4669a0aa2742139c3510381097e42584671071032e19d80ca83830dd493540cb890a115a015cad104be38345a180af005608b472781c1154a009433580cb0cd219b4337867f0cb229841398bbd1b86470c5b24a6197b605541408f3d1766111475e8b8718ee082c5de826d00ee01ec0f48bf91e760214303806f09560e045fb466b97ea045408b8b6518c22982015c25f1c1a2d0c568802b017e09240e08aa50cd604145c6816d18e60a625c6c105171931ce39a8b65022a2fd25c6ce0d16862f6c1408bb3248a31dc10586350c62105c6d0466b84e62ef475e866b176605b41408bda84e7009404282728e77105418f402b84be1cec082802a8e7703ec07f816d093e49145ed402b95a2097c7068b43005609240e08aa5004a1cea335cebd17660a043358bda8057097c7068b43047608bc5c6802b154a33bc53081cf177a44045d9828117b605b4335402b95a2097c7068b43171a00ac39dc273010602045b28d7114c109ce0578d2884bf1cec5de827304be35bc6778b8d039e298239dc27304be34241248e4f0b9e3aec5ed92450c62448c319427384be09cc727873b177a1ffc1448ebb17b51cee5688aa504be09cc7278b1f1a5e1ffc674828902c62f6a139cad1154a009412f8b1f015a1cec5de80a3243e2e941398c7317b636647044c7382c6080c64c8299045a18041384273820a31cc139473b954a1cec12f4ce9820a33a4139473b810a2b440128b1f015a014c32c866d019604146c4827284bf2b4458f80ad16ca041c12f8aa5004a020c694425f96ca33bc530808915a2298400f8d1c838300ec02e809716ca02545308099177a070458f82a517b607341328ba483832b4404a8a61003e097c0568cdb00e601c403f809700962d94325814d0e7619cc0718b43049604fc00981c105323532634cc69152534765308ad1163e09cc0568d1c9a5f02b40428d2e9a9b2e947048bda93e307ac66a45698ad227c265accb51a9a4542593c40108062c9a6dcc3671f160d8a6d8c8e90ac622a26d5d09f11d131062b18c409b3b0cdc70b4d97a39e174472644b989720aa26c7c31d06d5362e1448dcf1e15361e2ed908e9b0b05ac0a145b3873216ca683c28b1a0d1df626384cf08d21df26c1c38f067d35e62ff848d0c663a3c774477d82e61df207cc48f01f12ac65088111156128160878a04853f0a7c10190109acb086c4414d078552341c67e4d5f8ba6174407b80c69ab7132409181611a8d35466a8868a9ab308041068a8c9aa319dc5494d47a35a05fc2644d4382e6446269ec289232134ee88784831c4134e62e9863c9a572f6c5db85ad17c127764ea89d9207e277267fc4ff06da45aa28fc28b1311109630383d3092a35447d9863319fe0a5414b8453071e3834166854b027e1094009851f09d614dc2d04d27890638ca689c3d3092a3ecc2ff8e2083f32b3c5b08107163107d60fc81f517251e3e3c788649a1f173c2104cff87a612547d985ff0c66403c67dc1691c1533c67068e76926b))) (q (q (ReplayFast.packedGroup 6 0x3ae6426846710753ac681b88189d5f119c4184eab807e0062754d007101d3a8e40b8465103922de45b88b29d3f20642338816923b17942f3891c937f118423289be9d3b121c67d86329d2f216c2308830906f119c41b486b88c621aa748c0b51dad07b62c68601182607b2747cd231bc218ba4b7c5e312dd3a3614b8f929d1717942f188c49cdb31f4735d1471b4e399e2ca833e9c9b433c06e49db983212444ed4e3d9c7a23ba723c6010e5618c410782748b1b0a542c68f3a9c8315844514e3d8ab223b271cc01b228d088e03b80710445388603d83089bff172c2e985d10c7a02d407e807702da37fa70bc0f71bed384e039807b0781382613b82351889132e55184ca9c0b10cc214894c83ef3b740fb4dff89be070c07748db91b610cc4a34df7988a13741f04df388d6275a6f7c3b7074e01f26efc07500f206126eecc7f219d304e3008297182520ce23388329bb71f9421987c89ba7158c89f49bd802e00440d646698cd226f26e7cf9f071a37226e6ced9067e15526e4c3cd23a53666230883e9ae301c48424d61852e0a541d54d5b848609c26a6c3f30bad350e1e685d692fb33941fd43ab87560ef403e496d92da25f2697c0111d71339606d8ce49a5b11bc4614d2ba25620fa4bbc977085210c43e84d299ac62dca68ec7430b363062687c0b70289343624689da99eb120c8194ce985be0d8a672c0d30031306660e8c371831122626784c9091230da1b4d0ab06d108d611a911a8b33166403e4b7396e643d2671c307238d32be5c391e2991748144304c819ffa3bfc8594c73816e037230fc61f16dd313e68f8d4319bd0a4680d8cf881c303841158291189e322a611c2911862338c6118c8e98c303848a04c4f8d5a320435b8c2388d2464409d8f9e96572cac537810d16dd30862ed8ef2983f128c3704c1d8926488257cc52315f218ba395d1af0c61152638c872b0a9130668a5807c982b30b41fb49db93b618ba5f8c5fd1f32175a5f3c073189d2a960b08100954701d403c817e953f2a94551834b06922a7a551cbe506a22a8a552caa517e20d345f34c13892618ca2cdc2950b3529e614481771e9a29e2605cc3f196618da604cae704e9301e2f28d04980b02640304bed89ce41f25f1c48722fe430422b457d8b060cdc2be8f630346172c5e9c2090a452f463008b0a979f160c352862f0b9a172c3008455044e45122a5c583090e2bec2a586a50b9a18048a2822722fd2f3612c917895c328b4570452b88c614aa5ddc19522892ee62e785d3045e148c63e9144973336e45cc805c976b0ecc71984cf065e025c6b68db9173300446314b7f89c2447a59bc289224d2cd62f38d0495f32be410481a3163e466a57ccdc715f2451216dc32705b52cce2e585229653004c8124b1f8b9a43dc0738dcc963b165c0ef4b1b80720fea58bcb2f22c600622a5c4870ba2172c229854b15f52c366ba85d69617121c4ed8afa960305f48904afb890e18ba57cc4e722d12bde2c78f1e8e8b1d142924af5890e1322579c495083d2bbe0af817e95db0b941fa4ae9816a03f2573d0e901f92b9615982d695c70f1453b4ac197da2e9c2828bfc949717546874645836e1912506cac5141a072c5604a3f947e2dfc5cc81cf14952b768498acc95b714a48d58119021e2c040e48a1a95af072c5814aa181622a8255cc37105f92aae222833e9543111409e4a9b8baa0fea517c5e30ab2159c517426984d22cb2548c2d11ce10196032804a8b87158c2e14a4d8ac6134c89949e389a63bc24eec405174d271610d8bb693730ee42dd4997872e25c62ac85670b5d248e7b185d11c8521660e78a4c90a309a4595472f81b2397a34cc3cd05d20fea335c5510aae082c76c46478412339224fc297093d15c614491370c8e40aa20cd0a3118210a445842dd869634fa16dcf1704e71cbc2a3426390b22144239886a824b15145dd40e7889a0e3487b40e3896e19aa000c247000100ae1bf830080032cdc7df80350326070c039805121de049406f80010c02074a000c193166e437476e8fbf006a070c0398051035a451c2768105049643bc7c681250d32038c015840506fe0c7429c85370ad2098c1598db30da21b5466786c918ce1ba467480e701d20004032815905b62b5c56584331931098e59b80350326070c0398051035a14dc18e80e300560dfc0928699080a248c86e8edd228e04140f490ef1f1a0c6c677826315362f345e280870831098e2b882ce805700ac0c98b371f7e00d40e1807300a20c6c13b831517c500ae0718923166e3efc01a8193038601cc02881ad03d243748778f8d024a0c6c18e83150a6e09dc5998cef0056098c5dc8aa102b209ca071c69903262cdc86e8edd1f7e00d40e1807300a206b48a384ed020a07a403d824b21de3e34092831b063a0c544b88c1f17a22b746058bb5182a024c05683e7005a056463980e3183a19d43648ce905ba0ac41a3834092e310144cb8971180a2f3c60c815901260dc49134997a3fa03a40ac8ada92e30acc33a867d0d921b64674915715c5258630384211ed6175413d46998d32248e59b8fbf006a064c0e18073222a014234cc193166e437476e8035038601cc02881ad228e04147c68125034e06bc023831d062a14e429b869921ba43bc6118bd318262b946108371012605640568a908d3315a44d9860d0eb2) (ReplayFast.packedGroup 6 0x395c5d98df0905f26fc4ab845d12b50cbe72483b3065e1d9e5d98766905b0ff41fa83b91c6227d45d98c348f73253c21489488f03200423088068e5b304c300848715f627e41c7834117c6005409f46838c022bea2a3c71b0e5a3c5c71385468c23304c3a1859b214e2c0403e432f87660cbc719455d88c220ba2a1c6010c650ed667b805d076a133a059c0b30ffd150654d82488a57211c2318864816702cc40743e38c1e1bd479e425187a617fc57941e185de3dca059c5e70f02183c3a88c310166157483b8c99102902ce3c0854104a2078405985e7100620442ac852a84a302cc2f3860f0ea230c43c088e507c6150c59a8d791eba09422aec0b31021150e1f187810c2202cc9078c990ab90f8e30887810166483c47285e707c614ae295880887c70f8c2a1455d8bce183c3a88c31126d150e4c28b3484a321bc83b8872816715043c083ff0c2204143dc81e10aba200c40485e70c1e1d443558753086614ac35b82891a7a3f640a586b70bce08ac69e854304a202cc1e386828f7315043c085e70c22157490783e3200e34121f1c5e70c1e1d441f18c8a8abb39241d98d271c6605f45cc832e8a831e043dc8541128e3aca2a0c7b90f02184490785e70bb2214c533860f0dea20b42f3860f0ea230c43a985d9166a297c2ae9067113a3ff41e3854112e520b641689cf1131299e2418e76939f157469549478c22483c6bc8efe90a7123442983b92445214e2ff848d0dc11ee63c085e70c22483c8108a5f100215742338b348f031e0430887b910a63c040b982891c6924de42490771099243e45e84291199236e06c8e5090a71064415c0d91ce91ee63c08611105648443dc855d128e10a444d47b98c221ee441592110a6e243a3dcc7810f72236c8108b348f731ee4415c7810bce183c3a9861110a6200c38d882a90a703648298936905710a4429882a924f18644a94853a402214a3c0c9cf0f02247c5338f710c32273c493890e9ee3299c59a855910213ace2f388a51a09299e29b878094bf251c68247818bce183c3a8878111ca2cd452f8f5d1015297e49388028f03273c2f38a5f10164144168878094bf249c52f85e71d5e3e948284a5fa00e2cd24e7c927139e294640184631011273e2f3860f0ea634144018805078a150a1f1c22b07c6200a2a1c5e70bb232142a18972932f089c31a49378e5e3a5c8118d04925f0bd40d481ab1e89249e30892110c22036440585e70c1e1d4c2ec84d520a20b441fd83c312e5243e2f3860f0eb2190c3058b35106e254c4878efe923f14c41758a8b075a0bfc8c3891399de0c7a2a2ca5f14ce1514528490f890e243c26389971065241618b84c68f0346d41dc82ff19de1e0240dd187063d1ee690886108f030c7c29991868c2318443c08f710f7210c421b891f122636dc6f38603120a484c1688937139e24ba3c0cf710f023dc43088437103218447b889272426206a493c611087210c47b8881b124e379c16887310c0641b4759881e903710c440d4927924a24642ad86031bce42c44934f719ee21dfa6eac2e91ba93dc63088bbf8bce183c3a886ab04560a24128810f1c69184640787ff0c22182c13f8f710442086c5df4f719022184629b861085cf0b9c87046118c22202a7b5c5cd0c6518462f38efb0c221d7436187510d56179c144913103920a9a7b4c28b20293d9e63f900e9bbb377406e4f5f88c220ea761c5cf1d853d7611583e286630cc439a8e189bab0eb41fa83630596131a433c17710cd34360408dd4993317fc6864093812632622b8c5e30ae129ee2f48a7a9e9b02048d341b586e606d26dac0911b691ce604487389d3b173c74e4f4782d2050a7a1c55f1ecd2e361d9836a85830b045c64cbb814a32ea28ec5d90a39335e1308cd69e7b176c3a44f3986de48ba0e0c1f1038137560148dd4819b045c066408f811e4942024c151009106d60a881b49b6b0dc46da4e5b845a396a79bc78f0ab63cbe3c5817710c13cb640e81770f01373e6e4834100f2392c6e74945928a3fd274ec5d51d3a45fa795c2c31e53010417c4eff9dfe20da78fc2f107e93b8692282a68c770ee472b8ee1098e2a8c6b543e38bb2135475983e30c75138e271907c9e2b133c1194f1385163f7277fce9f1b3242fc75c4ef9890e38dc8904c159fea34142f285e720d210e43d842f185e20b846728c14923717643a48d050e3a16fc2f285e709e2246a778c3f507fa0f3c6724d7d879e31124a8c9a308ca2542531c48d1afa298c2654ee981fe45f41e883f69dc339c473983cd203a475417083409da300541a0497987a6120c817490f8bfa2c2a486c90d12f2243a486c433085a2432531c3a914c635f2766c84508c6218a419c8331089366642384671069254e4168d9912a520de41b88489c57212423188669afb37647158cb894c70eec1838dd9091a32e46be841c8fe31fc414787b493330ba41b540d187ee298c0684669933219a24bcc429123124f6145893c92ab25544a4846112f126864d08ede9d5f3abc4214ecb923a3b7a4d0c5c10bce178c83889a1120525b6813896c93433b84496491d8bc6247212ac25508da2682764c989086e1fc2762c98f086e1fda488c927086624426edd2471bb539de1e98e7708a6383480b841c91170bc417090e08c07180c18383cb1116394a761c5d521893aee0b8816d0839)) (q (ReplayFast.packedGroup 6 0x1d243788e7d9096215473e88689cf3147477d8853110621c443c8e790e91132e1a28c6309950ed673a82e9076a0bfa5e9cfaf17a6373a789c4e91639399e585848715ea17346a3815f08a908461088f12891347a424449bb8bb626ea71bcb0700f6282a6e7c5831f22148a3f0cddf0fc127564d8898d084e27526e4c5570aa2165c63b4c1f9b9e3ccc6e4426f8c0209bc76b8632902f0a2440b47fb80e201d460f47f992ae399c2ab47f598ca23a23f4c3d71ecd1f8662c8e368fb71fec3e187f50fb61f843f487f9079211ac3814f039f162154434885d085e3c0a0c6c895031a237a768ced11c0129e6412885514f221a274dc5cd22fd0d6e831835b1d36237a6c3c8f71b0e23a2675cdd119d53ebe61f8cb30c613eb61ad8ef49f53077c63e807700f6165c68086369f47347c14488949f43175c79184589b2300442e58f8d1f3e36442a9897f0c693e7e008800f0b2e16540ef833f0aad3e6e10485530aaa139c19f4f9587ae103c675cceb0c653e4e0a1816902d618ca4cbc99708a925fe63e82090532005c4bf4679803219e405a841e86730ce42ca85509f2336ec3174c858f023fd240ccc851031303e1738c0e8f331e642b087a69eff0b0c7bf4f8d8c5245a42a84b89867e46845c44f6997a22ed2693c3b91bd50fb62ec87691dbe1bcc2e085e307d930ce2758fec9393146c2a949599a46461c693489f9366182c30687511862227c4ac828b1391227e4d98edf1eb2227c6194f59a49223aa789d005222e1152670c58319c23bac2dd85cb220245121d3c58307660e9c75891450b96148c8ee862e9d6331dc63e807709461a92670ceeb188e338219ec33d19c93a7626784c7063e0e446b5448980fa05ec2444e1d8c022c2c1198495060b0f4c182448d982612346a34c9f8c022c2c2128232963b35d400c8f330aa22c742ab497182ee2022172c2e51e6603ca43bd1711dbe17942f189a889e716fc27948758ea230c443b8751186221d2440c8770ea230c43ac864312e2430c4404b35966a184a4b8c971193e38726ffc4d30a1121d678990c305163d8441988750a1e328a435ce2b1d9a430c435884c9a7b157c47743ed90820fb44224c2b8bb21cca5dfcf59109921de442887d1ed221da59acea31a0525ae309860b0bb215fc4a98d029037206c1b149038bb22cd43a48d050e3a16fc2f1907109e20b4c48149119d3a2bd4585824911671734701917e8d0b15fc8108732827702cc09d896b10821a144888bbf11ae10cc4594bbf8abe3acc21988b8922324444208d048d0b2efc5b28ede8277247420c85d90c1a1d4c3a886ab027621045b2873282771adc05985d9088a1a143998e27111e34f409d8c2a8d0b02cc29f86851d6124462f185e71221339e30582331bfd2be62c185ff19ce2be2775c58315f11a162f38fd9045632141448d3d22623bac0a580b1027a1a140c84ea39006117c4034dffa04215fc4d04bbf8bc6179c49685e30bce400c49c42f785ee1e9a070c0e110a9157630c855d1f191f7e1458dfe831b1ea453c88ca8277076409d818c8abb158c3cc8bbf111112be8368c011a0a412c75184af0aba2efc3ef4f8d98023b7a7c5c17710d13e1e9248563216622227c1cd751a853de61d78998913f19a46b48563113d261626d81a513093dc647f8f711eef176c4744f7192863bec47887330eea3f5447d450f88d2159449143f185a60fc42874f5d987620ba578caf10232043c5104af1946604445784acb978a0f9c5654f5988be217a78fc2e119c93bfe2708b870a42154a77dc8fb0abe23a256cc11315b1278e690824893771d344f189ba9d67157c46e4a7582c229d273bc3bb099d39465d9817f099d393606d8c3496cb2d944084e4989a213ca718cec71a890bde2af87a085cf0bdc1734e278abe20423d6c2c9003106ce3d887af0f6e1eb43da81b30f6526ee6c389ec83cb139c0f289ba9bff0a244954d2b80e601d42d24d2789ce2eba541c28b2439188e2f6862315061dda68bc17d026d33ce4598563113126064c089930732252a429c8531095245e145891699c3172c5d74c018ac620025c8c55704161542486cb3512192aa65c88aa918020d6427788a08cd70db4511866a910f035c2508a0110aa221c804885c8f93176c2ee87c88f0b118c3c24cdd8abe33724b1c5610abe258a61acc2d1e3d2f8e039805c978702cc3d444f38bb613ca5d7d0e30aa12e668228a769713165431a433d867a37225c0c5ff0b2a42725b2c55f101526764ce8ede938f345c4e34b0783be006a580c33d08b11e263c2845f0f1126ee19a8556933b322c77d852a8aff15fc2b0855f114115fe4738563114d035e4ce857f01ae11ac4dd4afb96ca2c62092c1251e0d2bce11f82c895bb29647224ac9942a1e4a505cf3f115d282650481c914152a6e26c8dfe94cf2f340634a5f8b022dfa520c4df09fd27864f0826a8e9f462c3a79146939f33cc47f49bf974e0444582498586da288c6d3495b9f42255a00dc01b0aa5082e10581de92af35d42a9485990b23d6452081cd171121665cd88591701253e0208e4c8a8b15140e68adc8a8b2b240848b06824b04940e68544824b2ebc0928bc29293005400880dc928f01ec680427384e63db249bc387099122768bc8da10c65214e22f885c8f8b01ec67042a382e2063c03d82a28a4b1f1429248478772) (ReplayFast.packedGroup 6 0xecc19785de8d4b0cbc0c6801107661d044a486a5065e02cc3fd86f08d4b2e3473581df00f6165c19f8e44876714f400882ef0dc62e32197c011065e2bd44598b0a865f004419780cf01aa1e641dc8e57098e1dbc24883b3176a30646ba911087670ecc5c6432f8d4a14f43f0832f0772160c42385ba8fc31a943f080110e8214f44a48ce117191f8600880db076a00443cc8b8d1dd6160c6e385cd0b9639342a983f5002e2e223ccc53d0d4b247c3528b8c8daf2bd44888e030c7245fa352c6a500221b5c12389108f1b23bc78588928e2300e41b546f185d60db2371c24706d91b5e008824709b60db416085d705c60c5c7c684c68d4b090c00845bd8f3210e4216879c88631e8421888c28a4b1dbc73b80508767160c6e38d750aa6461c4bf86a50772468418f433991f623c426b8567112a237c29288a8826702cc90388bb20ca17743784131a042370c097c36d05d61d3c110891d0c1e1bd42de8c3c80230044098824902660ecc29e8b8d0a4e160c19c8bcf12b6126c01a8103025e2f9c6aa8c830b7518d648e8ad2876714dc099813104920ecc31a88128c93481c0eb463581662a143fd43b3826600441d9872f2042370c2efc91d0bbe408468245df9022152e72085610ae222221d9cb8d026604c41248e591cde18d479985df0dae204a099c1310492004409985270a7a152c1d986491df21e34890464996662ed22a5c131049204cc29e89bd0a4e1924243854b0dc6389422c4649802204cc5dd853c826714dc09882490022247c0998e590166097c8328d9083af086c40241339cde1924409891f123a39bc0d38635002a30740818133026a05cc023860f0eb21d7434d86c303ae0aa410d8ce68c93121c31c833b132e165c24441318262236c324857d171919265c68011026227e446d8cbf0e5e2f3c234864908321f8443446499026160c810891d10121c441cb85bb042619240ec91450b96148c1018dce8c932064306875d0d860a9c40b8ae10c92207a6e4cc051f7216ea6e3c5831b8e15442e58bd2997f14dc46dc53d002204c44fc8cbf016641946e488db240e36426e4c0b320ca12ec3978d90997f04c465f814185d6050265fc011026227e43979021197e370e43b8d919aca2012673c289112532fe008813113f2247439782210e9e183c37a85bd048230f61b6831b10b116f62ec902103e616f43a449f993f20ee424384c693f314f42438be9123e121c5858af5183a131c2e689f907523b448bf4be9848224141b6413182622fa4614cc29171a30e62c183af0b7643ec65b84a30d4a080c6f64c29971a160c77585cb228a15444bf86a5071a45a4251801700ee077a5f4c01102622eee5c68b338b062eec1d985bb21f63c0460c8dc31666440a5ddc5831dd6172c1dc91110b7647a410f4131826214f2590c2890ea92b4e2bf88558f023412402c84b104a17748ed47fb8166136c6e48321123a183c3a9870110091f86425842710a91b5e8108d05102216f62b08800826309040088ad30b7a2c8417584ff0b9613743fd87e1190e0174677800d0262040c36b80770e552c8656985bd0166415c83288fb03c222ec2ee887910fe159c7d645bd86da0c6c3a78e5905d60b8c8108e6b164221a45c48e450aca220c5e185dd0b7a2eec4a54b8992fe2e225e1c8771f592eee48a852513192c8620c8add84422162569c91f15a602cc72c88bb0bba214c8328fa30ec605cc37f88a9099211a442e887f197e2152569c36d062e47a448f82e3098e2ecc735916915b9256e293895a8f1b380474d401184fe09240088e671cbe1e32542c3371cdd1e361198fbf03062e9c5b38f2d036e1e324cbc997228d201640488051852201a4f1c87d187221ba43bc8a90ac223ea3ccc79f086223023a2c4bb1eba413211cc7451509004613f8249002208e443b8a790673160c19c8527137a1e641d783a78b76342475e836b0086255a19cc5830352136c8a383a706723ac243bcb8d034e21dc56989e290ef21041198b6510ee204a569c1e5044208cc7df827f035239bc73690f3154f36046c749e3908208cc0c1827f2052204c48e8ce71cde18d400a82bf01fe3b7c5538b2115a62d9c5f48359020e1e0a31ace6b22d230f47878634847308e44f18a79816629e45e149e3925e160c3cc8f79075e34242dd47999dd633842e58bba847324bc3cc8239171924be88689bc8f3324bc29e42398a7a06a40d58e6f1cd63d1461e8b8880232e344f1827f049226f4886801501fe1374008801703ca0ce458e8e6f1e7e461c29b881304720c747ec42398bbe09fc11c87890f3234124f1c9e3171b02cc40949e384fe09244f184db09d206b4021803b0a7a2e3467049e393c609fc1248fb31f7a06b4293804300760f742eb82ff1b213ef613f82491f663ef21d3cce1074e45148888c769f7b39bc8c38e6d1f7a3f6618f8fcda2aa39427dec3ad188d39b61758e6d17113ece0ca81a9228a14f24f1c27f04923ecc2e885cb09b613a41fd852713c53ece13f82491f6639640d6804307f93ece13f8249001e004c0ca83b50ff1392612485d7034e3922308c6830c22163c3964da989c2163c6d48ff7058e0f7234cc3cd0d32416c6724eb39d66235a4f4d0a706cd27961e9900e8ab727942ad89e89d1b18047464c3392921d046194fb1a40e1bc27c8cf7f09fd3d9e28e8efb0de3))))) (q (q (q (ReplayFast.packedGroup 6 0x1d0c29988cb8442240c4074819802208b429088828e8700445e8822d0c02175c45c84e104121d0c2cd8c131c9e3a24286881911960bb447a48b9841220f4008822d0c02175c45c8197137a06b4275803b00860bfc2be853c9173082445c89039b020c6c6c748b9802208b430085d7107a08241fb84590f3a08cc29e857d18fe060c4078cb701fa22ce50a877e901f08cc42c457d8afa30e23cec01117a2304c6a3853d0b1a2ed442383aa88b300443008c9b21ba220a1adc22d0a4e26941ad826504dd0d6e11686010bae090428882708413004411682090c02175c41e83f708b214cc1ad46859132087c925435ba04208cc28e84e120461a143a9879d0c263e2c1ad479d8f3e1ea470f879c88b300441fb822d0c02175c10484e1107a13442998bd120320662104c83d04120044300822d0a4e14f42c68ca5048243d2104c83d002208b430085d7117231fc104916b1f421164228862e84130fdc104883d11660fdc45c902104661c867d2880310161c8440748b9802220f44598e4f07ee14f42c68233030608b430085d709d2139c45c852315020a1c14b8bcd0756084c92c8a151f021e4a459c83d002208b430085d717a222cc0cb88db937a13ac670853c91670fdc0088c1317a220f411686010bae393c6a388b30b1a3bac4238c7f01fa26e48d48f5a9167406445948cb875a0d8c17f84cb1c32448245ccce11165066681189270a3a25ac43881991f4a13c2459c96b102522660388c0c9107004472782571e7521a67098dfa8a43148486e483d802208b430085d71d0e137c0958011045a18042eb84f9107a004411686010bae0fdc26d8e8710d214dc43cc233044221646c0831d06d640844528ff510fe23ec6b2864911e2159c5e14869802208b430084f70bad20f6008822d0c02175c26f8e8707ee20f442ed0dd109f43bc318483d89f214dc41e48479be23574267483d802213746098d471bc213dc7ec831d103f406456e478b8f261e2c8b98790903318c47c98a66902f205c00886011f5d205e5c380110c0208b440285d1102e065463b8c7d00ee302240bc011100a205c40c881f0a7a20e657b844d1381207e2c6857d179e160c07381a29033004440286011f52004c00b83dd07fa004430088190b1e0c345bf48198022180429e8e751dd5205e0088805170e205c1e68537193e088461e48178ba20044300822d1f52004c72c8f90900b18048cd8ed90b2e3cea3fdc40d063d1f865be8a490392295a3ccd12711f51c7680981328b1716d4054858a8757160c1d585ba8e07232c57188ba8cd713842c785191fed19262ee898113fd180e06780d5003117fe8c385fe8a9315247b645ff9a4615522fec1971be916562cb859500f9161e4bd8993131a252c381899089af17f42c78af70c62135c8ee44939172158444c40118022344c5c68493002217fc6e785870b06180c10183af0b75180e2ff8eea8ab7179c1158eee8937259c2b189de8927004424d84930f3202cc441449389261f843fd801109361e642ad866b1b6e1922249c7fb0fc2258c008849b0f32201425d86030a3a1d24249871d166e242449992011229180e008849b0fc21fec40287991eee258c1e584bb0e92124c438871d1e2e0b448b78602900b258c65c87310aca097c28e87330e7a41d23fdc53109351f8624d801101661e66270858f195e479a24dc8130f32224c2f3849a8f331ffc8dd875d0d862c823c6c3cb09b6303c807836d047e394a24dc49b0c1d19ae6bc801089272cdc49f433d90ba118441c4209867a20f41e4883e83af39c478f8e5e8023004429981d70926004440980b309c2163c1048f63204219ac4868ff48cd714c42bf4209816632bc110858f0bfa1384296855308323ea40ca831510b1075e24980110bfa2c2c10480b311f6214c83281d685cf13641738d428927204c24980b289af0e344e04493802217f42498bd32215124e008858f0bfa1384657852d04420c3418a8e7123c23ea40ca83fd01b209fc51c420995ee124c2c79081053208248f2413b904a04ec43c85dd09ae25cc3568f0a8b9302cc09d884b208617740f28879104a08ac0db84d70b92159c44145f3986e133a2f7c9ad130d0cf61e383c5109d0ce61698a4c865f222c8b7423b923a08ec40f822b065e0ce4216857113510ce630687510d56093c0db886c865f15c44e6423b8512207a09dc13b124217bc49d413b8be217cc4d84011971a04ec0088bb90a7904ee008823b002204ec5c642f381660ce40f2413b846208bc2e985cf0baa0db4179866a826726d44ec84271321004619e878d0022032419781330276204c059857d204224743cc89a1120625b23ccccf30bbe25b42b18e048bbf18343a986b5242a230c516889a82771e3419e832f0022032409d92071ecd04ee3c6833d065e04ec2ef478d867a04cc19785370d4b204c05981410bbd126e3a886ab0f190cf6197801101b20634008832f02661a9406c80db01a602cc2c18bcf067a35d48a2849b03ba0eac2dd8213123a183c3ae86c3055e1b8e4b8877e8d4b14f406c8a79067a06a41d9c2ef06d904ce1978c2902650796059887e82670cbc00880c9076604cc28e81e502763bec7d841e58a3a21042bf8fb1121a3b2a099c3b3065e004406486a5019e1b8c09981e5188a1bc2371c3b3065e004406486e310ee3ec42ee884a8dc7) (q (ReplayFast.packedGroup 6 0x29c1048fdf09b6137453184f7190e33bc0cc42098032344c053820909b6298c137c8a522ce251440942098032088405384ff062e0c6c6f58199a2ce2162095c6011abe03dc0a1829704e9029e72980198412091c008812b0b1a082400c8741014e14cc0e140a7841200440958601045a029c64e82970a85029e3908209003200440958601014e0ebc29b857d1bba010438840a7802208b4300820900321d042188721025606640538523228a0a5c2e8824315d218f2053c20912923ca4008858d0c0208b46ee8c3300662a044079087043e029c18f419984120044300822d03322a6c5b941998486082200cc011025616341048601045a034c06d819904860b944d2826f170e0a5c1328019076a162434c8684876b0044116860101b60b94121858d0c7a15f41e683f3190e37bc677881a80330044116860105ca00640cf8d43228a2ed20ccc209002208b40cc8d2f09aa06f467241998412004411686010256066460f858d09aa070c64d83f3148213642de83b48b1716dc2c544d98c0208b4918908713e91356008822d0c020824069824321e90ed681187f909761ea447485db1e05066606d80d31f063baa095c209048e00443008209076a04ac0cc84d9045a1cb406484d50466060c110859b1c56086c319c77f12e22d7a2cdc23311ca166a26ac4d5025608241da89490022180411686330a2e1a0a396c94909c2266c7f644d5802208b43008209076a04ac0cc84d504421c84119880f17f209d429882870a3a239439692070efe25c4793472d9fea1e62390c0110e420822335c51d166a214c3cc44d59292266c62e866a8333066409583b5041203245c391e3114a1354008822d0c0204ac0cc8b8723c608241da89490e5a18ce62e91988a4b00cc29244d989b2253c27f4199802204ac10483b50e820324300822d0862478c452819909ab08cc319419992921cb462e8e87033110c60ef8c7d086104ae1048247002208241da87410256004411084d504120ed4390880f0a7a36041758d8e8e4318041168c130a872ba46ad4431886209d226bc4db129e0db226ac01104120ed43a0812b041200441da87410192180426b800d0a86229426a8b0b1c3a18ce810859b9fea1c0a26ac8a5203213522a1c0110c02082426b90cf09b614f226bc209076a0374019881e89ab249c7fa8b99109510c603b8ae8876b00441168209086234bc1da860109aa17441e684d70a8633940de8a7d048a2dca2a1cc3f03c632cc6058077128d135621880110412036c069822d17e110c629e820901a610c48e78d7d1b2d10c610480db01a60044300822d086212467c18c1e8863082406980110c0208b421885d7079e31141048011045a180421885d7058213fa218c20901b6034c71d43b58412036c1da8011041208b430084311a5e13542e884911f5e091c53e8ce4892300445e8822d041234bc6098d4709220cfc4e044d581b6034c47a83f4886314f410480110c02304c6a38491045a421c06980fd17a2036c21882c1079e13547238295186e3f6226acc4506d910c60088601045a38ec2eb42dba02621fa104c4d50a661354008820905b616342e88601045a1f6a16dc2db09aa08242e88817228a00447b484310466060c7278543120622ca2a1c60115ce05bc12c854289ab1c8426a881704120b6c2cd85d123c218cc73a88e51026004411981a70e86205c10485d123c2060c300878b142a2b9c0b782970f0a18da3c5c1a7062a00047fb87858aca278c7fa852b1e0a322a3a1c79f0f0a1e2a390c4d505b6166c73a88cb0a2e220a319c5310b3714f416d82090ba23f7c31c82090ba20b6c7ef81ab09aa10c400886010b3618cc00a872100ba01cc03a889924191c861758c868c6717447ef81ab03520044300822d07ba3dfc3d68f330c662b9c72382950762244c1b246338c0201dc14b872a8b3708242e882db1fbe06a40088601045a07dc3a144d585b608242e888170022304c6a3849109aa47842cd82cb214e27a470c84ce89ab0b6c10484d50f3a0b6a26ac0110c0217446098ae709aa3f7a218ce7505b70b6c2998633108e08cc8108431102e082416d91e307861c82423c81705b6478c00886330862066680c81988c67082421885d10022180411683fd0c6609040218d288c670ff400882090ba2205c16d822d14fa0bc2218c53105b70b6c2188633204208cc10485d1102e14f48a29023107918ce16d85bd086208242e888170c6645141e687f9102518ce218853c8b7b16f483544318a6e082421886390022088410485d1045a18042188d4305b6205c72784ff0636203c12d82571c8e18cc0738da6886314dc21847db994a1d0e1208b728863205c10488191cb20b6c45282210466060c4a287db1aca3e2c5af42db841217440088601045a2f4445c9231210e0b6c486874307723f6216dc90d07fa0b440088c131a8e22e42c68817041224245e888471372159447b88d30f02408c2188c07117e226c16d88c691ef1fe4469c8e911ee22a416d88d2921b14dc45c490997a2174458f8556917314f4008820917a2205c72c881920322294493883d9fea204a40ccb1f1b4d13560d482410ba208b45b98d5903850666396819912d621c426a887e8ff3408c64247439ace3dfa1adc5531f3e1fe2104c011107a22e4104824106b50826008822d1172416c10483f71032) (ReplayFast.packedGroup 6 0x149c09f8601014e00ec0f18611034e0b44021831b061a358c0cc81ad138609b441c85650c5a115c19081f30a5609cc64541f391ca08846c38c6512da43ca0f1c0d913e60b9c72e403b826600ec0008011014e006428b824704ee074e79d8265026906661168e871b3500ee01d8125848e04ca01dc0a7002208b400c8277206a18041368235033236a4099829518ee08840d1851d137a23941ee8d1d20b62fc4286912d1082348401d862f1c921d8c3b48c8708d2318c47486ff0e2a17ec4b688611f92049441a41a38a62029a0ccc011003209dc099892f0c0208840d380a71c12347473a83fd05a20c6c87987810afe31947a488e88267004400c822d014e12940998199037a18042888b308333004400c82772432033c2528601045a09b40a0822d1f32068c3324141996620e440241338032004490c80d9028221040998b87014e14c428e80c90a22145c8f08f3b11ca0a1c3b486f30332106473e41418032029c68e80108267004400c80a70a623474008801904ee486406c8601045a09b406790351b52239428e80190022486406c8841045a09dc81a811d0442033c25286011f3219947bf8c5d059214b418f8565072e3bd40f990f281db33bc67b9176814f004400c8277014e483c88a83eb0c0208b4078863d1cb648640648497050e14f41e983c3033e3b747ef84ff10322294168831b061a32648bb8fff108205cc234812b0b0e177473240a7814e14f2054d21901b2180405482650c6243745948c9a815309dc11681d30c7a2ca487740a7814e0044116801904ee3a3430080a9194e06a465281ab03a6437403d80ed0c6e311471d8d0107b2175a054c011003209dc053822d1d1a180490c84a5019203640678e3b0bae3f7c7c884ff07b2474416880f706360c5c36b80a881ef06ec30140a9a0420f0c1108edd01521cac452828704ca04dc0b98ddf0b4203dc0f9812b026627546b28e288257176468f40f78e063b7c53b85e512dd02a61e1822112ae15942ca80a902e603dc0f9841910ee35942d886491dc503de07b88df115208e447d40f781ee3a2c76f40f787de124a053c53d0032029c06a80f7028206a40088601045a04aa0a0c011003209dc0538601045a09c407b82210236047406a8e8d046a04fc13682950282078c67f83b11035078e0088601045a006413b826d052a078c27b81a58bae068e0d28b2e82830db44c28141062e4744054807d0b2a0cec0d140f78032029c06a801104ee180411a822d04a206a43d680d901ee09b414a8271023a3a3418f8b1d186e0ec410442518022006413b8601045a029c06a80d9046a38ec7c840a7814e14f210fce3b1661029e00880a7045a180400c9219035206ac095c4f91661029e008822d0c02006413b8235243206a40d58b1d014e09b414a8e8d09f204ac2eb83dd1e6608241d88a88841321044528209109621fc47d821b0bba237c7d685671cd20e644b4420988322512095c0110c02276a07bc4fb1efd029e72c853c803303dc29980190022109405382e522ce029c09582e501ee08245c391e3043d082607b853300320044212801901ee04ac10480a705ca459c10fc84111ca20f2104c4e10b1e479a0ccc8e50cd5029e008801901ee08b478d84e509c63394053412b8a6203de00c80110c0204ac0cc821f034e064c6528ca721ba01dc2c68dd91c3612540a18209045a37dc1f080f71a6e357a10fc011033204ac76e8019045a087c12c849f0b1a12740e1819f0e823c648a28e4f04b6095c6ec82511bde0e746779167030622ca12cc53d043f14dc008819902560064300821f0e82217210fcedd0022180422c88831c9e17441e983d507ae083c12b8fdf06b61caa0ccc12b00320044300822d1e360f2c0cf8521109d04ae09582470256087c3a0894904de00440cc80190c0208b414b8ddd09d600cc020803921520ed412c8183093e18042c58d610ff618ba12cc0191a4e066210fc29700221804137819900320f2c689849d045a3c6c7fd87310b1a127c095824304da0a1c16d8213043e4964685906f07ea0b440c182590f523e2c5a58a3103962d3a12cd0230bb2096435e42db803236dc0088601045a090c13680190e62060c1e5849d093e47441fa858d00fa358418d80a8852f14dc0cc426f802200640cc858d093e04ac300822d17da148c2c18287197209bc1d5821322ce3e04409426f845a3c6c2748ce484b320bc790904c833304ac12380191a2614f40cc80190022298c12c812b129218041378fdf05d617447c7829722ce2b7214bcd81063a0d9212cd21300310666095853d00320044300878d09ad04ae053801100321804116812b04b2069c2128199137a0b941d385fd076a0a1c14b887110820b6a14bd167052d0ed630090d91f2a09d21d3c0110032149c24f858d15f2160c6f783a685cb00442468018852f210414b8f2684b30064095849d002216340538d1303321234128825922ce240c1d7839d1a16216214bcf371fe90966053812b0022393c00c848d0306127c24e858d0c02148c1d5828704b2084c92c829722ce2b2214bd1671f01094600c8af922ce204c8118944833314dc095c011014e00640cc81a7025610942468209a2ce0822095c199002200640958e1704a104ae0cc801102560062104cb651cf221047fa412b845a37dc09583e0833314f400c8d130442))) (q (q (ReplayFast.packedGroup 6 0x3a7c41b8f6f1c6a086c75684691c5d032e1fc8d04819314cc2bf4045849209fc00c872f00020a6c022833d128603246d888e90bb61d8c618889511fe273c7e540c98a5e08846b2887713fa1af2022c0010a621e0405983f907ee1734022857f1a09011652f84232365006602280010c12006409880cb102600041fc829b0c123cac8e880c9248a090c5ea8b8b153a04cc68288330ae23a7a099c61919e613bc1ac87b90bbd00ce06e8741006604ae0e2827f0536491483c8b8a81db3ae441b8aaf1b31032e000829b01da00043048019008a04c426b874f06da035418b821f025614dc0ee86a519a6032c244413181b61242022cb8d1026000400c8249008a04c429e813b0266018c6778fb91b92003c4ac831e826700641248045000204c429e83f9248a04cc8108d050002092400c804502620fe414d853d248a04ec0998419155104ee1fc82d1248a04cc810891b1eb233cc70a88c31182170c44d41338772131c2348f6f1d723d646824131803209240228133171a14dc09841338032000414d80a701db02cc4a18537044216746b285691795029e00082490c12136c2eb853709b600045f48485089a22ba022c72f04fd00660768019014e011406480010c120a6c29e813b02820354922823321fd03b60228019014e2e3400080d901da036c3048d750bae0f3c160813300a20c7404f85bb0aca063411d84af113d04ce36f8551139604ca09dc4a1053602cc831894301ae28047d840a9a20216ea053c019008a000430480a70a7a02a406a813b028335d40cf40a9800203741dc803300823a72053c0010032011430480d901b614f405385d71aea18ea053c001058220b200cc0450002182405380190a6e1722053c0db1c76353427f404580021824124827f014e05ec054814107fa2e340cc8d7509ce01342ff80451f720c7a0bdc0a7049209fc0008609015203b40a083fd171a067c6ba804d1aea15346e4804482830a6c168814120ae36c44a18886828308ec6008781123503b631a81408153029c29b80010c120bcc0f08018814f092405480a70a7a03b40bd813b816622ec821813b03c905ee000827f0c12066427383691cae0ee40bd84c70a3645a42aa41998bae2acc2ab40ed8152029c29e824904fe0fdc1fe85d101da040c4f7817d13922e320a0c33d1ee102a60008609014e14f40a080a90332067e2eb83dd16523ccc5d74199828213a42a69101137102a6124827f07ee0ff42e880a8828330fc88289b8815303b408189ef02fa02a428d81ff1371029e29b80a681db05ec910816f13dd02a608189ef190605f42c2807c814f00043048e590032172201dc7a70ab21e9201ac07120fd006626d8f90800300042998019002200d4000849d01e20fac13b858d045a3a343008e5b222a3b7403e863d033e48641e9914500760edc076839c8077004400c8277000200d490783eb1cb6445411680f10c0218f490c8edd033e45141e98c990a6e210406483c30076029c47488a90a3a23c419c88ba814f2104811851d0e9a341438f85e3130622d44769201114500ee8118841007629dc45d403b90820fb201ac0010a6605040088601014e00d40548bd113e6069c0cc8419240e00ea0ccc51d034a3aa40cc91711d9a178c4ce40358022006400080a9014e05042938601045a09dc2c68e8d03460eac1238035190604e20d2d2071b561d3438f88e9202639fc4f6419999163fd20a0c0110c0208b400080a91502421c2c6801904ee3a3403e8141009e0ef418f41418022180400080a9045a00642529219019e068c58580a701b2147416881ad0032004411680010b1a180405481a52432036405381c305a2326c1e184a5019e068c58580c902820064008822d04ee3a34000858d0c0202a454081a500fa486406c80a70386005c79483bd1936129406781a31616066410985b71f8a3e020ccc3c3019216ec2b28198834b004400c82770c0208b400080a924322a04843826d04e204740d28d61063d069600c801124321804116827704da0a1c00080a9094a033c0d18b431d1a392c58580a701b2147406482d105863ca41d786031e96115431685bb042606940d6c4191b56481c4ea91f30bdd06967c08dab240e1c0a0d1c5831e262f3c2a8844d0bad06660cc8ff51d9a14ac6458f1d0a8e1d4a0ccc6191dca22da0a0cdab240e26ec53b89868153029c00080110032180411680a90a4e26f40a0819907ba175c0cb85fd1872236a0ccc0190002029c05481410022180411682770b1a3294136828718ee3a3406c83f70ba24514342862f1bca422403e804f07fa0b440d3813902e635bc8379023033212ec3fa41998bb21d1468f414183da0042099c5b5063d02a60088601045a000400c82771d1a163490c80a904e2046c08e8e570d0a18bc2db8a38825738ec0d240a78a6e000600c80a7000200441f580f1037a09dc0d1812b08e206b2095c011045a029c00c800107d606f427181258c06486201dc71d0bdd00060928133014e004400c82770076000428b81d28077004400c8277045a066474681330346149c09f8601014e00ec0f1861104da0a1c14a814123c607cc2e8812b062a013c2cc8ff68257239413b851d027205cc6b78185014a0dac810812b1aca0aaa095c8e5025507ce2eb8d9b08aa45ac24c805b00f90666008822d003209dc74681330346) (ReplayFast.packedGroup 6 0x4d6002813502821184233883e8283182c000813b8ac604e650f813105a622f209ac60b000204bc2b18a1f02620b4c68285e50bc625d44c7830719e904ce2708a52800b182c00241318bb20f8c2df8ef2825f200c2338800825703dc23f4125845a3b0a07cc3cf15d903de892800081db024462440e1856a3ce206ac60b000103462798d0481970ee48ff403b807622aa064c0870685031e49b84ce818b159489d40a996fa1f8451e4079837a09d2031c5d11a7101462549107072a16ea01dc56111f900ce2328e68803704e409a81610205006619b8f63115e34ac1c48db8801b14c4019800d0c16000401d921900a214dc7ef84ff05c60c6c0318079121e029c3058001001a00ec028827709fe0b8c90c8537003203dc76e801a80f3182c000800d0076014427f82e324320c6c03189b30a6e3f7c01985d90152183407688a51a0500ee00680330c160004063836d0a6e00ec03c90bd0196181c7ef85d1018a178450f860f0ea230c44358d3b1d45031630580011d8a40ac2f187511a0a30c45df8d3b10d500ee063853706da00cc006860b000203147ef85d10b96137406480e101aa038471e803b1c7e1d6c38a8751186203e4092812b08d20342095ccf1083d049683988cf024611b453f4123a0c2219207cca8b075a0bfc78080f90662132a070ce3f143e21d475140d58066031c1b68537018a032471f87590e5217843058e3d01aa11a41b685371fbe174426f84dd09a203840c18879035e43bc50185090f1e187a070ca8b075a0bfc26592030992115439a915e81ab38fc3a88c3101a340fc7eb887c8193182c00086130ea221ec6188880818f00cc17580c7019214dc065c60b000203b445280a71d8a178c68240c9801a182c0008033018e0bac11684db0a6e0c5c85e8f19141601d472890ba818f0bac00680330c1600040548537018b182c00080ed114a3fd2054c4db0a6e0c6c11088591dba07dc0dd8e38814f182c00080ed114a287a03cc03b086e41ca031c27707d6125c8bb80f72195014626f84dd024900ce1778f7301b6034c71d84fe801b182c00286f101650016002800d006501162bf90230ac622248df91cd03b2442c4514033800201140198cfd248a1d4c7b786b708d2014474f82910f01014667e87510f02308c3ff40458066287c1ff92450bc233f414e8f6f0ea61d741c086b70d8601142ae85631f0e041444482150432156c7678cf8808b15fc059888f19fa1d4435587530d6e0a747b783810b52178429f91cd045646fc12781b10d5100ce7ac803310e6209c75c85e70c1e1d7436187510d561d4c38d8de705a213d477081c9226100ce7ac8d050bce225a006c0330002003405985e10c1e491414e87530aca1adc8a3853703b246fc74f8a1f112614c42a54033800a0ffc0008033020a225c059853f0bce08ac30787530ea21adc35592450ab60a0c142824f152619d43508190806702cc3a7827f00330db429b831b044228e2006c3b3016500164098001000a174c00680330baa08a400c804500a202cc14d8231045e33f450f87530ea21d749228e9f1d5e249c38d86ab0d862c0463c90b30c06072440184f507d22b0a028ceb90195011600083f9248a3d64059860f053a1d4c2b286b70aa607641414033803200142ea832e8033003400282310002006407080450a6600ca022c005045e02cc000800d003203842e7804514be442c2c0831101510116002822f0ba602cc000800d003203845d7827f053608c407f81c5248a461c5678b19173a2f5c0228bd500a2018c54e80cb06ae0fa44144063980a33bc51c405187f23d64679855d07ce328c3b8850524510116511803702550066002823d04fe222c2a0400d800a08c411780b31e1a0db2002c813008a00640008051019e029c6b380050a660a6c2bf82210196491441b821b10062b2c7c04005808a029c000853d000a408475c8e9f07721df2002c001008a014400c80cf014e359c0068063053649141fc8079000a2b0c56a81331a0901e602280510032029c00080cf049214f4922860907f234146b380b3053604140068063002a3d64679829d1ede15941c080c71c1a031403c844515520f9c2148433164a056c5a64079828601dc03c8dcc818f359c006806301a2031c53085d1019103460918aa91cae1062064c01500262ebc2a98c472222077a053c01900a2033c05980450026000426d836d0a6e14c471b80a7025d01460228019019200340098001016603446b3813101c209fc0e2812b00a202741de809f1e2a2e3a068c4d70a621822064c27f0491011600c801301a60f4412480d104fd006640980c9008a0064280800107f204ec06a80b30a7e14c40a0817b0c32491474f89530c1e0a747b787530eba11a41c086b70d862c5c153818b04361aa48de417b800214c4299857f0195050675c8f5907f2243c76f413b81ba0104098c00101660db429980e184fe0a6c2bf822101c2287c92289c5106d03861fc8eb912ee3b7a064c04500020364064813111fe1e4c0708824826304c429980188263006402280c9079a036413f822101663bfc51c831b1ce1032600c804501b203fc06480d90002204c29983f90bb209fc14d857f248a2c643c0903b189e3052064c5310031011600c8001008a14c4064825f1b6214cc4a1851d0f310326064853307f2032c92290211d72)) (q (ReplayFast.packedGroup 6 0x5604b8b4f02a202645ca809b174a0dcc03f833d0c96194c32786cf0dda27c400a839b01262e4c158834715a22eaa19ec097169e054404c8b9501362e941b9807f067a0e6c1cf8093068e16a45d58357172627c41a18ccf00290d5e5688fb70a263cca1a1c097169e0254522800306b5005604d8ba501322e540498bab06e601fc1cd83471e460e7c2d48097169e054404a8a4500ea01c417e873707fe10242808b051f6e34ac5c9861d23921c2423e844521ee0cfc2eb80150c02040a19ec097169e026c5d286e5068601220cacba9067a0d5c5d1819515320d0e04a8099172a07c40f58bab17262a3c51c419597520cf41ab8ba301362e941b981950cb2196c32786ed06862e54051809f06d106565d4833d06ae2e8c1628359148a027c04e8b95169e07c40f58bab17262b442a7834718e23f047ba8b7b158e46dc0ca8eaa86b30d5c5d18365172a028c1ac4365858a07c40f58bab17262b441a38d3e86b32d3c1ac86510d1a35ec5d3435986ca2d3a1abc09b174a0dcc1ab86e90dce193c36e8359172a0264051809f15320da65a78a4506cb00741adccc7174d0d6604d8ba503de2e7419d8f97088a111c7a38b3886af026c5d2807f07360d2419d433d81362e945d48373067a2a6404a8099012e29145ca835706862e8c186825b173d0d5e5a7809b069e2e921a1c09b174a01fc1cd834706850d3e02486e48687108c04d8ba500fe0e7c04985a917561454791918713ca34aa19ec09b174a2ea41b9807f067a2c140ad87170cce1b94386839b068e0d2c5d18423088a11ec2018ba6867b026c5d28ba906e601fc19e8ccd01d62ce46a48b9c867b026c5d2807f0dca0e6c1a8833b861a2e7a064ca45003a026c0648ba486730c5452242cb8a9e191c165850d0b4d0cce7e78b38814b0c445d040a182322e9a04dcba70142026c54c80a5169e291400e8cc70c9a195c7a643319a922c12197cae9158d0bce59c8e0d16090b9e2fa902d1b7618c2172c8670f210b8e5ef8bd708022f720f1c1e310b108a6114885085b7100463a86d50df61102164c45122d10b0665d823a855715cc1954297888a128214ac0d9052a0fda127c5ed049e434464741cb839637fa14ac5cd1cc501e62ea85cd00f10a4607e910901f50a162eb819701864582080c0b505861aea07fc10101fe01c46e54283822a04645084273832a077c75e8c1684e329942238a2684a3094433489ae84df10b4806426d85d60db426d85370a6222bc03a83a319b60d92134c42708de118c1e28cc308161dd43bd86b50e2a41ec77b426584b642b47cb425f86a2312c31540c58ea61d443808c310189021604289f084b70dbc1a4875e84b319cc367840906fa48947bd42578046012c8f8808916a5094633489c683c7078c128825703921f842028a1a84af28f42028a1884a32df40e781cd15f908f60b181651579044608b8f5702222ab211dca15247608ec51b8115142d08ee91d8a05140d08e610d87a6843308645888b13152a3e245874219821e086211ac2c91d1d078e0f1840515fe2b5c50e422f95e22caa114cb2704d1087e18f84c70722421a10ccb5d152e2d647c48b5a841b2b6c42c420984362042100c5f50dc107fe0db880c83ef2e0c5588117021628820f9c6d300ee31320f6c0711c1507962f68c4e83c71f845c241e1843623220eeca8722f632220ecc3890b4906662e6819883a70b0418f41c397420df45d440638b96018a0dec5e90f8d06c61d684c71baa2ecc0cf84aa8327136c00c40f1832603c20d6c5db1ba5069603b80fc8347130c25f87870f29067e03a8333074a36e20ccc5d10baa2dca0c8c5071e8506364f0845482731b1c57240f1a1ba3b6c2dd404d81e2198c1838201151a35647ff8ebb037a122c4b0807d009a345a097cabb083d011618b83f48023182c0088045031a04bc2f38190825f01143058011104d0116059804509c204bc67e875d0d86063409c8755104501163058011008a063483681918c1e1d7436188971642221209cc60b00224912022c1990c1600440c6906d0c1e1d4c02281911c4e04e46154199808a0eb4305801120da183c3a88c3103320a3c7e58e2d1c6906663058011031a41b430787511862208c9228fd51121064605980190ba2390c23492451edd0636299860b00222054305801120da183c3ae86c30ea230c402283af19021ffa0bdcffd0a1e3f2a0a0c469124504ee3628d34818b47140628f108273201c22e8808825f33f43a986b71dfa43c48df404589da0112068c56301a211944044045825e182c0008045107600140d38cfd143e1d4c38d84f5048e0b4409a8e5d0f0101163058001249233f43a986b7008904be00290290c1600040a08563034e04bc09d80d1110a209c2f3821b027104ee30580010ac6069c2f08cfd0ea61c6c27a82d107fa09140bd412f8c160004097813a82830014814860b0002069c0a08241048e394c1fc817b8536158c068860f0ea6491438d8a9d06ae13d20a0c5630c16000400281a7187614cc419813a800b0014006880a8257125c095820d07d500160028800826b04bc50f41318aca26e2002c1350262182c0008815000a33f43a9871b045a158c3c08a911e4213c42688d430c0a2032098c1350c1600042b1813105a2379c50f8c0710ad04e62b18ead069e3ad209ac60b0002158c09a90210271) (ReplayFast.packedGroup 6 0x10f42b08467224d00be0108b4f07fe000c6688a9304963a4c59c402187fe000c03a807100e6386454c8ca90c9619cc0108b05152633ec59c40218006098405f8dd102fa19ea00ac3ff0006174c2e785d500ea01cc5ce8009153200545a7809d1d7e29145ca81ef174e00840aa815916722c1420a8ba1005e32a432586cf22a22e8c1428a38805f045c7018ac680432914001807f0e2e192c51c8ca9022e08fc5634015973a0054522809f054a2e5200ac14f00122a641ff809b174a01fc00e8ba7097a0464663864b0ca219cc38b868d051a2b7c60d82f28013026404b8b95054a2d3a001c09b174a00240178a990132025c5ca8b4f002a2e7c03680210006039a010c37506e20dbc5d58ba117461034209835f1e49000e036802f153200545cf803d174e000c5228097169e046404d8ba5097a02645ca800900fe0084663922b0ca616a42d686ed17560e6c6d283471da61432010c06d07fe00545cf802f1532025c5a78003148a002404d8ba5003e00845638b7b01562e8439c8b05082e103c080406d802a2e7c5d38003148a00bc54c8097169e046404d8ba5097a02645ca800900fe01c40558ba106e2038c5d581f10b5a024c102922b0dca2c1400f8021011e1c5c7dd8ac716f62e740a580b504ce2ce416186bb089e01b2071c09b005e2a6404b8b4f01322e5400480e301cf0a945ce40e380ea18b4267818e81570cec00acba7000629140178a99012e2d3c08c809b174a12f404c8b950012005412b86530dda024c12d8bab17460b141528b9d0c5a32ac7d585151bc100be0018a45174e002404d8ba500e200bc5cf80ab020a26fc08b8f89158e2e8420a8ae8815702ac0018ee7148900be0558003148a00bc77340bd86de2e8a017c075001201cc0178b4f1d7e000c5228ba700e204144df8117158e2ba405a8417081e0b0c35d8a38815701d40048073005e2d3c75f8b9500062914234809b174a01fc4fd834706960d4c1aa835117462e7c15f918523420b2429f8b3901562eac1ba81f10b5a02f4654864b0db61c5c2bd857902aa17a466f40bd800629145d38105137e045c5638041017a02d46ba40ab868e002404d8ba506962e8c1a88b9f057e0b2459c91a101ce0aac7918b930bae18a405540bd80e2010405a829081570a041088b9c805f000c522801d174e002404d8ba5097a331c08c864d0ca2195c3468adf167202ac5cf80bd068e0d2c01740ab800629145d3801d198e193432b80858136368c5d2406f974611141b7813b1f2d000e0018037862a2e82001c095153202745a7809f172a2e9c004809b174a01fc0428b9f006e000c1a3834b17460afc073918523420b242228b39029601bc8a7813d158e02ac0588b0d160a105c08e8ed680df0dc43438cbd0dda01bc10b8cc48007026c5d28371013a2d3c04a8a99174e01c46da86e90dce333c32b8f75158e032400182fd07fe1014582811d15d1032604a8a99017b01fc02a4085813a2d3c04a8a9901362e941a880291b6a1ba466786cb22ae2b948488b0507be3e9c5634043967200be8d18ba2802b025c5a78099172a0254522809b174a2e841b8807f00ea01cc0118b970096140432586530c9e1b1437680150b5216b45d58da50b422e7429f814f21ca00bc5c9854f1745005604d8ba50d9e1ae41ff8097169e02645ca837100fe45d41cf8ba3095a094c59c814b011e01ac4f88b9d17560b2c5c9400981362e945d4800909662e9a004cba9032a2e8400a8a9901d62d3c04e800901922e8a004c09d148a038c04d8ba506e601fc004839b0dce195c69f400981462e5404e8a4501362e941b9807f00ea01c41a3835105563c8c5cf8b93057e3cfc0f583410a7e002435186a10d4e193c32f8f35195228e40ab8b05020a010c59c80bd052100260f582bf03b63a140c5800916f645841ed8113010a055c0ad8b39017a2c12089cccf05fa0ffc2048e071e622c12075c09b174a0dcc03f81510226012466a86e501d60e6c522835106362e7a089c0e301362e941b98113148a027c5ca81eb1726067437486e7199e1b7432b81e717460adc1a591510d260ca420482b1967211146588b0483cf026c5d280730a9e0aac7e081e716f50aae1a3835115a20afc5cf419d81362e9403f839b073e0d1c1a585a906ae2e8a089c15101c6159404d8ba506e601fc03a89fb01d61ba4383839b068e0d2c1a9835506a22e8c5cf82bf1e7e2b4422281f508fa11ec2f58eec81d70074327835a81c7026c5d2837300fe2eac0758b950146027c5a78a4502262e8c15b834b0736038c37486e7033a1b741554113975603ac5ca809f148a028c5a7809b174a01c415882d90eae1ba4372864f033a1c146548577036a04143cd811307fe0cba16cc0eb172a028c5a78151013e291404d8ba506e601fc03a856d0ade097c5cf819d0dd21c1c1cd847d068e111479f419d80e2333c327802b033a32a41ff8b05020a044c19742b1948a00745a7809b174a0124325835a81d7026c5d2837300fe07c404986e50e2e03ac666815b173a0cc459c4015832a2e845d4809b174a026404b8b95169e00541588bab03e216b407642b197460adc04b8b4f01322e5404a8a4501362e945d4837300fe15941588b9f1e120d1c1cd80e30dce07bc36e8b9d223a388c59c42b18046096c1a486e90dce038c0e786cb0dba07ac16c8549005d)))) (q (q (q (ReplayFast.packedGroup 6 0x85c1128b94813f12842228009148a47c432586c51f2e2e8c1c690cd1d8e12a2042c4b51d4e331a013cba7004e2e9404280ab173e39c40588ba1063e027c05ac4050142047458240b180120c5452291f10ca61bb4058825b1746461c2118515068e2eac1ba875e813f02ac7388b9f010a2e9c0138ba507be002404f8ba1062a29148f886510df610f4058c4bd09662d3c5d4839118b1027e0558b9f174e009c5d283df00120bec35c831f0daa1bec21e84bd09662d3c5d48127013d02ae0428ba7004e2e941ef800305d20b8418d830d148a2e84047807f801232a432886530d1a1bb403f8401080a2ea45828f31169e12f456f8db516720d2c1648ba280ff002465486510df6192c3398059087a2e8c25e84b3169e2ea479882c900fe2c12042c027010a2e846db83ff174e2e941ef8009000618fc54c80ab173e0b8418d8a451a96016463386fb174610f425e84b3169e2ea40b282c903022ce408d8a93160902ae35c802906a204e2042cdb7174a0f7c0048003062a0c345228b9f1ce2008c8f884230c7e19345d18a9f0d920212050c401080a2ea47488b04813f05940c3409ba3e20d2415a8f530c9902661a8808f8c7e2a62013c0d9062e02645d18de71ce22e9c5cf802707be002404d808f18a2027c0508a99069a1f0421687c28143009c001863e813f1efc3e9408f974e2e8c004800301360c741888a451742023c1bb8ba9070e316c2518e9107822d3c0a48691160a160c0448b95080a2eac0f892268137002425087e3175102660138383062e39c487b83f4811f0adc00484010e1601645a7865d1531009e01380a4810b0ad416b4027974e0d1c1ef8009004e2d3c1748b9f07ea39c415983cb0e162ea41d184a3029205c40b5816f04d62ce458280b1080a039433a867d0d921bf416a8011087d01fe5498b38804f0ba4013406d880a01666a98ca8804f2e9c0048b9f07ea39c41e58c5b0cc23cc45d48b39160a100c6348c74804331440004009800604140048b4f0042009c52240218042015e18e8ba4804300245a78105000605fc01081051b0200245a78161160a0084522810919ee2b1a010c057004226fc522402180422e7c08280030b45015e0048b4f020a00be0018d72804f35cc4df4021804204140048de9169d00860108a45153200bc3658021004e2a62017c3510cb234fa013ca4506a200a40048b4f147200bc563803f004e015c5d089bf1aee3cc4303806d0822065c579867880af2b1c0828ae507be0372013cac7016a26fa010ca99062a2e9c7c48ba08013041400180a1148a0024582810719962b1a00ac3510d9900260048ac7022a2e9a004c0a1148a355c001c015153202645ca80091752009c5a7809b174a00840018b92804307ac10d80ec8007000c0398020802b00245d48027169e026c5d284b706e601fc00a839b0dce195c02c401581362e941a88b9f002a026c5d28075068e0d2c79f8ba2804f009c32c807100e601d470c8a99013a291400e801501362e9403f8da305ba015c5cf8ba3068e3cfa013c027158e01c403980751c322a6404e8a450c9e32a4017c117174d009e001823f013a028c51c40158012000c2ea845503da000a004c00301362e9403f8009005e2d3c05f8027173e023c522808504ae192c32686510cfe195c34680151672368c0bc8a99095a026444c8b95088a0a9409e8b9d016202e200ac027173e026c017808f010a291412b864b0d8a000c5d280710186051c7e78014812b11147cb408f804e2e7c04d8ba5012a2a641a8809f172a000c004802f169e02fc6d186550cb619fc3768fd11756023c66b8cfb18a62c145508b38811f027c5ca802f01ce2d3a013cba70156023c52280951532000c004802f169e02fc04d8ba516da1a3c37680c9004e0af415f8ba117460d2c6da40c981362e94055802f169e000c00480bf097a023c52280950d122a6205fc14f029a2e7405cccd71609009e04a8a990006173c2ea8027004a2dec56380b9225902ae0178b4f0012000c2e985cf00e204140878ae71609023e0178b4f01362e940478b05174e013c202873881271a0459c408f8006002403880bf045a040a042c02f0012000c2e985cf00e20414573879a805f002400185d30b9e01c404e8a45005e01d403980711c322a6404e8d1b148900be0828ae7137d005622280928013000c04d8ba507fe00545cf8009010a29148f8864b0ca61b3c33986c50dda1ae45d08415174e2c140178a93173a2ce48fa80c3158e023c5a780978cc2111422880939f2e2e8a047c4bd04b63f3c5d14085801200545cf83ff000601c404a808f15322e8420a8b05010a196433b8a931c162ce2004c009013a2d3c0478ba1082a2e9c0878b04811f00545cf8095153200a404d8ba506a20ffc35c86d10cae0322004c105002a2e7c001809b174a29140368ba1011e02fc6e88ba704c23e245ce80091531023e522806d1496000a036c415137d005604d8ba5002a0dc4027c30d1741005600a8ba6804306840ef4015802a000c0278a45004204644df8117169e09846bb8ac6809f000c2e785d5009e0c3c210404f8006173c2ea8261017e105402790b8804300541ff800301362e945228021169e12f40368b0504c210545d08d4b0df611043058001195501b604d8ba500422d3c25e828707fe01fc4fd802f0cfa1bb437e8fd30736) (ReplayFast.packedGroup 6 0x2e8401b8b9f003a12b4004800306262e9404c8091195a2a640148dac80ff2d3c01b8b9f174e0074256800900060124328868d01b1010e01b8b9f003a000c0218ba9098a2e9404c876f00a3291405580b0808700fc59c8ba70012000c3378c670ca2010c3b68a4480870024021403f9c063e745d4815b174e100c06f8041174200dc5cf801d095a00245a784cd0626291409b80230092021432586510ce61bec074843d04960f7c05980dd028a266c01f80048093008c6634041806e2e9c00e84ad001201041ef83f5017601245828405232e1bdc367867304b245445498ba906662e8a024c01d008200dc1fa80bb1ce2379c1ef8b9f05662e9c256800900063cc46588b4f16721c2c5d48ed7023a291401180890096193432886c90d1a2b9456f8347011d010600180b10092007402083ad1749012601b8b9f0012000c31f8a9900922e8c0288b051f4e3434522405180922e8c1bb80030c7e2a6401b8b9f069a2e9c00484051b6632d436a844518ce2a4c6878b388093000c31f8a9900822e9417d8ba7003a12b40048051160a101402481c3098a2d3c03f91df167101fe6a88ade80a32e9c01b8b9f00123e9c5228ca90c961b3c63a8ba9229a0142024cba7006e2e7c00e84ad001210146d986d518ce1c245498b39016e3f3c5d4815b013e11ea020cba7006e2e7c00e84ad00060dc404c8087012a0e6c52286e91aae333c8ab8b04806f00dc18b8ba4806f0c345d08ba70012000c1b880370dd21b9432780971746010454c8ca9148a355c6658127160a2d3c202814d009101061af863e806f0c345d0807f006e2e9c1b88041003a12b400480b9148a023405080b507362a645d1834719520be4328868d0df613f4002844107fe10042028ba9160a0b247988b3915be2d3a05cc397003a000c6658127099d00de5d3837100060afc4a48ba3012e1ba405a8a45024e0b7c5a78b45006e36d205ac01d095a023405080370735025e5d38009199e193c8a883ff016a2914021cca9008501fe001807f057e03e45d18b4515320d2c055831b148901fe1ef8ba10012000c05c831b148a025c0468ba706e2007425680a107362a641a3807e81730fcc1ef8ba1174e0dc41cb801d095a00241ff843d0dee1be436786e922a22e8c05e8483017102f67e384cc81730e348b48f41068e2a64043839a8157002477340a186c22e94001863f003a12b40468054813f11140a240978dd2193c05c4095803a12b4004809681030c645224055868e0d7c05e839a80a32ce4014801d095a00240288dd71a1a32a41a38ba5174619441c1868d15be2d3c2628d771e62181c8e5910f0846106a028cca90102346200ec095003a000c028835d0c7d014600e8051063a2912028ca99003a02541c18055173e0024001804719520204325864f0d9e0c445d38ba118ea2ea404f83c10b7216d45ca8bab03e20dfc66a8db302920ffc2028cc900a20284582858d0236351204fc009068e3b9a04ac0950087010c54c4095800602546ab8055148a2e7c5d180091a1902565d18055173e00740048003160a0c4418e8ba717422914202802300b2454454c86d50db218fc6338653068e2a4c6638cb5167202545a7406f868e0d347078a9880ab0c5c00e402786c22a6200ecba5003a2e9c25e8b4f004e01545d4401d804e2ea400e805582ca000c0c2403786962a6200ec037173e0c6c00e40498d9e19cc17e800701c900765d28b4f004e2ea401b8b9f148a010c00e8a988087000c656401d8122002400e8ca90c9a194432b868d00aa3a8456f83470085009e5d28ba7096611a401b8b9f0082009c0048049169e0624582840300de29141878127083a1f52037c00900de013a04ac4450cc101be046815b18d609646df4049974a2e9c2598469006e2e7c020802700120124582840300de1f54639841d16720c3c05f866e80df05cc18d813680932e940488373174e12cc01b8b9f0012000c6ab8a4500de1d5c1cd85a9068e2d1454c8ca90c9602ac024406f81220024374834f0c9e32a46de8a99042a2dec6848b94806f2e9c5d28009000600dc5d484b306e601bc5a78095160a355c5228097a3e2194c37680c8812b05440488373096600242018097036a11ec222809f167219bc33e86ed0129027e00480b70132051c1cd81690dd2497c5ce8677052603a204bc0910e121bac04ac099073501be5d2803717520dcc5d384b30012000c0378b05080602540ad8b390cc2057c222818108f6049c3838a450c9e47c204ac03717522e9c5d2806f160a100c004866f0186319c5d0865123e20ce2037c003023637f201bc037169e1dbc00182d1006e2d3c0378b0502ca2e940048a4523e2060432586730d8a025c59c8a9307fe008404f406f9e62355c39d403785a22e9c5d28009000612f401b8b0502de355c522831f23e231bc20a864b0ca211143628daf0d1a099404a8ba316720b148c3844d15be146454c803921bd00de5d28ba7097a024404c8037167202dc0b58fcf00de051a01bc003001200dc5d28ba7097a036656f80b0806f2e9406c8a45174e1a2c6679157006d03665d28ba7097a0244004800323e2194c37680990ebe0e841ba821b175637145ca40c981321d7a04ac39104a605ac5d180950945030e63486b88133000c1a38098817f2914004800318ce194405ccca9016332b454c40ab83d2)) (q (ReplayFast.packedGroup 6 0x2e840038b4f002a2e8c00e8ac70012000c5d2802718aa291400f808d0109009e0018ba5005a2e8400a8ba3095a009c6778a99010e0d2c8fb402780062e9400a8ba317420ddc0158a44800700b40128ba1000e2d3c00a8ba3003a2b1c0048003095a2e9c0138121148a016454c915106c21b545cf86fb1d29000e0168007169e009400a8ba317420adc00e8ac70012000c62a8a45003e2e9c02c8a9922a201a41b086d50d922e7c37d909107ce0d1c21f901f000900b60038b4f004a0584001818517422e9c2008ba9000e2d3c012801517460ddc25684c5174a00ac5228121004d00ae0038b4f002a2e8c00e8ac70012007c046803700962e7c32986ed07360d1c1a58b471531009e003802f169d00965d08b0513ba00545d18ba1160a00948a8801d158e02b400a8ba3056e0ddc00480030da21b5436e8c67065647f47bd8a9323ea092c5d48b39173a317c1138f06804b00745638b05002a2e8c5d0837700120d1c0128b9f069a2a647078a4513ba00b46d986d50db2319c329806521f100965828025174a2e840138a99010200545d1800900da2e9a013c055004b0d1c00a8ba3000e2d3c1a5834915322d1c5cf4007804a009c5d284b7012200545d18379003a2b1c0038b9f005a0ad41a4839b0dd21b2c8a48ba6800f013c0138007153200945d284b7012200545d18003056e00c45cf8ba708022ae4667802a806300545d182b7004a009c5d284b701220de41a4839b0dd200c46678ab880571ba40294027974e00545d18027173e00941bc8151005600f4522801d158e0f9c15a800906261c2c5d0403180860092015c02b004a0c440218ba08057019c0158a45003a2b1c0138b9f005a0094004804b0ca21bec5d384b51d2900ae00a8ba3004e2e7c15a8025003a2b1c0048313174209745d3402780562ce40138167010200545d1802506f2054400e8ac70012000c00f80890096192c32886cf0d8a081c34681e902f201f41c4838517562e8415b9151232a11ac2b9832c804f009400e8ac700122c140138a45003e0224025864b04b201fa013c01517460144013402b804a00545d1801d158e111c3408080804b00545d1802506ee0dbc5d08ba500560c2c5cf402b975200545d1802506de2e941bd8bab174e0074563802b148a007c663864d0d92192c34f800307ce0ad416b8347069a0c941918a990d022ce40b58a5903722e4c5ca8e85203e2dea015c015174600941bb8ba106de0c4c5d24025804a2eac0158b9d029e2e9c5d4801d158e000c0248a45003e022466380570ca207d43468a59006201040b58a99097a2ce45d280cd06c22e7a024c025175600ac5ce80030062336454c4031800e0a941818b94804b00ac5ce814f174e007456381fd00922e7c0188a99004a020c003808100af3304663403180922e7c0158b9d03fa2e9c018805586c22e92018c003012212f401891b080a701545a24049974e00ac5ce814f03fa00f452280490122015a024c0151746053c0fe803d148a0ad400e8ac707ce00b466a86cb00de0b5a01ec08919820122015cba7175200545d1800302e200ac1c38e99172600f45cf82b500a6291404480490c96193c3628c5f17563704699814b029a0ac2029c31d005500f6015808101120074563801f00562e9c663864d0cae0d840298a9880572e9c00a8ba3003a2b1c0048003174a001c04884bd153200ac522801f006e331c5cf8653006300f4376805500bd00ae5d38ba501222ea400a8ba3003a2b1c0158ba106362e7c1a4809306924242015c00318be2eac0b8801517460e4403e8e9904062e4c5ca85ad01c20c3c5cf4029888a0d1200ac01d158e005454c806106be2e7c1ae8ba500562ce4057800300ba00745638ba7001200c40144061802a2a640018060805700ac04740938d961ba46da402b81262e9400a8a99064233bc522808d0055024e00a8a9906ba3ee200ac015063a001a047cba908a23612015cba7174600745638a45003e0024001808f174a12cc1b9804b2456192c32886530d9e19cc36d86fb0dda32341cd8b05068e00ac04a8b9f07ce31d421e8ba107fe405c21191870a7e1114280851501262eac03e81e9230611dc38b402b8e0a1b3c1b984b317460074563800907160e3c5d08bab080200ac281856b157210f4220856d0c1e11e415c83e5199a112a04acba7011e2e942598a4506e6002400e8ac7003e012c32986ed07360d1c79f8445148a2e9c5d2801d158e002400f804b0c961c1436784b306e648ac1868ba108022ae4180847b08f20aec0ae81bc81270074563816102ce024c5a7408f948a0c5c5d3801d158e007c0048b9f0096192c3678c75014902166a9804a80ff0c2c5d04007802a0c6c003401580fe2912003cba5173e002400e8ac7174e368c32c866d010e0f9c6c98007002901fe0048d1a80a32c14028866d003a2b1c056800906322e7c6c98ba680a3007456386591eea0d3418c8b9e808710045d34041801205bc0b28b050ec22d3a01bd1f11a62096a014ca4523e2193434b8d92803b000c00e8037173e00a45828041174a02640218fa700a1010e6f38f31099d010602080a4805301045d08029007f0c445d24029807e291401480b7167201045d08037173e002404a91f106ea192c5d586731bf20ffc549403f8052000c0678cca805300fc59c8153008601fc5228b4f0082) (ReplayFast.packedGroup 6 0x2da201cc2431ce9001e7398039000e0ba402e8c71063d01761748362807320ac6c08998800f1acc00382e906c60cd441589991b0236dc2e88553014a39d2003c03905d20fec1e8836313320cd405d882b1b6e001c0ef81a5013d001e2e6800f03360174038800680730ba41fa899900720ba41b18335017620ac6db85cd185a066c01c805d19da001e0418001000d029605281d28177175458d90de81072ba404180fc8173086c45340b7801a18e472a40ab8156223a05ac28b0962328c2d58f808163176c66e402f843600ba057cb0717c60bfa055c24b002202ac00088ea81570a3c12580ab015e084c0588131053902c6057824b00223242020c0410c1d02be14785e70c8102ae008828f0bce02cc3078f6f0ea230c4430846d10b605ec054c037106102961c98d9e8057000401540a183de3f9a04fcc7d170e3df204dc123086641ca04cc1b70482000a00fc01f04c635a442b40978456093a04ac02118561d4a010c001012a33f4010860e812b183c2f18cfd012a025c398887b012a36dc04a80971bce1cc467e897911aa28ac17084691ebe025404b873119fa02644bc88d51eb2379c1688b770796183c2e085bf0bb230846218965064e04cc4f34099a426025204bccfd0002238404b8001012a184c67e843919c61eaa04bc0010c1e178c67e88f2812b184c67e860b000248f400080950c1e178c3098cfd02563b1204ac0010c2633f445e843700ae1eaa049c21b11f9016619080588123000414d408f800224aa046c46d08e62462045c53d09fa0c7a042c2ef1cb2036c0698ca11c760f3c62284fe81070f441fd405184fa014201bc037034e0344405407f93a606dc49440758aa6360c2ab40739f161e4a00fc3ff04c611bc00f406f838e078a036caa51b421322023c5351bc100fe16883f514a100ce14589ae80431794466401f88d6217a000c0210482000400f80f7004200cc13c803f095a182c02383df0e623ba429a806f00da394418e831706220ea404183f521ee0212036c001003e011c39880210bea03dc29a806f04f23ba41ef8033007e12b403f860b00e601c403a806d0be6005c626809d1d1e0cfc042c8590152078c21d86f70d9e454451f4047804208dc0234083800238446e28c8881031bf43384067941a28240e781cd157d011e033804680a7134c02940678002008413c8d79003d011e00f80f7008e015618e8fcc808f0084000801f01ee09e412185f50a6a08d403f82210a722274019803f10b2078c0f080470f121f2417b802f0fb1011e0888f548067000401082790a6a077200fc001224a022c0008c930a6a14e403f8033034e007c023857f00ce228464888e3111e309402a869d0e8d019e03388a30f460e6410d808280cf3adc391871b0d3a1cf403381b70101019e03388888103086c0e84047800217d46498c510a7200cc2938ceb048a069c045807f0afe020429a88ef11261e9c47384d31cfe06dc2f887190e461c9434e89f70a1607542b282fb008e40b4160831e803f01fc46e821b0002314429c853500fe00cc0d385f51926149c67582450442077404288d9003e2232042c9250fca27340db8ac51736042c581403380fe0004649853503ba08840198084810705dc6a74033800231441218001062a360418e808b010214d429c8c9300fe17d41fe8095006622740474033812a024c0008c511b02024404083fd062a0c74045853900fe15fc1108535192617d404187e919d602343e4879f0f2200cc3c1409580fe0822049c00118a2360404083fd062a0c7403f808b0a6a14e464985f5046204946758209011d024611e8186811f29442bf8221030602343e491db0365020e04083fd00020c546c0831d011601fc1108c9317023ed404181830b2e0244104808d011e1e42048c0010bea0c547da8f9318a202041fe807f0116324c29c8ceb002603d41058299041208847d28b3d17620a045e2408b81022a9c0008c930bea022c6288ceb0a72149c29a807f04420774042408f811e1e7a046c21916be2c540838acc8117022c0408aa68117060c046808b047601fc11c408d80023144121800103060204649853503ba01fc73a823b011a0b943dd87f30f9a06dc55a8b5107ce2d52046ce75011a01fc110808f83060ab4319408d8306022c11d879e811700041218c508103000418d8c930a6a077403f8081044202160c186e30a51020e6448f9b05cd0206000824118a101fe29d800080df0ba41fe83ad0a4a206a036c2f11de101a62b184671e79019e10d805480cb1acc3cb8e7480c30efc6bf405f8bca09ba02cc45f1bc500260b7800880171644005405781ee120202ac5610b65014e23383f080a335fc61784cf09920c74718404f98c2171c377404984422eda019c3990065010e17a8c2d12f900ae6db802a8083283c3ae403f95ea2f44243803f08ae114c0af85cd0dc100fe243803f205a000201fc487071e00fc020807104020002020c48716ea022c7b5917e807f121c8948000806f0d1c00240318436486a017c61b1cd21b0c1cb8aeb055d00b687d8584805739cc0d84027878e0312012c55f0b52035447585e10c1e1d743618c911a21007e84b8eb6803b0a2c14e401586e2097a004c40f2325001e87382748007000c19d8ba7003a2b1c0038a45003e000c00a8ba300120f9c04d803e800f0c54001c02d004a))) (q (q (ReplayFast.packedGroup 6 0x9a03eca5d1716073c5db4079885e11ac5bc40758b7221a2039c077192901a646284731be50186030801080c7324c008405f8992031c02b404f885e11bc147804e80b7002c1fb405987062aaa00ec00b0039015e22284aa809b11142534041888a050a01dc455100d00e622b8806806f116c40340338906201a016c3d3100d00ae2af9074802b021c00a4027978e2cec2238bc8800b001416d4025800a10fa010c00508810066002844280230014409400d88d2131a005c3cd100d001600080c30082002c0068005035202e461a80210eba1b0c37a85d90022006475c87488033030c05c800d000a06a461a8134802300ec1048d10801700340058537002202a2005c00b07720034002808b01e214dc4de804100421d446188753000200442ec8241048e09cc01287331eb2006401691110aa601d42b280cb09120a743138199050e11a40c6401981de018c0b6829e801b0104010875d0d861d4c380800101160044003800d075e006429b819f004e00ac4038e571c6600e40b9846906ce0164041402b875e0cdc01c8366804f0ebc000827723d23c047198bb30a3601346b5829f00e500660068001002214dc439808b001a010400c80010a6e00843a88c310022009c01b8287092e1d940194027801a14dc00888608033003402080010116004429b80b311ae00440038537108600dc0088007000214dc6ed8a51068e00843ad87151e5e287c0558e61017e00aa006c001003202cc04580270082136c00683e1123d009e00c808b0002010401388070166136c006826d07c20c84470805f1199009e00c80010016022c008819311d50066045804100421d44618800b0022006401380b711c5009e00580190082009c045805b09b6015a02dc01110d9015e403800714a200843a987010002002c045800d04da0f8419088c504aa309a013c00b011600040134019811600040058019004f009c26d800d017206a417580ae804f002c305853c8033022c000804100421d44618800b0022009c00c80b7066e174422984691fae21ba013c04100421d446188807004e15ac8e28808804f022c008802709b621ba013c807000e40ac0458803004e2022020c05700160004836805b00d20104448406980b60294005853700bb086c477405b814a0034045874f0132016c05285370436224a02dc057014a00340d38d150016017202bc001112e0004052800d034e015c0db902b0eb21a6c0e885370125015e00588f2804b3abc72f8e96801714c4052822d0a6214cc005808b09c218142bf80210ea617643998011004a350c757402580223a5c04a400b8a66001c000808b0016138430285d700421d4461885310022015c034805b0aca23ac0128f6480b713842a98d9d16520f74060809e804b11a402b83ad095a14c400080110116002c4758025135611cc403833718f60d9c1768d6d0999009614e815d068e00843ac86430022009446185b10b5e11d410e81ef0141015e29880010022002c01087511862022c27080571ec615944758f651a5a235a02bc00714a20004045800b09c218142eb83c300421d4c38085310022201c594825108920c845c8400b811613848278f19100e14c430285d7078602d402b85e10a66002c5288eb31a09002e0458307013614cc27085310022029c0058c91075a18142eb80210eba1b0c15382af050e05cc266848f081e01f403c805b04f5015e0008531002227444c4845f00ae14cc76489eb004a3fd205ac08b09c2201c0008021018a14c4059c01110e5029e04584e11e32413c298801112aa14cc04a409b89c2164c0df900a8117030c05980210ea6000404585d9014e001c29b8a510e66026c09188d1016a2042053c0c30116003405980210ea617641238e5914a21ccc29b88a48117030c0458537000214c404988f911fa28bc479408b818614dc2f080a70116229442a408b814e030c29b860b019214c417582ff075a2a246778c710115029e061800d0166030c29b80cf019a06a40eb891f014d033e05c80c2819b0f4c303819709060c12064c00d0187004440540bf88d21f3c40340b983560032050d25f073501a61d6833519d100de010875118620a7464b8fe90aca028200ec453100d004600e85d9000201a4256801100421d4c3ae81ad0d8602e40038a511c4e1cca00ec069095a13b401b8001002200843ae86c30ea230c440a88011a22341c00e8f61075e1b8c0ba81c1096a09dc5fa40b991560a2c05c4069901201a40038c010bb2004401086f50ea61c6c0348007000a069c27a80bf100101a6000801100421d74361875118621bd440188151a0e3d84034828b02e611a440087552062204204ac57f012902fe168912b1ce2201a05cc0b9054d02f620e80bb86221332026c277009a0fac72d84970376432a055c4330981029600880aa8143050440340838a3e0aa2039c3371ec615545c380ee80e30a3c0f2406597d62f942238b408087086c021405d83fe1ffa021c6c10ea900e63b384ce80570094305823303062d9c13f80210eba1b0c3ad871514a2068c1b9815d01420aba003c065000e00ac00880ab000236dc00382e90a62365c30481a90356010c6168f4501e60b3462b402b905600ac73980071b6e000425080d704fe01cc0c18b68803f2cb45b8810d14e1001e7398007075a00046db84a11056060c3718039003e) (ReplayFast.packedGroup 6 0x1d401a800b079e4164236846b00b20b3c0134011800600240308a8308d60142001c00905360184011805b0006005c008829b00120184011805b0006005c541842f02ee2de200bc7d7002e0c7400f402380120a6c0308023020a3ba401287d7063a08ba012c06100460024541817700f1008e004829b0022005e256806107be1f5c6088b71063a29c4044831707fa300c0018023011a0092008c0392481002600b80611506021c3ef80371cae133c2648011062e011418e83fd0016002402f80770446011a01bc0170fbe01845418087013601241fa83fd001e17342ea80a50a4a019410f8735006e0c44037402994e228846468a10802f018400b8085010e001c46280830052133c4cf8919134e25342ed8563213201ac7768461001600fc00789508053021c030804907fa003c052809d0051020e0308017010e001c14d83170622003c18e804507fa00a400583cf00060eec02c80a1020a08bc57784c501050286043801700c2003c040c8c500721f647a787dc802f0a6c030801701020234001831707f9023600380610622003c76a822881030c5c14d80810992004403083fd07ea000c005805f00ee3494043831d008f071c03281e28023018418580470021020604384c5013608a41c28080802f005c04380a1098e023404e80a700920c7a04ec087098e02340248e51013a0c7a050c0170536026c024808700c20fd40058ddf052e02041144017899e018400b801d852e014200bc03900c2021c774829b0452007400b83c9016a24ac11580a0816b11cc8c68bac814301844958085010e001c84c89d113ae25740508c40816702c404388908163018c035856b001e224a057c063112501ae00d856b00d6003c473406b8bb6134c035822b0bd21d2c35690c880d70a3c2ba85e90b8e06dc864824f09721ac435781510e521afc91f82a70572101c7c2806a8157490448b84350fbd012601c8183007a016c030800100922412001c11f000502a63b98002814f04b4001407380e6000a052c1290005028e1108a5a81431174230895c813f088c85a4017838a071c00b8e20807f064401f80b08137018453a4099909221347a78844812b0a24145890a812300e40c1408f805a107a046c391010301841848d8d008f0f3c1fa4011808e004203dcbc1002101ce30a801080d317e40084065848a000a02bc0a31bf900661f38d9301020062025c063053500960258ea500490076008800b07ea0b840308535008e461c00e4051807a016a024caa302ca015a01ec243000500e6008827d000500de39a8c4c803714e40084013802235fc2fc802d00662ef2007c53b002100162f485eb1189000e0088c930122004429d8011010e000c02888c5001e005400d8005052a2f740098427176e086c4c54005803601440438003001e00dc00a8005000201a43f98bdf043635c41128bb6806f021c0018051118a00542178bdc8037021c001800513a6005410d8048802700546fd8c4d1159000e0088d7f002214040078015000201ec29d80030b4a1f141ca839305c5000e03d800f0a02071c0018015000a0004039918700260a8c1c884a9219a2f845ee8bd91b1a05245b081fb06f62f5401e831514b9004e280807b00e6461c00780150002004c741859f167e2f645ef84470071004e03d80730a020054046801317ba2c642018bde8027003c0e3800303f6461c00280010f8a0a841848d8d029205a40b182c7006e01940098bfb17e62da418a837b007a09c2009c0010026006a046cb2317fe100c5fe4073801e14040e38003002a0014000913d0b3e0a8c039407b8a0201ec008800f002a0014000853b0b4a00a40ec87c5072a023a03dc07b0022003c28081c70006005400280010a760a8c014913d0722433418888ac80f700442808015000a000403d853b0052023404a8bfb097a0c445fb4095896a12dc1888bf4811b004429d800f0a02071c0018015062a0c44046808f97be2d245ee408d801e000465582a1044a058c5ab81cd146101ee008800f0a02071c0018015000a00045f7853b005244f40018ac1096a0a840b18b630a0a2daa039c00315822fbc2018b08801f024400740698fce1fdc23788c480a335fc008404d836e1ef47a787ba801f004400a800517ce2d8429d853517ba35fc0078077002a0014000807317be12d4014840308022c645eb8e832326461c01b4029918a24644d18645134d003e008807b00ee00540028001009a0144043809117be003c6bf8012801f00446bf800e80270004034400f8022021c03b807b00020014026801500062a1c8c5820f038a003c009801712ae04fc29d8103061200a404140878a6a004203ec21b0ff901a60db806880a300446bf807700f60004002804d003600540488bde8037023482f808e802b00446498086800b018c043801100fa006c18e831b062a022c29c853b00c6014430b85f71f7e0414256800100062f745eb8bd517b6001400a8f011ade0bfa00ace0f153a0d4400a81b71216241c53d89008037004403e8539002235fc03180510a4e091c00d408b80c6024203ec06300020a6c008806300fa14ec110407d802201446bf808b048e01f407f8aa521a9022e0088bb70a7608e203ecafb1b1207e2028c011000214ec30b89b70536173c1248221010e01f40088525024e0142043c0012489020e110822903c2)) (q (ReplayFast.packedGroup 6 0xa003c003000e002601c8054800f218c002c087000e00140044007801e00140008093001500160078003062a001c00880050026003405885e90c421dec38a8a7e801b00440018315000a004c0438063001a001c53f87130e1e190c6188fcb016600ac49c4005810e018c0038031010e00140588177215d00460018039062a021c2568021002a11bc0098010802b17a4035401388d211b4016807a8023231401c805e801b018c00d800d010e24b40078018801b0034008804f010e00944624011803600e43d0400d8036021c007800d003a005a006c007086a021c2f684ad00a20a3c01281770c4a11b40144007810e008c000801f02ee00d405885e9215d000e043801b00220054003800f006a000c009800d002f00e43f6401380721fca006c55f00c600e4019800d0f6d000e0318015000623142ee8007001e0044009845f002e11a47f1805d004e006c24d855f0ac2257a00bc01b08be018c2ee805d002e3d4469e892c804f411c410401780e200bc49c4003878a10ac00a800300c62082001c00307fe001c007803d00c60414008861d051e1bbc88c8aa5002e151404f8074800f005401a801510c6009c00a801100c6001c018c8c5009e02cc134400780220054028802700c610d44108177020a17b4147862508d211b401680068053006c0168177020a24b42f6828f0c4a11a40034027802a004400780390043006c02880490fda1fcc2af8030803b006c01c80630c3a1fbc3f88f4e802b000c0088015001e006405785e90162157c00e8e810e7a1cfc38d872703963ada00ec1cd039e39ea00cc01b00c6187449889351e9d005601280118022000400788fc8023002410d800b8002018c6c588968013000443d4003801e022c00a800b095a000401c80630012021c00881af038e45ec0018fe514aa29cc00c8a3300fa02cc25a80968023022c00a8039010e008400887f30066010a008c0090016021c0108023084e004400e8027002200840148015000200e4031807d0f7a0934521402780e600e402f85e900d611a4236808e8047000401c8063007600fc012803680430054008800b095a00e40bb818300410066045801100e90056000806305360024031800b095a000401c8003001e006c004808700c63f0c008800b095a000401c81f315e228cc00e84b5097a1fcc3fb87b70fda157c3bc4011801612b4000803900c6002402580030022015c51984bd1d8229b2008c0390002002c25680630012012c0018a55001e00e40088001001612b403180090006021c03990fd003a086c3f94011800200e4025800b095a018c0048003010e10d40bb8a331fca31b402b800f0b4a2954539821b002202c4013400b800200e40318087001601a400780150032008c02587df21fa291c03f80410087086c52a4041800200e40258063044607cc02940238002018c14d8087002a006403180010fbe00e40c1822e8033000401c8060802b002c00c804300b20054780804123da008a020c063001201a40008087142e08ec08a8065041a2a1c8ae8a210786013402340238036000401c80630012012c07d8695008a008c0238935012a0b4c51a8115142500560058019008601640368041002a058402d4015802a288202dc01b001e018c004804100d2000401c808721fa03ec34a80450a4e0054534806707ce016a036c01b0082003c000803900c6021c7f1848b091e1cd42d281c700da03ec293924514aa291c0e48a3a80db00040438a25143a0174058809280b3003c11040538d2a008a026c01b0002018c49e893500a60252021c01501be0004031829b00e9010601c80630151008611d80650a51006600583ff0012008437b867300310076000803900c6021c0268a47013e1f146ca8a43003a293a014c0010072018c0438a1b005200cc0db87bd01661eec512821b1a822872019c0010072018c3fb828f0f6d00a6000803900c6021c510804d013e450c3f94019803600e400780690002018c043829b2482006451090fd148e01343f987f70f6e1fb42af800d8086431c1cb800c8033000401c806324820a6c1ff800901be2a4c5148019017a380c0144019891e0104019400b800200e40318009010e0164007829b00164904037806d1b4200f45108a11015a101400c8a6b061a29a2005c00100c60a6c004800b01be01d4023842b150501d601e81f680170004031829b001200e4005842b1506288401e8aa50045002e0008063053600e40058047144101be0008063053600240078039010e4904538806d080610045108a6b154a02ea036c001010101ae00d803900c602c401286210f6a3fbc3dd4059800200e4043805900d610ac030c7e700c21faa035c00100c6021c4d388c5004a2462030c063004a1eca02fc063004a1ec2004c00f0012022c53740098002018c004821b0145000e00180aa80b7000c04c4059800622c2028c00314a1012600187c8808f000c48b40458006359a01fc0030f9500ee00187d0806f000c3d74035800622d2013c0031315009605881b7051e3ff431187770b8a1daa011c02305062adc08b8a32804729bc56c8b6e803f000c426401d816201f200bc08700c61cd40e340118006086c4ca400b80c601b2004c28b1281001e034812f0075000e0008063001212b40488061001212b400e8007001212b414d8061000600443eb800f008a) (ReplayFast.packedGroup 0 0x10e0014001800111c20014003800300c6009440e40038012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28571 : (runProg 6 (evenMask 217) (s28571,get4 s28571 0) p28571).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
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
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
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
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h14 h20 h22 h28 h64 h84 h90 h94 h100 h108 h116
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have u3 := (R (R (R (R Z4053 u14 14) u22 22) u78 78) u86 86)
  have u67 := (R (R (R (R Z4054 u14 14) u22 22) u78 78) u86 86)
  have u5 := (R (R (R (R Z4055 u14 14) u22 22) u78 78) u86 86)
  have u69 := (R (R (R (R Z4056 u14 14) u22 22) u78 78) u86 86)
  have u29 := (R (R (R (R (R Z4923 u14 14) u22 22) u78 78) u86 86) u93 93)
  have u32 := (R (R (R (R (R Z4924 u14 14) u22 22) u78 78) u86 86) u96 96)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s28571 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z4926 u14 14) u22 22) u78 78) u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1161 71),Z6589,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2194,(R Z7772 u108 108),Z2194,Z2194⟩,(R u121 Z3057 121)⟩,⟨⟨(R u7 Z335 7),(R (R Z5053 u14 14) u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u29 Z1461 29),Z6890,(R u29 Z1461 29),(R u29 Z1461 29)⟩,Z2427,Z3443⟩,⟨⟨(R Z544 u67 67),Z5458,(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R (R Z1790 u3 3) u36 36),(R Z7211 u108 108),(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,Z2613,Z3735⟩,⟨⟨(R Z806 u78 78),Z5772,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u7 Z1997 7),(R Z7497 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2852,(R (R Z4736 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4961 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),Z6755,(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨(R Z2239 u108 108),(R Z7829 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u71 Z367 71),(R (R Z5262 u22 22) u86 86),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1604 u96 96),(R Z6994 u28 28),(R Z1604 u96 96),(R Z1604 u96 96)⟩,Z2448,Z3519⟩,⟨⟨Z577,Z5479,Z577,Z577⟩,⟨Z1871,(R (R Z7253 u28 28) u108 108),Z1871,Z1871⟩,Z2652,Z3782⟩,⟨⟨(R u65 Z854 65),Z5797,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2056 u36 36),(R Z7590 u28 28),(R Z2056 u36 36),(R Z2056 u36 36)⟩,Z2874,(R (R Z4778 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5014 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R Z6802 u108 108),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,(R Z2267 u36 36),Z3333⟩,⟨⟨(R u65 Z428 65),(R (R Z5278 u22 22) u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1694 65),Z7084,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2477 u64 64),Z3617⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z5507,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨(R Z1920 u69 69),(R Z7354 u28 28),(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z2720,Z3829⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5821,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z2080,(R Z7694 u28 28),Z2080,Z2080⟩,(R u57 Z2940 57),Z4852⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u78 78) u86 86),(R (R Z5036 u14 14) u78 78),(R (R (R Z297 u69 69) u78 78) u86 86),(R (R (R Z297 u69 69) u78 78) u86 86)⟩,⟨Z1379,(R Z6843 u28 28),Z1379,Z1379⟩,(R u62 Z2356 62),Z3385⟩,⟨⟨Z503,(R (R Z5297 u22 22) u86 86),Z503,Z503⟩,⟨(R u100 Z1740 100),Z7164,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u121 Z2544 121),Z3670⟩,⟨⟨(R u71 Z736 71),Z5740,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1963,(R Z7444 u28 28),Z1963,Z1963⟩,(R u62 Z2786 62),Z3868⟩,⟨⟨(R (R Z1072 u69 69) u86 86),Z5855,(R (R Z1072 u69 69) u86 86),(R (R Z1072 u69 69) u86 86)⟩,⟨Z2138,(R Z7740 u28 28),Z2138,Z2138⟩,(R u57 Z3019 57),Z4881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R Z4930 u14 14) u22 22) u78 78) u86 86),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1169 71),Z6734,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2207,Z7779,Z2207,Z2207⟩,Z3069⟩,⟨⟨(R u7 Z339 7),(R (R Z5211 u22 22) u86 86),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u32 (R u29 Z1554 29) 32),Z6894,(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,Z2431,Z3470⟩,⟨⟨Z548,Z5462,Z548,Z548⟩,⟨(R Z1817 u67 67),Z7233,(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R Z2635 u52 52),Z3754⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z5778,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u71 Z2013 71),(R Z7518 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2856,(R (R Z4743 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5002 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1235,Z6770,Z1235,Z1235⟩,Z2245,Z3254⟩,⟨⟨Z386,(R (R Z5266 u22 22) u86 86),Z386,Z386⟩,⟨(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R Z7005 u108 108),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64)⟩,Z2452,Z3525⟩,⟨⟨Z584,Z5491,Z584,Z584⟩,⟨(R Z1893 u5 5),Z7260,(R Z1893 u5 5),(R Z1893 u5 5)⟩,Z2658,Z3789⟩,⟨⟨(R u90 Z899 90),Z5802,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u100 Z2061 100),(R Z7594 u28 28),(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z2878,(R (R Z4782 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u20 Z153 20),(R (R Z5018 u14 14) u78 78),(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R (R u90 Z1338 90) u122 122),Z6811,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,(R Z2316 u61 61),Z3341⟩,⟨⟨Z440,(R (R Z5282 u22 22) u86 86),Z440,Z440⟩,⟨(R u65 Z1701 65),(R Z7103 u108 108),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R Z2503 u108 108) u110 110) u128 128),Z3633⟩,⟨⟨Z705,Z5711,Z705,Z705⟩,⟨Z1925,Z7400,Z1925,Z1925⟩,(R Z2741 u61 61),Z3833⟩,⟨⟨(R u20 Z971 20),Z5830,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u57 Z2095 57),Z7702,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R u57 Z2948 57) u61 61),Z4862⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5040 u14 14) u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1387,Z6848,Z1387,Z1387⟩,Z2401,Z3412⟩,⟨⟨(R Z518 u3 3),(R (R Z5301 u22 22) u86 86),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R u100 Z1749 100),Z7183,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u121 Z2551 121),Z3691⟩,⟨⟨(R u71 Z745 71),Z5745,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z7450 u28 28),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z2827,Z3876⟩,⟨⟨Z1129,Z5860,Z1129,Z1129⟩,⟨Z2154,(R (R Z7744 u28 28) u108 108),Z2154,Z2154⟩,(R u57 Z3029 57),Z4887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z4934 u14 14) u22 22) u78 78) u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1175 71),Z6739,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2230,(R Z7791 u108 108),Z2230,Z2230⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u7 Z343 7),(R (R Z5217 u22 22) u86 86),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u29 Z1566 29),Z6898,(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2435,Z3498⟩,⟨⟨Z555,Z5468,Z555,Z555⟩,⟨(R u116 (R u100 Z1850 100) 116),Z7241,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,(R u116 Z2643 116),Z3760⟩,⟨⟨(R u1 Z823 1),Z5784,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2021 71),(R Z7535 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2863,(R (R Z4748 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5006 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z6783 u28 28),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,Z2252,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u1 Z398 1),(R (R Z5270 u22 22) u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1659,Z7044,Z1659,Z1659⟩,Z2458,Z3577⟩,⟨⟨(R Z594 u108 108),Z5496,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1899,Z7284,Z1899,Z1899⟩,(R u116 (R u100 Z2695 100) 116),Z3806⟩,⟨⟨(R u20 Z919 20),Z5809,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u100 Z2069 100),Z7635,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R (R Z2900 u52 52) u64 64),Z4804⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R (R Z5022 u14 14) u78 78),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R Z1364 u28 28),(R Z6819 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2336,Z3355⟩,⟨⟨Z470,(R (R Z5289 u22 22) u86 86),Z470,Z470⟩,⟨Z1712,(R Z7132 u28 28),Z1712,Z1712⟩,Z2507,Z3644⟩,⟨⟨(R u7 Z714 7),Z5722,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1937,Z7415,Z1937,Z1937⟩,(R (R Z2766 u118 118) u125 125),Z3858⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z5842,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u121 Z2119 121),Z7717,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2961 121),Z4867⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5045 u14 14) u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1391,Z6853,Z1391,Z1391⟩,Z2408,Z3420⟩,⟨⟨Z529,(R (R Z5305 u22 22) u86 86),Z529,Z529⟩,⟨(R u100 Z1753 100),Z7193,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R Z2581 u52 52),Z3710⟩,⟨⟨(R u71 Z751 71),Z5758,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1984 7),Z7458,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2836,Z3880⟩,⟨⟨(R u7 Z1139 7),Z5868,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2161,(R Z7754 u28 28),Z2161,Z2161⟩,(R u57 Z3033 57),Z4893⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4956 u14 14) u78 78),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u32 (R u20 Z1199 20) 32),Z6750,(R u32 (R u20 Z1199 20) 32),(R u32 (R u20 Z1199 20) 32)⟩,⟨Z2235,Z7811,Z2235,Z2235⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z363 71),(R (R Z5258 u22 22) u86 86),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z6961 u28 28),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,Z2441,Z3508⟩,⟨⟨Z564,Z5474,Z564,Z564⟩,⟨(R u100 Z1857 100),(R Z7248 u28 28),(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u116 Z2647 116),Z3775⟩,⟨⟨(R u65 Z847 65),Z5790,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2044,Z7582,Z2044,Z2044⟩,Z2868,(R (R Z4773 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5010 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u90 Z1316 90),(R Z6796 u28 28),(R u90 Z1316 90),(R u90 Z1316 90)⟩,Z2261,Z3319⟩,⟨⟨(R u65 Z421 65),(R (R Z5274 u22 22) u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1674 1),Z7077,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2465,Z3613⟩,⟨⟨(R Z598 u108 108),Z5500,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1909,(R Z7322 u28 28),Z1909,Z1909⟩,(R u116 (R u100 Z2706 100) 116),Z3824⟩,⟨⟨(R Z943 u3 3),Z5815,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u100 Z2073 100),(R Z7690 u28 28),(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R u116 Z2923 116),Z4809⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u14 14) u22 22),(R (R Z5029 u14 14) u78 78),(R (R (R Z271 u5 5) u14 14) u22 22),(R (R (R Z271 u5 5) u14 14) u22 22)⟩,⟨Z1373,Z6833,Z1373,Z1373⟩,(R (R Z2346 u110 110) u125 125),Z3375⟩,⟨⟨(R u90 Z482 90),(R (R Z5293 u22 22) u86 86),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R Z1735 u36 36),(R Z7141 u108 108),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u121 Z2535 121),Z3651⟩,⟨⟨(R u7 Z722 7),Z5731,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1943,Z7436,Z1943,Z1943⟩,(R u62 Z2774 62),Z3862⟩,⟨⟨Z1023,Z5848,Z1023,Z1023⟩,⟨(R u121 Z2126 121),(R Z7735 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u62 (R u57 Z2966 57) 62),Z4873⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5049 u14 14) u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u90 Z1424 90),Z6886,(R u90 Z1424 90),(R u90 Z1424 90)⟩,Z2422,Z3427⟩,⟨⟨Z538,(R (R Z5309 u22 22) u86 86),Z538,Z538⟩,⟨Z1763,(R Z7198 u108 108),Z1763,Z1763⟩,(R u116 Z2590 116),Z3727⟩,⟨⟨(R Z780 u14 14),Z5762,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u7 Z1992 7),(R Z7483 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2848,Z3884⟩,⟨⟨(R u7 Z1146 7),Z6029,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z7762 u28 28),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,(R u121 Z3047 121),Z4899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R Z4927 u14 14) u22 22) u78 78) u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1163 71),Z6713,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2196,Z7773,Z2196,Z2196⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z336 7),(R (R Z5054 u14 14) u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R Z6891 u28 28),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,Z2428,Z3445⟩,⟨⟨(R Z545 u67 67),Z5459,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R Z1791 u3 3),Z7216,(R Z1791 u3 3),(R Z1791 u3 3)⟩,Z2630,Z3738⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z5774,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u71 Z2007 71),(R Z7512 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2853,(R (R Z4740 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4963 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z6760 u108 108),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R Z2240 u108 108),(R Z7845 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z368 71),(R (R Z5263 u22 22) u86 86),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1605 u93 93),(R Z6995 u28 28),(R Z1605 u93 93),(R Z1605 u93 93)⟩,Z2449,Z3521⟩,⟨⟨Z578,Z5480,Z578,Z578⟩,⟨Z1873,(R Z7256 u28 28),Z1873,Z1873⟩,Z2655,Z3783⟩,⟨⟨(R u65 Z856 65),Z5799,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z2057 100),(R Z7591 u28 28),(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z2875,(R (R Z4779 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5015 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z6807,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,(R Z2268 u36 36),Z3335⟩,⟨⟨(R u65 Z430 65),(R (R Z5279 u22 22) u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1695 65),Z7086,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2480 u64 64),Z3619⟩,⟨⟨(R (R (R Z649 u69 69) u78 78) u93 93),Z5508,(R (R (R Z649 u69 69) u78 78) u93 93),(R (R (R Z649 u69 69) u78 78) u93 93)⟩,⟨(R Z1921 u69 69),(R Z7357 u28 28),(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z2726,Z3830⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5822,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z2083,(R Z7696 u28 28),Z2083,Z2083⟩,(R u57 Z2945 57),Z4857⟩⟩,⟨⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),(R (R Z5037 u14 14) u78 78),(R (R (R Z298 u69 69) u78 78) u86 86),(R (R (R Z298 u69 69) u78 78) u86 86)⟩,⟨Z1381,(R (R Z6844 u28 28) u108 108),Z1381,Z1381⟩,(R u62 Z2360 62),Z3386⟩,⟨⟨(R Z514 u3 3),(R (R Z5298 u22 22) u86 86),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R u100 Z1741 100),Z7166,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u121 Z2547 121),Z3677⟩,⟨⟨(R u71 Z739 71),Z5741,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z7446 u28 28),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u62 Z2789 62),Z3873⟩,⟨⟨(R (R (R Z1073 u69 69) u86 86) u93 93),Z5857,(R (R (R Z1073 u69 69) u86 86) u93 93),(R (R (R Z1073 u69 69) u86 86) u93 93)⟩,⟨Z2141,(R Z7741 u28 28),Z2141,Z2141⟩,(R u57 Z3020 57),Z4882⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R (R Z4931 u14 14) u22 22) u78 78) u86 86),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u71 Z1171 71),Z6735,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2212,Z7781,Z2212,Z2212⟩,Z3071⟩,⟨⟨(R u7 Z340 7),(R (R Z5212 u22 22) u86 86),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u32 (R u29 Z1557 29) 32),Z6895,(R u32 (R u29 Z1557 29) 32),(R u32 (R u29 Z1557 29) 32)⟩,Z2432,Z3471⟩,⟨⟨Z550,Z5463,Z550,Z550⟩,⟨(R u100 Z1845 100),(R Z7238 u28 28),(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R Z2637 u52 52),Z3756⟩,⟨⟨Z811,Z5780,Z811,Z811⟩,⟨(R u71 Z2016 71),(R Z7522 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2859,(R (R Z4745 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5003 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z6779,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,Z2246,Z3255⟩,⟨⟨Z387,(R (R Z5267 u22 22) u86 86),Z387,Z387⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z7038,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,Z2453,Z3572⟩,⟨⟨Z586,Z5493,Z586,Z586⟩,⟨(R Z1894 u5 5),(R Z7261 u108 108),(R Z1894 u5 5),(R Z1894 u5 5)⟩,Z2659,Z3801⟩,⟨⟨(R u90 Z910 90),Z5804,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u100 Z2062 100),(R Z7596 u28 28),(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z2882,(R (R Z4783 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),(R (R Z5019 u14 14) u78 78),(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,⟨Z1341,Z6812,Z1341,Z1341⟩,(R Z2320 u61 61),Z3351⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R (R Z5283 u22 22) u86 86),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R u65 Z1703 65),Z7119,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2504 u110 110) u128 128),Z3635⟩,⟨⟨(R u7 Z707 7),Z5715,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1928,(R Z7401 u28 28),Z1928,Z1928⟩,Z2757,Z3835⟩,⟨⟨(R u20 Z973 20),Z5837,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u121 Z2112 121),Z7704,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2955 121),Z4863⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z5041 u14 14) u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1388,Z6849,Z1388,Z1388⟩,Z2402,Z3413⟩,⟨⟨(R Z519 u3 3),(R (R Z5302 u22 22) u86 86),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u100 Z1750 100),Z7185,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2556,Z3692⟩,⟨⟨(R u71 Z746 71),Z5754,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7452 u28 28),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z2830,Z3877⟩,⟨⟨(R u7 Z1132 7),Z5861,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2157,(R Z7745 u28 28),Z2157,Z2157⟩,(R u57 Z3030 57),Z4888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z4935 u14 14) u22 22) u78 78) u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1182,Z6740,Z1182,Z1182⟩,⟨Z2232,(R Z7793 u108 108),Z2232,Z2232⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨(R u7 Z344 7),(R (R Z5219 u22 22) u86 86),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1571,Z6900,Z1571,Z1571⟩,Z2437,Z3501⟩,⟨⟨Z557,Z5469,Z557,Z557⟩,⟨(R u100 Z1851 100),Z7243,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u116 Z2644 116),Z3761⟩,⟨⟨(R u65 Z840 65),Z5786,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2022 71),(R Z7568 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2864,(R (R Z4749 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5007 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1276 121),Z6784,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2254,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u1 Z405 1),(R (R Z5271 u22 22) u86 86),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u1 Z1663 1),(R Z7049 u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2459,Z3579⟩,⟨⟨(R Z595 u108 108),Z5497,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1900,(R Z7287 u108 108),Z1900,Z1900⟩,(R u116 (R u100 Z2698 100) 116),Z3818⟩,⟨⟨(R u20 Z922 20),Z5810,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2070,(R Z7647 u28 28),Z2070,Z2070⟩,(R (R Z2904 u52 52) u64 64),Z4806⟩⟩,⟨⟨⟨(R (R (R Z268 u5 5) u14 14) u22 22),(R (R Z5023 u14 14) u78 78),(R (R (R Z268 u5 5) u14 14) u22 22),(R (R (R Z268 u5 5) u14 14) u22 22)⟩,⟨Z1369,(R Z6829 u28 28),Z1369,Z1369⟩,(R (R Z2342 u110 110) u125 125),Z3359⟩,⟨⟨(R u90 Z476 90),(R (R Z5290 u22 22) u86 86),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1729,(R (R Z7133 u28 28) u108 108),Z1729,Z1729⟩,(R u57 Z2509 57),Z3645⟩,⟨⟨(R u7 Z716 7),Z5725,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1939,Z7418,Z1939,Z1939⟩,(R (R Z2767 u118 118) u125 125),Z3859⟩,⟨⟨(R (R u20 Z993 20) u52 52),Z5844,(R (R u20 Z993 20) u52 52),(R (R u20 Z993 20) u52 52)⟩,⟨(R u121 Z2121 121),(R Z7729 u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2962 121),Z4868⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5046 u14 14) u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1392,Z6855,Z1392,Z1392⟩,Z2413,Z3422⟩,⟨⟨Z531,(R (R Z5306 u22 22) u86 86),Z531,Z531⟩,⟨(R u100 Z1754 100),Z7194,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R Z2582 u52 52),Z3713⟩,⟨⟨Z758,Z5759,Z758,Z758⟩,⟨(R u7 Z1986 7),Z7463,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2838,Z3881⟩,⟨⟨(R u7 Z1141 7),Z5869,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2171,(R Z7756 u28 28),Z2171,Z2171⟩,(R u57 Z3034 57),Z4895⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4957 u14 14) u78 78),Z35,Z35⟩,⟨(R u32 (R u20 Z1200 20) 32),Z6751,(R u32 (R u20 Z1200 20) 32),(R u32 (R u20 Z1200 20) 32)⟩,⟨(R Z2236 u108 108),(R Z7812 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩,⟨⟨(R u71 Z364 71),(R (R Z5259 u22 22) u86 86),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1601 u93 93) u96 96),Z6984,(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,Z2443,Z3512⟩,⟨⟨Z573,Z5475,Z573,Z573⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z7249 u28 28),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,(R u116 Z2648 116),Z3776⟩,⟨⟨(R u65 Z849 65),Z5791,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z2052 u36 36),(R Z7584 u108 108),(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z2869,(R (R Z4774 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5011 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z6797,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,(R Z2263 u36 36),Z3321⟩,⟨⟨(R u65 Z422 65),(R (R Z5275 u22 22) u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1675 1),(R Z7078 u108 108),(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2467,Z3614⟩,⟨⟨Z599,Z5501,Z599,Z599⟩,⟨Z1911,Z7344,Z1911,Z1911⟩,(R u116 (R u100 Z2709 100) 116),Z3825⟩,⟨⟨Z954,Z5816,Z954,Z954⟩,⟨(R u100 Z2074 100),(R Z7691 u28 28),(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R (R Z2928 u118 118) u128 128),Z4810⟩⟩,⟨⟨⟨Z286,(R (R Z5030 u14 14) u78 78),Z286,Z286⟩,⟨Z1375,(R Z6835 u108 108),Z1375,Z1375⟩,(R Z2347 u125 125),Z3380⟩,⟨⟨(R u90 Z486 90),(R (R Z5294 u22 22) u86 86),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1736 u36 36),Z7144,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u121 Z2538 121),Z3661⟩,⟨⟨(R u7 Z723 7),Z5733,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1949,Z7437,Z1949,Z1949⟩,(R u62 Z2777 62),Z3863⟩,⟨⟨(R (R Z1046 u5 5) u22 22),Z5850,(R (R Z1046 u5 5) u22 22),(R (R Z1046 u5 5) u22 22)⟩,⟨(R u121 Z2128 121),(R Z7736 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u62 (R u57 Z2970 57) 62),Z4874⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5050 u14 14) u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1430,Z6887,Z1430,Z1430⟩,Z2423,Z3428⟩,⟨⟨(R Z540 u67 67),(R (R Z5310 u22 22) u86 86),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1765,Z7201,Z1765,Z1765⟩,Z2596,Z3729⟩,⟨⟨Z791,Z5766,Z791,Z791⟩,⟨(R u7 Z1993 7),(R Z7491 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2849,Z3885⟩,⟨⟨(R u7 Z1148 7),(R Z6409 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z7763 u28 28) u108 108),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u121 Z3048 121),Z4901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z4928 u14 14) u22 22) u78 78) u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1165 71),Z6731,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2198,Z7775,Z2198,Z2198⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z337 7),(R (R Z5055 u14 14) u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),Z6892,(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,Z2429,Z3446⟩,⟨⟨Z546,Z5460,Z546,Z546⟩,⟨(R u100 Z1793 100),(R Z7217 u28 28),(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2632,Z3750⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z5776,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u71 Z2010 71),Z7515,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2854,(R (R Z4741 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4964 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1233 u84 84) u96 96),Z6763,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,Z2241,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 Z369 71),(R (R Z5264 u22 22) u86 86),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u32 Z1614 32),(R Z6996 u28 28),(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2450,Z3522⟩,⟨⟨Z580,Z5488,Z580,Z580⟩,⟨Z1874,Z7257,Z1874,Z1874⟩,Z2656,Z3784⟩,⟨⟨Z859,Z5800,Z859,Z859⟩,⟨Z2058,(R Z7592 u28 28),Z2058,Z2058⟩,Z2876,(R (R Z4780 u22 22) u86 86)⟩⟩,⟨⟨⟨Z87,(R (R Z5016 u14 14) u78 78),Z87,Z87⟩,⟨(R u90 Z1328 90),(R Z6808 u28 28),(R u90 Z1328 90),(R u90 Z1328 90)⟩,Z2295,Z3337⟩,⟨⟨(R u65 Z431 65),(R (R Z5280 u22 22) u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1698 65),Z7096,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2489,Z3620⟩,⟨⟨(R (R (R Z650 u69 69) u78 78) u93 93),Z5709,(R (R (R Z650 u69 69) u78 78) u93 93),(R (R (R Z650 u69 69) u78 78) u93 93)⟩,⟨(R Z1923 u69 69),Z7367,(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z2735,Z3831⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5825,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u57 Z2086 57),Z7697,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2946 57),Z4859⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5038 u14 14) u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1384,(R Z6845 u28 28),Z1384,Z1384⟩,(R u62 Z2362 62),Z3388⟩,⟨⟨(R Z515 u3 3),(R (R Z5299 u22 22) u86 86),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1743,(R Z7169 u108 108),Z1743,Z1743⟩,(R u121 Z2548 121),Z3689⟩,⟨⟨(R u71 Z740 71),Z5742,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1973 u118 118),(R Z7448 u28 28),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2825,Z3874⟩,⟨⟨(R (R (R Z1074 u69 69) u86 86) u93 93),Z5858,(R (R (R Z1074 u69 69) u86 86) u93 93),(R (R (R Z1074 u69 69) u86 86) u93 93)⟩,⟨Z2149,(R Z7742 u28 28),Z2149,Z2149⟩,(R u57 Z3021 57),Z4883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z4932 u14 14) u22 22) u78 78) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1172 71),Z6737,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2226,(R Z7787 u108 108),Z2226,Z2226⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R u7 Z341 7),(R (R Z5215 u22 22) u86 86),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u32 Z1558 32),Z6896,(R u32 Z1558 32),(R u32 Z1558 32)⟩,Z2433,Z3472⟩,⟨⟨Z551,Z5464,Z551,Z551⟩,⟨(R u116 (R u100 Z1847 100) 116),Z7239,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,(R u116 Z2640 116),Z3757⟩,⟨⟨(R u1 Z814 1),Z5781,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2018 71),(R Z7526 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2860,(R (R Z4746 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5004 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z6780,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,Z2248,Z3257⟩,⟨⟨(R u1 Z389 1),(R (R Z5268 u22 22) u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),Z7040,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,Z2454,Z3574⟩,⟨⟨Z589,Z5494,Z589,Z589⟩,⟨(R Z1897 u5 5),Z7262,(R Z1897 u5 5),(R Z1897 u5 5)⟩,Z2665,Z3803⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z5805,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u100 Z2067 100),Z7602,(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z2888,Z4802⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z5020 u14 14) u78 78),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1358,(R Z6814 u108 108),Z1358,Z1358⟩,Z2332,Z3352⟩,⟨⟨(R Z462 u14 14),(R (R Z5284 u22 22) u86 86),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u65 Z1704 65),(R Z7124 u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2505 u108 108) u128 128),Z3641⟩,⟨⟨(R u7 Z710 7),Z5718,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1931,Z7412,Z1931,Z1931⟩,Z2758,Z3839⟩,⟨⟨(R u20 Z976 20),Z5838,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u121 Z2115 121),Z7707,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2956 121),Z4865⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z5042 u14 14) u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1389,Z6851,Z1389,Z1389⟩,Z2404,Z3415⟩,⟨⟨Z522,(R (R Z5303 u22 22) u86 86),Z522,Z522⟩,⟨(R u100 Z1751 100),Z7191,(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2560,Z3696⟩,⟨⟨(R u71 Z748 71),Z5755,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1977,Z7456,Z1977,Z1977⟩,Z2832,Z3878⟩,⟨⟨(R u7 Z1135 7),Z5864,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2159,(R (R Z7750 u28 28) u108 108),Z2159,Z2159⟩,(R u57 Z3031 57),Z4889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z4936 u14 14) u22 22) u78 78) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 (R u20 Z1187 20) 32),(R Z6744 u108 108),(R u32 (R u20 Z1187 20) 32),(R u32 (R u20 Z1187 20) 32)⟩,⟨Z2233,Z7802,Z2233,Z2233⟩,(R u116 Z3106 116)⟩,⟨⟨(R u71 Z361 71),(R (R Z5220 u22 22) u86 86),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1597,Z6906,Z1597,Z1597⟩,Z2439,Z3503⟩,⟨⟨Z559,Z5471,Z559,Z559⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z7244 u108 108),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,(R u116 Z2645 116),Z3762⟩,⟨⟨(R u65 Z843 65),Z5787,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2023 71),(R Z7578 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2865,(R (R Z4750 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5008 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1277 121),Z6785,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2255,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u65 Z415 65),(R (R Z5272 u22 22) u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u1 Z1666 1),Z7069,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2461,Z3589⟩,⟨⟨(R Z596 u108 108),Z5498,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1903,(R Z7289 u108 108),Z1903,Z1903⟩,(R u116 (R u100 Z2700 100) 116),Z3821⟩,⟨⟨(R u20 Z924 20),Z5812,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z2071,Z7672,Z2071,Z2071⟩,(R u116 Z2910 116),Z4807⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),(R (R Z5027 u14 14) u78 78),(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,⟨Z1370,Z6830,Z1370,Z1370⟩,(R (R Z2344 u110 110) u125 125),Z3372⟩,⟨⟨(R u90 Z480 90),(R (R Z5291 u22 22) u86 86),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R Z1733 u36 36),Z7137,(R Z1733 u36 36),(R Z1733 u36 36)⟩,(R u57 Z2512 57),Z3647⟩,⟨⟨(R u7 Z719 7),Z5726,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1940,(R Z7419 u108 108),Z1940,Z1940⟩,(R (R Z2769 u118 118) u125 125),Z3860⟩,⟨⟨(R (R (R u20 Z994 20) u28 28) u52 52),Z5845,(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R u121 Z2123 121),(R Z7733 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2963 121),Z4869⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5047 u14 14) u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1393,Z6884,Z1393,Z1393⟩,Z2418,Z3424⟩,⟨⟨Z532,(R (R Z5307 u22 22) u86 86),Z532,Z532⟩,⟨Z1755,Z7195,Z1755,Z1755⟩,(R Z2586 u52 52),Z3722⟩,⟨⟨(R u32 Z768 32),Z5760,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u7 Z1987 7),(R Z7464 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2842,Z3882⟩,⟨⟨(R u7 Z1143 7),Z5871,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R Z7759 u28 28) u108 108),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,(R u121 Z3045 121),Z4896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4959 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z1201 20),Z6753,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R Z2237 u108 108),Z7822,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3211⟩,⟨⟨(R u71 Z365 71),(R (R Z5260 u22 22) u86 86),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1602 u93 93) u96 96),(R Z6992 u28 28),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,Z2444,Z3515⟩,⟨⟨Z574,Z5476,Z574,Z574⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z7250 u28 28),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,(R u116 Z2649 116),Z3778⟩,⟨⟨(R u65 Z851 65),Z5794,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z2053 u36 36),(R Z7588 u28 28),(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z2872,(R (R Z4775 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5012 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z6799,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,(R Z2264 u36 36),Z3326⟩,⟨⟨(R u65 Z424 65),(R (R Z5276 u22 22) u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1689 65),Z7079,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2472,Z3615⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z5502,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,⟨Z1914,Z7345,Z1914,Z1914⟩,(R u116 (R Z2714 u84 84) 116),Z3827⟩,⟨⟨Z958,Z5817,Z958,Z958⟩,⟨(R u100 Z2075 100),(R Z7692 u28 28),(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R u57 Z2935 57),Z4812⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u78 78) u86 86),(R (R Z5034 u14 14) u78 78),(R (R (R Z294 u69 69) u78 78) u86 86),(R (R (R Z294 u69 69) u78 78) u86 86)⟩,⟨Z1376,(R Z6839 u28 28),Z1376,Z1376⟩,(R u62 Z2351 62),Z3382⟩,⟨⟨(R Z488 u78 78),(R (R Z5295 u22 22) u86 86),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1738 u36 36),Z7157,(R Z1738 u36 36),(R Z1738 u36 36)⟩,(R u121 Z2541 121),Z3663⟩,⟨⟨(R u7 Z725 7),Z5737,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1954,Z7439,Z1954,Z1954⟩,(R u62 Z2780 62),Z3864⟩,⟨⟨Z1062,Z5852,Z1062,Z1062⟩,⟨Z2131,(R (R Z7737 u28 28) u108 108),Z2131,Z2131⟩,(R u62 (R u57 Z2971 57) 62),Z4875⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5051 u14 14) u78 78),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u90 Z1436 90),Z6888,(R u90 Z1436 90),(R u90 Z1436 90)⟩,Z2425,Z3430⟩,⟨⟨(R Z541 u67 67),(R (R Z5311 u22 22) u86 86),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R (R Z1787 u3 3) u36 36),Z7202,(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,(R u116 Z2602 116),Z3732⟩,⟨⟨Z802,Z5768,Z802,Z802⟩,⟨(R u7 Z1995 7),Z7494,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2850,Z3886⟩,⟨⟨(R u7 Z1149 7),Z6497,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R Z7765 u28 28) u108 108),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,(R u121 Z3055 121),Z4902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R Z4929 u14 14) u22 22) u78 78) u86 86),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1167 71),Z6733,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2200,(R Z7778 u108 108),Z2200,Z2200⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z338 7),(R (R Z5056 u14 14) u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1553,Z6893,Z1553,Z1553⟩,Z2430,Z3449⟩,⟨⟨Z547,Z5461,Z547,Z547⟩,⟨(R u100 Z1799 100),(R Z7223 u108 108),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R Z2634 u52 52),Z3753⟩,⟨⟨(R Z809 u96 96),Z5777,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u71 Z2012 71),Z7516,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2855,(R (R Z4742 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4965 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R Z6769 u28 28),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,Z2243,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u71 Z370 71),(R (R Z5265 u22 22) u86 86),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R (R Z6997 u28 28) u108 108),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64)⟩,Z2451,Z3524⟩,⟨⟨Z583,Z5489,Z583,Z583⟩,⟨Z1879,Z7258,Z1879,Z1879⟩,Z2657,Z3787⟩,⟨⟨Z864,Z5801,Z864,Z864⟩,⟨Z2059,(R (R Z7593 u28 28) u108 108),Z2059,Z2059⟩,Z2877,(R (R Z4781 u22 22) u86 86)⟩⟩,⟨⟨⟨Z141,(R (R Z5017 u14 14) u78 78),Z141,Z141⟩,⟨(R u94 (R u90 Z1331 90) 94),Z6809,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,Z2310,Z3339⟩,⟨⟨Z436,(R (R Z5281 u22 22) u86 86),Z436,Z436⟩,⟨(R u65 Z1700 65),(R Z7097 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R Z2501 u108 108) u110 110) u128 128),Z3632⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z5710,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨Z1924,Z7398,Z1924,Z1924⟩,(R Z2740 u61 61),Z3832⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5827,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u57 Z2089 57),Z7699,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2947 57),Z4861⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5039 u14 14) u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1386,(R Z6847 u28 28),Z1386,Z1386⟩,(R u62 Z2365 62),Z3390⟩,⟨⟨(R Z517 u3 3),(R (R Z5300 u22 22) u86 86),(R Z517 u3 3),(R Z517 u3 3)⟩,⟨Z1746,Z7179,Z1746,Z1746⟩,(R u121 Z2550 121),Z3690⟩,⟨⟨(R u71 Z742 71),Z5744,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z7449 u28 28) u108 108),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z2826,Z3875⟩,⟨⟨(R (R Z1075 u69 69) u93 93),Z5859,(R (R Z1075 u69 69) u93 93),(R (R Z1075 u69 69) u93 93)⟩,⟨Z2151,(R Z7743 u28 28),Z2151,Z2151⟩,(R u57 Z3022 57),Z4884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z4933 u14 14) u22 22) u78 78) u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1174 71),(R Z6738 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2228,Z7788,Z2228,Z2228⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u7 Z342 7),(R (R Z5216 u22 22) u86 86),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u32 Z1560 32),(R Z6897 u108 108),(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2434,Z3475⟩,⟨⟨Z553,Z5466,Z553,Z553⟩,⟨(R u100 Z1848 100),Z7240,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u116 Z2642 116),Z3758⟩,⟨⟨(R u1 Z817 1),Z5782,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2019 71),(R (R Z7527 u28 28) u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2862,(R (R Z4747 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5005 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z6782,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,Z2249,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u1 Z392 1),(R (R Z5269 u22 22) u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R Z7043 u28 28),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64)⟩,Z2455,Z3575⟩,⟨⟨Z593,Z5495,Z593,Z593⟩,⟨Z1898,Z7264,Z1898,Z1898⟩,(R u116 Z2693 116),Z3805⟩,⟨⟨Z917,Z5806,Z917,Z917⟩,⟨(R u100 Z2068 100),(R Z7633 u28 28),(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R (R Z2899 u52 52) u64 64),Z4803⟩⟩,⟨⟨⟨(R u100 Z185 100),(R (R Z5021 u14 14) u78 78),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z1363 u28 28),Z6817,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2334,Z3353⟩,⟨⟨(R u90 Z469 90),(R (R Z5288 u22 22) u86 86),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z1706,(R Z7128 u28 28),Z1706,Z1706⟩,(R (R (R Z2506 u108 108) u110 110) u128 128),Z3642⟩,⟨⟨(R u7 Z713 7),Z5719,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1935,(R Z7413 u28 28),Z1935,Z1935⟩,Z2761,Z3854⟩,⟨⟨(R u20 Z982 20),Z5841,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u121 Z2117 121),Z7711,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2957 121),Z4866⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5044 u14 14) u78 78),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1390,(R Z6852 u108 108),Z1390,Z1390⟩,Z2407,Z3417⟩,⟨⟨Z525,(R (R Z5304 u22 22) u86 86),Z525,Z525⟩,⟨(R u100 Z1752 100),(R Z7192 u28 28),(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2579,Z3708⟩,⟨⟨(R u71 Z749 71),Z5756,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1981 7),(R Z7457 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2834,Z3879⟩,⟨⟨(R u7 Z1137 7),Z5866,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2160,(R Z7751 u28 28),Z2160,Z2160⟩,(R u57 Z3032 57),Z4891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4955 u14 14) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u32 Z1191 32),Z6749,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2234,Z7809,Z2234,Z2234⟩,(R (R (R Z3120 u108 108) u122 122) u128 128)⟩,⟨⟨(R u71 Z362 71),(R (R Z5221 u22 22) u86 86),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1598,Z6935,Z1598,Z1598⟩,Z2440,Z3505⟩,⟨⟨Z561,Z5472,Z561,Z561⟩,⟨(R u116 (R u100 Z1856 100) 116),Z7245,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,(R u116 Z2646 116),Z3763⟩,⟨⟨(R u65 Z845 65),Z5788,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2030,Z7581,Z2030,Z2030⟩,Z2866,(R (R Z4769 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5009 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z6789 u108 108),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,Z2258,(R Z3263 u125 125)⟩,⟨⟨(R u65 Z418 65),(R (R Z5273 u22 22) u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u1 Z1672 1),Z7073,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2463,Z3591⟩,⟨⟨(R Z597 u108 108),Z5499,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1905,Z7291,Z1905,Z1905⟩,(R u116 (R u100 Z2704 100) 116),Z3823⟩,⟨⟨(R u20 Z926 20),Z5814,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2072,(R Z7688 u28 28),Z2072,Z2072⟩,(R u116 Z2911 116),Z4808⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),(R (R Z5028 u14 14) u78 78),(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,⟨Z1372,Z6832,Z1372,Z1372⟩,(R (R Z2345 u110 110) u125 125),Z3373⟩,⟨⟨Z481,(R (R Z5292 u22 22) u86 86),Z481,Z481⟩,⟨(R Z1734 u36 36),Z7140,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u57 Z2518 57),Z3649⟩,⟨⟨(R u7 Z720 7),Z5727,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1942,(R Z7434 u28 28),Z1942,Z1942⟩,(R (R Z2770 u118 118) u125 125),Z3861⟩,⟨⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z5846,(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u121 Z2125 121),(R Z7734 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4872⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5048 u14 14) u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 Z1423 90),Z6885,(R u90 Z1423 90),(R u90 Z1423 90)⟩,Z2420,Z3425⟩,⟨⟨Z535,(R (R Z5308 u22 22) u86 86),Z535,Z535⟩,⟨Z1758,Z7197,Z1758,Z1758⟩,(R u116 Z2589 116),Z3725⟩,⟨⟨(R u32 Z777 32),Z5761,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u7 Z1990 7),Z7465,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2843,Z3883⟩,⟨⟨(R u7 Z1145 7),Z5872,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z7760 u28 28),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,(R u121 Z3046 121),Z4897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4960 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R Z6754 u28 28),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨(R Z2238 u108 108),Z7826,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3231⟩,⟨⟨(R u71 Z366 71),(R (R Z5261 u22 22) u86 86),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1603 u93 93) u96 96),(R Z6993 u28 28),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,Z2446,Z3517⟩,⟨⟨Z575,Z5477,Z575,Z575⟩,⟨(R (R u100 Z1866 100) u108 108),(R Z7252 u28 28),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,Z2651,Z3780⟩,⟨⟨(R u65 Z853 65),Z5796,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z2055 u36 36),(R Z7589 u28 28),(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z2873,(R (R Z4777 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5013 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u90 Z1322 90),Z6800,(R u90 Z1322 90),(R u90 Z1322 90)⟩,(R Z2266 u36 36),Z3328⟩,⟨⟨(R u65 Z427 65),(R (R Z5277 u22 22) u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1692 65),Z7082,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2475 u64 64),Z3616⟩,⟨⟨(R (R (R Z646 u69 69) u78 78) u93 93),Z5504,(R (R (R Z646 u69 69) u78 78) u93 93),(R (R (R Z646 u69 69) u78 78) u93 93)⟩,⟨(R Z1919 u69 69),(R Z7353 u28 28),(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z2719,Z3828⟩,⟨⟨Z961,Z5818,Z961,Z961⟩,⟨Z2076,(R (R Z7693 u28 28) u108 108),Z2076,Z2076⟩,(R u57 Z2939 57),Z4850⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),(R (R Z5035 u14 14) u78 78),(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨Z1377,(R Z6842 u28 28),Z1377,Z1377⟩,(R u62 Z2354 62),Z3384⟩,⟨⟨Z493,(R (R Z5296 u22 22) u86 86),Z493,Z493⟩,⟨(R u100 Z1739 100),Z7158,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u121 Z2542 121),Z3665⟩,⟨⟨(R u71 Z733 71),Z5738,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1957,(R Z7440 u108 108),Z1957,Z1957⟩,(R u62 Z2783 62),Z3866⟩,⟨⟨(R (R (R Z1070 u69 69) u86 86) u93 93),Z5854,(R (R (R Z1070 u69 69) u86 86) u93 93),(R (R (R Z1070 u69 69) u86 86) u93 93)⟩,⟨Z2136,(R Z7738 u28 28),Z2136,Z2136⟩,Z3018,Z4876⟩⟩,⟨⟨⟨Z334,(R (R Z5052 u14 14) u78 78),Z334,Z334⟩,⟨(R (R Z1445 u84 84) u96 96),Z6889,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,Z2426,Z3441⟩,⟨⟨(R Z543 u67 67),(R (R Z5312 u22 22) u86 86),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R (R Z1788 u3 3) u36 36),Z7204,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,(R (R Z2611 u118 118) u122 122),Z3733⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z5771,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u7 Z1996 7),Z7495,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2851,(R (R (R (R Z4734 u14 14) u22 22) u78 78) u86 86)⟩,⟨⟨(R u71 Z1158 71),Z6513,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2189,(R Z7767 u28 28),Z2189,Z2189⟩,(R u121 Z3056 121),(R (R (R (R Z4922 u14 14) u22 22) u78 78) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28571 ok28571)
