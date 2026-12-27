import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s38730 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457325) (lf 675621313334919188) (lf 57349)) (node (lf 2885984291) (lf 1053958868151468043) (lf 2885984291) (lf 2885984291)) (node (lf 1613893) (lf 7896044232040197341236) (lf 1613893) (lf 1613893)) (node (lf 6913024067) (lf 1103475376589717516) (lf 6913024067) (lf 6913024067))) (node (node (lf 1188989885118226438) (lf 3408215) (lf 7305739397988488773654) (lf 1188989885118226438)) (node (lf 1351104630041640972) (lf 8855256896282189807644) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 99739700883462732043010058) (lf 9150503894947532996662) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500738633) (lf 134701315129382) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3288604689) (lf 864776894657298443) (lf 792723699739787300) (lf 3288604689)) (node (lf 12550824083) (lf 102266795671606) (lf 12550824083) (lf 12550824083)) (node (lf 14295916739) (lf 8634031095177303195712) (lf 14295916739) (lf 14295916739)) (node (lf 811091) (lf 693629111553441800) (lf 811091) (lf 811091))) (node (node (lf 14563844233) (lf 954862082686615563) (lf 8560172056890246201400) (lf 14563844233)) (node (lf 34638576050203) (lf 128658296356966) (lf 34638576050203) (lf 34638576050203)) (node (lf 1777879) (lf 9150611993433217990732) (lf 1777879) (lf 1777879)) (node (lf 3285391) (lf 8559955859918876213260) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204357) (lf 3227961) (lf 909808493555613716) (lf 1204357)) (node (lf 10773132750418740527108) (lf 1080983766396960858) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111747289221) (lf 981883680853655604) (lf 117111747289221) (lf 117111747289221)) (node (lf 55531981545509) (lf 1103489670777962516) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 81000834017446539126980612) (lf 3318163) (lf 891797393312579610) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 8855301932278463594524) (lf 3288719403) (lf 3288719403)) (node (lf 42336231399437) (lf 864793387868880954) (lf 42336231399437) (lf 42336231399437)) (node (lf 199018785882154) (lf 134702523088952) (lf 199018785882154) (lf 199018785882154))) (node (node (lf 10403111059) (lf 12080021515) (lf 6789167522324991524902) (lf 10403111059)) (node (lf 31339772796967) (lf 136351925076026) (lf 31339772796967) (lf 31339772796967)) (node (lf 117112149942421) (lf 9150611986836148224064) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007269) (lf 6789149491433807593480) (lf 2007269) (lf 2007269))) (node (node (lf 102814874558611) (lf 1116992772206690358) (lf 891817185193279550) (lf 102814874558611)) (node (lf 34638576148527) (lf 7822239236948668891180) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245066955) (lf 8855491114249139077204) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293453) (lf 7453178237092054122508) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483101701) (lf 3178821) (lf 7453367392674450538516) (lf 2483101701)) (node (lf 10846928735012479320070) (lf 94568469331996) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217821735768226848774) (lf 9150548929844295155764) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9003074083391570215076) (lf 1103509462121775126) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 385041) (lf 3457387) (lf 828746999200677914) (lf 385041)) (node (lf 1450033) (lf 8855419025868775440412) (lf 1450033) (lf 1450033)) (node (lf 1062970472097464460) (lf 9150503897146556252218) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175177901) (lf 5460866824533992112136) (lf 16175177901) (lf 16175177901))) (node (node (lf 10537312389) (lf 14227767307) (lf 891803991053746214) (lf 10537312389)) (node (lf 135802102669479) (lf 15435874376) (lf 135802102669479) (lf 135802102669479)) (node (lf 65427317907479) (lf 1035944469373550664) (lf 65427317907479) (lf 65427317907479)) (node (lf 2023607) (lf 855758701360300040) (lf 2023607) (lf 2023607))) (node (node (lf 86322065875085) (lf 981890281211904064) (lf 8560289157077627813956) (lf 86322065875085)) (node (lf 12819325103) (lf 981879282807144492) (lf 12819325103) (lf 12819325103)) (node (lf 14832804045) (lf 9150639022727563657306) (lf 14832804045) (lf 14832804045)) (node (lf 3293463) (lf 8191093036038052151308) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221666949) (lf 3457357) (lf 693636808134836246) (lf 13221666949)) (node (lf 102815948431523) (lf 8855211860285916020764) (lf 102815948431523) (lf 102815948431523)) (node (lf 57729259986953) (lf 7822284278442500816950) (lf 57729259986953) (lf 57729259986953)) (node (lf 15504007335) (lf 134704670638112) (lf 15504007335) (lf 15504007335))) (node (node (lf 1695883) (lf 3506553) (lf 101160438923296) (lf 1695883)) (node (lf 1080961229026328720) (lf 128654404042796) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 62127843418185) (lf 1035933474257174592) (lf 62127843418185) (lf 62127843418185)) (node (lf 1892559) (lf 7231790284410349322248) (lf 1892559) (lf 1892559))) (node (node (lf 84023517546408279781031942) (lf 864785695783780396) (lf 7969822198936891752496) (lf 84023517546408279781031942)) (node (lf 66524816023607) (lf 136353669906516) (lf 66524816023607) (lf 66524816023607)) (node (lf 8191327264458147414166) (lf 1080989262411497544) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007261) (lf 8560262102494514708488) (lf 2007261) (lf 2007261))) (node (node (lf 6375858207) (lf 128652189450312) (lf 6375858207) (lf 6375858207)) (node (lf 12953518256) (lf 8855491092258906521644) (lf 12953518256) (lf 12953518256)) (node (lf 14967070935) (lf 1103473177297993736) (lf 14967070935) (lf 14967070935)) (node (lf 3293473) (lf 8560117989505461846028) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 548869) (lf 3211569) (lf 7010456383720266088468) (lf 548869)) (node (lf 11476967587) (lf 1117009265149542484) (lf 11476967587) (lf 11476967587)) (node (lf 55530505150531) (lf 7527136372163099492404) (lf 55530505150531) (lf 55530505150531)) (node (lf 15772459235) (lf 1103490769752735756) (lf 15772459235) (lf 15772459235))) (node (node (lf 106507) (lf 3211609) (lf 8560172038198548529174) (lf 106507)) (node (lf 95119232770189) (lf 7527109337371195686940) (lf 95119232770189) (lf 95119232770189)) (node (lf 120410416455883) (lf 9150539923744552026166) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905372803303) (lf 1103490771766001706) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11879456909) (lf 963856087935844363) (lf 7305766427282834440228) (lf 11879456909)) (node (lf 1387139475112869924) (lf 117659958689846) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14430134419) (lf 8412679173491640680512) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 7305604282303086018568) (lf 2023669) (lf 2023669))) (node (node (lf 118757323341960) (lf 1026919677798285323) (lf 8560181064089500958776) (lf 118757323341960)) (node (lf 105015911276715) (lf 136355146301546) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711885013) (lf 9150639015030982262860) (lf 16711885013) (lf 16711885013)) (node (lf 3449251) (lf 7231799293808627335180) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335431) (lf 3391803) (lf 738671708118220820) (lf 1335431)) (node (lf 125906229436579) (lf 1053967664244621323) (lf 125906229436579) (lf 125906229436579)) (node (lf 954875284410613892) (lf 1116991671688036404) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13134550210374361710628) (lf 1103509461987557396) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 112710479126669) (lf 3391845) (lf 6125057707475405668378) (lf 112710479126669)) (node (lf 4228243499) (lf 981870486714122268) (lf 4228243499) (lf 4228243499)) (node (lf 1495237412451287052) (lf 8855301948771138011194) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906726059) (lf 1103490773108179006) (lf 15906726059) (lf 15906726059))) (node (node (lf 14161240211) (lf 12214951990) (lf 7010591501604692099110) (lf 14161240211)) (node (lf 34638307680295) (lf 117660629778496) (lf 34638307680295) (lf 34638307680295)) (node (lf 9003002018649834406084) (lf 9150639008433912496192) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121147495) (lf 8191102041038283653128) (lf 8121147495) (lf 8121147495))) (node (node (lf 6862900449933387776138) (lf 954865381221548043) (lf 7453376426261984362564) (lf 6862900449933387776138)) (node (lf 11732417495893667069982) (lf 837764093523214380) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 999920078253867210) (lf 8855419057754612645974) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244303) (lf 747674506507845644) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630618117) (lf 3162439) (lf 7453376399873705295892) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 10469572636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575395639430) (lf 8855464075059188760628) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13208400238713586335814) (lf 1103483074110750746) (lf 13208400238713586335814) (lf 13208400238713586335814))) (node (node (lf 647179) (lf 3482023) (lf 8560172040397571784730) (lf 647179)) (node (lf 11216124826914795126800) (lf 9150620974244193681436) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5436465227) (lf 9150548933142830039098) (lf 5436465227) (lf 5436465227)) (node (lf 8855504637150434525356) (lf 6124949611188743929864) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14295408773) (lf 15301959780) (lf 1044926379995037734) (lf 14295408773)) (node (lf 105015642742935) (lf 116561923440716) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511405016791359471638) (lf 981902372551442504) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2039929) (lf 7969876220142187741192) (lf 2039929) (lf 2039929))) (node (node (lf 120956816408716) (lf 1053947875249963072) (lf 999907975236288582) (lf 120956816408716)) (node (lf 7084410014100092207262) (lf 7896161321232462676012) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 12913148743045081579550) (lf 9150639028225121796196) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3244315) (lf 6789167508031340363788) (lf 3244315) (lf 3244315)))) (node (node (node (lf 188423) (lf 3211601) (lf 855766396733489174) (lf 188423)) (node (lf 6862972516324592599178) (lf 7084360458003596869660) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57730333745221) (lf 8486367065097252634678) (lf 57730333745221) (lf 57730333745221)) (node (lf 15503777959) (lf 1103486373316771876) (lf 15503777959) (lf 15503777959))) (node (node (lf 1433759) (lf 3416479) (lf 972881979022753824) (lf 1433759)) (node (lf 3691421747) (lf 102266661453876) (lf 3691421747) (lf 3691421747)) (node (lf 12396716465226540220432) (lf 7822338327135587500096) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7584161873) (lf 8191020976244990836744) (lf 7584161873) (lf 7584161873))) (node (node (lf 14429905047) (lf 1053936877918584843) (lf 7305793455477668479024) (lf 14429905047)) (node (lf 106115288719541) (lf 128657222615126) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798001593970114710) (lf 1117019159478976584) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023615) (lf 6051198665889813790732) (lf 2023615) (lf 2023615))) (node (node (lf 12819095703) (lf 136347495497739) (lf 12819095703) (lf 12819095703)) (node (lf 5033746499) (lf 7084369478396991160372) (lf 5033746499) (lf 5033746499)) (node (lf 14967038159) (lf 1103486371437723656) (lf 14967038159) (lf 14967038159)) (node (lf 3309861) (lf 7969876222341210996748) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 286731) (lf 3326257) (lf 693635711844433940) (lf 286731)) (node (lf 12013854883) (lf 1053959969877868630) (lf 12013854883) (lf 12013854883)) (node (lf 55531042086981) (lf 8412580087702768582708) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007363) (lf 1103509461450686476) (lf 15504007363) (lf 15504007363))) (node (node (lf 1155211) (lf 3391835) (lf 8560181045397803286550) (lf 1155211)) (node (lf 130304007577741) (lf 864776895194464284) (lf 130304007577741) (lf 130304007577741)) (node (lf 8043708269824413548682) (lf 8855419040162426601526) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131957033582820) (lf 1103483075587145776) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1543675923) (lf 1080949679992307723) (lf 7969876235535350530084) (lf 1543675923)) (node (lf 101716973740197) (lf 128655075131446) (lf 101716973740197) (lf 101716973740197)) (node (lf 1744981) (lf 9150548936441364922432) (lf 1744981) (lf 1744981)) (node (lf 2023651) (lf 891787497707929608) (lf 2023651) (lf 2023651))) (node (node (lf 118759605043336) (lf 1116991672963498036) (lf 1044936275599687736) (lf 118759605043336)) (node (lf 104466155454634) (lf 7527082324569524437036) (lf 104466155454634) (lf 104466155454634)) (node (lf 50033349713947) (lf 8855401042256591503444) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227913) (lf 6051225687487578062860) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597579) (lf 3522875) (lf 7305703368091958116372) (lf 1597579)) (node (lf 125906229436549) (lf 1117018061242564708) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026937276964839556) (lf 7896161325630509187124) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 125909316706469) (lf 1103473178237517846) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 112711552835717) (lf 3539301) (lf 6272640667264605274138) (lf 112711552835717)) (node (lf 12819243183) (lf 1080949679992668188) (lf 12819243183) (lf 12819243183)) (node (lf 112713566560397) (lf 963872580610621498) (lf 112713566560397) (lf 112713566560397)) (node (lf 129207851638955) (lf 1103509465208782916) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10182836931262867980292) (lf 12885426187) (lf 828753596270444582) (lf 10182836931262867980292)) (node (lf 65424633159703) (lf 128655746220096) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761367) (lf 1026932871938015304) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 7305703361494888349704) (lf 7986798647) (lf 7986798647))) (node (node (lf 8043618172539877081226) (lf 105562176553024) (lf 8560181070686570725444) (lf 8043618172539877081226)) (node (lf 106115691405471) (lf 7896071249239915102252) (lf 106115691405471) (lf 106115691405471)) (node (lf 999919527894007962) (lf 9150621006130030886998) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178773) (lf 882782497342226444) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9463472261) (lf 3293511) (lf 8560181044298291658772) (lf 9463472261)) (node (lf 1035927981531652230) (lf 125354795368476) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933166964805) (lf 8855491096656953032756) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108608643271) (lf 134701314785312) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 81605370723245044590002182) (lf 3473779) (lf 828753594659684384) (lf 81605370723245044590002182)) (node (lf 132503030849709) (lf 102266124582956) (lf 132503030849709) (lf 132503030849709)) (node (lf 6375989323) (lf 9150620990736868098106) (lf 6375989323) (lf 6375989323)) (node (lf 1974503) (lf 630578719991365640) (lf 1974503) (lf 1974503))) (node (node (lf 117110136283269) (lf 15704612970) (lf 8560118005998136262698) (lf 117110136283269)) (node (lf 9076653869361651925158) (lf 131955086458956) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415303) (lf 1080981565829988424) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872496543862660726840) (lf 891787498379329544) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 2214846487) (lf 112155286896647) (lf 1044946171204337738) (lf 2214846487)) (node (lf 35738356162593) (lf 8634040091381441675308) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967070935) (lf 9150666050922397696102) (lf 14967070935) (lf 14967070935)) (node (lf 3375389) (lf 7305703363693911605260) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1237127) (lf 3342673) (lf 738672807629848598) (lf 1237127)) (node (lf 8633913991695749628042) (lf 9150395794262824747036) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48933703852041) (lf 918834384642572342) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129454243941) (lf 134701180911652) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1187857) (lf 105562176487435) (lf 909835981346619424) (lf 1187857)) (node (lf 12282405043) (lf 116560312827956) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 8486421113790339317824) (lf 5839167571) (lf 5839167571)) (node (lf 16175177961) (lf 6051207670890045292552) (lf 16175177961) (lf 16175177961))) (node (node (lf 118209782210711) (lf 1116987273641295883) (lf 891809488611885104) (lf 118209782210711)) (node (lf 12953526453) (lf 126458467762266) (lf 12953526453) (lf 12953526453)) (node (lf 66526426882121) (lf 8043735291414593568844) (lf 66526426882121) (lf 66526426882121)) (node (lf 991345) (lf 6789068428839538032652) (lf 991345) (lf 991345))) (node (node (lf 10625612834976808796176) (lf 981896878281670732) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14161584323) (lf 8043600170231632674868) (lf 14161584323) (lf 14161584323)) (node (lf 14899970264) (lf 1103503963624030216) (lf 14899970264) (lf 14899970264)) (node (lf 3260711) (lf 7969885229540465754124) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548899) (lf 3473717) (lf 828743699054985236) (lf 548899)) (node (lf 8338730055520019054755) (lf 1117010364661170262) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681115943860034904068) (lf 9150449850652492824628) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 8634112179769926238370) (lf 1103473178103300116) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1155085) (lf 3539291) (lf 765696601867157530) (lf 1155085)) (node (lf 1062946280693907596) (lf 8043645193033766928412) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8634058124478159274122) (lf 9150620988537844842550) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1925227) (lf 1103486374658949176) (lf 1925227) (lf 1925227))) (node (node (lf 10134659219) (lf 11543830572) (lf 7969885242734605287460) (lf 10134659219)) (node (lf 1098979476296319124) (lf 12482838586) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1531272257522515988) (lf 9150566950839874437184) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1859763) (lf 7453223270889304653832) (lf 1859763) (lf 1859763))) (node (node (lf 85232590831888008332066826) (lf 981884783653765174) (lf 882809985938522174) (lf 85232590831888008332066826)) (node (lf 855786745484361882) (lf 8855247897879028072492) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1558295504352788506) (lf 9150566961834990714964) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178765) (lf 6789095450437302304780) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7158066364012550996100) (lf 3309887) (lf 828743700665794580) (lf 7158066364012550996100)) (node (lf 1026919682161262724) (lf 1117021359509012586) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 56630687899719) (lf 9150539922645040398388) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307497435301) (lf 1103489670912180246) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7527046280383705464964) (lf 3457383) (lf 7453250302382673575962) (lf 7527046280383705464964)) (node (lf 1433771) (lf 8855392004271011168284) (lf 1433771) (lf 1433771)) (node (lf 130305886822541) (lf 1053944574500208698) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726093) (lf 1103509465611436106) (lf 15906726093) (lf 15906726093))) (node (node (lf 12147925139) (lf 13691314252) (lf 7305793449980110340134) (lf 12147925139)) (node (lf 105015777091751) (lf 14227767368) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232641470535) (lf 1117004865827602504) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712130775) (lf 828737103596027912) (lf 16712130775) (lf 16712130775))) (node (node (lf 15944730714125) (lf 954868679756480523) (lf 972885277557784644) (lf 15944730714125)) (node (lf 12953575599) (lf 9150449846254446313516) (lf 12953575599) (lf 12953575599)) (node (lf 14832853149) (lf 8855464095949909688410) (lf 14832853149) (lf 14832853149)) (node (lf 3162391) (lf 972854491231813644) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10000375941) (lf 3195211) (lf 972858889278717972) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 6641602571436743295004) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729796874311) (lf 8855274924974350483510) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257831) (lf 134703328296992) (lf 15638257831) (lf 15638257831))) (node (node (lf 1433745) (lf 3375481) (lf 891809487940616224) (lf 1433745)) (node (lf 132503030833297) (lf 116559775957036) (lf 132503030833297) (lf 132503030833297)) (node (lf 1695947) (lf 954868679756546112) (lf 1695947) (lf 1695947)) (node (lf 1974447) (lf 6124985639985762959368) (lf 1974447) (lf 1974447))) (node (node (lf 10256632915856606773254) (lf 16644104312) (lf 7453376411968333201450) (lf 10256632915856606773254)) (node (lf 9076653868811560468630) (lf 125358553464916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068487) (lf 1080983764853276744) (lf 135804653068487) (lf 135804653068487)) (node (lf 1121531563521933496) (lf 909801896888844296) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 4228112411) (lf 116557561364552) (lf 4228112411) (lf 4228112411)) (node (lf 106115691389105) (lf 9150566939844758159404) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967038111) (lf 1103464381204840456) (lf 14967038111) (lf 14967038111)) (node (lf 3178785) (lf 7231952416195958210572) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1188959098322862084) (lf 3473749) (lf 7453250300183650320406) (lf 1188959098322862084)) (node (lf 24741897609229) (lf 7527091322972686172188) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 1053942375476953142) (lf 1663051) (lf 1663051)) (node (lf 62129454243913) (lf 1103478676869480486) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 5435957261) (lf 10470121500) (lf 127550328799264) (lf 5435957261)) (node (lf 12550856883) (lf 126455917625396) (lf 12550856883) (lf 12550856883)) (node (lf 5839151171) (lf 7896161332227578953792) (lf 5839151171) (lf 5839151171)) (node (lf 132506990739632) (lf 7231799291609604079624) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 12416376969) (lf 864790088797028363) (lf 8560145035292481929272) (lf 12416376969)) (node (lf 1116998273120780468) (lf 126459138850916) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1549304248486494280) (lf 8855401037858544992332) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3187075) (lf 7453151215494289850380) (lf 3187075) (lf 3187075))) (node (node (lf 1297071879269629968) (lf 1117004865827602443) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 15235342531) (lf 7084387492795500675124) (lf 15235342531) (lf 15235342531)) (node (lf 1859683) (lf 1103466580496564236) (lf 1859683) (lf 1859683)) (node (lf 3244331) (lf 1044912086343876620) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 90117) (lf 3506477) (lf 6125012668180596998164) (lf 90117)) (node (lf 2886000675) (lf 1080980467862077524) (lf 2886000675) (lf 2886000675)) (node (lf 42336097181763) (lf 8043618184630142189620) (lf 42336097181763) (lf 42336097181763)) (node (lf 7181459523) (lf 1103478675124649996) (lf 7181459523) (lf 7181459523))) (node (node (lf 9731907717) (lf 3424599) (lf 8560117995003019984918) (lf 9731907717)) (node (lf 1351106279510409228) (lf 9150404801462079504412) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 99740291179273090748661770) (lf 8043735279319965663286) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642313) (lf 1103509463195516966) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5436088337) (lf 918820095219302428) (lf 8560081973902582349860) (lf 5436088337)) (node (lf 6863008549520194945170) (lf 105565330604086) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14295916691) (lf 8855392024062220468288) (lf 14295916691) (lf 14295916691)) (node (lf 811059) (lf 6051225685288554807304) (lf 811059) (lf 811059))) (node (node (lf 14564139157) (lf 963869282075574283) (lf 7453376419664914595896) (lf 14564139157)) (node (lf 1414164371814629418) (lf 131956831289446) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16711885015) (lf 8855473095452583051340) (lf 16711885015) (lf 16711885015)) (node (lf 3318163) (lf 5682272791614206427148) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335429) (lf 3277113) (lf 81369229426708) (lf 1335429)) (node (lf 10773348923200854310916) (lf 1080983764853276683) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907840311429) (lf 1026919677798449204) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731139018789) (lf 1103490770289606676) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 81000834017453136398098442) (lf 3342687) (lf 909811792090497050) (lf 81000834017453136398098442)) (node (lf 3288719399) (lf 9150449837458353291292) (lf 3288719399) (lf 3288719399)) (node (lf 44535388872717) (lf 7527136375461634375738) (lf 44535388872717) (lf 44535388872717)) (node (lf 1630361895557480490) (lf 1103500668310323256) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 12013723795) (lf 12080734260) (lf 7453250308979743342630) (lf 12013723795)) (node (lf 34638441930791) (lf 12885491776) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510599237829) (lf 8855473088855513284672) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007253) (lf 7231871349203642138632) (lf 2007253) (lf 2007253))) (node (node (lf 120409073885339) (lf 1116992772475125814) (lf 7969885257028256448574) (lf 120409073885339)) (node (lf 96111964126363120197550110) (lf 7896026213243641315372) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610245066907) (lf 9150639019429028773972) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326221) (lf 693631313797922828) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630585349) (lf 3195205) (lf 882786896194338836) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 98966515908636) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821735768159698950) (lf 8855419039062914973748) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9003074085041038983332) (lf 134700509429786) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 647185) (lf 3506539) (lf 8560117997202043240474) (lf 647185)) (node (lf 62126769446959) (lf 9150566931048665137180) (lf 62126769446959) (lf 62126769446959)) (node (lf 8707854107422429315212) (lf 8634031091878768312378) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676941) (lf 5534653800828964536328) (lf 15906676941) (lf 15906676941))) (node (node (lf 12147990677) (lf 14362402902) (lf 7969885243834116915238) (lf 12147990677)) (node (lf 105015642841255) (lf 15704342600) (lf 105015642841255) (lf 105015642841255)) (node (lf 65426780905495) (lf 1053958868151468104) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577781975) (lf 7305793433487435923464) (lf 16577781975) (lf 16577781975))) (node (node (lf 121506572230805) (lf 1026926277485690944) (lf 909835981749305414) (lf 121506572230805)) (node (lf 12819325087) (lf 1080958476085690412) (lf 12819325087) (lf 12819325087)) (node (lf 14832803997) (lf 9150666044325327929434) (lf 14832803997) (lf 14832803997)) (node (lf 3326231) (lf 8560027917512914272268) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221798021) (lf 3490125) (lf 6051225692985136201750) (lf 13221798021)) (node (lf 129205167038635) (lf 9150359765465805717532) (lf 129205167038635) (lf 129205167038635)) (node (lf 48933703852101) (lf 7896071254737473241142) (lf 48933703852101) (lf 48933703852101)) (node (lf 127008828350631) (lf 1103473179177041956) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1302663) (lf 3539321) (lf 972878680487821344) (lf 1302663)) (node (lf 1080969475564880016) (lf 131952938975276) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 62127843385361) (lf 1053947873035092032) (lf 62127843385361) (lf 62127843385361)) (node (lf 1892527) (lf 7305577260705321746440) (lf 1892527) (lf 1892527))) (node (node (lf 12282159251) (lf 94562832187403) (lf 8560118009296671146032) (lf 12282159251)) (node (lf 66524816023605) (lf 119861129461846) (lf 66524816023605) (lf 66524816023605)) (node (lf 9076798002144061571222) (lf 1117018059967332424) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1941725) (lf 5534689831825006821388) (lf 1941725) (lf 1941725))) (node (node (lf 10671579287) (lf 131950455947336) (lf 10671579287) (lf 10671579287)) (node (lf 1597507) (lf 9150638997438796218412) (lf 1597507) (lf 1597507)) (node (lf 122610245099679) (lf 1103475376321282056) (lf 122610245099679) (lf 122610245099679)) (node (lf 3326241) (lf 7305766414088694906892) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 155655) (lf 3244337) (lf 7231817312605183361044) (lf 155655)) (node (lf 12013838499) (lf 1026938369496236043) (lf 12013838499) (lf 12013838499)) (node (lf 46734412161093) (lf 7822284277342989189172) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789635) (lf 1103492968776024076) (lf 15369789635) (lf 15369789635))) (node (node (lf 221195) (lf 3227993) (lf 7453376400973216923670) (lf 221195)) (node (lf 130303739125901) (lf 8633913981795782049820) (lf 130303739125901) (lf 130303739125901)) (node (lf 129206375243971) (lf 8486466144289054965814) (lf 129206375243971) (lf 129206375243971)) (node (lf 136905372803301) (lf 134701583564842) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11879456905) (lf 981870486713761803) (lf 8560145024297365651492) (lf 11879456905)) (node (lf 1387139475112869908) (lf 119858981978166) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14698569923) (lf 8486466149786613104704) (lf 14698569923) (lf 14698569923)) (node (lf 2007267) (lf 693629114774667272) (lf 2007267) (lf 2007267))) (node (node (lf 118759605059732) (lf 1053941278180196404) (lf 909828285167910968) (lf 118759605059732)) (node (lf 105015911276699) (lf 136355548954736) (lf 105015911276699) (lf 105015911276699)) (node (lf 2040025) (lf 9150666036628746534988) (lf 2040025) (lf 2040025)) (node (lf 3514795) (lf 7305586270103599759372) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597575) (lf 3440955) (lf 6789149498030877360148) (lf 1597575)) (node (lf 99517413499013) (lf 1080989262411497483) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026932878448541828) (lf 8486421107193269551156) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1603336999258325028) (lf 1103466581167652886) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 112711552868493) (lf 3424613) (lf 6272631660065350516762) (lf 112711552868493)) (node (lf 4228243495) (lf 1026906483658915868) (lf 4228243495) (lf 4228243495)) (node (lf 1495239061920055308) (lf 9150449853951027707962) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 15772442827) (lf 1103490773510832196) (lf 15772442827) (lf 15772442827))) (node (node (lf 7748434236364146507923) (lf 12483354682) (lf 7231952430489609371686) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 119859653066816) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002018649834406036) (lf 9150666030031676768320) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121147479) (lf 7231889363602151653384) (lf 8121147479) (lf 8121147479))) (node (node (lf 8043492070650799079562) (lf 954865384912748602) (lf 891820483728162884) (lf 8043492070650799079562)) (node (lf 11732412989545260630046) (lf 864785691287486508) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 999920078253867162) (lf 9150566962934502342742) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260687) (lf 765688905285763084) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483200005) (lf 3211591) (lf 891794095449096212) (lf 2483200005)) (node (lf 819750800901554310) (lf 112160655638556) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1035945575865442438) (lf 9150611980239078457396) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 13208400238713586335782) (lf 1103489671180615706) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 385055) (lf 3359091) (lf 891797393983979546) (lf 385055)) (node (lf 91882494649641645491191824) (lf 8855491083462813499420) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5436465223) (lf 9150566947541339553850) (lf 5436465223) (lf 5436465223)) (node (lf 16175161575) (lf 7231754255613330292744) (lf 16175161575) (lf 16175161575))) (node (node (lf 14295670933) (lf 15436144742) (lf 7305703380186586021930) (lf 14295670933)) (node (lf 135802505322663) (lf 125358016593996) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441748167) (lf 1026938369496236104) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121032793) (lf 8191237149027105013768) (lf 8121032793) (lf 8121032793))) (node (node (lf 120956816359564) (lf 1080969472745799744) (lf 1044943972181082182) (lf 120956816359564)) (node (lf 1581121) (lf 8634031084182186917932) (lf 1581121) (lf 1581121)) (node (lf 1576312102422429726) (lf 9150666049822886068324) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3277083) (lf 7305676342096147333132) (lf 3277083) (lf 3277083)))) (node (node (node (lf 319495) (lf 3244369) (lf 891795194289324054) (lf 319495)) (node (lf 8633859947400709554314) (lf 810733699665920028) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933166948361) (lf 8633941017687197483062) (lf 48933166948361) (lf 48933166948361)) (node (lf 135805189808295) (lf 1103489671851704356) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695903) (lf 3383707) (lf 891820483057057824) (lf 1695903)) (node (lf 3959857203) (lf 105565196386356) (lf 3959857203) (lf 3959857203)) (node (lf 12396716465226540187664) (lf 7896125303430559924288) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7584161841) (lf 8559955857719852957704) (lf 7584161841) (lf 7584161841))) (node (node (lf 100615985488019) (lf 1080958477629521964) (lf 882802289357127728) (lf 100615985488019)) (node (lf 12416639157) (lf 131955757547606) (lf 12416639157) (lf 12416639157)) (node (lf 1777753) (lf 1080992560946430024) (lf 1777753) (lf 1777753)) (node (lf 16577716415) (lf 6124985642184786214924) (lf 16577716415) (lf 16577716415))) (node (node (lf 14966579351) (lf 136348770959432) (lf 14966579351) (lf 14966579351)) (node (lf 97322144410151951708749891) (lf 819754093060210740) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 14967038111) (lf 1103489669972656136) (lf 14967038111) (lf 14967038111)) (node (lf 3162407) (lf 8560172032700990390284) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548875) (lf 3375413) (lf 7969687075554907602964) (lf 548875)) (node (lf 15235080355) (lf 1080981567373705302) (lf 15235080355) (lf 15235080355)) (node (lf 55530505150469) (lf 8486367063997741006900) (lf 55530505150469) (lf 55530505150469)) (node (lf 15504007331) (lf 1103466581033435156) (lf 15504007331) (lf 15504007331))) (node (node (lf 1269899) (lf 3440987) (lf 909809593470238742) (lf 1269899)) (node (lf 130303739076749) (lf 7527136358968959959068) (lf 130303739076749) (lf 130303739076749)) (node (lf 8634004080183119200394) (lf 9150566945342316298294) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136355080093924) (lf 1103489672657010736) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1812111379) (lf 1080949681804935196) (lf 8560172045895129923620) (lf 1812111379)) (node (lf 99517816152213) (lf 131953610063926) (lf 99517816152213) (lf 99517816152213)) (node (lf 46734814781461) (lf 8412697187890150195264) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023635) (lf 74772159660040) (lf 2023635) (lf 2023635))) (node (node (lf 1269787) (lf 864791193073483830) (lf 8560262128882793775160) (lf 1269787)) (node (lf 104466155454618) (lf 7822230229749414133804) (lf 104466155454618) (lf 104466155454618)) (node (lf 1558297154224275530) (lf 9150548947436481200212) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260681) (lf 6125012663782550487052) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335443) (lf 3162431) (lf 792714903646765076) (lf 1335443)) (node (lf 810742502000967812) (lf 1080992562489983082) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1630279) (lf 8043735278220454035508) (lf 1630279) (lf 1630279)) (node (lf 130307766132933) (lf 1103475377260806166) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 112711552966797) (lf 3359079) (lf 6789149501329412243482) (lf 112711552966797)) (node (lf 1450159) (lf 1116978477548503068) (lf 1450159) (lf 1450159)) (node (lf 121509793849485) (lf 981886979388538938) (lf 121509793849485) (lf 121509793849485)) (node (lf 1062978719843958954) (lf 134703462613062) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10182981046450943836164) (lf 12886040640) (lf 7969822193439333613606) (lf 10182981046450943836164)) (node (lf 105015777091763) (lf 131954281152576) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232775721031) (lf 1035940071326974024) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986667575) (lf 792708306576998408) (lf 7986667575) (lf 7986667575))) (node (node (lf 1286173) (lf 105557948629003) (lf 909834882237677636) (lf 1286173)) (node (lf 12953575611) (lf 8043645201829859950636) (lf 12953575611) (lf 12953575611)) (node (lf 1810651) (lf 8855491115348650704982) (lf 1810651) (lf 1810651)) (node (lf 3195157) (lf 891789696731185164) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10000343173) (lf 3342663) (lf 909808493958610964) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 126454307012636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259987013) (lf 9150639001836842729524) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608643239) (lf 134701583253536) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1187979) (lf 3506547) (lf 891803990382395424) (lf 1187979)) (node (lf 132504104607919) (lf 105564659515436) (lf 132504104607919) (lf 132504104607919)) (node (lf 6375989319) (lf 8855491099955487916090) (lf 6375989319) (lf 6375989319)) (node (lf 16175128783) (lf 5534689829625983565832) (lf 16175128783) (lf 16175128783))) (node (node (lf 7822230220957683957892) (lf 16107233392) (lf 7453340383171314171946) (lf 7822230220957683957892)) (node (lf 9076653869361651925142) (lf 136353133035596) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441649815) (lf 1117010363385823304) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775456441) (lf 7969885227341442498568) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 4228128799) (lf 112155286896651) (lf 1044953867785797712) (lf 4228128799)) (node (lf 4362592289) (lf 8855401020266358947884) (lf 4362592289) (lf 4362592289)) (node (lf 14967070927) (lf 9150666053121420951658) (lf 14967070927) (lf 14967070927)) (node (lf 3440925) (lf 792710505600253964) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1368199) (lf 3375445) (lf 6789149499130388987926) (lf 1368199)) (node (lf 1417261) (lf 6863008536317934354460) (lf 1417261) (lf 1417261)) (node (lf 57729796874249) (lf 954863182198407222) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500755045) (lf 1103500666968145956) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1140957193) (lf 131950455947275) (lf 108857020432416) (lf 1140957193)) (node (lf 12550840499) (lf 117659824472116) (lf 12550840499) (lf 12550840499)) (node (lf 6107603027) (lf 8633995066380284166208) (lf 6107603027) (lf 6107603027)) (node (lf 16175177905) (lf 6124994647185017716744) (lf 16175177905) (lf 16175177905))) (node (node (lf 7896026205551422750854) (lf 1116987274916986924) (lf 8191264192615101841456) (lf 7896026205551422750854)) (node (lf 136902151184565) (lf 128657491050586) (lf 136902151184565) (lf 136902151184565)) (node (lf 66526426865737) (lf 8855392030659290234956) (lf 66526426865737) (lf 66526426865737)) (node (lf 991297) (lf 7010429357724455305228) (lf 991297) (lf 991297))) (node (node (lf 1297054836638056464) (lf 1053954470104891403) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 15235326147) (lf 8486322028001467220020) (lf 15235326147) (lf 15235326147)) (node (lf 1818844) (lf 1103509461182251016) (lf 1818844) (lf 1818844)) (node (lf 3309863) (lf 8560181039900245147660) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506485) (lf 855765297221861396) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 1026940568519524363) (lf 1351717) (lf 1351717)) (node (lf 117111747289283) (lf 918833285130944564) (lf 117111747289283) (lf 117111747289283)) (node (lf 1876069) (lf 1103475377126588436) (lf 1876069) (lf 1876069))) (node (node (lf 42334217805837) (lf 3162463) (lf 828746997589868570) (lf 42334217805837)) (node (lf 1062944631225090188) (lf 8412580074508629049372) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1679437) (lf 8855491097756464660534) (lf 1679437) (lf 1679437)) (node (lf 58830516477995) (lf 1103489673193881656) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10403094675) (lf 11543085067) (lf 8560181053094384680996) (lf 10403094675)) (node (lf 1098977826827436180) (lf 125356808634426) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1531270608053633044) (lf 8486529200181396406336) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1728691) (lf 738665111048454152) (lf 1728691) (lf 1728691))) (node (node (lf 85232590957989897410068490) (lf 1053942377691824182) (lf 7969876249829001691198) (lf 85232590957989897410068490)) (node (lf 1564735) (lf 9150395803058917769260) (lf 1564735) (lf 1564735)) (node (lf 122610379350219) (lf 9150611997831264501844) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195149) (lf 7010456379322219577356) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1089541) (lf 3350935) (lf 8560117993903508357140) (lf 1089541)) (node (lf 8412526040113556504708) (lf 1117021358502264843) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98530627489893313900199942) (lf 8043744285419708792884) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074085041039229124) (lf 1103490770423824406) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 7527046286980976582794) (lf 3359083) (lf 7969759136447480545306) (lf 7527046286980976582794)) (node (lf 12819226791) (lf 9150539909450900865052) (lf 12819226791) (lf 12819226791)) (node (lf 1062970472097464516) (lf 1080966172667084858) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15906726061) (lf 134704670638160) (lf 15906726061) (lf 15906726061))) (node (node (lf 14295408787) (lf 13690830859) (lf 882796791798988838) (lf 14295408787)) (node (lf 105015777091735) (lf 14362001480) (lf 105015777091735) (lf 105015777091735)) (node (lf 47834326425623) (lf 963886874261880904) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130743) (lf 8191183105831576469512) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888187405) (lf 963875882433953856) (lf 999906875724660804) (lf 18143888187405)) (node (lf 12953575583) (lf 918828887084433452) (lf 12953575583) (lf 12953575583)) (node (lf 1810645) (lf 9150612001129799385178) (lf 1810645) (lf 1810645)) (node (lf 3211543) (lf 6125057699778824273932) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074117765) (lf 3342667) (lf 999880487445594132) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 6715389547731715719196) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120453641) (lf 9150422830154240180278) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805324288199) (lf 134703462531104) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1695889) (lf 3408249) (lf 96762392346656) (lf 1695889)) (node (lf 132504104607889) (lf 117659287601196) (lf 132504104607889) (lf 132504104607889)) (node (lf 14966972615) (lf 963875879145504832) (lf 14966972615) (lf 14966972615)) (node (lf 1925351) (lf 6493920521460625080328) (lf 1925351) (lf 1925351))) (node (node (lf 10256777031044682629126) (lf 16643981323) (lf 891806190077001770) (lf 10256777031044682629126)) (node (lf 1515577) (lf 126458065109076) (lf 1515577) (lf 1515577)) (node (lf 122609976533143) (lf 1117012562409111624) (lf 122609976533143) (lf 122609976533143)) (node (lf 1121531563521802424) (lf 972852292208951304) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 6375596059) (lf 117653516124167) (lf 6375596059) (lf 6375596059)) (node (lf 12953567416) (lf 8855464070661142249516) (lf 12953567416) (lf 12953567416)) (node (lf 1827023) (lf 1103466580228128776) (lf 1827023) (lf 1827023)) (node (lf 3211553) (lf 7305739392490930634764) (lf 3211553) (lf 3211553)))) (node (node (node (lf 9740205138888510980100) (lf 3490133) (lf 765694405394120726) (lf 9740205138888510980100)) (node (lf 26941055082509) (lf 7822239228152575868956) (lf 26941055082509) (lf 26941055082509)) (node (lf 50033081294923) (lf 1080963973643829302) (lf 50033081294923) (lf 50033081294923)) (node (lf 66527500755017) (lf 1103483074916057126) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 2214731785) (lf 810733704162213916) (lf 6789149506826970382372) (lf 2214731785)) (node (lf 12282388643) (lf 128654940913716) (lf 12282388643) (lf 12282388643)) (node (lf 6107586579) (lf 8043735284817523802176) (lf 6107586579) (lf 6107586579)) (node (lf 974947) (lf 7305586267904576503816) (lf 974947) (lf 974947))) (node (node (lf 14563860617) (lf 864790093830291508) (lf 7305793459875714990136) (lf 14563860617)) (node (lf 1531963) (lf 128658162139236) (lf 1531963) (lf 1531963)) (node (lf 14564384981) (lf 9150548943038434689100) (lf 14564384981) (lf 14564384981)) (node (lf 3195139) (lf 666609716033650700) (lf 3195139) (lf 3195139))) (node (node (lf 1297071879269613584) (lf 1117004867103031372) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 14161633475) (lf 837768491569725492) (lf 14161633475) (lf 14161633475)) (node (lf 6913040483) (lf 134699569905676) (lf 6913040483) (lf 6913040483)) (node (lf 3309867) (lf 5682272796012252938260) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 155653) (lf 3522861) (lf 6272586620770541846548) (lf 155653)) (node (lf 6644097059) (lf 1080980466318344203) (lf 6644097059) (lf 6644097059)) (node (lf 46734143692867) (lf 8855274923874838855732) (lf 46734143692867) (lf 46734143692867)) (node (lf 7181459491) (lf 1103483073171226636) (lf 7181459491) (lf 7181459491))) (node (node (lf 79174032212100) (lf 3490135) (lf 7305793441184017317910) (lf 79174032212100)) (node (lf 97318390292645) (lf 7084387479601361141788) (lf 97318390292645) (lf 97318390292645)) (node (lf 99740291233317385788735498) (lf 8486457137089800208438) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132506789404901) (lf 1103478677137915946) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 5436219409) (lf 954848891969896476) (lf 7305739405685070168100) (lf 5436219409)) (node (lf 1482805) (lf 12214403126) (lf 1482805) (lf 1482805)) (node (lf 14698602707) (lf 9150539929242110165056) (lf 14698602707) (lf 14698602707)) (node (lf 679987) (lf 6125012661583527231496) (lf 679987) (lf 679987))) (node (node (lf 14564139145) (lf 981883680853491723) (lf 891813886658396216) (lf 14564139145)) (node (lf 1414164371814629402) (lf 136354877866086) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16711885013) (lf 9150621000632472748108) (lf 16711885013) (lf 16711885013)) (node (lf 3326211) (lf 675616912067182604) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597573) (lf 3309881) (lf 972858889278324756) (lf 1597573)) (node (lf 99517413499043) (lf 1080983766665396314) (lf 99517413499043) (lf 99517413499043)) (node (lf 125908377182341) (lf 1035926877187407924) (lf 125908377182341) (lf 125908377182341)) (node (lf 1603338648727339076) (lf 134700107169812) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 95117487743109) (lf 3514795) (lf 84667764310042) (lf 95117487743109)) (node (lf 4228259887) (lf 954848888547246108) (lf 4228259887) (lf 4228259887)) (node (lf 1495239061920104516) (lf 7822284280641524072506) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1630361895557480490) (lf 1103503966845255736) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14161207443) (lf 12214919222) (lf 6789194543922755797030) (lf 14161207443)) (node (lf 34638441930775) (lf 112163071557696) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311307415701) (lf 9150620994035402981440) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007221) (lf 7305658325498614562824) (lf 2007221) (lf 2007221))) (node (node (lf 120409073901723) (lf 864793392365174842) (lf 8560181067388035842110) (lf 120409073901723)) (node (lf 11732417495893935570974) (lf 8855256905078282829868) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 122610245001371) (lf 9150666041026793046100) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162383) (lf 7969687071156861091852) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409392645) (lf 3227973) (lf 8191237155624174780436) (lf 1409392645)) (node (lf 10847144912192639614982) (lf 100066027552796) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 963883583311200390) (lf 9150566944242804670516) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1892455) (lf 1103472078994309146) (lf 1892455) (lf 1892455))) (node (node (lf 253963) (lf 3539307) (lf 7305793443383040573466) (lf 253963)) (node (lf 62126769446957) (lf 8855464061865049227292) (lf 62126769446957) (lf 62126769446957)) (node (lf 1062970472097415308) (lf 9150539925943575281722) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 15906676909) (lf 5682227753418909384712) (lf 15906676909) (lf 15906676909))) (node (node (lf 14295474325) (lf 14630871130) (lf 8560181054193896308774) (lf 14295474325)) (node (lf 105015642841239) (lf 16107044936) (lf 105015642841239) (lf 105015642841239)) (node (lf 103367511432038939215151174) (lf 1080980466318344264) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781943) (lf 7453367386077380771848) (lf 16577781943) (lf 16577781943))) (node (node (lf 86321998758028) (lf 1035933476740448320) (lf 8191264204709729747014) (lf 86321998758028)) (node (lf 12819292335) (lf 1116987273641525292) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 9150621013826612281444) (lf 14832738461) (lf 14832738461)) (node (lf 3162395) (lf 6789149493632830849036) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1105927) (lf 3539277) (lf 6272586621870053474326) (lf 1105927)) (node (lf 102816082649251) (lf 6715425576528734748700) (lf 102816082649251) (lf 102816082649251)) (node (lf 57729796874309) (lf 8043645207327418089526) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781959) (lf 1103475378200330276) (lf 16577781959) (lf 16577781959))) (node (node (lf 1433735) (lf 3187075) (lf 1044936275599491104) (lf 1433735)) (node (lf 1080969475564863632) (lf 136350985551916) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 12396576851988690042896) (lf 1080969471201968192) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1080992568866095278) (lf 7453151213295266594824) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 12282224791) (lf 918828887084204043) (lf 7305766433879904206896) (lf 12282224791)) (node (lf 1405158271937331252) (lf 125358687682646) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 9076770979996205891734) (lf 1053968763756265544) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16376496348) (lf 5682263784414951669772) (lf 16376496348) (lf 16376496348))) (node (node (lf 12819095707) (lf 131948912115723) (lf 12819095707) (lf 12819095707)) (node (lf 4765294659) (lf 9150666019036560490540) (lf 4765294659) (lf 4765294659)) (node (lf 14967070927) (lf 1103478674856214536) (lf 14967070927) (lf 14967070927)) (node (lf 3178789) (lf 8560145011103226118156) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548871) (lf 3260721) (lf 7305604288900155785236) (lf 548871)) (node (lf 15235063971) (lf 1035945571368353878) (lf 15235063971) (lf 15235063971)) (node (lf 55530505183301) (lf 7896071253637961613364) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789603) (lf 134699570298892) (lf 15369789603) (lf 15369789603))) (node (node (lf 352267) (lf 3342681) (lf 891795194960723990) (lf 352267)) (node (lf 97318390243469) (lf 8855274910680699322396) (lf 97318390243469) (lf 97318390243469)) (node (lf 129207314784459) (lf 8855401025763917086774) (lf 129207314784459) (lf 129207314784459)) (node (lf 1117024664621465828) (lf 1103500667370799146) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 96766755176584) (lf 981870490002604060) (lf 7305793448880598712356) (lf 96766755176584)) (node (lf 1387137825643986964) (lf 125356540198966) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14698569875) (lf 8634040102376557953088) (lf 14698569875) (lf 14698569875)) (node (lf 2007251) (lf 747672307484590088) (lf 2007251) (lf 2007251))) (node (node (lf 972878684649324680) (lf 1080962875676033076) (lf 8560199078488010473528) (lf 972878684649324680)) (node (lf 105015911211163) (lf 6715425585324827770924) (lf 105015911211163) (lf 105015911211163)) (node (lf 1794139) (lf 8412679184486756958292) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 7453160222693544607756) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204363) (lf 3473723) (lf 7305658332095684329492) (lf 1204363)) (node (lf 125906229502117) (lf 1080989264223535204) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276495052932) (lf 8855355988668131672116) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1603338648727093284) (lf 134700240994326) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 95118293049477) (lf 3457381) (lf 6493992588950267789338) (lf 95118293049477)) (node (lf 11879702699) (lf 1035913683047874588) (lf 11879702699) (lf 11879702699)) (node (lf 121509793849541) (lf 918836583665827898) (lf 121509793849541) (lf 121509793849541)) (node (lf 15772442795) (lf 134703328395332) (lf 15772442795) (lf 15772442795))) (node (node (lf 1220629) (lf 12483387450) (lf 7305739406784581795878) (lf 1220629)) (node (lf 34638307581975) (lf 125357211287616) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002017000365523092) (lf 954875276826345544) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147447) (lf 765686708812726280) (lf 8121147447) (lf 8121147447))) (node (node (lf 8043618172539944263818) (lf 1116994971498381370) (lf 7969885260326791331908) (lf 8043618172539944263818)) (node (lf 106115691405495) (lf 7527136367765052981292) (lf 106115691405495) (lf 106115691405495)) (node (lf 999920078253801626) (lf 9150611998930776129622) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293455) (lf 828739301008474124) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630683653) (lf 3227975) (lf 7969885233938512265236) (lf 4630683653)) (node (lf 1035923583015338118) (lf 116558702215196) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486466157489704943750) (lf 8855473082258443518004) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214755541699262988326) (lf 1103490770692259866) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 647199) (lf 3391859) (lf 8560199061995336056858) (lf 647199)) (node (lf 11216124835161333678096) (lf 9150638988642703196188) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6376005711) (lf 8855464078357723643962) (lf 6376005711) (lf 6376005711)) (node (lf 1974507) (lf 7305541231908302716936) (lf 1974507) (lf 1974507))) (node (node (lf 99516339626117) (lf 15436177510) (lf 8560081977201117233194) (lf 99516339626117)) (node (lf 135801968320663) (lf 126457528238156) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610110881991) (lf 1035945568885194824) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121032761) (lf 8560172030501967134728) (lf 8121032761) (lf 8121032761))) (node (node (lf 1302559) (lf 1080969473014235200) (lf 8560262136579375169606) (lf 1302559)) (node (lf 35738356228145) (lf 8855392013067104190508) (lf 35738356228145) (lf 35738356228145)) (node (lf 1576312102153994270) (lf 8855491124144743727206) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3293467) (lf 7453250294686092181516) (lf 3293467) (lf 3293467)))) (node (node (node (lf 581639) (lf 3260753) (lf 82468741054486) (lf 581639)) (node (lf 8633913991695816810634) (lf 7822230220953321111580) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 57729259970569) (lf 8855301946572114755638) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076843046387410583718) (lf 1103490771363348516) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1695919) (lf 85770966892555) (lf 107757508788256) (lf 1695919)) (node (lf 3557187619) (lf 12080185396) (lf 3557187619) (lf 3557187619)) (node (lf 12396716465226405969936) (lf 8043699256020504772672) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 62129454063665) (lf 5682272789415183171592) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 118208171532435) (lf 1080958476085461003) (lf 8560172052492199690288) (lf 118208171532435)) (node (lf 12953526455) (lf 136353804124246) (lf 12953526455) (lf 12953526455)) (node (lf 48934106603593) (lf 1117021358502264904) (lf 48934106603593) (lf 48934106603593)) (node (lf 1827007) (lf 6272559594774731063308) (lf 1827007) (lf 1827007))) (node (node (lf 14966841503) (lf 954875276826345483) (lf 14966841503) (lf 14966841503)) (node (lf 13356277955) (lf 7527091336166825705524) (lf 13356277955) (lf 13356277955)) (node (lf 14967087321) (lf 1103490769484300296) (lf 14967087321) (lf 14967087321)) (node (lf 3211559) (lf 7453376395475658784780) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 286739) (lf 3391797) (lf 8559982885914686996500) (lf 286739)) (node (lf 12013887651) (lf 1080981567642140758) (lf 12013887651) (lf 12013887651)) (node (lf 97926090784102505085681668) (lf 8633941016587685855284) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15772442819) (lf 134700106776596) (lf 15772442819) (lf 15772442819))) (node (node (lf 1400971) (lf 3473755) (lf 1044917583902015510) (lf 1400971)) (node (lf 792728653582860428) (lf 7822284264148849655836) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8634058124478226456714) (lf 9150611981338590085174) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 136355549880550) (lf 134701986218032) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1812127763) (lf 1116978478555529244) (lf 7453376408669798318116) (lf 1812127763)) (node (lf 101716973625493) (lf 136351656640566) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972254741) (lf 8634058116775067467840) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023603) (lf 7231862342004387381256) (lf 2023603) (lf 2023603))) (node (node (lf 50031738724379) (lf 918834388870463542) (lf 8560289150480558047288) (lf 50031738724379)) (node (lf 104466155389082) (lf 7896017206044386557996) (lf 104466155389082) (lf 104466155389082)) (node (lf 1558297154224275482) (lf 8634058127770183745620) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293449) (lf 6272586616372495335436) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3244351) (lf 7969786154746709934100) (lf 1597587)) (node (lf 1026919682631049378) (lf 1080992560946429963) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 47834058006599) (lf 8486457135990288580660) (lf 47834058006599) (lf 47834058006599)) (node (lf 130307766132901) (lf 1103483073842315286) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 6346382602072256233604) (lf 3408231) (lf 6494019610548032061466) (lf 6346382602072256233604)) (node (lf 11745452199) (lf 9150503880653881835548) (lf 11745452199) (lf 11745452199)) (node (lf 130305886871693) (lf 1026922976333332538) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175177963) (lf 1103509465343000646) (lf 16175177963) (lf 16175177963))) (node (node (lf 10182981059645083369476) (lf 1105992) (lf 8191183122324250886182) (lf 10182981059645083369476)) (node (lf 101717107957927) (lf 136352327729216) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232775720983) (lf 1053954470104891464) (lf 52232775720983) (lf 52232775720983)) (node (lf 2040055) (lf 7231952413996934955016) (lf 2040055) (lf 2040055))) (node (node (lf 18143888236565) (lf 918839886428602432) (lf 7969903274725300846660) (lf 18143888236565)) (node (lf 106115691372703) (lf 8633941012189639344172) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832853205) (lf 9150639020528540401750) (lf 14832853205) (lf 14832853205)) (node (lf 3227925) (lf 909804095509102604) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11074084997) (lf 3408201) (lf 7969903248337021779988) (lf 11074084997)) (node (lf 1400875) (lf 131951865233436) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 9150666023434607001652) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 134702522892320) (lf 16577798375) (lf 16577798375))) (node (node (lf 1187975) (lf 3539315) (lf 91264834125856) (lf 1187975)) (node (lf 106114751766673) (lf 11543314476) (lf 106114751766673) (lf 106114751766673)) (node (lf 13893198023) (lf 9150666026733141884986) (lf 13893198023) (lf 13893198023)) (node (lf 16175128751) (lf 5682263782215928414216) (lf 16175128751) (lf 16175128751))) (node (node (lf 1237015) (lf 16107044875) (lf 882798990822244394) (lf 1237015)) (node (lf 9076626847213796245654) (lf 117661971955796) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122609976631495) (lf 1026940568519524424) (lf 122609976631495) (lf 122609976631495)) (node (lf 136904835801273) (lf 8191246156226359771144) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6375612447) (lf 116553870278663) (lf 6375612447) (lf 6375612447)) (node (lf 35737953509409) (lf 9150548925446248644652) (lf 35737953509409) (lf 35737953509409)) (node (lf 1827035) (lf 1103458883646619656) (lf 1827035) (lf 1827035)) (node (lf 3473693) (lf 7969786150348663422988) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1630343) (lf 3391829) (lf 7305658333195195957270) (lf 1630343)) (node (lf 26941055131685) (lf 7084369465202851627036) (lf 26941055131685) (lf 26941055131685)) (node (lf 57730333745161) (lf 963870381587365942) (lf 57730333745161) (lf 57730333745161)) (node (lf 57731273498697) (lf 1103503965503078436) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 2214731789) (lf 136348502523915) (lf 1044943972181000224) (lf 2214731789)) (node (lf 12148170915) (lf 119858847760436) (lf 12148170915) (lf 12148170915)) (node (lf 5704933443) (lf 8855355995265201438784) (lf 5704933443) (lf 5704933443)) (node (lf 16175145137) (lf 6272568599774962565128) (lf 16175145137) (lf 16175145137))) (node (node (lf 10134659209) (lf 837768496066019380) (lf 1044931877553176624) (lf 10134659209)) (node (lf 16711622837) (lf 131956025983066) (lf 16711622837) (lf 16711622837)) (node (lf 1549287205854937160) (lf 9150539935839179931724) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 925761) (lf 7231790286609372577804) (lf 925761) (lf 925761))) (node (node (lf 1297071879269629980) (lf 1080976068271767563) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 13624729795) (lf 8855256909476329340980) (lf 13624729795) (lf 13624729795)) (node (lf 1818840) (lf 1103463281961631756) (lf 1818840) (lf 1818840)) (node (lf 3162411) (lf 7969903243938975268876) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1106053) (lf 3522869) (lf 882786895388737556) (lf 1106053)) (node (lf 55528894275619) (lf 1053962166686400523) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907840311491) (lf 954862082686779444) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731139264581) (lf 1103483073708097556) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 80999653353768227677749252) (lf 3244383) (lf 855768595756744730) (lf 80999653353768227677749252)) (node (lf 1062946280693858444) (lf 8486367050803601473564) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 44535388921925) (lf 9150639002936354357302) (lf 44535388921925) (lf 44535388921925)) (node (lf 199018786078794) (lf 1103490772705525816) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 12013707411) (lf 11543863340) (lf 972867685371740196) (lf 12013707411)) (node (lf 1098979476296204436) (lf 126456320278586) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1531272257522401300) (lf 8634103152771341254720) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1108019663920054450) (lf 8191093033839028895752) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 102815008792731) (lf 1080963975187660854) (lf 8560172060188781084734) (lf 102815008792731)) (node (lf 35738356244535) (lf 7084369473998944649260) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610379350171) (lf 8855473099850629562452) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244301) (lf 7231817308207136849932) (lf 3244301) (lf 3244301)))) (node (node (node (lf 872488965) (lf 3547567) (lf 7305766418486741418004) (lf 872488965)) (node (lf 1026919682631049348) (lf 1117021359777448042) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 98531217785703672605851654) (lf 8486466143189543338036) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074085041039229092) (lf 1103492969447112726) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 7527046286980775231620) (lf 3391851) (lf 8560054946807259938842) (lf 7527046286980775231620)) (node (lf 1433767) (lf 8855401011470265925660) (lf 1433767) (lf 1433767)) (node (lf 990904631520952460) (lf 1116994970222919738) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175177957) (lf 134705744511056) (lf 16175177957) (lf 16175177957))) (node (node (lf 99516339626131) (lf 13691347020) (lf 7969876236634862157862) (lf 99516339626131)) (node (lf 135802505339063) (lf 14630469704) (lf 135802505339063) (lf 135802505339063)) (node (lf 65427317907527) (lf 981901273039798344) (lf 65427317907527) (lf 65427317907527)) (node (lf 2023655) (lf 8560117987306438590472) (lf 2023655) (lf 2023655))) (node (node (lf 1279038238836817932) (lf 981890280943468608) (lf 1044942872669454404) (lf 1279038238836817932)) (node (lf 105015911309487) (lf 954857684640268332) (lf 105015911309487) (lf 105015911309487)) (node (lf 1810637) (lf 9150621008329054142554) (lf 1810637) (lf 1810637)) (node (lf 3227927) (lf 6272631652368769122316) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221601413) (lf 3391821) (lf 1044916484390387732) (lf 13221601413)) (node (lf 90068884532267569981440010) (lf 7084324429206577840156) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57730333745223) (lf 864791188845625398) (lf 57730333745223) (lf 57730333745223)) (node (lf 128108608413863) (lf 134703730999328) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1302667) (lf 3449251) (lf 972874282441244704) (lf 1302667)) (node (lf 864788446912544912) (lf 119858310889516) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1695943) (lf 981890277923422272) (lf 1695943) (lf 1695943)) (node (lf 1925327) (lf 6789068426640514777096) (lf 1925327) (lf 1925327))) (node (node (lf 10256777044238822162438) (lf 16644137080) (lf 8560181056392919564330) (lf 10256777044238822162438)) (node (lf 35737953558581) (lf 128657088397396) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116066455) (lf 1035953265466703944) (lf 135804116066455) (lf 135804116066455)) (node (lf 1121530463204868280) (lf 999873890375827464) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 4228112407) (lf 125351037042699) (lf 4228112407) (lf 4228112407)) (node (lf 12953567408) (lf 9150611975841031946284) (lf 12953567408) (lf 12953567408)) (node (lf 1826975) (lf 134699301470216) (lf 1826975) (lf 1826975)) (node (lf 3244321) (lf 7453313345080875483148) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9740205138888510980100) (lf 3539285) (lf 7305703369191469744150) (lf 9740205138888510980100)) (node (lf 1351106279510458404) (lf 7896026204447548293148) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 58829979623499) (lf 1116992771199664182) (lf 58829979623499) (lf 58829979623499)) (node (lf 66528037642341) (lf 1103489671985922086) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3288473609) (lf 819740903416971292) (lf 6789167521225479897124) (lf 3288473609)) (node (lf 12282388627) (lf 131953475846196) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 8412670166292385923136) (lf 14430150867) (lf 14430150867)) (node (lf 974931) (lf 675614716265152520) (lf 974931) (lf 974931))) (node (node (lf 14564139159) (lf 918833285130780683) (lf 7453367412465659838520) (lf 14564139159)) (node (lf 34638576115755) (lf 131956697071716) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564384981) (lf 8486484170782192386124) (lf 14564384981) (lf 14564384981)) (node (lf 3227907) (lf 7969660049559096819724) (lf 3227907) (lf 3227907))) (node (node (lf 1335331) (lf 963886874261880843) (lf 1335331) (lf 1335331)) (node (lf 15235375299) (lf 7527109350565335220276) (lf 15235375299) (lf 15235375299)) (node (lf 7181475939) (lf 1103472078054785036) (lf 7181475939) (lf 7181475939)) (node (lf 3375405) (lf 7231799298206673846292) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 286725) (lf 3178801) (lf 6789095454835348815892) (lf 286725)) (node (lf 11208532131) (lf 1080980468130512980) (lf 11208532131) (lf 11208532131)) (node (lf 46734412128323) (lf 864790089333997620) (lf 46734412128323) (lf 46734412128323)) (node (lf 15504023779) (lf 1103489670241091596) (lf 15504023779) (lf 15504023779))) (node (node (lf 1138699) (lf 3178841) (lf 882787995705966614) (lf 1138699)) (node (lf 97318390292621) (lf 837755297430192156) (lf 97318390292621) (lf 97318390292621)) (node (lf 113813212455107) (lf 8855392018564662329398) (lf 113813212455107) (lf 113813212455107)) (node (lf 136904835916005) (lf 1103489672254357546) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 9731940489) (lf 963856091224653852) (lf 8560118002699601379364) (lf 9731940489)) (node (lf 31339638464533) (lf 116560447045686) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134467) (lf 8043744292016778559552) (lf 14430134467) (lf 14430134467)) (node (lf 1666396739890462770) (lf 7231817306008113594376) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 101165137297544) (lf 981883684142137396) (lf 8191246182614638837816) (lf 101165137297544)) (node (lf 1414162721943142426) (lf 131957099724906) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1777877) (lf 8855491109851092566092) (lf 1777877) (lf 1777877)) (node (lf 3350935) (lf 6051207673089068548108) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204359) (lf 3359035) (lf 7305649324896429572116) (lf 1204359)) (node (lf 125905692565667) (lf 1117012563684425818) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026937276964839618) (lf 1080962874132201524) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1603338648727339044) (lf 1103503964429336596) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 95118293082253) (lf 3375461) (lf 972862187813208090) (lf 95118293082253)) (node (lf 3154468903) (lf 963856087936204828) (lf 3154468903) (lf 3154468903)) (node (lf 1495239061920104460) (lf 7896071256936496496698) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15906726091) (lf 1103509464403476536) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013756563) (lf 12214255627) (lf 792724799251415078) (lf 12013756563)) (node (lf 31339772698647) (lf 116561118134336) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510330671253) (lf 8855491103254022799424) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023543) (lf 747672310303211528) (lf 2023543) (lf 2023543))) (node (node (lf 120409073868947) (lf 102263910105146) (lf 972881979022901310) (lf 120409073868947)) (node (lf 11732417495893935505438) (lf 9150404810258172526636) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 120410684874907) (lf 8486484176279750525014) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211535) (lf 738667307118886924) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483134469) (lf 3342661) (lf 8560172037099036901396) (lf 2483134469)) (node (lf 10847144912193109417990) (lf 105563585773596) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1035941177349128326) (lf 8486529193584326639668) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 57731273252903) (lf 1103473178505953306) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 385035) (lf 3285391) (lf 882790194729222170) (lf 385035)) (node (lf 11215908654132681342992) (lf 9150611967044938924060) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1695823) (lf 8855401027962940342330) (lf 1695823) (lf 1695823)) (node (lf 15906480301) (lf 630578716770140168) (lf 15906480301) (lf 15906480301))) (node (node (lf 12147925125) (lf 15301640203) (lf 972868784883367974) (lf 12147925125)) (node (lf 100617327796375) (lf 16643981384) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151126) (lf 1117009263874179144) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577650871) (lf 882780299124572168) (lf 16577650871) (lf 16577650871))) (node (node (lf 120956816408724) (lf 1053947874981527616) (lf 972886377069412422) (lf 120956816408724)) (node (lf 12819292319) (lf 9150503889449974857772) (lf 12819292319) (lf 12819292319)) (node (lf 1826911) (lf 8855491123045232099428) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 7305658327697637818380) (lf 3195163) (lf 3195163)))) (node (node (node (lf 73735) (lf 3178833) (lf 7010456384819777716246) (lf 73735)) (node (lf 129205167022243) (lf 6862999529118679597084) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535120437257) (lf 8412580088802280210486) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 1103483074781839396) (lf 16577781927) (lf 16577781927))) (node (node (lf 1695879) (lf 3219847) (lf 891817184522125344) (lf 1695879)) (node (lf 1466419) (lf 100067638165556) (lf 1466419) (lf 1466419)) (node (lf 101553901283135817486237712) (lf 1116998268757803072) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1974385) (lf 666607517010395144) (lf 1974385) (lf 1974385))) (node (node (lf 14429708439) (lf 981879282806915083) (lf 7969849220534656024624) (lf 14429708439)) (node (lf 1405189058732695604) (lf 126458199326806) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 9076798002144061472918) (lf 1080990361923141704) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023647) (lf 666609712812425228) (lf 2023647) (lf 2023647))) (node (node (lf 14966579355) (lf 136348502523976) (lf 14966579355) (lf 14966579355)) (node (lf 5033730115) (lf 6863008549512073887796) (lf 5033730115) (lf 5033730115)) (node (lf 14967070879) (lf 1103483072902791176) (lf 14967070879) (lf 14967070879)) (node (lf 3195173) (lf 7305793435686459179020) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155659) (lf 3309873) (lf 7453178241490100633620) (lf 155659)) (node (lf 11476983971) (lf 1053959967663112203) (lf 11476983971) (lf 11476983971)) (node (lf 55531042054213) (lf 8043645206227906461748) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772475619) (lf 1103503963892465676) (lf 15772475619) (lf 15772475619))) (node (node (lf 614411) (lf 3359067) (lf 7969885235038023893014) (lf 614411)) (node (lf 130304007577765) (lf 9150422815860589019164) (lf 130304007577765) (lf 130304007577765)) (node (lf 129207314768067) (lf 9150548930943806783542) (lf 129207314768067) (lf 129207314768067)) (node (lf 1117024664621465828) (lf 1103509463463952426) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1204243) (lf 1053928084040663068) (lf 882795692287361060) (lf 1204243)) (node (lf 1387139475112755220) (lf 126456051843126) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 8043744303020015894674) (lf 8855401031261475225664) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007219) (lf 882780298318970888) (lf 2007219) (lf 2007219))) (node (node (lf 118759605059720) (lf 1080962874132037643) (lf 999900278654894136) (lf 118759605059720)) (node (lf 102816351084699) (lf 6862999537914772619308) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232909840411) (lf 8634040113371674230868) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211529) (lf 675616915288408076) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335435) (lf 3506491) (lf 747678907372978196) (lf 1335435)) (node (lf 125905692565637) (lf 1117018059967332363) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172895966150788) (lf 9150503893848021368884) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108474425509) (lf 1103472078725873686) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 112710479093893) (lf 3506533) (lf 7010501423015074758682) (lf 112710479093893)) (node (lf 11879702695) (lf 1053928081825792028) (lf 11879702695) (lf 11879702695)) (node (lf 130305886871749) (lf 954865381221662778) (lf 130305886871749) (lf 130305886871749)) (node (lf 15772246187) (lf 1103500669115629636) (lf 15772246187) (lf 15772246187))) (node (node (lf 46732801187861) (lf 12886007872) (lf 7453313359374526644262) (lf 46732801187861)) (node (lf 65425170161703) (lf 126456722931776) (lf 65425170161703) (lf 65425170161703)) (node (lf 9003002018649834291348) (lf 981896874993221704) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986798679) (lf 7231916385199915925512) (lf 7986798679) (lf 7986798679))) (node (node (lf 8043618171440365453450) (lf 105557948628999) (lf 8191246189211708604484) (lf 8043618171440365453450)) (node (lf 106115691405487) (lf 7822284272944942678060) (lf 106115691405487) (lf 106115691405487)) (node (lf 990912328639266970) (lf 8855473100950141190230) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326223) (lf 855760899175350284) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630814725) (lf 3260743) (lf 8191246162823429537812) (lf 4630814725)) (node (lf 1035927981061849222) (lf 117658213859356) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120453701) (lf 9150620987438333214772) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257891) (lf 134701180551200) (lf 15638257891) (lf 15638257891))) (node (node (lf 647215) (lf 3424627) (lf 891802890870751264) (lf 647215)) (node (lf 106114751783085) (lf 9150666010240467468316) (lf 106114751783085) (lf 106114751783085)) (node (lf 5302214727) (lf 9150611983537613340730) (lf 5302214727) (lf 5302214727)) (node (lf 16175161551) (lf 7453115184498247565320) (lf 16175161551) (lf 16175161551))) (node (node (lf 117110136348821) (lf 15704580202) (lf 828755795293700138) (lf 117110136348821)) (node (lf 7010591510958326464662) (lf 128656551526476) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610110881943) (lf 1053959967663112264) (lf 122610110881943) (lf 122610110881943)) (node (lf 8120901689) (lf 7453376393276635529224) (lf 8120901689) (lf 8120901689))) (node (node (lf 2214846491) (lf 1116998269764829248) (lf 999910174259544138) (lf 2214846491)) (node (lf 35738356228129) (lf 9150539918246993887276) (lf 35738356228129) (lf 35738356228129)) (node (lf 12913148743045081579550) (lf 9150639029324633423974) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3326235) (lf 8560054939110678544396) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1122439) (lf 3293521) (lf 1044917583901622294) (lf 1122439)) (node (lf 8633913990596238000266) (lf 7896017197248293535772) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57730333810761) (lf 9150449851752004452406) (lf 57730333810761) (lf 57730333810761)) (node (lf 1908841) (lf 1103492970386636836) (lf 1908841) (lf 1908841))) (node (node (lf 7600842271574581133446) (lf 1105931) (lf 1044942872669356064) (lf 7600842271574581133446)) (node (lf 3959873587) (lf 112162266251316) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 8412634137495366893632) (lf 1728595) (lf 1728595)) (node (lf 7583965233) (lf 675614713043927048) (lf 7583965233) (lf 7583965233))) (node (node (lf 118209782145171) (lf 1116987274648551468) (lf 7453376415266868084784) (lf 118209782145171)) (node (lf 16711622839) (lf 125358956118106) (lf 16711622839) (lf 16711622839)) (node (lf 66526426882133) (lf 1117024657037197384) (lf 66526426882133) (lf 66526426882133)) (node (lf 16510599358) (lf 6493920523659648335884) (lf 16510599358) (lf 16510599358))) (node (node (lf 35736342749213) (lf 981896874993221643) (lf 35736342749213) (lf 35736342749213)) (node (lf 13624713411) (lf 7896026217641687826484) (lf 13624713411) (lf 13624713411)) (node (lf 14899970264) (lf 134699301863432) (lf 14899970264) (lf 14899970264)) (node (lf 3227943) (lf 891789697402585100) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548883) (lf 3424565) (lf 765693303332274196) (lf 548883)) (node (lf 15235113123) (lf 1117010364392734806) (lf 15235113123) (lf 15235113123)) (node (lf 97926681079912863791333380) (lf 8855301945472603127860) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772442787) (lf 1103472078591655956) (lf 15772442787) (lf 15772442787))) (node (node (lf 1663115) (lf 3490139) (lf 747682203089240090) (lf 1663115)) (node (lf 1062946280693907620) (lf 7896071240443822080028) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8634058123378647646346) (lf 8855473083357955145782) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136355549880548) (lf 1103509463866605616) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 5570224147) (lf 1116978478823964700) (lf 891802891542118436) (lf 5570224147)) (node (lf 1098979476296319140) (lf 105565599039546) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1531272257522516036) (lf 8855419045659984740416) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1859795) (lf 7305649318299359805448) (lf 1859795) (lf 1859795))) (node (node (lf 85231410240267290920763402) (lf 981884780365135883) (lf 7305793463174249873470) (lf 85231410240267290920763402)) (node (lf 102816283967642) (lf 8043591158634331406380) (lf 102816283967642) (lf 102816283967642)) (node (lf 1558297154224209946) (lf 8855419056655101018196) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326217) (lf 6493947545257412608012) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597603) (lf 3277119) (lf 7305739396888977145876) (lf 1597603)) (node (lf 1026915284114751620) (lf 1080992562758418538) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 56630151028807) (lf 8855392017465150701620) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108474179749) (lf 1103486372377247766) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 7526974222789667537028) (lf 3424615) (lf 6789167515727921758234) (lf 7526974222789667537028)) (node (lf 12819226795) (lf 8634031075386093895708) (lf 12819226795) (lf 12819226795)) (node (lf 121509793800333) (lf 1035930175722291258) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726117) (lf 134703731048522) (lf 15906726117) (lf 15906726117))) (node (node (lf 10537312403) (lf 1138760) (lf 8560118003799113007142) (lf 10537312403)) (node (lf 101717107957911) (lf 13690830920) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106488855) (lf 1080976068271767624) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130791) (lf 7305739390291907379208) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143888236557) (lf 954868683179196480) (lf 8560199085085080240196) (lf 18143888236557)) (node (lf 12953575607) (lf 8855301941074556616748) (lf 12953575607) (lf 12953575607)) (node (lf 14832853197) (lf 9150666042126304673878) (lf 14832853197) (lf 14832853197)) (node (lf 3277077) (lf 76971182915596) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221568645) (lf 3162443) (lf 8560199058696801173524) (lf 13221568645)) (node (lf 58827831877675) (lf 136349911810076) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933703852103) (lf 7822257256844736544822) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257863) (lf 134702925594656) (lf 15638257863) (lf 15638257863))) (node (node (lf 1302673) (lf 3252619) (lf 891806189405683744) (lf 1302673)) (node (lf 132504104607917) (lf 112161729380396) (lf 132504104607917) (lf 132504104607917)) (node (lf 14966972619) (lf 918839882200711232) (lf 14966972619) (lf 14966972619)) (node (lf 1974479) (lf 666607513789169672) (lf 1974479) (lf 1974479))) (node (node (lf 47832447049751) (lf 16107266160) (lf 8560172049193664806954) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 119860995244116) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 1035947767908483144) (lf 118211661586583) (lf 118211661586583)) (node (lf 1121531563521933528) (lf 8560181037701221892104) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 2080595991) (lf 116553870278667) (lf 2080595991) (lf 2080595991)) (node (lf 4362477601) (lf 8855419034664868462636) (lf 4362477601) (lf 4362477601)) (node (lf 1827031) (lf 1103463281693196296) (lf 1827031) (lf 1827031)) (node (lf 3490077) (lf 8560081960708442816524) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122313) (lf 3424597) (lf 747680006884605974) (lf 1122313)) (node (lf 26941055131661) (lf 819740898920677404) (lf 26941055131661) (lf 26941055131661)) (node (lf 99135754527527676485877828) (lf 1035927976699035702) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66528037642343) (lf 1103509463061299236) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3288473613) (lf 10469212171) (lf 111056043720736) (lf 3288473613)) (node (lf 12148170899) (lf 125356405981236) (lf 12148170899) (lf 12148170899)) (node (lf 6107619411) (lf 9150503900445091135552) (lf 6107619411) (lf 6107619411)) (node (lf 132507057856689) (lf 6493929528659879837704) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14563860629) (lf 864790093561856052) (lf 7969849224932702535736) (lf 14563860629)) (node (lf 16711688377) (lf 136354072559706) (lf 16711688377) (lf 16711688377)) (node (lf 1549304248486510664) (lf 8043744298613848326220) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3162371) (lf 7305577262904345001996) (lf 3162371) (lf 3162371))) (node (node (lf 10625612834976808796176) (lf 1080976070084001868) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14161600707) (lf 9150404814656219037748) (lf 14161600707) (lf 14161600707)) (node (lf 1802456) (lf 1103464381473275916) (lf 1802456) (lf 1802456)) (node (lf 3195179) (lf 972854491232206860) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1138821) (lf 3178809) (lf 891794094777696276) (lf 1138821)) (node (lf 55528894341157) (lf 1053962168901124186) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182403) (lf 963869282075738164) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731139264549) (lf 1103486372243030036) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 81000833945388945089052676) (lf 3277151) (lf 882790193923620890) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 8633941003393546321948) (lf 1433647) (lf 1433647)) (node (lf 44535388921869) (lf 9150666024534118629430) (lf 44535388921869) (lf 44535388921869)) (node (lf 199018786078762) (lf 1103492971728814136) (lf 199018786078762) (lf 199018786078762))) (node (node (lf 14161191059) (lf 12080701492) (lf 1044925280483409956) (lf 14161191059)) (node (lf 1499191) (lf 131953878499386) (lf 1499191) (lf 1499191)) (node (lf 119311307530437) (lf 8855464081656258527296) (lf 119311307530437) (lf 119311307530437)) (node (lf 2040053) (lf 6272640657369000624136) (lf 2040053) (lf 2040053))) (node (node (lf 120407194837147) (lf 1080963975456096310) (lf 7453376422963449479230) (lf 120407194837147)) (node (lf 35738356211759) (lf 819749695013699628) (lf 35738356211759) (lf 35738356211759)) (node (lf 121510733373595) (lf 9150621005030519259220) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260685) (lf 7305604284502109274124) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1409359877) (lf 3457347) (lf 7305793440084505690132) (lf 1409359877)) (node (lf 1368103) (lf 1117024658043895920) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 8855401024664405458996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003056068993060733092) (lf 1103503964563554326) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 253969) (lf 3441003) (lf 792718202181648410) (lf 253969)) (node (lf 1564847) (lf 9150548916650155622428) (lf 1564847) (lf 1564847)) (node (lf 1062962225558880396) (lf 7822338323837052616762) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175177933) (lf 1103509466550960216) (lf 16175177933) (lf 16175177933))) (node (node (lf 117110136283283) (lf 14228185172) (lf 7453376409769309945894) (lf 117110136283283)) (node (lf 101717107859607) (lf 15301640264) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232641372183) (lf 1026937269984591944) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023639) (lf 7231979435594699227144) (lf 2023639) (lf 2023639))) (node (node (lf 1279039888305586188) (lf 981890277923356683) (lf 8560262135479863541828) (lf 1279039888305586188)) (node (lf 12819325111) (lf 963864884029227052) (lf 12819325111) (lf 12819325111)) (node (lf 1810589) (lf 8855491117547673960538) (lf 1810589) (lf 1810589)) (node (lf 3277079) (lf 7305649320498383061004) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074183301) (lf 3440973) (lf 8560289130689348747284) (lf 11074183301)) (node (lf 129204361732267) (lf 8633850931400998748188) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933166964745) (lf 7527136373262611120182) (lf 48933166964745) (lf 48933166964745)) (node (lf 15504007367) (lf 16442327072) (lf 15504007367) (lf 15504007367))) (node (node (lf 1433739) (lf 3473785) (lf 891813885987192864) (lf 1433739)) (node (lf 1080969475564880044) (lf 126455380754476) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1827023) (lf 1026926274868215872) (lf 1827023) (lf 1827023)) (node (lf 1925295) (lf 7010429355525432049672) (lf 1925295) (lf 1925295))) (node (node (lf 10256777044239291965446) (lf 864785695515344940) (lf 1044928579018293290) (lf 10256777044239291965446)) (node (lf 66524279136309) (lf 131955623329876) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076798002144061571270) (lf 1053967664244621384) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007277) (lf 1044909887320621064) (lf 2007277) (lf 2007277))) (node (node (lf 6375596055) (lf 128649974579211) (lf 6375596055) (lf 6375596055)) (node (lf 106115624272048) (lf 9150620983040286703660) (lf 106115624272048) (lf 106115624272048)) (node (lf 122610245099727) (lf 1103472077786349576) (lf 122610245099727) (lf 122610245099727)) (node (lf 3277089) (lf 828739302619283468) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1188989884648439812) (lf 3359063) (lf 792716003158392854) (lf 1188989884648439812)) (node (lf 1351106279510458380) (lf 8486322014807327686684) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 58829174300739) (lf 8855355989767643299894) (lf 58829174300739) (lf 58829174300739)) (node (lf 62129454227529) (lf 1103490771497566246) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5435957257) (lf 837755301926486044) (lf 8560054952304818077732) (lf 5435957257)) (node (lf 12550824099) (lf 136351522422836) (lf 12550824099) (lf 12550824099)) (node (lf 14698586323) (lf 8486457142587358347328) (lf 14698586323) (lf 14698586323)) (node (lf 974899) (lf 8559964864919107715080) (lf 974899) (lf 974899))) (node (node (lf 12416360585) (lf 918833289358835764) (lf 882806687403638840) (lf 12416360585)) (node (lf 34638576115739) (lf 136354743648356) (lf 34638576115739) (lf 34638576115739)) (node (lf 16711885015) (lf 9150566957436944203852) (lf 16711885015) (lf 16711885015)) (node (lf 3260675) (lf 8191020978444014092300) (lf 3260675) (lf 3260675))) (node (node (lf 2617548835) (lf 981901273039798283) (lf 2617548835) (lf 2617548835)) (node (lf 8338874188302428700867) (lf 7822257255745224917044) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181492323) (lf 1103473177566429196) (lf 7181492323) (lf 7181492323)) (node (lf 3440941) (lf 7305586274501646270484) (lf 3440941) (lf 3440941)))))))
set_option maxRecDepth 524288 in
private def p38730 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc9c945485b9076216a968c7990f8b23943e252918202023c94892d082b304440ac5343806a10ba9a0c77503f14cfe26f9326a67b058c095533b840e08da3fbc7f704b947be04a91ee81a3041426680d08f571eac068533982f20d62968c4c925a14bf603592fc8fd71fac05047b7918e1eda99bc3d103e14cd623e8b3ca66721243c6478380ce023c3c19314a6634a9442548b5919a22d2997d2e503f102060338080a56b4ad4068527f854e49fa42cc8e710b14cb604a82ad01dd125604b8494a6570b6407752b780ce4caa426c0d1256e056a3d4c0d10f4a1ea447288d70f1a2134995c07b001210ea994c5810bed126604b8498a64f01cc15780eea64b119c272532381024b540fc532187a22a4298fc32d25154c7606d82e2a63700f405053198f221fe298ac4c900ce0fa498a531780ce4c5622d843c80fb03443d4879100f91ebe3d780d0a627019c0ad531182ca0d4a987c79110d54c363d280d084db09b412148cd91d22334383530b84120a72984c067008201e2983c79110154c1693d8080a60703ec151928aa6030f44166528b80ce4afc45087f304820054003928aa57f019c3ca87c1257d4ad695a8246906f231c41b529781a24a5c0fc52ff84e60b7297ec11503ae02341c0832d032e4bac3e4c7bd0f911fee45087faa5470254951484591ae211297dc23925f3082414c48539076214a97bc3d90dea0b8a3e6c8a10f9949a693492d88fd71fac06852f580b60a24979c20904651e9e3d380d0a53f0e04068929f032d47ee06884eb23f61e92978d2d503e11f2e10387caa5df019c079809d00f64bb63c8879ca5d704540ac42598702096293cc07324f14ba60468258905323a441452e780ce03ec0e881f102b24b963de87dca5c721c441d87a28f431fec45087a0a5c3042414682dca5970244084828d25954b7e157824a8f171e2c43d5279855e49e2448c8e911211eb63d680d090eb23a443a52dd85d60c2a96dc2eb07094b6617583088f0f041c3c352d7832a4a72967c31504654a7617592ce8fef034494e87f68feb23943fa47ef91ae1fba96ac7dd0f23235c3c852a980d64aa2969c06901a24adc0b052d1820a0342967c30924be0e12413c8eb104d1e6e473879aa4fb49f416452cd8c4e4a0e3839283114d4b2e02d80b4a58b239c3fb52b5a56a1fba958c06b25891fae3d288e50f311e1e048805101691e0e42980d10f0e1eba3bcc7eb0fe61de43c1878d10a24ac2964c7a901a14ac6958807ca58f235c42652c58406090a961c3e90a7e110a3c0c0690f014b065c38257163d4afe03c800502b14af602a91fea5674acc0684809813a0b1c3cd88e710114aee0348158a5734adc06847818f0203423dec8d70f794ade3de92b591ae1ea23c0c7810f554ace3d682cb101f1e0c40752b1801210f23dcc8e50f714abe034804101f64ab603c927b81a249ec3c647cb857601cc19c824a8f7f231c3e547818f021efc0ac5287a50e1faa955c1d702b14aa601f8078a54f23943f552a591ce1f1a951c20904e121264728848a543034494fc7c7253b239c3d3529b83e24a660689297a4f61f620d6c09303594a5606b82dca5270344948c7a50ef24a3e3ec81f2a51b1efc46387f0a517056403c92898f724a1e472878ca50b1f6c3d9c8e70f654a0e47588ca847b025411e5215812e4852940c7830fe522f647488bc84db1fcc06887830f5908f615b826c846b08d4011823c8363024c0d8527f840609020d8c121036149f6068880724f723943d25279840e092a93bc0730576081c12652758b8e17ca939c025006e08ca938c0930361497e92f8826a4df0844109871c8f171e2c470526d82d20d52935c0a9098949a646d881591d22052933c72505e20c62932d2190071498e02d8236a4c31c8c27e857d0b860514295525f91d6204a92ec4f30a31233e467870690ef237443b488f911e23ac3e8525b8bb6491292cc58b0bed495e2ca8385105f225c452882ea4ab21cc929c8eb111d494638f86890ead1e262a2847d1106164c3c48892a49f16fc0e4524d8b2a492e383889311ba233a924c54510e621fe475887ea48f0e4c1ca82ff04d5205e46e8816a48b0b6c16980eea48317149205243842e0ae413552418152072291fc2b704d148f615a826aa47715b491cc4f10a2d48de0108035085148d61c983972467025410482b704d548c61d983928acf0fd42b3522f812e13541fa8498a45b48b47ad84591ea548b69148f5f08ba3d42915c7eb11ca201a914c46f08ae3d5a913c075088e1d0c2225225909e488e46387bea44301d426a921f888e1946328865b0e3948761798316a43703840738038a433082c106871ca42f01d426a8444a42b135c24c52138df20acc908c4df01dd483e08f850ea41b16f4260520b8e221c5c2b15209899213a244dc8e51135481e2de84c4a40b1b1c3b2475d8e3e1d72901c71f0e6a1d6a900c06f021602128ffc06f010947f642491fb91ca219a8fcc139044a00e28fbc7350e7a1a322b3c09709aa12422b0c5670e2615828fac07507da111a8f9c231045200e28f8c5c50ec947be15c826ca3db083c13451eb88fa1a828f4c8db115323a445451e78d8e47962de8764a3c711f42cc51e18cd2475a8efc129038d477609481aaa3b71c5c389866d057a092a8ecc5010a0600e28ebc20f056a094a8eac3611625) (ReplayFast.packedGroup 6 0x185c30a51cfa39e133426991c2a39f473c26591c4a7fb197c332871ca7f7186438e53f98b861d921fcc3f907ee1c7294fc08d05524a7a3fbc08d05520e043fb5287a50e090a975c32d25d64a3412053f787e610a29fac80104f94fce1828130a7e307fc984928704814f5e1788316a5534aa413e53bf82264efa8c1c4cb27ae460a9f7c4cd10ad4fb603881e901dd4fae39f85d70edd4fa601e8467094601ec9f3d2ed013d4f963cb887109d54f8e35c86b2a51f1ee494753e1803e47fa9efc6090c754f7602991fea7b70acc16e53d985661bd417053d78cae111a9eac6c105354f4e1d880eea7a307b49da53cf87ca10ea9e6c6bf0ec94f2e35d829aa7934c8c03c53c7823205ca9e2c06308514f0e0f9809f27831e6c3ed53bf80960c1c09853bd87e610b29ddc03d036e4bc29dcc32725554ede121801908790fae1f5883ea76b0afc90853a389b64e8a9d9c6090d654ec604e8131275f1ed43ce53ad8f6604ca9d5c6b50d654ea60db81f2a74f4c3c27253a5816a06cc0fd53a38ab6112a9d0c471264602029cfc3ed0a9a4e7626d8444a64b00f40799324a737128c04f5399807a01e29cbc15b251a09223bfc15b24461dfa991d3230f254e561f68428a72711c40405391a43208da9c7c71f0ec94e363dc87b0a71714fc0b0538990621c1a9c3c51502654e1626d91f4a70715ac2fb53818936139a3e4c15b0f9206629bfc64508994df62e08764a6f71e4403d537989ba47d29bbc78510253e361938f8ca6eb132c878537387ca10f29b8c4dd01dd4dbe43384e4a6db215c43384e8a6d71ae435f8b86a6d30c9c1ab53678c6e10b29b2c115039e1e743cc879f0f7a1f143ef92bb032e07c418f837b07960f229b1c09d255e1e729b0c79101014d7e3ef81f8a6bb18dc9adc3ed08594d6604e93230f3d4d5e35d8298a64b02743d0825aa6471f7c0f9531b85921dd416343f387e60fc438e531780b60a4c25c80b8a6270a4c3b2530d84e602d2981c1db10ad4c0603c928925554bbe25c8764a59f0afc1e452c381fa0a8402082750402096c3fcd2af0ff1202615180f7008e09ec40452b589e6102c28b52af8f2201e2916c3d103a607e21abd27f0fe2488c955434f869e1c541ab40d1820a0342914c0672645202604488088fd702243f5426d80d609b2910c06b2569487e03a921e8f07133c3c1477980da1de28fcc1d1255d23ae1fa922091d3051c8fc4259811a0962473c0ff2649239626684ea91bb0a9498048d789a24b0a46ac08925dd234e337922c82b307440ac408580ea0212468c1d12625233e0e893029193132c98b48c781124c6a460c05f259d22ee238922880f3019c03c407f80ce01fa03dc06700f5065e0458196848301ac12040a18112028212dc08d04b5066604581988337022c0cd443f80da10fa21ec06d08790276044809c8907023c241443b80da10ea221c06d088511060368440848b01ac122424980d60922121c06b0485091e035824682c301a40b0415b80d2056a0aec06902b9057e034815e8903023c240409f8112027a051c08901450976046825c890b023c24248b791ba233a455c8dd116d220e46e8882914b2374455485d91d221723bec8d70ef9222e46b888a9043235c41047b591ae1ed242bc8e526191dde4728776907b239442b4831907a20c240ec83d1039201641e8804912f229444b4885914a221243dc8a510f5218e45288628faf22943eb43eb91920faa45cc8c9118122ce46488b890c3232443048ad919222b23c2c8eb0f09228e47588ba914323ac459483b9076228a446c83b111921c641d8870908f20ec4234825914220923f4c8a10fd1227e463889e9047231c41147df918e1f7a3bdc8e70ef5210e47388428fcf239c3f3470791aa1c1a465c8d30e0d20fe46887068f0b232c38343eb907e0faa00dc78500351dfe3bf801a8efb1df400d477b8ef6006a3bbc77700354bc607d806725e14d561c081d905520e8a9a9c2b70d9a0ecc138527f80d649fa955c11500d24aaa9a7c1cf269d4b7e03992dea4870254921523d812a48f291fc095247d124604b8490817b024405e40b9812202e231ec7210c790c6e392831aa3c301cc8f0424b80e6092a249c0970925125e04b849684a701cc129424f80e6093a126c07304990946039825084e302541384269812a09a2135c09504d547b604a91ec84df025413747578e3e1d5a295c7230a55111e03a844682e701c40b940b7812202da05ac091016902ee04880ba8c771c8431d46438e42190a31fc7210c7d190639086408a5f1c8c29745298e4614a2296c7230a590c663928318863b1c9418e43178e4a0c5a3acc71f0eb11d6e38f875aa3bb024c8ee41ab812606aa0d4c093035106be04981ae889301d4224444b80ea112a222c0750889494639b9250a43b1c9490e521787ea485a9a8c0552401475e03991d6a5e34bc403c534f8116044c0da8196a64711c499146158c2a00e29a6c6b90ec94aa640c880191922002419c8e510660e9a810c0fd25513ed67da81b7036a3de27dacfb5037240829a5c2a502020f4416352e583b24bac97281f0a6931b1c25d534780a2041c8ff52eb83b201ac19692ea8f4b0f440fc40d181a213343d288e50fb2219c0fc82c509d11f1e3e388e70fb607ca226c07508994afe3de883490734afc3f9c8a110711f363e687f2a68b)) (q (ReplayFast.packedGroup 6 0x3e5e04880931ff63eba481c25711820ddc4ae802f04e6025c00f809512063e5c855823727662542481d50707ba095c3b18273012e025404990a913e21acc366876d0e2e16c4a9e85bd120527c62d995109207240c0ca89f09f2f0244049827904ea3e5a486c09701221302460d50506ee2574a8390791182243447c8fab04ae254413980df01a6025c00f8095005e4ecc35a86b9046e0b84a9d893c943f17f4313490daa0a0ddc4ae950720f223048029153121a287c12b8faaa00b0ddc4ae950720f209cc06f80d3012e007c04a802f27661ad435c823705c2454ca9e89f09f5702548028fab036e06e480b4faba00a024404a8f6d036a3eaa83cc09701261d9438695090b5e23e44a28091012606546fc8e130376390a460c02f01be092c49491232a4600bc13988c12a6e41e485c86b5127a54f64a2953b0ee2244aa9dc091012a024c0ca809b21563e5c13a8f94a173025c04a809311f2251449e8951032a42e283cc27301a6448ca91953701be0f6417086b5127a025c04a895120f22512a9bc6bf2a6d54e63b88a2caa6f1dc44ab5511aa22243aa9ac719063554ce23e869caa6317f412b869eaa5f11f42c95523812e024c2da9522aa5b289c8a9c097012617542d65123805a007c1b88152a0f3095c23e915320f20cb4891552b8bfa095ca94c47d0d45549e28c9525861642b640e887ca157024404a80931f2242ac13b90acaa4713fc2d750b984ae11f485c50a9803e00bc831c3710465400e854832d20c53fee801832d1ff641840dd8f82aa43543c18e551f8b8e1dba84bc5c70b29193e327871ca00702440499097200606ec7c9551d8122007c04a802f0eca546ea0e829aaa331b0414c551784ae0e1c34f9515917220b285ec8ad0c49426612b819521794016048809501263e5484c81bb2009509e2679426aa27037c06982e0aa23065450f55018b02540a80dc35b07c1402633e89569f5f024404990092a02406c0dc8faea013402484e550fa6a20f82a86c7250ec9542e2eb85f0aa1300b400f87250e46054a463c03d00f64bb446355078122024c9275505805a03740b985812a093e8e0dd81b51f45541606e802d02e6540e2eb85f4a01340240dd8f9aaa0306d40db8f72a9ff1dcc4d254fd83723ee2a7dc7390b061d6aa7cc2b5041e0932a7bd289257553d615794eca9e7017405c538596b22d242068b3889fb05a427e85290ac64e142b254f1842a085c38e54ef811a0a843d654ed840e0932a75c115109953a624984990b6e524aa73c08f09a2215aa72c1ff0441538e0848287017153860f2838d0351537e34c826a895f16f42578764a9bb137422554db855a0a14a6cc20904d1535e7f08045207518ae2fe862aa9ab127c24e8f74a9a71dc468b5415a82a10eaa68c4cb08b6505422054c18e725302a67c03d093e027aa66c45b0881532e2c784808f43080c04e87a125d153062bf94c0832f075c08a8196a70f01349c354c9812a0adc07754c7824e0e2c2f09270a98b044408a8f64a987049c93854c18bae158a426c06910994c6698c92e8a97f09dca5ec20325d152ee0318038a9731844a5bc7450e3952d616a86c701560a62a59c6410d861b1405e54b18542080413a825aa95f078c0908172a95b1534a55c4db0895522626a9488a573074495c815ea95307941c682b70791529e1c6923ea94b0a44172c10901710b7e17280d905bd528e1d682f9072152862e280b30395527e2dd85f6a93b17ec31352cd8bf64b32a4dc143063152660a583710631525e2dd8764a92b1cec3458758a92714142d55491823606a2a47c4ff0a5152362c2947ca9170ddc3ad548987ea111a218c625114a22fa213c427004a10c2a43c05d096252161f78428a907207418454818e321902a3fc861095151f62da84ff0a5551ee1798396a8f321d445486250e02145aa3bc4ff0a5951d6116831aa8e70dc418e54718e8e0d4aa37c7170c7a18ec03183f1085151b627e852aa8d7228c3fe5469a4be4b72a33c74702d20d4aa32c263072d518e43b882aa8c316dc24685a8a8bf16e4a2ec1a30b55516e3068038a8b318343058038a6570b4499554578db203baa2ac5870bdd514e0a2852aa8a30b1413f544f857e1b92a26c12f0379512e4028280a89317542f9544785ae0f72a22c183038d510e1318390a8830bac1c3543f841209aaa1ec08f011a50ee2fe86a2a8731b043b2543789e61662428c06b10a24b1c94092c90022090aa1ac021046550ce2e2924101de02440e4543187da111245ac8b50c954f060f893c1013950be02e80b6a85b0e041d5542b892a12641f79206a85303fc07980fd1fa5509e1f48461282d5096022806901ea50840ac94238f721e62a10c1bb0139507e15283d10745507639287210471506e2df81caa833010c22a9417887a5056999807aa82716cc2de81ab004202daa08c051016d503e04985db0baa03bc01381aa8bbf177c28285a8a81b078c09081a88b47168c8ee540b824e0bcc0d452c382164a7602b91fe8c03077419692ba89eb4b0c153820300ce023401f902102221e343c78777254e1fd43d9927f25620974398832706560cb4300929d070a04d441584f5116d502628285b30ba216a2a03c235046e0bd418c540587da500e2ad939ca80303e402484a301413e367c68fdca7671adc9d953ff835206b409485a88c2b) (q (ReplayFast.packedGroup 6 0x6d47cf55758f724aeaab9c32d05564ae2ab8c6c701661312ab7c3e9090153ae0eb94ea9dab3b1c76b8ec1036e3b52763d56f1d8e06e4780556f837606d476253af813e4ebc099556daaba3cdaab5c07500de3bac22c8ee2a82f006400394169dff01d4038806f1dfe116477d55698e6a1d62ab3c49b085d55961938924aac71af431d55618bf61892aafc2d707c1557622d846722f5556e0e888569dc301d4770845b08ce40fa770c07500de3b8c2278ee08c6700ac00e86330859556643884e4aaaf1b143b2555586ee480aaa9c73b06de1d6aa0cc3e52831554603a807300de115c2388f24aa9f4ddc184554d93ee5272aa5c731250555262e185c50851551e1d983dcaa8b42b496e554385ae08caaa0c73122a554fe362822d29020c5aa9ec439081e45ea1a7c07300e20edc1a7553b8046092a95bc793109e116c95b541f83a6507a3bcc77904854eee38b871b04312f4e5e98270a5a303e40ed81b90b1e4e6c96893baaa6f16e40e5552d87ca114421d552389ca54669bd886aaa23486c223550989ba111aa42c4b129070fbc248529b83a60f3c94d53bb822606e40cc524fa4de092a7f2c3cd059936be2c7819a9af302340458f2d071a3c2a663c06903be1eb264dc3fd0e3932362d285668f93075c08a81b50f9128560e4941b023649c24e5c4d90d560ff4249499f8af6542a44cc8b9112920c6a15920c8dfb1ca4395872d0dfe1bf437d87710ee6226446288c31062225c4cf8c8d1a1e284c50a8daf21560edc2e385d50bba176c6d486e30db616542c980ef1b66064c23e8d7924822af40ca8bd3198d267e9f585d70736267c4e590ab0766324462c85b32926064c1c249cba7d60e6c2eb8d1718da16cca4983bf03260e14654499fa7d60afc1cd899f1396348c4e68c6d0dc21b6c1e383bf01de349c6548383070a095c0c98195176e3f94550499fa7d60afc1cd85d721560eec1d98c97133e267462c86e10db60e0c1c280ef1936095c0c98195174a2a047f2c0a7249d2f4e17c8392913322646468d0f142628546d790ab0baa17742ed8da90dc61b6c0778db30d3a1a7c23e82551af252d45e982572946331a44cd3eb0bae520ca4290ab113242c45404899a1560ecc62c839b27763f9444c5485a9064fac15f89cb1a46273463686e10db60f1c1df80ef1a4e32a434e869f08fa11e412b8cf5176e16f405586c70981520e9f59485076e348c68b86db2812520c6935485992e324436d94091936520e23c869ca7770afc85583bb0766325c4cf899d18b21b8436d80ef032a326ca8b869f23c62e9412a94b518fd1876409881d0f0a238c30e8750a68701c40378188a50f01cc126802f01dd454e17781952499448e280842aa2171cec3488756a177103c85cc5fd0c4942de37e86ff2a4d42c62df85f2a15f0dac93350ab8e820edc3b750a9881a1a043125079881e51e2832c63d0c76018ca4244318bfa10c434e501985ee04fc18d4faf8bfa229c451869c9f2b17fc34e4f9380424d0a51bc05d017928b647c892901c2037c04b8095145a4ecc3724a2d918223e45168a370e6a28b251bc929146d3e0e39a8a378d221d62516c8f91252255c3b8895c944b17f4503c62713ef520c458499b81220254362822d05352656943807a91f323e44964903a2a23f8413b916291f3230449e9507132a23e4460950512e6245c48185bd2a5a25cca83891701be02540178093032a266c51e8257216e4194193824b2161266e2de86b909861c8c3b24903aa0a037c048802f012627ec04d899b04ae28f44818a27032a281c36d82529337024404a80931f2a06544818a269333073c9dd499591f2268c460893c928b1614901493d8e6a23f62c5875a91f32474a8388f911fa24f44818998927b0654048809501261dc44cf86cd1336095c7ca809b132a244e2de8fae91f35414460891d1226541c47c87232a0e525c3b895230122024c49e8a25032a251412b8a370d7227dc04d8f990e9e161c7d24945812a024c85b874f0b0e42ea49ec6b50d7e24f2489c91d2a0e244c47c88c12a0a454c4a287711f5e255a4a2c77101be024404a802f012625144fb8a25013606547ca8a0704ae094c36d8a36928b1b3449ec93d145a544412b8944945b037c048802f0126026c1258a068987025c04a93b3012200c400f86b90985244e48e95070b6616f448988f904ae24f44a2c0970122025404d8fcd08fa2512489c91d2a0e16f42d98912940f3e647c183271f25244e04b80910062007c04a80930ee240644898a37140e28944fb93b3032a026c2178a2d08223e7280cc6cd12a1405e20888cb9196401e43d8516a00b21ec46550038d7a1d927fdc5c509813f96418819507093eae80c9007036e3dc2460c37712ba23047d5891c9f5f1afc48644c3885a130a7d5c7711fc93e5e7d58faf07023e5a7f2c92912ad3e6e31389f1915a2062494c091012a0b5ca8c490f85d20c2a460c8c11259240e2d991529183024404a80932a0e230448188f91f56448ca9185c1128a24f40ca809b1f29240e460950506ee2574a8380df005e092c13980d3012e024400f809504ae240c1ec82e1121e4ecc11b93d90d9624a41c089f1129219cc4a649f19fca09e4885492984e600bc00f823701be092c0488093125227c413c9003215d27c67c18f93065a3e6a487c99b121e27c47cb85bb2245) (ReplayFast.packedGroup 6 0x3c447a8806f00ea01c477d81d10222056c3de87dd1bda038c06a801d020607cc0d981bb036a3b3478480b7016a504c9024939837624e2816c0d5003a0a2405a5001811a080c3bd493981ea027a47ac5c328d9081603780751ea208147a984631e8617dc202c02b003a16ecad042058ad601bc03a8f5101a2039c07180d50056009c00e85870b1608142f685b30b7a16fc7aa81ab0852124405b8f091e863d3c766804d25a10816068806f00ea3c4449c8ded01aa00742f987650b8e4004acc866f1e8608140d981bb1d9a02dc36380b4840b0344026806f00ea3d4408180711df6074408880731e4a01940f987dd0f6a1ef4099815909e2101419583310a8a220444288cd11c20814adc88f50ef924e603780751bda24e4814c5bd2799409e0dd93c2927301bc03a802b003a10a47a18939081624fa800c07500de3d5c4ac868312a53ffe02280f5275d3c3e03a806f1dd73c3c789844f1e213b9603a806f1dca3d0c7a884651ead3b9676e8f4d089e3d7a771c44f1e4d3b4e768844f1d9510de797844f1e65034621b80d100ea01bc7698f371e6a113c79c4ed3ab6a034421b81831da53b86038806f1df23b7e2278efc9dbb1164ac84ed380de3b8477344e38ec617ca21bced308ce138c21b95b700ea412a21bced308ce10da76bc27b014123ce479877111e93b4e27180d12b6a01d48bd8183207d18ce2e4883b0f85138eada80d108aa116c821818308b610de06880752af10346ada802b003a3b7c76e95b50306034427184370c66118482e463380de3b9a21bc4e300de3b9cada8edd0eaa18cc06884e31dae14fc0ef85bd09a64bdc0398ed9086e3dec258902f20663b4c8294437a5ee134c24d85bd1dae077c3aa8ed9086e40ca76cd5850ec93b5e03890009da7023c03295b2886f03cc01e8073205e019400e8029054610dc3f5902904e618dc11b44e38c6603442698edd00e201bc22d84591da63bac29f806f1dca3b640388ed303be126c03284e326da040c76b44e389c63b8a772c089011e3b042588ee49dc701bc76c80711da6077c03295bb0f5d034676e95b50c6601d4ae1904b00ea01bc771847320a240b43aa80711ffe077c26680ff00ca00ac00e80d12b8a4b243d7879110e2409c215849b09d21b9c34b50278c6e409a068c07500de3b8c2399051203e416c03a80711ffe01bc771902d03be03fc2e38065093616dc0688f77096241242d494e709fe1e349b39027a612409a068c07500e23ffc0378ee3205a077c26680ff00ca022401e87af0f561fac43887df01a213a40fc90310dce0f2caa8502d80e601d481682a3055640c481e83d92b8f1bd4aa855c581ce01d4044808f1eee521482455c39dba56de0c195b4a07321f440e830ea06f01c403781869dbb56d403a806f2b6e149476e903708b640e2adbd5b72b835664adfd2f70ec956f63e195bb90761732adcc6fd0ea156deada802b003a148cad0478b8f16145aadac6330b8e17d2ad9c0fd0546215c426878d000a01e2ad8c78d00f156be22e84691e8556b6038806f031d569ead391ad08ea46c2ad3c46b08da4732ad2c45508c2117c8df55a39d66119c7554f3b88be116c23091d28c6718cc79d95a72b4a116c22a845f2b5a568c8dc55ad9e7617daad5c20304d956a64f8862cab4b18cc79d95a700ea56a423584712b4a46aaad4c075238e119cad291aca5630a9c95844fd8e8e13f2ad3cf3b0c6601d403795a71ea63d4423195a51e85569e03795a71eb6113cad28f48ab4f01bc22b84511e8e56962fb95a38056007429395a18b7a10a2acfcf5708a23d3221bc2a303fe09ec3f580a1086e1e743f78242ab371cd43ab558983a207e297bc02b003a461e391872108593cee8c3863300de4bdc0c18f3aaaa3039406a82e2a5ef18cc8c392f700de17b4aa8844f0306161c6f38f351e2b56643b246f1899601bc03295891e56023415388570f32566c78a86f10d2d3c5607380d500de00ac00e86c30d8a18d405c84931e2a3b2c7a28279093e0282ac4c0e500525624135959b8d6a1adc34b55898d8a1b0434b55518c66461c03795889eb33d642508ed0a5ef461c97b8632a30f18cc8c38467080201d4aa851878c6601d4015801d230e17b40c185872b3610b4acc959d8e421d92acdd55d22fd5666015801d085a1b0c214518fa1d6116c876518780ea463c0c19186a31f116c0c1918eab2f4c8c984557d8e421b0c8f85551830655e297bc07500de060c79b504f865a4682826c07500e6450caa891409dd33ba4238847323993ba68e38475239518ce774807500de3b8c825847320a211c48268ee11c4618cc827505b80ea01bc7718471209a4bdc7704ee99dd2116c230905d1dd21154abe845f08b6416c82190590c6717b42c38632a5ef00ac00e8edf8b0e10a276dc58103113b6603780731db2039406a82ab05463b7c97b8edaab2b1d44ab5c78511b13ba60378ee900de375c03881890bda3b9c77085872ad618ce3198764ab27213c96392232592003c0ad559188a63d1aac7c6070c79563638b87110ac9562e39291f0ab13060c79c55878d2e1a543038640ab0b039406a86f70d2e1b14170558385564c7aac0c815061d55fe2e0946caafb00ac00e87230e4210b4710557b807a4ab2abcd1852aef11548bf5367805600749b353af83764eba7cfcf9f214206e47d94f9f8376)))) (q (q (ReplayFast.packedGroup 6 0xcae2c585810b0e115422d87a108c20cc43c587b106563b648de432b88aa116c3d0846101ca0354039801d1db2452487c832b036606ec7fc9487016a4b848e88287223e023c267888122bd0cae0e8832a8f6300fc06a80730056007486d917522d6449c07d81d1085a4d9c30d9101261207fc9e4878f036606ec3f38fd3261a088a3c5c36d06e21e2a3d0d2f71d591e2e1e5803f124a24fc4a1891f02ae04bc9788e5f21f23b6486d43318b0e118422d8455066246f475e8f14866303f401f80790f1e1ecc3c685810b0e116c22a811100e601943c5833111de250c89d90ed086a0a8caad478b81fa00fc03c878d254e1ee408880732b82116c22a913b21da443c15188d103fe10e412146f78a1e1c72301c1bb036a3e92291c0d1025a4d0a27ac49b085111fe0ef84038a7e056a1f5d47d08510cc600e802926ce18dc11c8511060a04d2102c27b013907be0f7846708da472a0f7d1ab08e646c20cbc20501a201d40cb90df03de43641f583310522100c06a801d016e01d472d84f888070cc414880751cb61d9425b84f4866301d472d80e501aa007405a80b90b8a0cc487a87650dee0b821f5c07500e241ac088807321a600fc032802b003a3ecc04480f308fe148c3ce809d013e09cc24d83eb219e4c240ff878f0ef61ecc201813321d61516288842887d7039406a801d00520faa291c0751f6603cc01f92ae89eb43ac23390f288ff01d47d980f300e241ac03990d3007e06cc7cf847f21ce0774ac1447f804e038c0d4837b01ca035403a83d929c2435c97f807300ea434c10182a701e61fe497441ef81a201d4038819720d6044403990d3040a038c013902105461e343fa87b90c02439c0f781b308fe3ecc7cf94e10352435c1bd94be88ff0344102819700ea07bc0d9807321a640843ca880f054603f406a801d016a09cc98d433188e643ca0f7c07500e241ac088812d00e6434c810878d0f721804873878f0fce1ecc3cd803f02661444879807300ea434c07e80d500560074014846708e6463c87a9367085210b4867849b0c3607fc04f82231f6609cc13a84b7016a435ca5381c6832f0344102807500e601c407d81ef032e0cc40e8907520fa40843c987df07ae07ea198c20501a20cae07d803f2791065e766832b040a11cc2388467032e07bc06880fb007e04b407280d500ea0194015801d09ea04440e8833107b207cc3ee82dd0f6a1ef4a508133026205642888305063e10a41bc858b23590cc60cb82050656119c239847f01a211c427a811103de03ec01f812d01ca01d419883cb0a4614442e1813303961ec43db92e10f721e4c30093092211148e068820503de0cac2338473032e11c427a8331079601d409680e501aa00ac00e955105ba1b04a5084292b4613e62df876488ff01d4039802b003a413473f913908fe451227ac07500e200ac00e8e3b210a423c848847f8eaa552476c4331807e0744978432b832e07bc10280d100ea01cc038918522824234088832b07960f6482792e6865704b40388075211a044407d803f01ca0354015801d05ba0b8ca5086f5239611b48d5807908521e3c28893ac832f07bc10280d101f604b403a807300e201bc0c38189066211fc8a0908d219613d40cb837b06560f2c1ec92e523410cae0388075211a00fc195807100ea4234039914101f6039407180d52612445c16e828d29b609cc7f7915b013a4bf49b291a089eb074407d87c688ff15ac102846708e6161c2c0858b120a241c48a84f10e561e2c3a8433191da081406880fb01c6019401381ab0662119c239847f09ea15140ea84cd252511fe03a80731cfe44e423f914489eb038c01381ab00ea0aac15384f529c20f64ae3915c89eb01d47549197234a11fe29187551db10cc601380e303520dec03a807322820cc415582a7234253848ad433180e201d48468073228203ec01f80e501aa0074014832b2612445c19883eba0c60b72198c273051a0a147f787a122b50cae0e880fb264507be10280d101f6038c06a807500e601c4013801d036606ec0da81ef228242347f790cb03a202d40d4827306f60cac9658287222e456c98481ff054e4c62195c02701c606a41bd807100ea4234039914122e23934810931f0f1a46843fa94e1297a456a0f7c0d1037606cc10280fb00ea0354039807100ca0074233847108e622141958e3b210241d47c59085211e424405b80b5096e1d5425882731db2422c83e8e4d011e1324810878d0f2a215c40781ef058d0cae01381b301c603441028467110a06ac0dd807501aa01cc00e832b209a3f1c89c80b7097201d403985231cfe1d92195c1d101a2044407181b3004e08142338473110a06ac23881b5037603ec01f807500ca3c247ed8fe71fe638247f887550a463b647e88e4d2042233c98f878d0f1e0cc41958fe30f7253844688fcb011a13d4800885709f211fc30183ea8a4700ac00e85b70a4610a2817c5b709813c261028f0901aa007405b80b50d8e038c01381ab0b6e01d425895a30ec93c2606a801d016e02d436380e3004e06ac2db95bf0975393603a802705460aac153916529c2452a442c1b5036601d406a801d1c9a3e7c86280b7096e4bba440c2a723f115162b582050b0e16042c58905120e2454278872b0a8a2204442887511c21d44236923a9d9b03440969036840b01d403780d1040a) (q (ReplayFast.packedGroup 6 0x1b044b4427f9242138c3b1827f0bed138e27185c70116023c3508597112a21842c246a18d6e1aec2718921011202342c28865100a17544e9896312cd16163b1892112761adc044808f0952129c27085850bee1a844eb45858ec616142fb427f84fe24ec2c2885f14011a8620886a092cb1c541c84963843e0a0242fc9df011e0224270840b094e217c43b923b0b02283a350c08f01122774270840b094e217c43b923b0b02282a2c2c27f1276023c04485850d421adc4b186bb12e227a4270840d094e217c452896493d31dc44f449718cfe19f44f449658c5a087c4b849638ee228ba350c771147509fe047808d04fe1a82462c207049509fe49d808f0112230c43184a709c21dc413f8763118a27a404780891186218c25384e1095217dc2c289dd0822275a462c6c512c509fe0478089011a1a8446288c3100a218c79f827e92772594361893a92cb25944a349d38baa286a4b2c089011a274c4f689650d7e1ae451a896d287a087ca2588c492cb27b4044808d13ea259435a821f13e627be140946b287927b636086c713e9274e4f789ed0112023410f82810ffa228ca1e89d30d72277a4b8c77112e127e617c835093db27b44f7c91b0d8e24ea4f6c67f0116023c044808d043e0a043ff87fd102e229492988a30c4e18b4a1e87010e06103c2cc830d0ee204b44f686b914762804a468a1c93db27bc4f6948d13f13cfe37784a69e770abc12841358a2a04d2795c033004208e23d4c7a90006004ca0a4f1b840e093a78ac3271dc53c3ea0b82449e131c643364f078c121adc31e4eff81fa1de277bd3c703213ba613a934a9dcb136415c86af0dc91de6a0b87789dc707fc1204ee18bc2524a76cc05f02a53b4e208862a8c07180ca7e90a68a5716ec2954e3b8cfe38ea766c45b03dd396e5a386771681234e72d88d29d53042c1714e7f872e0a1491a48bb9cb63d7c45d8f609847308c69f812f1555396e79d8ee89c9b2cfc71dc68316fd35e6208840f166d1f1e01e87c6923f01bc08393b4922b4a340af4907820e5042482c2850c6e23ce104823691e3079ca4848ed8e3a0fcc467c613007122061f3849d09011f9606580c1036e09e402393c08fc3195ca8447c9841e48f23e3c0f326c51ede07d8078809f013c2328623082d1ec61ba87588f172904528821f14851dee2df94388a47098c14b44058e221c2c38b926f040b0abc126419780ba02d2025c04b0a4503462e281ca80cb06ec102404b80e20194037878b1dfa3b340cb877b01a23bfc3aa840525ee01c4037802b003a161c2c08eef085a10a49b3861b09363bc40258ed91ded012e037807100e63bcc0ff84cb05461ec4037807100e63bcc0ff804b0206035400e87990fb21f944338939044613a47618273058a4e923d8d2a7048610e44a1478b832e01943bd840525ee01c476680d101ca01cc015801d005200fc22d8461212a41dc3aa906d01f6161c216842926ce186c24d907103fe4c243c6878f107a1e6c3f3893904463e3c1398ed9290e41fc8498275099e0fa424194df20f51dee0388ee108aa116c84346f18b8214b221bc44f1eb910d6279851686631d5434b40658a4601942c39599080a56fa195c5a503550b2e02280f5204d039e0e88101109901960cb80e7066201bc195843705463c3c08081d101a2044403286f10dce0b2c7a383e5009a1ec43db878b086a07c4800877b036606ec79681ff1da640b478d47b780de00a404688f11e5a4d4c1ee47b186620a8c08080e500de00a41e88f410f6202346bc8f2d0d9a09c23d8c06f1e8e01341f281d10662044403284350f361ecc800877b1e5a07fc3e38f1b026604c4205830512724bd476944358f7610d43d342cb832e039c198806f065610dc1518f0f02020744068811101aa0194013801d089e132c16583cb07a23cfc44081f3036606d478394e11e5602340dd936d1da6126c05b42cb854604040e8806f00ca00a40fc87dd0fc21e2c3de880f011a022c30082cb1e563c1c79f8273294d1bc60cb80e7066201bc19584370546148c7668f0f02023b943aa81d101a2044403287b71da61ec43e4844f03f21e2c046800311e23cac378837125ea561a3e4c33105463c3c0808ee50eaa3c3c0e8811100ca1a5c34a86070f9207c4479878a8f9301bc6f780e301aa009c00e81b3036a02d405b94b31e164c4c2db81aa8f6301bc073832b032e10dc78783d10f92132c26987b11e811f2603780e70656065c21b8f0f07a20f2c3db8ed306620a8c08081d101a2038c06a8065004e00743e4844f1e7e22040f981b3036a02d47838273035253841bd8f2b0406221697487fb29dd22060e8811100de01943ee878b0f7a023404581591e563c1c3fcc31f29511f2678783d106620a8c08081d1022201bc0328f471e820f9402688ef0f161e9c8008f2d03e61f1e0378027036606d4a708f0a8f6f065c073833100de0cac21b82a31e1e04040e880d10222019404481bb0f1607ca3d8c76d1eb91e2e3ee87d90f7a215c21ac43502b50cae07385231d9a065c068806f1e1e3b940e887552b0a1e2c19595512b0e09cc1e5828d1da601143d0c1bb01ea4f023c5c0e70dea3b92198c07300de3b8c791432b81ca035417040e7832e03442918ecd08b6115407380e30056009c19585b30b7a10142df85ed0356124487691bb218e46cc29f858f0f91) (ReplayFast.packedGroup 6 0x143ca7855e3882210d482d862ca36b0bcca4d4fe9881646e48da849f1fd1549e17484f32a4d578627084a4a8b700dca2d55df857a493aaeec63b00c608caaedc72f09e2232aaecc1430635575e44995baabab141c84749e38096278aa4dc3712935574e26b8494aba311e420084baab9f1ecc42555cda4a61652ae5c14d04620c6a9f4c3bf27d152fe1d994beab93135c24955c7881648ea925d24b23c5571610494c6ab87181c31f50d38d7a434aae0c6bd0c8554962c995250b3156fe4308878ab7713cc8f155b7804600dc21454b78e42181ca5b55b596b619ec59c55a7883a1902ad2cae706c22baa642c72d0e523212ad1cb1506ba2cd2ad0c36306be2c0aaccc363164d516e019850f28b50996a778390843300a410c826501dd5646049802f275d54960c99524ab0b1cb43958beeaaf31a0c33c8c4eaae30ab408482e0aab72bf43418aecaa930e4c1ca809529dd54962e390ceaa47024c04a8394aa3753bc01c94fd83424ebaa77c2ff060200e2a72c1cb020e0622a5fc395012a52faa6fc0ed01b60b82867d0cf291953461d983daa98f0ab413554bf8766491c15c8394a97b0be41df8741276a0d62a59c39110061c72a49c133250a07caa46c3b30edd517638d8713077e0d4a801c7212005516e39082ff0c1a1c72a2ac47d1b09512e0a281caa87b0eb41b689f8a85b19b4a10c4dd0889505e90c8232a7d31cec17c83910f924fa2a09c2f9077e0e4aa08c2f9077e0e42441c883112548f691e867d0d06357a91ecdc70d0235aa7e8cfd1247927de37f89f6a81f016405a51bba376472422a8f5ca06340c469453e986de27e29e4c5bb28a94f0e5ec8d192296324a9e0c7450c261c729dac7c907214ebe1cb8393056e09aa9d6c35f16194e9639186bf26f94e8610f8adca73711bc234845d23554d9e38c8390a6cb47a43a85363825a243a9acc6bd0c0e1a1431d53538e8a23b29a5c7731a010e6617c8398a1cf4a348735007a00e42e29a1c4f12633103c85d9007a00e22ba873d0e7261b1b5c24a52ff8b7e06ac1cb52fd89e64bc62788daaa5df10445a952eb89b21252973c35b0cde55a2972c21f15a549ae2e2926aa5a3018c21652b9882251e295bc4d909314abe019826aa53f0d8c596528d8b7a17ca4aac53f1efd20163b1880509b22552921c255287548f61d98964a453549428e50dfa1be22ba8f6c1a5078616ac8e8c7130edd469e2b5959aa34b0ba49bb9026a3470ba43988784a337190c31e842328b545ee174830893e327c418751658e8a0d5239cc5830e721d5a2d3c5a70e3944060d19100a2bf1d1c0b48562a2bb1d3431346898d121d628adc68121754556174835d0611452e174835d2293087c184514580b602f2893c35f13ee3b4a88fc2e906be0c2264dc3fb1935442604d84a8a20316ac3868764a1f30be41d68392a1eb10a432050ed915e22c440e887b0e0a0c327f7c3631fdd439e2d985f28e0b1c1428d50df90f6147286bc3631661434e30386850c79433e38a9230a00304bc80050cb877e431e3a0876ea18b104491c50a785f252e284ac3f509aa124a849d1a72346113c8cd496592ca1dba848c397072207940d5488f911e50da847c73f0e39422e33d8b78a1030d7c589507f8cfa19fc6b6507d917e229485c507b905e0e1a83bcc530ee6305283ac2ad04e141c60128238a0db42b428b4d278ee6349a831c3fd0931417628d905b90f622ba828c3fd07de18ea827c353209b078c09081aaa097236c40a88750616412638285189fa30ecc7e85039a072146281ecb3306ba2c4a469c5090e3922ee46988baa06f13cca1b92550a2d40c61b18b88911f223ca264ef79dee063a802c2eb20091a8e45b88bf0d4540b6207923aa04f0d74487502186be243a800c81d121d3fe6211822f0c813fce567812f1b4917be2c585ee9fe301a495c4fef86be31aa7f2d0390a393f8e33f90ba9fb7083c15a82709fa31dbc39e8ee49f971cd43b74fc78236054a7d2c6712a993e2e07f95229e8316fc50a4f3f81ea4d62796c1d9253d3b7607f93a08fef07643fb4ed781fe48a209ac04d0269019608080649b5f1d7ca8d4a3b81fe4ada51ac2a51fc928be07d81f2945713342e64a2981fe534227ec57d09f928760f694c694370aa4a164a0f83ce503a505c2ab25d51e0e07f8782923f024448f45238d76148a4fac0471dad27ce2308edc93df5694ad349ed83b636ba4f4c04129c9279607c939a93bf16fca0949dd808a50824e9c0f927d10966154825891cb040c47248dd8202237246bc06d11ad235601e88d4912b16e444a490580c62412440c4c9110125c60f3832a9273011449c496d8b8a55c2261c5bd098525a6338949c82b301a40ac408582160212329c2f307211016329840492cf050c857493b86ee53ea2d1c1e70b45200e35692428b0b0ad48f644e3a2b6455422a8f2c84ff138c35a827f0d6e28ac490893b0112023c04686bb12da087c14085851005255624a8493006e0feca2e826e912b068c2d648058ec6068c2d5871b072d1a86045808d2881138e13f89211276023c044808d0d4228d427186bd1452087c140880310c612a420689de8d43248449d827f0d4220144aa486589be217e15c80ee900b1af4044808d128e246c4f78947043e246a350c08f01121b143608a2b287a230c2c2c863095210344f244e3946a))) (q (ReplayFast.packedGroup 6 0x41b61d993eaa0c71b243b2505ba5c613a26bfc5bf17af15fc2fb401d9406007251fd6090869288668c8d2b1442339a519c4731bbd288627989ce942f30643ba8c5493cf100420789e71009280e2eb90b0939f103c33f90069363162ca45401d942656442df801d07660f6c1ee8391055a09ac0118029136226dea719637039526c62df90b10bee176c07780af8152060c068401d803a1cd405789b1136e2e2439a903716a526de39a8b6093631cd4501499d860a1dd44e74969a50625a2057c73509121c2424d899d2bda58544db873d13621dd40578d2894270f0c0ce839293631cd43849615171502be6958d250ce202bc803499d9a321dd46bf401d8b7e00744d08a032bda26c4509899d142e2f8c6948d89193a1044836914a942f17f481b8cf7178e35ec4e38c80942716fc6c98bcf1b4634142fe89c7133a32224d8c01d1342280caf6848916c2284c39295e50326285c20889b0942f42c42e38595112621dc21a840f1a71284e617903720ed280e2448b769377494c84b49b18a2e21cc92996330b2926862df925892df19bc30cc58b2b3500ae2089630803b1224ac8801d136257b401587250ebe2bfc4dd87750c3206744de89cf0db220c451c896f1342285c4f1c5fd138d20c685885db01de02a441849cf9ba62f946db905b193e17f4b0349c78e6658148a54619a75e00a430c49bb936257b4015872515fe34146948d110bfa26f44dd8c6e937b16fc4ce49bb8e660ba446580af881e339a015c9b12bda12249bb95912c2a579401594b30e3a0efc1e085f913760c14057877517ca327c6db960720b502be2fc819d2c2a1224ac88bb91a5631bc4e78d11043e1ccc17493bd107e02bc45689691a4926eeb0a89b72b224ddc24495e5005652cc1e0871d033a26c4af689bb0eea28fc62a93bd256e546c90c95d893771c742fc94b3078206740c99615091256442df8d2b139e34a460c93bd256e02bca8d8d25243219c418d90072be60704afc49b79a0a1dd46d249b1893612242df8d191b8236646d587750bfa13c46bf8725188a257c4ced4bd12d70efc9da817d0bed257e6499607278518661c9839724820f0ca6485db2161007624493772b2216fc38f95f727d2579401594b30e3a0f044de89b7003a18644af877512d6284c519960b1339257e4af89c71326582c4dd4619833a1c7c2449591277a02bc30c8023131b10b48f6401d89e616fcafb89b10eea00748808a0318a10076014801d131a48441ad89e294071c7ca5983c10e3a06742df95f70912564488093bd015e3134613840f0cea401a4d8c5bf2bee26c48808c17140630524d8c029003a25dc90889b106b6012a501c4f30e3e1c742fc94b3078206740c984892b2244049de80af20c6304a4dbc9bd2b224ddc244871f2bca00ac9f485bf2bee280c4db8bcd0eea2eba4dbd59126ee1224af2802b0e3a17e410f89b70eea321c8aa8d90936f56449bb84892bca00ac38e85f929660f040ce8d03136e318467c93bd0e660ba427b80af107e33fc4568968940716fcafb8a210eea30dc5019100944326dc8808c0a937b56449bb84890e3e579401593e90b7e57dcb1c89bd25ce288410f8bb30eea2f5a973cd150eea36fa510ca210eea36a49738c90944331949738d06937b16fcafb8489137a1dd45109101188526f624489bd2202303ab1cccfb0eea365ab1bc3b307b658d60c185f6ac67171c8585631881e34ba831c671200e57cc2008479100902be0ce86132a3602bc85885db20c603440308804abdb13cc27b8d92a77b0fcc1fe8804a56f0534b015211846e0c5a880c7250e3a067424495912bda440418d9219046e009403191eda56e2012880c725029a42c42ed9063277a2012015c19d0e26143c01583f307f6201444ac3c105720e42402c5bf097a02a490890b0891356442df81a30baa0e4c9d791ed112a44041e08029100a490424480ee913322648f152638412498ab17d24507c1165e34e88990b2d58b6376927cac5713dcb0e49f793ee189a467c7430e3a184630888ceac3f1cb4b0f53c1a78200e220dc41b0a5958a6031842b2c4f00dc11b5625877e1d049da52a984aa0e341ed83dd06b60b049548308ac474b8c272505b98aa452c64f4ed388223b4c82d8434ac431a5c3364d7f9b8658546bf507da0fa220a442c2a11109587e174835f0f0a232c30e88d90612188c3a8561d85d20d7caa7561b86b6553ab0cc3b30e820db49da56178e66232ab0ac6bf23e11a2639b8688abd342b428d462babd218aaae6d5cd1025584e92283dcac2310442078d368a8f13dc2a3560f8ad6583643d8434ac17087c97345478a8e1652503c7352b361d6c337835b140d4b9e17485fd09e21ccc383883f103a22b418492e7143d582682d862aa9fb1eac44f85c8a76b0be49da89f8a6ef00cca7e5155843e0ba427b873326ee4552b03c7332c0b0ba49bb5603815e0342b00c40f1195469e33791a6abff13dcafec2e90e6622daafdc193038d57e62008479097957de35f938e910717f434f45e5843e2892244c5e5091216b22a3c8830a8d57d626c8c9b093157cea1b95f191321a729b8c07526e157be01b850eabdb0f0415c8652abd7146c82d90b8894b11f42525243843e45ea81bc47d082210d481b8879032622e49218396abcb4ebc1cb80332bc957a692988a6abcf0fe422655e5806e) (q (ReplayFast.packedGroup 6 0x190c31e860b0851581e38c871106a558162c0958cabf34a943c755f78cce1c72af9c4f30a3557963a2866ca2931d148ec91488a0713fc2819270abbb1834113863c8dab1b2c36a8270ab67191c5a0554985fa49c287ac60d21e9068601c81a12a9156a614d829d05a209c2ad2c2332b47081c6d454b985e252e213ec25704f92ece5d995a18ade15cc66d5599a20e3f8413c9150ab2320744718750aa9f30242058c06aa3717442f84501883e140429648d38e86234aa71c093012a0e5a87ac6bd21e94ed604b93b4a97b07b41c9548b8926182c832545f84ae0e0a831c6090c7a418ca1ac0630c754a56074929493cb01244f253e98e32082caee53d385e60c629e1c1e524e14ef60199434891336ac2448db4a76b0fbc01c5377892e182c1f78640a1eb008c01b90f4a697056c0078856a5e304440ad52e785ae0a7295bc4d1239d4aa616b829707ba49b615b8270a4b70fec248524d8b0e14ba920c35102fa0d62908c1691b5251c48f6c2bb049945de0e08190a2d7136c22351618a7e53aa799cf3322d611548b8515f88a63d4a6ccd5ed25e236628a5c745229324d438e5127807e01ea880cb2306c62bb2871c8a30d3d40c61f6903698a740c462950dd9fc62ca2854d59915e1425e1aa9087824a1c7279bc45908e63cda842c74711a541de31e8719062d04f609e8038a0c7182435992f30c7940de17a82f7007124d617d8934a02f07ac0c7493585fa00e2025c04b12693fee15e824c9fdf01acad94fe386c62bca77cd01906360bd401c4ed38e8e142417e871c9b8305a48af85610a0e111a6d4c74724d9365e0598ffa9b23050c18e4d8fa2ee45841e890e2879b0f341e790dc8f5301b43d44d898b7e4e3a693c11d023e1c72683c6bb0ec933b60928358993b080c3fb4c91814e0722635c0ef014e3d02632c2b305c5313660a8c4c98c31c84628c6bb09f13136ad18afe988b1fd43ec4c15ab4256921d7c3af27a52fa62858492855b0ab41704be1987e15c46134487a41a50ac24392149793542c5da4bbf979215cc2b78bbe97932f242b88bbc976f2edc2b9856f1a9d2ede6a185711b1d2ed63b8877319ca343c2b68d02976733642b88cf8973b15ac4bb4a39a95e0622510c5bf270600724e3d5a9061126f68438ef908b642124dbc5fd21512676339867d1899264e3b88d268f8f09ec3e3462b8c56478a4c6c21f15c925de2df85f692d70fb422448058bfa1a7230ec6810cfa2d12244c47d1af5007600e82178b7e02be2c385f6803b122410b801d015e18744ce8489297e0ecc0c981a307b60d6c40282e70e2a52342e3896b09e6165444988170ee231448a48be092d71dc46df480587660f74a5f81a3033a16fc1c882ad04d6008c0148037136e541c4c6461da36a1222057c489042e02ba10cc8db0ea1085e2df861d0e1e271c3b240af803a1dc42fe848920da52fc37e96190326068c05782e70e2a0bcca4685c7042e20c49268992842f2f346438c371b2e364410f962a815f12241d983dd297e068c0ce906d2c3200743b8950707221f24156826b005200dc4b589771062264c81b80af187231fc8589215174a201410f8401147d02be1d983910412085c1ed95070b7e30b485885f70bb602bc10c4993988630e46484977979a321c61b82e9043e4aa24b5d49b091120c627984f11b511876a838a1307660e441ee82d304d642c4014925a89130074244871b05e60be441887731a0241dc30e483189120be4179870f05ce1c6c00e85fd10621dcc4bb9615212e25ac4c984f318722e7462f821f1da5264e5d98c6519da087c89349778ee61dc46368c1720ee30e42798d1692d7303c5f48c0909e61cb480b48318bfa1224179871b003a1dcc83b896a8913288400e8489147226f45db88310ee6187660a8d15176a31ac10f8fef05d213cc396830910361874b06483194721dcc4de8a130912564459584f3206e25dc61c89931062317a61cc5fd2c3d25de604897710612f8e17485e4976f00749a5801d1442122451c85fd0ee625aa418c6bf0db220c24b5c5bf181633ec5d7821f140633e439584f72c3a3184a5e874112d528e63b98b271662122459590370e4a585459249bd8e8226f2510c9e70039285e3b98771176d279e3b887731665278e27984f11a0d26763b88da092bf1dc43b98d02803b16fc00e870f134226743b2895f138f0ecc37983dc92bf1c3cb0a82f905e60b9c38d85bf20ee278c4f389c72652257a4e3cbe31b12370464e8d29082244024afc5fd12be13cc4e38bd5178e452c5d349c789e617f410f8a3f0822320467b89c71af5279e6178c5317ee311420885fd09e6232c39886d1189d278e61c8a0313c5267600e89a10e1e16fc8318a0305f20bcc38a82e70e36267450b8a212a0e16fc83b94bf076652342ee85db07ba0f6c2e382b306b6279c51c80ef015e17da4f3c1930bfa3f8caf695f30b2a11e4449887713ce10d27f1cbd91b56324c10f84f10e66553a510c2f905ce1c6c6c98bcf1b46322410f85fd0e6641dc1d98d9907b657b4b0d4a179872314c62a8c4117ee17f427887330f0a229c7f18c28933b0be4179871b20ee26746e987751a51267650b89e30bfa257caf6899d1441257e6d584f112bd278e6c98bcf1b4632246828d9909ee278a8aac58b0ead452e2089616a203452c8568434a12f1c6c83bc5d528bd) (ReplayFast.packedGroup 6 0x438c3fe44ab813612aa0f7c66f08c207bab96c091012a0a64048801f012a00bc362823905295cae1b6966a9f3f08cc38c863c93573e7c4d5572981be037447c83c89e131c5478457279ed2188c7ba53e181a64f82b92c09501260efc1cc57238a4a10b2b28d2c70879235e0eb81150a7e594446b5721aa465bb2a3dc095012651ea4b7c96f12b94cc646b933113d95c7e4a689490cea24da8cdc6c323355c76a4484c0ae3700dc01a8302ae331b0c31d571789ee11f4afe88bf0d395c560a294a0ae2700d4131830127660e5c26c81a709215c4604a80972765148e13185232e1f0a6cb85c109016d17a62f4871f2df25c141ad83db0bd25c2c1af96f9076e2c22b85c71f2df22db27f1d347030d17a638f87250bd25be462045e986b61c942f483e12df23f8a2f4c7730ec217a42f95467882242e2623cdf3188e3af24bdc7210e3e5c0a2f4c35b025a5c3c2f481910a9e061a2f4c35b0e1e1c7c39285e907b6519c62645e9821601bc39282b103da5c2c4bd85e901dd5c2e085806f2e2205a4b85571186b604b42c0818aae170ecc2f4970b2c315c3e3928af2ae1b07540fc56eb88da11cc2308ead2dd63aca624c45b08ce3122b85c7610ebe547447c56ed925223e2624d6ed1d69311e22d8eb4933b0d7463e4677933a311c33b8c48ae1304440ef815aae0f081caee570596da0d8c5944fe39fc63032b81c6f50d2d5c0607f80fd1d295bfe0ff8244adfb1c8438f8696adf71c0c18456f98ec24ca2b7bc0fb00f55bd6392872100aa08e410482350ebe4d1c9a88298ade7212444356f1ac760f72b77c5fb25074a0c31256ed9d625bae03196daadd307fcb73c2a304855b966a287711a8d21064248840adc712c421756e181fe58faaa0c5fb2a815b7e0978ab2adbb1dcc5d956db8e421c8c9ad56d98ad65b5e3b085f6acab0134b2a56d5981a04bc54b459788fa165ab69c2eb2da3095c1c356cf84c6099c11b56cd871e168ca5956cb814e0a729fcc72327f15b262a692168b430fec2d08498817b016405e56c78d8a08b4ac756c58d8a18f22f5c73f0bd61dbaa5ec1e729794d4e49a9352ad87141492d4f1381fa04040828f12ad83075c0e78eeea1b703fc07d90daad7f019c07e82a10f555af63b181c8a60f4c1c98456bb876e0f7aa49c11103a2524ab5cc5b30b7e06aab5bc763053143a602890e8a49348e42789248ad5b13dca97509b8d76098c1ca83910e32049c4b886b29f335ab47cc81b921355ad637a8ee4a63709ec07b87ef10164c6ab59c6c30c855ac608d811f0b555abe2ea948cad5b06ec7cc42478556091a00cc64700315aae37284df0edd5aa615c8270ad4f58643b7509f8b8214ba7d8c40d0c493eb67d68e43037637e27d6c1b9036a37ea7cecf9d037206d47d84f9d9f3a06ec84f49ab9f5a3dda4bac9ab025e25d2809cf7d202606dc812500da01606dc80e4fada03e06dc8064f999f5a06d47cc467d8cfa2dfc5c58671170926365bf898d15fd5a962fd9152ad471dc45be467d8cfa2df433b8b78ad431dc4589467d8ce619f45c1541780aa505a18ac31507c15a7e020807a901b1f7c406569d84a209341a0926ead3700c42155699822a056ab4bd4f104d15a5626b85a529055a4e0f2838d27fd5a4626b9482ad1f083c32c824cad1b1724087858d03554c1e98382c6ad171d2434b5689854a4a5a833c1d320cd5a1e29b8574ad0b00f403d564dac9a07e21c2c2ef07095a0e01b803506060fca997c1d1265e4aea057c5bb015d211e42387a2ad03015411c82330d8a18eab3fc10303e559f610782b50495214626a83f508990066428843d00260064136567b88ae1392b3cc3ef2b9159de3608296aceb16cc2ea85aaace70af41285671ace2317c1b18becace30d841af8c0893ef04bc48746fb8df627dab37c4c909cd59b681b803902720c62ad1c36b2cd548461b582f12b464842b35c3b707b559a626b8490a9731c94a5c43b5876a0f7a1b4c36927ad599e03193b4a4230dac908482f905e165277fc2a31dfd59960e081aa80fb019c03e566384664f4c91f5661807e044c0da80fb033257e403d404f893a013ab2fc1df0a6a4bc2a96c4d32a59597626585372a59596e26783e90875596608981cf0331595e0908970a717077c9c5565587ca114428a841490ab21d442a551f8736547ab29c0fd00f55946427922302b5514e2e19452ac9f1abc249564da5aa01eab25c455237959261758784ac8f14fc51d5645892a1afca155643857253c45e955dd8cd23fea032c04500c9286e0ec8a1aa56f171c95b4ff98d8e3fe248fc1ed123d27d607b89f493bb03d44ee55978b663b82a47c6c52bb9267e2da948e91fb16ec4cf473b8e760dbc47e557380d655ca8c1c4c92305564e07d9596897f01a4ac944bd897e1d8c25e4a35854a1eb44078a34ac830744978563f88ce010c03d54158fe21e4c03c8007048528ee51d845b2446234400b8005282958f604594eaa4cb0154932563b85aa0b3c07754498b665122b1cc12f25b958de0308428ac6317742f9562b857222541ca8127035514ae2c3852aa8af1b5ca2b561b87b658661dd83b901dd585e1dc961585660f72b06c29d05360b3c138515f80ba01840e2456593de3d248af8f6082df05bc2b2916b0ac5582e268858f2add459e0b18354a1d3041c05c43cd879a459c1ea90e8ac13))))) (q (q (q (ReplayFast.packedGroup 6 0x1c8439182d105ae09cc4b68e711d5a4b8414280631c1a36bcab388c692db02c42f487230e4a09cc4b68e171bf2396470388d5036606ec76c8e209bf30a146d787610e421c8c360827300c610bc24d84c11bf2231c6fd4df98e421c940318239040e07f40148723050a36bc217849b0bd209cc3738e691db2231c7008dff1bea0a9c01f807b0f1a1e5c3fa887104b623942738e450d32383c0668df9242a1634b304e698e421c8c6d7842f09361d8413981b3039223547228e65a6c221aa722c6e711ca139c70784c703ce392a70bc7230e4a393c7358dfd11aa06cc0dd8e171c1701840a9496d81621c84391828d1cd601744b68a0b87de5b8a4b6c0b1051a39ac02e85e90e421c8c39286e71cde25b403d803f1c2e054c059842692db132439087230f2e21c4273849b084d02c616882d704e61b9c20080431d3e282c1468e7108ce01ec3c8879710d602c48098e6e81630a3403d878d0f8a39c41438e650bd21c8c39282d10dce214c43888e51cea135c705918712da02c40a989711c2e39149a7876d070239a28c3d1870dea39da705c58d0b4a382c72251878922159c24a803707c639b4365824d099610f43238e629c17073c391872500f659843c98e170fbe01640a981b32cfd282e13982d705a23a7c02184010bd21d8439187250d821b9c2628a0b1c1a37f423382851b5e01ec3cb887111ca383c26f90131c1612442c685a51bf207240e796611db237d2809c49d2cdd282e2f4827314163a9637a86d49417010c7528a0b1ce13a9602187230e4a01ec46a878f036606ec3cd8ed92802389274fc0431c9e397c97084671bf6282e50594009ccf1dcc5974e4b8e421c9416c86c126564cb4717c0912e6a0a6a505d37b0f3917a62f490130e1b060cb6b45e994160b4401987090e1e404c08c82d70e4a1c7c3868c4d06aa0934322831f023617a43908f2b006a008439186e72bba38bc0208e49085a392c23396ea9c97392c9808e389c5f1c843918e2f1c8a39c473692ab0996116ca0c87c31cd621c49c08f929c931c94880971e94175b6c2f4470d8bd21c3407d8e548e1b17a4390870d004e00b499584c7006a008439186e71d4210b474d973108ce4f92386c0eb2026046471a811b1c921c943908f2b1cce17a401987610e1a0b4450581ed1d4a16ac72a80fb230e3a6cb988e9f0f1a07fc3dc8e7b25560c7c96f5187806a00848c34e9f8bd2404c08c87250e423cac733811b1c92395407d8e3503ae022c0208067021e00d4b98878d0f721ddc23f815b07ce3a742988e9f089a1b2c9175731ac7e3a82505ce350e121c3c1a98e99049639ec0ff8a0aae43119c9f2963eae3f1c7c5a356eb88aa3acab6dc0ff01f6397aa8cc0ff08e2546427545e980420b648ff85e8ac3b1c7c3928379189a3a743238e7a8bd317a46f752f799be1dcc6b145e9a5ee1bd42f452f79bba0b5c9f4831f05b2043c37390130232046c6ec8ddb03ae4aec3e1887125ed4fa638f872506f24fa297bc13725ee040c27653e9989a379a97bc03500421c84391849b085e02dc6f584a31ba9404e16c86c125ca1bd480952e58ec217ca809c027005a1c3c386921303d6079c0954eafa5c6139a72ec49f0376397236ac2d90bd2404c36a8ebd1d5a3acc230929d1bdd1b5697288c11d5e404c2f487610e421c8c16c82d10d8237bc75696eb084e428c14d86d509814b962f48ebca02717a4809846d1d79404e2f490131d7943f60bd8354a027114c2f48eb30bd23abc6f74ebb8e3e1c941bc8c4d1d4d36be01b80251b5d3abe2f482d923fe015c75685e905b247fc75e80230e121c3c38f872505ae11a475d95dd030a05ec1aa8c4d1d4117a616c8eaf08ca113c23184671d6a3afc6f9818523fe014c75380251c5217a429894209d5f3abc9a3901321463ac42398deaa1470174b6d5013988e11642398dec9d5f1b043b087210e1e1c8c16c82d11d5e109c80984c105361abc97b83ef09b24cb42168023214609c236ac6af0e1e01d426e83ed2db603bca8480230daa428ea5e90e69d5f1d843928eb11c0e11cc2378deb1d5e5bd48ff81851cd6014c74d8e590396388418381bb1485404e3b087210e46109c03184c107de10b27dac84d097e3e7e00b843a938b0e5c0f28390930f079c2ce81ac92ff4fa411a496f824e06a24a8caeb25ca2cb24a4c45b089e3d32496c465238d166e8328426895b12b42cd9690918325bc7da892d118224de3b986d1138923067da88c10d7a19bc494893711f2568c7da8929118224b400f802f0466434c4a64937803e00bca3d8f9f29c524b64b7867b126d24762ff9532918325fc48e97331f6a25bc4a4897f003e02540178987060a087c11d971f12661b2c4a888c12026528c49682570e9a43f2809d721076623e2460c36d11820eccb9050098e5a58724c3d7331266261c491497fae6625fc7da4987803e00bc80489869f6b24dc4b7868312ad3e8604d8fc8931713c42b78518930f5cc411b836892ff24a449948fb930e23ec4bf898b08fa3e82301c603202527263b986cd13913e8604b809101263ed4b9b90a303763e82b9cc9b508fa2702b9bc0970122024c7da900ea7ab024404a93d4ae6b007c0178238ae671dcc4b749cd8ee61dc44e65731a8f623e4804c92913362524804896eabe311f4af88592ae5f0aa43c050e38d8e47c23fec27d04ae) (ReplayFast.packedGroup 6 0x1bb42754e2d857213643578ee50926125401b8e2b8b3e50e41354e2984ea0b22713d53b23fd389626b85a09c474aac7b24e2187121b7473f4e1f811a56aa70ecf6d29523d9270dc4cb1ef538660808f669c2f16949174e15a57a3b02709cf65039e3d9a707cf7f1c1b07547b34995800600444ca4e0781023b02702c53102b5380698f8f629bf759f47b64df9a9f23db26fbc45b1ef537c60bc817d1d82117c7be4de99ece37860ea81d31bbb3dfc6edc76d1ee5376607d8f669baf05e47b84655a8d24b6a327c6550c9d36be36295869b1f029c0e5496d92da3d2422d91b892db113c22a8f5a918f3e647d545518aa2152c38e45598aaa1564937470d9ce239ac2518dfc8dab3414551812f183117a62ae871c879b24d4a38417182e21d1c2b1430789ee57c2168c5fb2be109662e284ba84430f346c74201a9aa410a0acc15920a612847bd4159894612747bc40b18702097200cc0b10032377400c871f0e4a0b5c0ac8379189a39520acc01902b20614b6c8e6082b3006472a96d7063e1b5400c85e90e121c3c360817b1c5a0d541a98307268e393c70a87610536072ca708e431f5a4aac9c693be803302c416c82d700320c7c9f493dd05ae1c9438f8019063e31341bc8e1d04e6056470280b127d21d841008e3502f617da100c1bb008a074479f415985ae006418f80b10441006605882d704e6006403982d1118e4fa46f78dd90206074438681871bae0ce4a12811102b237a46ea87bb050e0a349628de31bbe08046fc8259098e13346ed8e4b03ce37c2386c7090e1e0b4416b80b1118e4fa4b6b818306a60064039870c918f006418386c1118e59f49a3829a918f0064b6b818505a201cc384870f06a61c3697281ed1b5d0c1e02a862285a35b5c00c80b105a20b5c139817b27d205f40bb83491bce375c6f483cf03a60c1c6ef92e10c46375401d87a0860f1c941838aea8dab014c16c91fe8c3f137430f46238e421c9410382388c3f577433480370899006600c82d701623784b6b87090e1e1c7c39281851cf643f4626401981621d84384870f05b20b5c00c80710c3e4fa40b28e4b01c25b5c0be835127a217ca30fc01902f65b5a2a0c1d10a6e057a08bc4cb08ae13aa00cc01901621d8413981170a8237646ea94252c6a375a2a0c019022e0614b6b411781621c24387871f0e4a0b6416b827306aa31349f48e051c6a50949ee8e1c803302c4384870f05ae00642a0870f0e121c7c39282d706f20d640588075050e137472581e5268e37646f183571bb5006637a86d5050e02c416b861f022e4d1c6ec8de31bde37b40e882a70206132c00c41179be63a3c7208ebd1d6a05fc04682a703a2040c26581171c51187e384870b0cda1c3c1aa8ebb2c3a2c3a2a0c35504434d1c9f4411782221e02058c6f5044203ec463872505ae1c7c1bc811706760ce418f870d050e02c402085e904e61b54b4f878d0f1e1ee495387e70a824fc4b7f80cb0c8a07fc93f82231c663a3c323815f0c463a24298896b1d0d150639187251c6205649558e191c8e07045054221918e1c9416b871f06f2045c19c831f0e1a0a1c0588e531ca20a9c9f880ff1cbd045e39282d70e3e231c1bc831f01620104b6b817d0306045c72b8e151c5a077408892bb24461e4c37a86d500fd045e37a8dfb118e1c9438f82d72dae05f408b8e370552074c07d80b104020234387870906f20d64039870d008209cc36a8e412d3e1e343c7807d0fea1f9c26382590446392c715862303ce38e471f896d09a238f208bc0fb016237ec100808d0e1e1c2439282d70e3e231c1bc96d702fa0d640398183063e0d6c020827303a2380470f8df70552384c37a86d51c525a7c3c6878f23f21fd43dc87e7098e4ba495d815f0442088c725837d022e4b7430f81e71026389c2a087849c0303ec058872505ae1c7c4638379063e01040ac92230f263a9403d4dfb8e1e1c2439282d70e3e231c1bc96d702fa0d640c1831f0e1a0a1c05880410e4238cc70d8e5302b203ec911879300f61b54349865d1d16116c7444df9811a5cba6fbc201063e4aac3dd87c1258a4a0412c8e1f067249fc70c48c78e1a17a439187251bf237ec72a8df71c3a03ec7508e35141607440d980b303e64b544634dfb8ec21c3404887090e1e1c7c39282d905ae31342fb85f31bf605dc1a9835503da4cfa6fdc76105ae39242f987250e3e31346fc8077030e3894038816508b6392c26d8e229bf301dc09681871bef01c43b085f303d636be26f8e4a918f1c84391963f1c011c36058804105ae3a946fc80ff00f61e343dc88c71b5e1c7c39283790e1a0c7c6fa96d702fa37ec0ac8df69b5f392470248c79bf203fc75280b1008201ec3c7879b05ae09cc4639401093636bc7248e069b5f3a9413988d51bf203fc058804100f61e3c3cd9401118e1b0410d829b0ec236bcb1a8ea504e637e407f88c7093602c4020807b0f1e1e6ca0087210e46109c7104daf893606ec72e8e5907de36ba703c7210e4638062138e9a9bf33a9436080b104360a6c2f487230e4a09cc7008e0702a600940308e0d01e6231c24d8df91b5f1abc6d74e07836623547064e019c4a3a941398e0d11aa06ec72f4dff80c610ba6fccead09423ada6d7d5c921cd282e02c815292db01743908723141502c616882d7016203ec0798e4f25c237ea058cea50162)) (q (ReplayFast.packedGroup 6 0x386c2204e239f02388c7b746eb8dd623728ebc5bb0a59388e07580d701d21bd432c93d90dca53e49e5483981161e022d0c0131eda110c32294f8816320e476080fb1ee6073407580e900ce37d4711831f24f23da40209673049659f403c86450cce19a40fe8f6d0f1a1e449378f770552394c3fa942709a63de47bf85a103ce1a640588f649c473b0407d81cd1c463da4020930100f23d943c681e70f723dfc0af85310a7e187c7bb4e239d8203ecb838f7708c24e340408f7f0f1a079c3dc8e2290733b047b981cd01d23dbc15291d7063e20e28ebcec11ee60f4415280fb118a3da4020930704e609d47b6820f23c2475c1358f770c8a1abca138f78a72f59f40468f6c907303ec1e8883907514e3607d853f09a628ec7bd5381863e092a843c26d10ae001cad84955841e3db41038f69005e00a48438669145225547bb50878a6200dc22490871eed4dee1078f6d040e3da42988037005e00a49a593d11efe14fc7bb866908914d2e1508f6f145237722cdc1e902e5055e18f807700da132c07f859b0f1a1e4442492a702ae4dec7b18f0f1ed60ce4a7c8f7326963db2787c4610c8e3c3a9bdc0770b361e34424815708c20cfcad98f6a8b37116c07f808082af132c76080ff0c8a116c03688c90882004c004801700f61e343dc92a72702166c7b1853f26f63dfc0ab88570eda3dcc30082a91bf63daa2cdcec108b603fc32288c9001201ec3cb8871262a3de41f184cb088250647ba866f02fa3df4b3d853309363dfcae496910c1e1a9ca3e859aa7030c7c9bd8f63067e0cec7b582471ee54dee95d935583a23d9a9a5c1dd1ca54cfe08582af049a47fc7c0805500ae570c02b8f7500aa5c9c59f84651ef53b8e265804108e638cc3cb887101fe1ba4275482581fe5c321f3c4c907ce120a1d2cf67020601bc1d286450c8e3e046f08f79104a042c7b782a307aa3b8c9aa87f0904b136404b82bf27a203bc7bf81e50a7e3d94045835729d63db415196b51edd0e960ff8f6703a201bc12287f124464d540af92bb07aa14fca628f6f1efe024c08593d0864b3dec0368f6703a2132c081934b1ed60c941e7839b26aa213c99f87c10f7a1fcc41287dd1ca60d940f88f6d041e0ad41d2819301161eac1528f6f25be3fec5e986450cb21abc7c08f7908b20fa421e43a5837a1f44413944107494cfe7b381d100da057c95d853f001e53147bf87ab0126079c1528f6f02164cfa9aacf67020607449af534b864a07fc15582410fe21fbc91192c92667003c95d531f87f2111a974c2bf0fc2137401880eea5cb0e040cd52d583ba01a419691fb25924b4c3f78015049147ee0078011272d39d67b186450a62080c73a82bf1ee539d614f81dd1ce947e60e881d3230f3d8c71cc3491ee528a604686691eee01b432c8f8101e2036c06b80d901a628a47608e691ef63d9c7b784cb0dda0a8413a927d059220444388e39022e3df2514c6691eee19647c080f10082118403d8a290f1943f63768f7a94533dec51484cb208719a47bb4a299ece3dec07880d7008219140468df50cd23ddc514853120860aa47b986610cce414c7b190878a7e392a829c34902e6048c843504380ce47e442b8f63039e074c7b28f73069252ba7d6cf7b0992132c2668f791eee3dfc7d5c3f5280537760858ec11ece3dec07880d91bba3dac7d58ebb04993eae078810b1d823dec7b38ddd1ed603647d68f771f5609327d6cf6702163b040e880671ef603c422d8a3b0a7e5a7c7bf87911ca6376a7d5c03701b6111a75dcdf50992132c2668f791eee3dfc2ac88509bbb02340e882a723f2560c2668ddc9c6b14c429f8e349d6f156c7bf4ea5899a47ea74fc463166d3a3e95e8f689ceb0cb448a82489cdf21ac43387bd269539a6037810b01dd37de6fb8f7f1ece03c404087930f2e1f7c43881d501e23dec730d34111c9397e0d981a88b9b07542e645a780ee0d6c0c38e4f02d23dec07880db1cba50c47bb931508b6169a72ecf7b01e23dd4a6a963f08ce4e9a72cc1d3054a215a72bc077021938ae230843d0b4f4ccc04043a386923dcc19f8f71057a0d1c1a68e4f02c60594038831f1bea025c26c80ef01e23d9c1d18f6d041e1abc71595f517a619842d343a3879e074c04682a90f564a6c41b81b326aa0e8c7b2837b035138ae15e820f0d5e3b94afa8e2b17a5394e04682a9259139462698e4a9c9f3dec0b484cb09923ddc724d2171ef1390e1f994ba9bc301b4264808f0206378422784571eea3df49618f6f1c8e38e442b8e429c7307440bd8f629bc3040c03684c9011e39247b78e471c7237849644e4b8eda3dfa724c479258612f4a6a8b369c734b1cb2d8e491c723dfa724ce4903a6376a724ce4709920fa4963843d0c8a596c081806d011e215c3ec88671c7e040c7be81170a6e1b9c7b1869502f2480a722c08f08b23e042278f7525863dbc7238f670206132c03681d510ae3912723c29f05420a8c7b6968f1ed539167b381d5089e3dd49618f6f0206115c7be8e438fb238fa71ec2a3099601b408284df09b23dfc7bc808f1ece075442b92c90fb24b1c71e84571c833df471fc1851ee20f540fc4e3dacb638e629f85331ec638de0bd8f7c9c6b05cc7b142119bea008c01b8213042238d406d80371bea11142ac85f49c6b154422280db23fd25569e889549c6703fc03d4e31820a) (q (ReplayFast.packedGroup 6 0x1ab438e495589b21aaca74491583aa3a92446c2b328ae03bc171883589be42aa3fbc2a91ed915460ee879100d216c47298f6d0f1a2124007801710ae0aac1528f6b1ede154476087f729f1154610794f90cb24cfa202c1dd00d216c441284050f1a1e4442487b902be4aec29880170c3e3ddc26588c91ca619146fc44058b6237d4b1f8f7507e601ec22d847308e23ddc7c08f7d080a19742a88448904b0774004800500824aec7b487c329ea214c3fbc6451192410a3f8d3931ef918061e89688810b137400a82b31cd2007c04245e3811e13342d884dd1ece01bc00a85352ae63dcc15f85e31ede042c73492e911823e022f1c53500d6023c0ea84cd0b62005415192910f5e53ac42681b310765a347b2404f854604040e881ff04861fb43f892811086227c0278f7f099a331c70f808f1eda3de43579217245e15de298858d0b91013e26e854d295a5b249cf84450cae3de47ba83e3009e3e02276ce531ed911761e585b11ece075494c88248807005432284031ed60abc26f92868807191426585b100da005426f82b30dca1db434c8f7307524cb40778f6d0126080c3fb8f6487530aac0388f6303ba0cb4aa883cb075220d441b87bd26661eaa1e7c0151ece4f846f08f7909ae0c961598e68848f023413a927c81c712fc21d407f80fe038c7c08245804a02147b78e471ece04041fa8f79011e0fb47ba83f7006a00546fa8f7b097a056426482451efa118c27289d110d2219c42c88571cb222040e881cf1ee616347b18f652746156c0b990a72785091632b94ac81c701fc1fa83ed1eea3dec25e815908ca2cda03fd16b00fe031e3348f6a80ff3d9c26d84450ab63d8c0e8853122d619146ed832d122a091a00ac1cd00fe3dac7bd80e31eee16c47b380151efe07ac0f681e71ec63dcc7b294c505560cb4045878109924cbc7bc895507ea522490b86cb0bc6485200acf7b064a3b047b384cd0b6201fc7b5806b039a00547b181e903c63dcc7b282ab01161eac3ef81f9079e375a00acf7b099a3d9c2d880e31eee01fc7b580eb018e07947b982ab065a0054322844b291214c47bc808f1fe1031e1928ec1018e3dec06b82451ee206147be929d08c63dd2122c07f1ed60c94760840305463dbc9a88f6903fe3d947bd84cd01c63ddc0e680eb064e4ee43e087c3250220ec1228645089652242988f790b1e1722201cf65011653147bd84cd064a3b042d8807f1ed60734b1e845d0f010c960638f7b01c63ddc075846708e63dd47c0865723e9031e03f8f6b1ef6031c2668f7f03da3dcc0f58f63065a3d9c0f394c501c63ddc2648f7907ea16c4300932f0f86255443886e709da126c84a85670d96178c22440c79ef607347b380c71ee607a40f281ed1ec653147bf83251efa14d40ad87c310e2223447287710aed0c967bd85b1064a3d9c2018ec1018e3dcc0f48f6303ca53147b2807f1ed606147b8832727724cbc3e083d525023dbc9a896ff1ed1031e7bd85b1064a031c7b3807f1ed601ac0e682ab0f561f7c00a8f6303d63dfc75286e703f2255606b80e907960f441718f6e802b01fc7b5806b1ef616c406381cd05564b243f7832d049200543c040c79ef616c40718f7700fe3dac075808f0116031c7bc8f6507ea078c0f28f631ee64b5441cc5310889100e7b38f7b0b6207342018f7f01021e4c3cb87df10e23982375c77511c916c60818f66864b19147b380e31eee3dec03f8f6b01d6111c225948907da0fdc2988f79097a023ca6a81671ec655cc7b981e503da3d942d88f7f0b1e34ba071c07f1ed6038c7b181e91ee60aac7bd8f6702060c94760845b09961de47bd80e31ec63d9c08181e31eca022c0e6807f1ed601ac0f48f73055607ac7bf83251d82116c75286e70c8a191c7c08fcb0d290c960718f6302f60c921d2c44f279d0c960718f6303d617d2071cf7b099601fc7b581cd1ece040c071853f1efe07b40f38f731eca5314155832d1071038e7bd8f670206132c1928f7303ca3d94b1e807f1ed60a8c7b783251ee63dec7b384cb020628ec76080e31efa01fc7b59351030a3da47b8832707490c967bd8f670996040c51d8ec101c63df406b92bd1ed20c940b2c1851ee1038e7b38f7b039a040c07187c30f7a21c43ee9341022d038e03f8f6b0a82038c0b2445d864e14d47b881851ef910fea788270880701fc7b581cd03d607b47b18347ab063dca0b2c32d1ee5038e0e681e903ca07b47b194c508063dfa058c0fd261101fe03f80b11d82059421f40b1816201fc7b380fb00ce07ac7bf81e91ee6073403c879101c659f47b68e5302d713347bd40e382ca01fa058c07f01d2038c06e8df50082010c7b48f75040e09341258745068e05ac721407f80fe035c01191ff1ece3d8c76080fb00fe081c1078f691eda010403c878d0f2a1ee4407845d1ee602c47748e2288bb07340f28955298a056a21fc0d701d2389a1dac1e70edd01fe074824d0cb257747bb845d1f0203a4125831f02ca3d8c03f853f1efe07b40f38f731eca3d9c95580b10f824cfc40786eb1edd01fe074824b02ca3d8c7c0831f049a19140e6815f0f86488c4298793076a3b04230807f001210fa1dac0e904963e0406b933f030a3d9c7b783b51ee20f5494e8b2308a63dd222ec0e9049a19647c095dd1eee092c18f8645039a3df422e81651ec614dc0af87c310a6) (ReplayFast.packedGroup 6 0xd401680270042066c7b1815d065a3dcc1a682490c8a031c2e7831f002a0c9c7b881651ede0f641e494ef1ef616c470f8f6d29523d94095808b0a1209b40ff8f691c4211120b2c19b1ec6059476082490c8a0d3408780351c321374a0a92230645173e15882b71ede3db470c8e1e8b2319a4124416582ba0c7c0cd8f63006a0084019807f23fe036406d824b088a489c7b585090ac60c9c0b240c7818e3b04242c07f07a73dec2668f7e818f030c06684c7049219140cd8f63069a043c01a84450a62056c9119415018d0e9e1968dda864720e40ad4249806a111c0cd8f63069a043c26384db09aa3dfc7bc8f7b03be023c2d8884d006a14c4224415d82ba136c7bf819b1ec6131c0ef8f7b0b62043c1a684d51ef2023c3c0415d9ef600d42238645088a0d342d883a71efe15347be807f1d820f4c0ae84711ede1f04911832325021e4c7b5807b000e09221e9c035088a0e9c7bf854d1efa057491184710f260e621d3c5b1006a111c32284450a1214c40cd8f63069a043c6fa81df099a4b4c04591fb1eca3dac093866287333864040432380660abc191432f80f6001c120415d83363d8c087853102b90ca64ca9220864719a4126425d80664e020dfc31f049d066e1a6810f006a37d40908123024a3d9404581bf06520acc15f82b9057a3dbc7b98f6d1ed638641c0806b065e066c7bb8e271efe17a47bc89ed09a24a820cdc1bf05663dbc15e8f6b02423d9415f8f7305723db41c08e1906520d340cd927f06463dc40bc8ec11be202047b3878d07a220ca0cdc1bf057a3dac03581211eca0afc7b982b91eda0e0410182b31ede386419480ed01160d3408780350fda1fbc96292a5259209740cd84cf0d320e62197c1bf057a3dac15c8f6d04060acc7b78e19057e3dcc07681211eca0494091834d1bea19149fe8f77065e1f3412143998b1a12647bc43298242384a0dfc02d004e005419480ef01e206fc7b983991ed601ac0908f6501160494091834d021e00d40198df50ed21db438e8f7f03b60e9c7bc84d129ce163c3d587ad0f5e201c3df889f2502216c4f685cf06f614c41e982711eda387c93f8645063e1b941e486e7079649141668f6e87a71a64307848508920fa47bb43a78d5639fa194c3991ed628a4263806b02423d94045834d09be13647bf8f7903b6163c3fb87aa837f0e647b5806b02423d940458123069a043c019839b03b228a46fc87bf037e131c26e84df09b21ebc7bb8f7f1ef2216c2c789ed07d20e044e88484837f37e43df8a2902423d941cd83991ed6049409180331bea06fc32293fd1eee0cbc1948f6c865f07641a6810f006a080c1c08e1f2562066c26787ed0b1a3de496284990d320972194c6db0cd506fe6fc87bf145204847b281d907360e647b581250246043c01a803312aa42140df8f791cd219ac90a8f6d0b1a4b920dfc035210a28a40908f65069a07641cc8f6b00d6048c09289551bf220dc3df839b021e00cc6fa8c9d0cd63db43b383811e5a286c38e819b074e0cbc19485f90b2222dc3e983d3037d32760358df50d321d9c38e86ad1939421651481211eca022c1a681d907323dac0358035024604944aa87af10b637e43df839b021e00cc6fa8f7f210a3de42c789ed07023db433586ad0d321c7424283e91eee157422450859eca39a473fc499092616dc2d54e6980d61a643578c9d993a3db24aacdf51cd23dfc26984d11eee3de42f4c44912aa17a2734ce271cc3386c7bb4e278ab611226fcca2902423d940ec83991ed601ac045812502460d3401a8df50f5637e47bf8f7b099613247bb8f790ab64ff44284e238d561d9c38e4df99bea134c7bb93fd2a1128a62d88f7a93a31a643358f6c8fef227c2e5466b872609c21ccc1630731198e331866b0e390d361a686db13a20a7c019824c873300cc12541618fee05821a6c9d1053e043c019839909ba137c26c8f7b1eee3dfc7bc8a2904a60c7c663834d1ec614fc9c587f7a44a596a1a6c03313a20a7c51482531bea0484092834d06923dccb2187f6998f116c7228ec094531b841ccc9d1019e030414f80350042009c0168033002a37d4077839904e23db415082a91ede3dcc7348ec1049a191432c86610cd228a47c08f771ed249e418f914b069238ac0948f6300124c047b24399805a0a7c01389d1006a00840198df529de0e641268bd38cc257da1ccc035005a009c01094ef06f6274414f810f0066049428681291ec612647b28f79073219143348f7707264cc4725439984a60efc5e9839893a3030414f810f006a0084013802d006600547b582ab05460a9c7b98f6f1eda3dec6638e691d8227441bd94ef071a3d946fc826b1cfe4cac7b4876d0dca01047bf87691c46143424c8f79261257e44f64e238c8a033c0608df50e3a4ff43278f771f02116ca138f8b1ef2126c4e54df99ed60aac7b98e4b1ed60a9c7b686af1ef21a641558f7313a20e347b2837b019e032c08780350b1e27b43e7885b107612142e483e90a6250847bb49d19ed60a8c7b78015005a0a7c6638e691d820aac7b980271ece03bc7bd82a71eda033c0608035006637d4138923f0d5a0b541e482fd210a1db44e886db1efe04942248f632c8e3dda663cf6b09b23de426f8f7f054e3db41558f73019e032c14f810f00661b74138837b071a3d942c789ed0f9e20ec2e549d18ed2)))) (q (q (ReplayFast.packedGroup 6 0x37d415181ff1c520b3416482411eda0f2c139831f10060f24225844707125752064c01101c63e040428f6f01ce3dec37680d91c3213747b394ed1ed601ac151804f10de203c0648f6303a252242258f790a621324737404f8022038c7c080851ede3dec3768e1909ba013c22342459d6e3d8a008c0e31f0202147b78f7b0dda3864460806f004e19143348f6b0546004440588110fde21c412181fd03fe3da402a8039009f0fb41fa8f751ef211948094011848a3db40428f6f01c63e043348f6b054619943228f7b0dda38644608f67004e37d416680c905920f547b182731ee209447b4804f00223df2128c06f00aa0824979803906220fe2122c0851ede038c7c086691ed60a8c3228f7b0dda38647b392b10fde202c0648f6303a2121470f40e7810a3dbc26e80e31f0223047b3806f002a03bc14f82bd05720afc7b58f6d1ee6080c073864504861fbc4058ee91d1d039e7b382bf1ee6074c15c8f6d011a02147b780e31f020af47b5806b053e38647bd86ed11ba202c40387ef10ae49fc26484cd065a3de47bf8f6307ea389a064ce191ece0b341ea8dd680ff0a8c26584590c8e38c443592c70fde4eda008c0111ece0744151806b01c63e043768e1908de3a9403f40119ece0744151806b1c32038c7c0808f019200447bc83f509aa039c7be846f1c6221ac73787ef0a624dfc12140e7811e3de426a83f51ece038c7c088c100de009c6fa92172912489c2a5864524ca013c7b440e39ef616c47b3837d1ec6074403483991ede391c0718f770cae1f84a448037048a3de4aee8f7f29ce3dac3ec85e31c81038e7bd8f671bc23de41be8f63004e039c29f8f7f01c6022c7b2941b12e1038e1cc8f6f1c8e0df47b180691ece07447bd85b10996215c3ec80e31c81039e7b3837d1ec63dec2d883991ede391c0718f7d0996074425f83cf1f6a039c7f8844f002e0c7c7ba8443253a19140c280d904a23dc41938f6a879f0e647b78e4706fa3d8c7bd8f6703a216c40718f7d001e056c3de87dd1c7d038e26581d108ae14dc07180131f69038e22b80e2874f485c2bb856687334f847bd8f67002a02141928f771bc23de203fc07f1efd0df67bd801506fa3dbc9f08325074e3d9c7bc8de11eee154c1cc8f7c8757154c2fa432589b20c921d3c17b0bea3dec1d38f7706fa0f3c7b743a782f63df490b8f7b07333de41be8f6f25863dd425e94d51d3d0df61be8f7702f601fc2fa437d9bae0df422b8e3681c7074429b80e286fb3d9c1ea835b05820f84591434d8996113c9b9432f9ece132c26c84df1ef23dfc6f08e451c623e02123cf771ed60cbc1238f68865f0a8c03685b1098e036c013801509b2137c7bc8f7f011e0fa46638e0d0f5a215c96492810f1a4b1c21d8e35063e0cbc70a4247854613647bc84df1efe331c04785b1098e38f476080411c1a01f211fc4d91ef2137c7bf8cc707d2023c0fe806d0b62131c0138015047e081c1078f691eda0a8413a8e0d048e1eb496488850dda1fec96394b1087610f434d8e350a7a14e429f88b51ec60df471c434b83be07848c3434189ba0cd400a92868673005426d8339055e0cd49434339a95a3df423884db1bea3dbc19c844d0a62156c2ac8f6307321e343dc824f049a0c7c15d815f03ba3dca19cc0371ff50cd679d94f51ed201047b38f7b00ce03c406c91f900f21e4412694f91d763db47298ddd230d0c8e18f833f06720d0419a8f63080a3dca15ace1926c109b61f68e310fc23e02124d4891ef108167b181dd1c0106fe304864083370fb43f0415d855e57747bb824d07ca191432c8f811ef616c42658e2a818f0754a7340279bea00d40138f77018e3d94093812902ba131c26984cf1efe3de42d28e2309310576514819b1ec64d540ae8f73040a392a0aec19b1ec609247b5834d021e0cb40ae81bf0f0105760ae808d05723db20aec19b02ba3d8a124cf6704920ad47b6808d069a0abc7b78e1903363d8c03482bb1ee6077442b87d907a207740fc42499452031c7b28129024e066c7b1834d021e00cc6fa8f6703a22f4c0df824904a5081601982051ed609b415d9381040a3dac13682bb03363d8c0ef80271eee14fc0638f650252049c1a6810f006637d49c587c310a628a4969808d011e004c7b68f7908860e343228fdb04a61ac41a5871c84db3dcc0138f77021e066c7b1826d27161f0c42987bd040a3dac0ef853f00d20d3451492d31ca61682136c2051ed60c7c01982bd049508161028f6f03363d8c0ef80271eee14fc1a6810f056628a442681bf818e3d9401a8033011a023c7b681bf1ef108160cd8f6303be009c7bb853f069a043c70c8f67109a00cc046808f1eda3de4102825d8d5e5aa2102c0c71eca009c7bb819b1ec6043c1bd838d1ee60cb49c592bf283d06fe26c86af04e2069c24c416589a64582063c0c71ed6066c7b181d70116009c7bb834d021e28a47bd84cb22c21e041d38f7e818f00cc06381651c3208147b74165818e097401981bf02c909760138e60818f009c7bb8033018e0aec514824b063e39440b24249863e1e02063c0c70cb23e020b2c19b1ec6022c0eb815d821e0d343c040c79ee6009c7bb8e1b0336009c15e8a290c8a3d8c0eb808b1eee01a41a687ad0f5e1fcc429825d1ef6116421e83e91ef2286c1d58f6d06f61abc7ed402783363d8c9aa85911ed6) (q (ReplayFast.packedGroup 6 0x3b049c98f7d0aa63ddc22d8080805300a4027c0111d82395c009402980523ddc00980111d82013c7b9876d1bed013e0098f671ef600a47bb8027002a05cc727831f01e20044760806703a6013c7b582ab27e23da403986450c8e3e0437a807d1eea3974b1f8f790f223b94276407d8c6e1a42039c01301e2004476082ab1ece074c7bd845b0651013e00980111d82009c00a817300ce0cfc19a8f710c8a169c1d18f788053009c00a81731c9e004c06d80111d8250c472e8e488027013c7bb807d0026136c7074013809e3ddc03e80131ec607747b981d71eca024c03a81df27a23dfa009c029009e3ddc03a80131ed6009c00a8173063e01cc3c692a724fe3db404a885e80e700a47bd804f1eee004476096e128623dd2014cf7b009e3ddc03a80111d8200a40098f6b1c3200540648f7329923db4039864525624a9c3c680e50aa61fc2072c0131ed600540278f7700ea03247b994c91eda01cc03e8f6303ae3d940498e7501dd01ce0648f7300fa01cc0728f6280e73dec039804f1eee00a470c80111d82154c7be847129120ad47bc886b09ca09b4a6a40c980fa013c7bb81dd03c2091203ecf7b00e6013c7bb802900263dac15180111d8238640648f750086119c03e8995011e191412440c9809e3ddc1f681571eda02540278f7700ea005442f804f1eee13547bc808f0192112432280e6819314c401480131ed60a8c70c80111d82019c039804f1eee13547bc808f0f5e20ec7bd84db0191055e7bd8073009e3ddc01480131ed60a8c0088ec11c32019c0468e1f259219143c896e126f23dd2073c0730052004c7b582a300223b0470c8067210d01ce7bd816b1efe00a40098f6b054638640088ec100e608147b9804f1eee01d42648f79012e4f42039c04f1eee009c00a8e4f02e6156c1e9404f9ef610cc01480131ed60a8c0088ec11c320054123845b0996013c7b68095057203bc0388f6326aa23bc03940e583be392a03fc59d035501ce0339304809f004c7b5808d09960044760845b00520a8c70c80671bd24c12009c2bd1ef601cc0148e1900223b040338015009e3e0446086ed08e603bc263801309ba3ddc11f84df09b2094c7bf8f79063e0d2c047807f1ec60cfc1a48f71146a3dca03fc53f02c2596c00288530f2e038a009cf81208619140088ec108e600a470c8012809f19640278f7700520054126823f250d013e32e801509ba4a1a014c0111d823dbc0278f81005201fc7b582af0cba0d02064ca2b1efd01fe7b7802900ea00540648f7b0b623dbc014807500fe013c7c080111d82019c00a8f6d011a0a9c95892810566039407784c71bd21eb2072c6571299032626e932c80533ddc03f8f7b00523de40088ec1262a214c3cb845b0b620202014cf7b009e3e0407380c901ca005404b93271ed63ddc26585b100fe00447608067056603bc01481571eda1abc13883b307523dca0abc4cb00223b0422d85b1054e1de2073c04f0dea3e02072c07f1eee00447608f7b0b62116c009c4d90025038e22d8e3280ff013c7c0807f01931bd4632407f809e3e0437a804f1f024f64027807f1ed60b3c7bd82730c8a3e040088ec100ce1a4430d80c91eee116c26584031efe038c7b482851eda0234153845c81c707fc0208e3304461fa43ca40c98c8a005426e807501de00c4223407f8c8a0054157928701c23cec039888c809f0044760804f0c8a01fc02788c1002a191c7bb82b326e1013e027894b009e03243a2807500e619bc784807106aa3ddc0088ec102ae3dea064c04f00e63dac0388f63019255947b840c9809e032407283d90da20b8a064c0111d8201cc7b580711bb23dcc155820480ff3dac15794f51ed201fc1a08f76810b49bc126407f80223b047718f7a809f23040088ec1002a0acc7bd804f01dd004e7bc931510a61e5c009404f89b23de426e8f77262a214c3cb84730b62004e7038011802a01bc0718f811182013c322801300223dbc15980850da603ba008cf7b0026013c32280111eee038c7c088c100de005426584590dda039c15e80ef09b20cbc7bc886b07d25942009c04f00fe3dac333866101c63e040858f6f1ef61bb40088f7708b2132c3228f67002a37d40098f631c6221ac43792c7101e110446e853120a63dca009c07f1ed6038c7c0810b1ede3dec37680111eee116426580f1009e19140368f6700de009c0e88e3110d621bc43392c7101e10f41a6844111ba004c1f48f751ee6215c7bc805726f64ed203fc0111eee038c03f8f80809f00447bb80e31f02013c7b580c900ff042c7b7807f1ef503260088f7701c63e040278f6b0c8e23047b3806f002a03240738f6f05660c947bd80ef1ef2132c22c84df07d23dfc21e91fd11c9039e7b5801101c63e04460806f002a039c07782471ef5039e0718f8100223ddc3238f6705720afc7b68f73256248ac46e40c980223ddc0718f81009e3dac32386e7010a43f47b7408580223ddc0718f8111823d9c037801505660c941718f7b01de3de41e585b10996116426f83e91efe10f40ea935f109d013e7b382bd2ce653e47fd94ed23f23db40118f6923fe02340088f7700da038c7c080f102163dbc7bd82a104ea132cb16401181ce00440278f6b04223fea027c0e31f0202147b780e71ef61bb40648f691ece013c437880f11ba3dcc43587ef0022036470c84dd002a) (ReplayFast.packedGroup 6 0xaec04246678d7a18f2331c3170e2a1d6a32ec47d11321a72323c7351361189e0ca83848bd31ae48f841bf8d6e06fa2f1c16924e6063449a95a48b9f0bbc46645b18996139a2d3c049082a211c04f45a1843e22a440a96fb0c4d164611a82390d824be22bbc03728591566b088d45081a35ca2a8c411093114f62658a3a8a7307440f944ed8bf61cbc383449985d6271a24bd6190bd6515a242c6732a9901d603a903088bb06a40d781e70b5110f67a3849f1e891086210843d1695110e1fc8444888300cc01b95b7233610b221ed3850842102c59f44219af24e12202c12f1fc9100e26285b7093212f21fec371062d0f56269853f0885030e2ba8887111621243ee843b019a030c0f943d389a614cc21d96f30ae90f3e39e876e87534b3c3b743a3acfe4a149c3439989a2532a1bec1c900b2071a1a5c4112bd50d26131971318c242421a3c69f2a2a0e0a1a1c6bb271d0d0617894b927810cfea2c822d02c10cf608d81aa8673016405b433587f21122102c22d0ec60814a40831a865f1c9481b871c86531acc14d84d929090c9619286710cf22cfa192cb410cfe2de2191c70924090b3601b82b904d10b260198021046d0af635d826305350ad6b5c876484eb0ff424b426da1f2528c1d6812129f20d62129c6c105ae1be2128d0370635092e208862484931084378418d80be01540c6424785e20dac6d442458d8e0a72121c3b727d5090612b9150804f009c7eb8fc304ea3f3a11fc2f92a91088e3909556842325b42338f52841f04bcaa2851c840b107c21285271df105ae2db950c82c31b14320415d8f6a04ca0abc56f2189039e35d82630d65035624693e2819f08ac0a8831a81931b1c6cb40c58e321c441a840738bfe1ff2027c10900b602e48f892ca8053046cb324027804e453413c9102804f09ec13b90fe802b040c9f7401380ba4ed2008c011063e03247b580291ec601cc009804f24f23da49a58dfa80230044009810d01923dac03980291ec6004c06a80d300223b040138df5066a033c7b980151eda4d2c7b49279040e199c1a180c4802b033c7b980c91ed600a47b180111d82004c0788027002a083c0738f65260200ec0208f690f960a14b3140cf80263dec0648f6b00523d8c0088ec100e6033c06580f1104a01e43c685512ae9039e1c694e1294e49c42dc8d8e819300447608f6700e6032c01382a305560a9c7b78f731eda03247b2838d29c2536c0d995931ed103260148f6301923dc41938073054e3db40098f7b05463dbc0088ec101e24ee49809223008601043c98f751ed2020448284731f01032607380291ec60044760801301e203247b493090f1e1f9c020807305563dcc1518f6f07b20a9c7b68027002a0b7c13989e9060a055c0ae831f26023d941c694e12a6e49c20aec3790eaa06220abc0111d82004c07880c91ed24c243c787e700e60a8c7b782ab1ee60f6407382df04e627a418281ff0082088c7c0972702ae0de43b4915482af00a47b180111d82004c07880c91ed24c243c692a70f7201cc1558f73019e032c06d8df5063e0cf4199815f2dfe3c3c1f985310c8a11347bb40e780223b047b3801301e203247b493090f2e21c403982ab1ee63dec1518f6f0dce1bd47c0847311ca392a064c07305563dcc1518f6f07b20a9c7b6801301b20a1410482df0d9a09aa039c073019a00a47b1801301e200447608f7b099a03247bf8f6b0eda0d1a064ce1b1eee004476084cd1efe19a419c40c5819205747ba407d85e60c6a039c0291ec64d54039807d1ed603140148f63002603c40088ec100ce4ab400280410f023da418f80e6818b004c0138015011a023c0458f6d1ef23d94107838d29c2529c938859f1b1d01f60148f63002603c406283cb00fa1e4c3ef95891ecd01f600980f100223b0403c8de9000601f2062c07300523d8c062935500fb01f47b780291ec6004c07880db00223b04033885725924ab47f7878d0fde001c2988081048610e4322844b1eed03160148f63002603c40088ec1011a022c0628f6d1eca1fe4945407d80e600a47b1801301e200447608f6703a24d149458f71063e0f6403e808d0116387203ec0291ec6004c7b381d11ef603c406d80111d82019c42b92ad0f1a00140218081109a3dd422d853128623dda039c01301e2004476080291ec63dcc0ee80732b063daa039c07300223b0403e80411ed2039e103801301cb0364125407d80523d8c7b981dd00223b04033801301e24ab403980291ec63dcc03e8f6b065a249a03ed39700e73dcc0398f6b00fa03947ba8027011a3db4107808f1ef2004c06a96671ed2003c18f80291ec6077407880111d824aec944930881cb01f40078003063e00a47b181dd002603c40088ec11ef6119ca7b807a80fb3dec008801300fa0432064c2071c8501f600980f100223b0403380291ec6077496487bd063e009c00a83351ece1d1419192ab080a3dc47b282f91cbe4a6a039c0291ec63dcc0ee801301e20044ac18ec0805300a40b4804f0052004c0088ec100e63dac19a874300f901ce01480731eee156c1d5407380e62124009804f1ef600a429880f100223b0422d84cb2cb611047bc86450c8e3e04b5a8f6d054e37a43d4407d80e62124009804f1ef600a429880d900223b046fa83350c8a493c2ab8f771f5a5332039c78d00263dec01480f10022))) (q (ReplayFast.packedGroup 6 0x3b2e2ea85f092b30f3c1cd83830e061a7a4a9c6c3240d253e348959a92870e340d6455d8aba1d14226413d8096053409e443d887a3b2a49fc455227524be1f28414925708b43629076924b0dc41ed49198d860d3a3fbc6b9069f16f4a8641fb86e253420faca0f246102fe0fd80bf03e901c622a90f280df103c2fd87f68097012c1ad8f7912b224bc025835b12a6557c0378071030e04b4ad685811ef653441a7893f12862464495898b05de0f6c439839b104e0e0c3668257129d0d3e497835b069e24924a9c77112a53dee2c395ac9ef301c4037858b031d3dde2da94769eeb132c21d4f738b1a12427b8c6c527f11c16382830a925f24bc1ad804a9edf07540f9492f925e1dcc49e89589edb103c9414653ad9e194a7b5c6c12a193da620887c09ecf15bc91c4f658bf619c43124f63a81a50f4a574f578e3a0e3cb4b4f53968e2dfc33a8b84929325247af964b23953d16394872d161d3cb638c87150e36577c3364f0f8296526438d852a9d9b1acc15c9696856f0adc21f49499d9a25247ab4f09a9f227e277fc5c30a5d3be630682070c793bb62a6818a9dd316042fa4ee39dc606e40db90229dc700440da8fb69dc3241c3c385bd26913b0691e8dc920fe374a641cc8306ba33ea75dc5b30b76143a75bcfe103764392726ceb70c3a39345be4eb7971638ec5a34e9f9cba51b4abf87632b1e10aa72ec42d08521b0cac7492d9852188e3b88c2681cb081c02a80e523fe0364a7686231d3e3972229c4531259397672e876d215e06042fa4ea5a37e473422791d29d3f015410380e50c460dac74f4a358f0204bc51a4e4b9c9633943b88ce69c971dcc3ba8d6e8cc31db4946462380de0154103862301ca47fc06980d929da19849a882390cb2392c75b87450c7208cc9a38ea505f238dc28693f72bea483275bc41f22913a96103805523fe0364a768659268e4d4402a82330472392c31c86db2d520a6274fc17524cd3a3e2b585f4847f08fc1c892709cff34843ba8dca9ceb081c7fd40a18992127c27292e3014139be3b88d1e9cd3287c45688df2b71059604581649cc32c24594836116d9397e3b88b329cbb1d14178836b06a5395e27b8cfa9ca306cc4b8450d8e3a142e286850b0071393e5868b7f06c22cb2695cc9f1a560e7466a4e4b80aa08e43039680858b2e2c57282c5166939262d9951a8a4314849074e478bfe57c2722ced91c161902720c4b7285d38fe26c80e69c7b10e44d54e39ad823c040e88eec83b307640eb81d103ba42720ecce39039e07648344e39a0ce418271bc26326ad38d626c964e90cb02544324e3381164c0a715c4c90206031c9b74e2983ca0e2c4b74e2788b63bfa711d2690ea13886391937c9c3f0ecc1c84d799af2482a70ec1d503be41ba072c0e523fd386e282856283d307a41ed92949c33044c0dc93b09c1f383c0e24e15838a072c2dc93c29c2748944054e0faa6e06c2706c08d05424b22703c7630bed065e2de86f9098204240cb4e018822437c12541978982065c25d485589ee065432e44778ada48ec42a84769bf719d42fd8fb09bf31d042ea876e9bef0bf499e4df58d2a3c1a6f8d0ad24b937a66078a69032a2fe22b4c1af035a4134094803501d6111c2b44de183ce06b26eed59125b9376e00f969a9bb315aca854dd7873a315a14ac0910529365e01a802502a535e68b5958c98af0654279882f905e0e125f3cbe714e604bc62b480d80c64d72319c63310150b1e08082c7101a07e26b9d2371c15331e0799398993b551492e4c65832a0e6c32a438790520e1a629c0f501412f4e1ce838485771c6415d4b7986c62bba5a5c1e507510aa615582a9224128ee4e585a88a3b1474856869a946b42b418645e18a0a1784770873f0ede423c0f2896e887f1c54387871b087d28ae091859a8f131c5438d94f12d51117622e85ae829313dc3c4413b8276052401c4a2982c64d4a510d523248d20460e7881084db0bf41364a1b839e598208bc103022d252622c894893db0234b5f49e981fa02024e8c61b1441007630d801c9393133cab743e7893a0f9a3fdc70b0ff50c8e2de8322874b132c1d2416b8d8e05aa4e3c2872ae1265614492628837170420d496d939227324aac0fd21b52536079968485af0b5cb3b494b8a6654b2493c1b52cb1241636092e691df1adc9ef41b183c606c246ec5bb249922d61e0962a913301bc932486f8d824aa242fc2fd212d216e36095a8908f131c8c148398b664bfa41bc681211520ce31992f0904b485c260481181ea4ea2407c4b1290e4984483480b83ae5a62403c5bd0bed070e02e83ef096210aa03fc1e70236070c03f48038b4a485222fc5cb11361f62108c21112da117c22b84511e8d0846108880308d6118c7a84803a35611c47a14211842246b23fed56d23091fee388871906691f062fd86730ade1f0491c47f98e7605ca3fbc7c120591fce2c394528fe341341c947ef8e82504c17c83bf209d1fa6279925d0b2a04b4afd47e7a42e4d223f0c57325691f362c085608f871c8ca4b47c1a17a21e23d6c5fb0cea19223d4c0ab090d1e562ee85db248a1db41ef42118422471a3c0c12f0a391de662990d715f51d6e3ad8c1718aa0d845fa475b8eb631b41b18c9e8eb70d741af8d2a8e0f022403380f32af51b4e03097228d634ef476c469b85d60c3215dc35306aa) (q (ReplayFast.packedGroup 6 0x104e39295a318fa479c5e285bd0eca1ae46b685fd04ae104c1cd892488270bbc1a344099c46236c310947880570c8c059802a856b1dc45a2402b80963d0406b80eb0bba5a9a00dcb371672006c15a802b0d9a102459e84111362104c3688d64882713cc209873b18f1104e2fd82ef0e62232c8d39282881332cc4d88cb880571b4465a8d5509e635743668d5f0bfe57c432e85c7032a42c4555401b856a006c6978cad1a5a00ac66b86d1082613cc6988d391a6617ec33987290d9a102469a441385de0bac63895a31835102645b8785117e229c4418a1f04aa095c10d82d7177500ae3b98d3880370ad429a86a70da22cfc00d8d3d1ab600ac6ab87c12a02352200dcb3f0d9a32bc6a38d410ce61ca40258d430bfa11f44ea89d913ae0f2c36b8381100a12542048413117e230c45288ab10c65274324864b03fe31cc27b84fb1a76006c24b885301ae0b6c21d8f7509a6129c2cb81951012584c3b6917298e731ccaf84caf89e632bc6b68d690bfa11f4af888050b8e22fc8558c7d05de32c639888b6995f32442798411070210446b285fb0e521f049418d4f05de090c63c4c918ce62d02353c6a7177b356c354c77319b91a9e15a92f70d52253c36884110d4e339c6718ce10ce60e02353c6a708220e043b98d6c929f351c3b98cd88d531b3415a46a78ee63d4a29ac2b5196a32bc6598cbd0d9a32e429a86d1196d14d6339847a864b1dcc65042b5864a1cd435483250e6a2ef464882b5064a2c6439a86a70bfa26c44ec8d450eea33644a78535154a065432e84ef09ee34ec2bf85d70e72195c2af494f88fa35044a78f950afe22fc4618d3b112e13dc39796ad18e722dc2e382ef215631ca4d8c47d082211ec337959b0ad610d443c88b910091a9e15a83250e6a35ac3ba89b119c514d602586e10e6a1c7c6c486c92c2e1a9c29a4c91a0860c967da96e5056a3df41928d591ad6393423d43259f5a0ad421383251efa10446488ec108fa1b8424a86e92365324620883810ee235b2353cc6b01ae079cb53453580961b842df876519220df4b5e9619294a0f72192c67d0d1a14d47be8411064a35646b5838188fa10c2192cfad20c213cc2088f65064a064c0ca86a707010c9686483250362422229accb9196a32cc23dc47d082210c215acb3716720ad423d86db036232c420885351ab2355c7b288af10f6253c2b58517218a13bca608d488a6b11ec36d8f8309e632c4208853508f61b6c8338cb1082211ec36d90529963410c23d453588f61b6c6588cac88f71b6c7da96e5056a1a3433e81b10326109c7be8411211211ec2088d591ace0c94ab0447b8362104484490610822064c7b28fad064b22bc43d88a724a613cca1b84350b2a146c23d853503be56f4b2f42b58db62cdc59c82b5064a13bc8218b450822253c2b5851710f222b47b28b409f6300ccaf74cb1996a3ec465743258db60c921bfd02d19750c967da83252dc90d0e0ca809b03790c9615a867d0d1a13bc21383431efa1044864832520d235641bf90311efd0d0e15a867d0d1a0d0c27784271efa10441c0d0c91c960e046b78d6706fe1ca42fd919d25060edc1778c7a870341848648f650ee222bc6ad887b032a146c559812d038d0d0e2138cb5195e32cc20890131efe0c9636e925a856b1b6c1c082b51a6e1a44ab4877506ee335a15acb39070232c42088fb1064a35646b384f305690c961c08cb108220c946ab8f65115e21ec4a7856b247215fc6a44325864a0d0c1c08cb11f62104421386912b3643242b58195086a21e44568f650b7e2ab27d8c411196632ec65b904f1ec932c682183818db63ed41a196e50d1a19f4213907f0ace3df420890c91f6241bc6588380a0ff1a3433e84271efa104486490691ab241be65d81950b7e2ac2834cfad082243247bf901319630654353c7710b7e2aca1a1c3430d4e32c2833cd67056b419c2b5843510f222b415a95608d4f1c7c3534cb19f6a1b6c1a196e50d1a19f42138f7d082232c2830c7711ad132c675886a78d4e1d921c0c411197a32dc80987c11eca32c4457873f2c1e157a1a1c3810e6a0d0c354cd370eea26c466b434386861cd43548bbd9ab21dd44b4c9b119b91aa636d904320c232bc6a28d41177a17ec3ba8cd9129e15fc69d84f70e5e1aa460e82eb043e25a2830c41120c22d12833cd670bf6566c885866f18f6092c177954aa0c31cd44d89053864a1dd46709561209f22bc43d84350ad6253a821c7351ac21dd44d88cde9f070ddc7c146a986e63e0a1c0c6a91f6a1b6c2138fb10cfa1a347be96e50822455c7bf90c920260e04818c76d2339404e2088cbd196e1f042eb8cb08d53404c38f86a90ec9404e7da86db084e19f43468f7d2dca1044354901286ff32ec6b78d6706fe1ca4b77502d8ee232f2811c7711561404e75887649fe335643ba8cdc9fdf35143ba8cd89fb71cbc2fd93889faf35843ba8cde9f9f32ec3ba8ca09f873ae4758849d1d793ed669c87711a6d3ec66ac8fad8ee2356a7c0c7711a893dfe8e091b70b1e43227becd630ee235827bdc77315213de6131936701cd12362db848d01aa5a4c2d64ecb9a8e4bbc6b14e2d8b663b2a355c5b30baa1c5c35585a88c2b012c30a45b58b6a161c7654713adbe351a15ac32516890696a4687090e260ecc1e78965219e069c0d285b30b520ad47e886bf1c59) (ReplayFast.packedGroup 6 0x1b6c8f741f58cda50b4064d71b088502ee2ee8aa707b9006e00d80c901760ddca6840bb9672006c06483b32a4607d405d86d70bd62f4a05dc01b01920ecc0fa9523017615ac1ee8aa70bba17d205dc01b019207d4a68835b07661b44415826d03f60694a91944707ba0b6c1698aa701d61774225948d251a1b34867896521ce1c9c05d826b295e008c7e389d918464bbc97e8f53200e35b2611cc9104322cda4ecc4271a9634c4611815913b12a9e16d8c2084db06943a090f9215609b42ee81aa938f06ac19e82c900f920ae1d995230b7e0f6c1ee82db12ee51140ce8c208d4f1dc463d41f58036032483681f5168e15bc3b88d508b472acc2b78aa683eb3df4658801b019206941d98cb510560f740fa8cb3168e1dc46ac8bc30d4e309a0fac5bd0646481416782d5291a1c3c0fa43018b4606ac18094b2905716f41d995230bd2271c3af870f0d2e39344e88a13112a20ac75f4cb5968e3df400d80c91c9a53441ad87710dfa086469b49c7aa8e0ecc1ed85bf2a4625dc0c19445283606744e38c6b0bb62592659d023156532c600d81fb019106962ea81a48193032459c49b1821202ea432c9b115f5012e0258864995f012cb0d450d80961432285c04b0a1504ee025813a9453012c51445e38096178a102c04b040909460258250867f012c19f444180961102308c04b0c21233e02588ce865f012c197434180960d02009c04b002532b60258e42993b012cb33488d809622321e6c04b079931e602596f098e7012ca2c4c7180965a9a132c04b04c931ae025963a98af012cb0c4c39809659b2610c04b28ad068602581a09837012c9da43af80960eba5fdc04b206d24d6025893497d3012c6354bd38096584a5dec04b2c5d2eee02594ee91db012c4764bab80964cb25d4c04b26552e7e02593d09557012c9224a878096484a474c04b11d1281e02591f281df012c0774039809600e24ebc04b23b1165602591da819303242ca85d7140d1656064858b100e03242c5959b0cde24f41ad89a724a2275c2ca8b3f140e175454384f109e63522543cb3708222a1c28d887910fa22b440e824b2ac21c0c1858c24950f04bc5764a078b1617d24ecd03f208a14fc7fe49d7819226845244595915603264d3801b0b2a337c67380c91522275c2f78c07025e188466d8bb3131621f440e902118ba432c2ea8cdd00561a9c5d540c999ce03244ebccd70822540466d87c10da233824eac3bf27d503263d480c90d9a27424d3cb23129f1dd45a248ab86ea24f2431d3351685214e363950c905f1754a30482b809642c42ed80ef24d602a4a0d84c109161b4a2f4d2050bd227422d6c5d52cea2fa42d6480990f6262a3cac79519ad1ea62ea90b08f2b055c66d471384ae2562348d3ff0b59006ea24801a84334ae410c43258baa4a3200dc3250c8e006c59c4535a7122f4a015c04b12261afc2ee86cd0f52515a00dcb1900360c940158535167e2cf439d84f30da24a342e3869119c23174aa08a908d231a4463b8dd715591a4627985fb160a0bbc39888b710562f4c0ca8a488a6b0c9400d85c524b10c9659c801b09f60c92209c12f06be3272192c01b00560c9429a869110121afc2de950d082635546ad8bc11552308410f812f0d36206c43d898b1a9218862eb928c88270c9400d802b0d7e16f4a8688090a6a1a443108d63178a30a4389821f082518862798325003600ac35f85bd2a1a14d43488809167e20bc3ca885306be327409786cd0c41214e5cf86a714ed20be35f85bd2a1a2cfc2798a6b0f2a2fac396928d0b8e454c2fd86d118491e56025891321560db43ca4809803600ac19289130c951a4665a8cb3197a2ea43488a870d4e17bc5fd46a7843e04bc92e887910fa22b440e830d061e1c0c8ae4691934e192e02586d7216217743b696128c432abc5358c3914ed14d60158325092f094c3688692864b253c192802b003614d436685ef25ee125c3108bbc892f16f49c184968c4316f49c186bf0c961dcc6038ce30c422eaa325cc29178a35b4310c21f04ae28fc200920704b2026423c896328d650ea2f7c725205116563b98b468a6b006c2de802b064a3dac06484fb092f125c5de44fb8b7a4e0a24bc4f3092e13ec0ca812f24ba21cc92992750b2913ee7bd8ab2892f30a43b98c0681931afc05980c909b21b34a154325864a32f2209cdf10d3500ae015864708250e16a31838488273fbc015801b1f9e125c20984fb1ac22f0c61382eb043e162cacd8a070d2217f436d8d6a89f71dd4591449788263fc42798fd7092e33945e1873b18f60bbc27d8d6b0d72562c558819517a620ac36d8d670bf632c227dc39d05de17f412b8346892f13cc24b8775175616f427d8a91032a14d467185ef07363f2c9f586db0b8e336c67087332d4917be0ca84f3105e171c2f7453585de17f4a8b44fb85de562c6bf86b919b6338c39985fd04ae22dc45f869e892f1dd439d8c5c88271c7c8f3402badca3934015437f93761dba015ce4b00363df41bf82b51ab635bc2098c2905d600ac5e2849709e613ec63e821f073614d45598713032a1a6c92f83848a6b012c1dc83bb073642c42e385db105e064ca1944fb85d60edc24bc49706b60f6a24bc21f0bca3e946b686db1ad100aeb958c7d23ce012c38489eb1ab600ac55984970ede17742ed96f0892f1d841cd927518ad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a0c5af41f58ee207d43688b44847f1c8436191e483eb07d4368823e833f308c0cf85d5075107d60fa866f1b121b4434186070e42013c46085e1043608a4589873d0dc2188c188871d0b2a110c1fc8509140d188e57183db29a20e6c58f903107c20bbc1c182c127ea20b22f0cd8903ea013c1b8866f2b861c844608317063a018403a8f2c83eb1b440fa85e10e92392a2f0c1f50da2362402787490cde1a0c3ad86230bc21b440fa86831be117862b986830da23624303804f0cde1dcc63682e90e9a086c8bd881b10f617842df923926521f323a6c5bf2b861004914812d038e064c9948d0f09e248e4a2490b110e626ec68b46239be21d243ad85730c0e1dcc6368aa105d204bc91485e18802102cb8c8cf483eb1d2c0fa86d10c461dc42f086d103ea362402788c10cde35ac63d8bc306be2b042df821b0bce585c8bd943f1032204c40088270e9a32ec1d9927304c91d3612b96d30502064c04c81c88bc31b440fa8d89009e1d24337892d080b1cf430387710e4231ec558835f05d204bc4fb92291036100443d863b24ba262c3b18d590bc235420fac6d12ab6101439e86d11b12181c390804f0cde1d34560821b0dc216fc2f387650d862e942058fe5025a506ca52932907ba0f84aa387cb03e92e963418b5095831cf439095c32b1e1b0c56083ed1e5a0fca560ce5d2c6e0174a0d44058da2556c337804f1b121b44341874d0e7a181c5d2821b1fe245ec40d887b1ffa401c202843524722b0455e90138b664ca2803c40b16a13ff639097190802101421a923915822af42de85e1ad5e17827f8ca81080a1004205971918fd2e9633795c32b1e10043618d73146e2e941749229025e29525d2cba5150231fc04d812f002111762d9845c901358e40978809103536362b885731b193fbe1b883b117793be60c183da809f02bc0274a3b8e2e175451d4ec7a1d2072a760c72b0e521dcc6854e258bb603ba6ebc77319510f1e1e3931099db1dc46eb47cd99b61a0c6874747a7661b7424845e780b6017c0e5404f809e5cac11fc77316661a0c591404f8e823e0c46086d1009e0bc411f822904623fec7fe80352025013e11f85e700c6013cadb82330dae2fa47e745e79f0619bcab18717047e1b44a808ec12e561d1c3b685e68e8f08fc7c186d12a023b04b95804f0d7a19bca3785e7078e558c3fd86d90dae42c437c8fcf0be64d4497093bd0d625ae476345e7aa0223047c186d10cde558c3fd860b0e421d0490c8ffb0db21d1c77c87cd113205f42b28ff0809f54044608f830da21af43a08721009e18c4031841d126a1c7433086cd0e821dbc71285e70a1e00cc7fd8cec8bcf230433785e718421be4084902e809f1b3435e87210cde558c3058fef078e1b5c0274fef8d9a1b443a0876f0dae1af4390866f2ac63fbc30581eb009d25ae8038aec8f9b1c640b18358847f3e0ca8087cd11821b4433795c112d63b0435e86670c1a3fec30587190db21b345f486d701de1be47e78109021609aca249645241a5824b1b9237208654044b587410cde08fc920915f0c0622ec5245043877e1db49e190b11d8f1dcc5918ec7148d3fc63b98b228f9b19bc36886670c1a1c643a083b706da3fc2201c1690f9905be284816e809f19bc7e786f9009e100a09dc8c10cde18fc32187170c1618343b1813b0a5940fe15c94d8a06f142c2d45031a5822b8a816cb5f0ade2daa811c6830ae62d7a810c0e901ae0b8272dd0210e92396c5a250218d0619ec5c1501386d635fc503427d84fa200443c4ee79d7617da763c9ab08c211647638ee69d833b0433d857116cd401e33d8af89da71c843048ed28e8f183412680c482df1d1c0b74ef98e323be26bcc7191af13ff639088c10cde31cc65695629fe33fec1a84fef8d7a18ec38c87111df318347fd83589af31c441aa83531df247b268ec60b1af1346e68d8cfd1a1234746778d1309e2391a5f4c741078e2fa27eec77319c13f662fe83069faf16cc3b24fcf918219bc3608fcb97521be27dad29f15ed3e9601b8025046d3e0e6c4883686fb0df405c81c8906f20dc648cc91106e2cfa6c4c6d11b113df69d08af49ecb4ce41a843bd86a20d541de93ec9eb31d7c37c41518d7e065a09fc151027d3b3e1f694209a974a740c44d3d852e34f414c4d3f9a9615bc69f4ec1967615bc59c4d5f8d7e357c08484869d7f19a42b04e43823606ba6f8c773182d375e3b98aa09147228c96e413f827e00e26c4c7491c990eb61d683da8a8f06542a34d7f85fa459a6b3c7710ee6347a2e9c5d32161137e26f8c789acb0fe4af248e98ee22b12467c2f1215e0dac474831686c32c8c1b08b048a0f141c4674c2598ee0d7c6124d6189e657a496e4d5f8d7e1be26aec4792811355e35f958a90a716f442945a38b462a926aac2ef1a9f095c6974d458532486469ec05b047109bea78826e9a7741341ac4d358766511a699c6c10f85224e44991e28d47095c3514d3185d21212697c47d09ee065483d8598803702bc00d48a3832a5732441c8a71146220a696c31119590e7665e8ce7073a31f2671c19d18d532e617585e4996b32d465bccb7093e12747ec4cb7a2fa128c7ee443d887a3d6424e84a31d9d32d67ef918b094245fa659c2a1224132c61db972918ad308e9e1927117d317743b74bd387722fa24ecc21f093120ae49a835484db) (ReplayFast.packedGroup 6 0xbfc0b08cf919b6145c2058cea82c308b446d8875164e3d9c4c58401025a08140b0442588fa44221c3c749189a07d41c3872d015e2ecc3a888db102a2c9c52389f715d5083e212820f0e92393a212c20f0e92109473081f5136e006a212c0af164d083e057820f0e5a07d42128d0919fa15bc3a888db115221d43b88d1f0e4a40a43ca4425815e1cb40fa8b27084a236cad08750884b22a48ad801a85ff278c5a6420f8e9231340578387041e304454d8cfd05fe04bc40d887b1639083e0fa80af0e5a10945d8820f181615bc3a891e91cb1083e2fe82e9144a2b7c10744258ee21cb40fa8425181a302c60b856f04323024015c02b251910962fe8b2715be2ca217fcc11153627dc67e42058e3251d2067c205133608b406794750a0210945fd426185fe09846afc397138a0cf21c3c5bf070e0d6c6af81430396071ca578fe29abf30541c34a878bba357c54349b78ae24d0a1c3c387047e26da5f1c41d17f526de0fa872d070e085c2df8bb30ea2236c43a9003136e51245f14d4b8d8a54325f1cbb30e92278c3b885171c96102c67a4baf8d7a13e24dbc217164d0e1e39681f5070e14444db8bb30ea2236c45488750f2a355c00d915b1cdd26de1c381f5136e1cb42888bb30ea2236c45488750f2a528472d47958a222f8c85d8794936f144439681f5025a050c5d9875111b622a440a890f182242ec60343878b7e1cb40fa8f81038e064ca5789b71a9633f45d9801d0ea232945d788db05de0e1a6a5c5bf0b0e3bfca728d4a936f52843f98bb326ca26da3f9c5bf039602b4a5087f30b0e448c77f49b7936e33f27c0c145164d33ae11f8cea99bf1b0cac396b297c733f46848cdf2b8e33ba4dbcce9136e33625d8cc0d17622f8c6844f6b8ee223f46874f5380be23ca79bc4ef2ce93cb614d90750539399e681821919e910fe2d98f6a85b31b0406c82d9087e0a5a72dcb2d1cb3254450f4e578ee61dc46364df199d211f467d4baf994a095c5d74daf8206524a19fc72509f1033e80c833f02c21c640674d2f86da5aea68ec6071a3932c61d98cb08bd317142f4402b8baa00aa41bc8371ea51e263878788888300bc22045cd899a1732515c1031a5d14f607d853c8d071c54341494383ca250a290c3f10a410ade1c482b6868b0d145154da7871a5b326c4c2a32635354603392ac86831c941a049cda6b236ba49bc937139922d607488b48883008c2204d418202396200ac1d5002931262398c488a471aec29142af855e5a72697c4cb2cf5324635b9062840b266c102433f93360cfa132d52304c9322e3b987711a3e168450b4c778ee237c2612c7731811304e8c09189089e4642341c71b0d0659d25e1c3f317830184217441b8dc232ba124c40f081a32fa09fc71b08360bd409f824917f52e961e194bd079d2d3672b8cf896830eccb554b3f8ec61c7469391de963b34244c58cfc8a1b1cf428649bb85de5b42172c28d05c919ce68f86731a45166e0c789bb0b352c168ea8b3295bf15bc278961e95830ecc1e74ab1825e262a51dd44f27d526ee0c88119031d25ae1748c58925b08ac0a3807c81771db405d486387b61b5c1dd8bbc8e971ca43a547cd89e654ba33dce2903ca12a6a488318869f017c01c420f975e087c67e41f583ea396c25481f5041e19ec1a7896b0d7a1f3459b8b430e5a24b42ff8ad50ee62c8c3e1950d2b6a16cc59e886309e61a8c0fd8b188d470bbc351492d895224b24b5ca3b095307d4107867b137612a233dc8c10cde20dc116948f2d8a570438c860b28ea018409c8038895312a433d820f03ea3c3c733474b8e561cb464544a9869e25ac35e867b041e07d4ada8adf14a62d343a58b810816026ca8685b316e211f421a95bf09510d3e35f834f041d28ee0fa8c90925b07d45a0420f83ea396c107896b0d7a1f0a107c1f51cb6083c496866f0ee6094c5914a358b6628ea4f9c12f245126ee2df900312d707d441b420f8e9607d44b581f51cb624b410789bb0b7e00748018b3e937707d4ada804f03ea083c49689bb0ce61f3459f877316461af4390835f0eca40a452485b3166e27dc59e8863102613cc9299524937731dc6128d41155a04bc3b989f719c2206c43d906d034a262c92e8da6925b1d2c0fa892d12d5254e3b98c12925b07d472d81f5125a16fc8018836925b24b40fa95b4925b19ec0fa804f161e0d7c174867b106e294c39086bd025e48a420587650b7a2d32416c77319fd083e3a581f51cb620dc20981f512d6083c3e682e906be20dc72d86bd2b6a23043378a49025e27dc914881b080221ecae0956324ba4ef4358871718e61b5c02d801112a62cdca45809b08ba2f02107c1f512d656d472d8837009e19ec587820f14a6104e2df9002841f0d7c58e8573041e104c2058b71064a2d323e6c04f16091f2e0a5807c8eb70bbc697474d8d8e3882341c5d50d0507d605781f48d0738a43b746238e7a0ecca5f81a5291a0c060f3830083df07bc4f98f4308ca3d422f0cf371e7211848c2459588fa095c04d8fcc880b161c40341f58cde362430386d103ea5b1caad85951672362430386d103ea19bcb63955b0b2a1d247258d890c0e1b440fa866f2d8e556c2ca86c50e42013c3a584f908091656341902316be19bcb62821b0d8a18ec200804f16260ba451a8a550a131c8427c41f58da207d47c081f50da2)) (q (ReplayFast.packedGroup 6 0x19b20b2c23d06b6543c0b283e1124a0ac44a4812d00be0d1c79a807506ce0ffe11b82e1006e036c216844507ab030400d43678ad6214c21383670707537406043679ade351c6b48d631a1234e2142c2852b89059611e835b02ca0f82106c38316fd059603a8f351c9a08f41ad95a324f2249471789490626017c09c820d10a6109c0b2420d846e00dc106873d285905962b5821b0e4a089414788530eca16cc1b381650cca03021b3c4e30cda03044f5861082cb351c6b18d5b2bc634e203cc3cb060a0d9c411879310421f741ad8317243a249433d834512b201e466380411f223eec7de93691f0d01d611e835b00ea0594193c31d00a60ade8ff810b07c1059611e835b2a1e01d611e835b064e4f5c71783cb047a0d6c193831d028e3cd434a8697062e0bd4173871b243a4f5c322830502ee0f84492891925be0ac433d82b72e16090417088f901b630e4341849507c60ffc03a876d02ca0f546a98ab3178a32f469c8d4f1ab505961ad88d702ca295c58a8ae516a6129404d8f8c87ff1a5434b86070cae0ffa32dccdf169a107447c8c38864f0c9c80d823c8a1b196c271c3f92436110a193cf3525961a5c1188635045208b431b86950c8a0f2c11e835b0e4a0c1465781fb2b461cf4a8694db11f20f6c15883bb0cf625240f482e1278e0c4c06d80f10a1a110c11f85ed28560c9c6a98ab3178a32f463e8d391aaa356a193c4e3064e273c22d84a5007a3fb2193c43d174e2f1c6608c8104ae0c9a0f4c18f03d23bda657d5a324f12f7664e83ef045210b23f2cba71e4d05960b28f051e3e3b243f28f0c91af3bc47818f171e32235c78e43d597ba0d9c4e7881f007a21247c38fbf07aa3f025eec04100f10c9e1938ef497b33ebc50f4ba79e46113c79244e389c62e9c49f82a706ce208ca0a4ba79e4e3bf47858f511cde3d724a4c319068a061a49fc93f08ce116c89c493f927e45020b2cec91e4e03e40b247b79e5e113c79841659de63c1479281651e5107be07d81f8818307bc4a4407986ce207c41192a70f261edc03c8cc701823e9c7c28f151f512a3e2338a3188aa42324e7c36710461e4c3db8cc7139d256671c8367103e1ee44ac8a3101ea07e2518cec31d924ee476249cf9f6e116c7d949599dde3c349dc8f00914327bcacf471396da10e45c245e18bc21c4a3fec7fd1cc255dc79c47139e7a464422d918889531c641ff44a596a611f45bb441b914221ca1c1c40f21be42ea11ec23d068f0dc41f095a31c5e4d44085831d028e47fa120d70b06e254fc362822d2b6e4874796423d9e6a24941b883e103f6090400d8ab3197a08fc72d8d8d1a722f1411e814704ae026cb858fc8848324941dd837103f612a4ad183830ad63cd41f08241047e0d1c37087131cb608f4658841b17aa04246648abf1af6095c7d0441b847a08fc1dd84a90ad60e6c278876d083612945478ab514c6138412b914e894b3e6428c887910e6218445c8827289225646608ccb09c2102c252495992b2095c5d3862717b11c4e55d8a091aea32bc27081091cb243821a3cf3506e20f84492856b070607ecad183bb0952090415886e501b6397a120c3bb1b261b841a38a19199236b4635867f0d2e08f41208bd4868f1b841dd839b0eda106c1a384f10e262a0c5478ac70e660bbc2fe867f1ed91c4e7cc89cf0a3228c4667887910e631ac45c88270e262f721a3cd9b1412331464485fd18d60bbc1a38257179d364e33e868d218637146c98cc91b5a2afc0ca93191e6e36aa6e2cdc5087253748c44dc59b3e4d0c6e243838ad63cd4492839b06e20f845678db71b4a3634278812d0a3221cc4138da509e235bc0fd95a319aa327c17783830e663bfc12b8dcb17ca396e16a8e5a9e6b0dc41f0873b0b16198c9a88e2e9dff17f4b004e6f854e0592730d55d089e3cd272fc2e11cb707ec1b8953f04461b141168b4d2b6e3904b064e59a18206dc7ef441b8122042420d4d0b9a162bea69fc2b30dc9342e69f8d0a9c5f0dc42cd89249b1b4f4c18e867b2596231a69fcb8906e224f268fc67909c2102c23b4d0b915634a2684c6710bf6380267ec40b087211da348cbe90b6633ac2ea869109b2124c2d68035035133ae1df8df8960722a445e90b92ba220123f9c1450fe5216e394872b1a1505860b0877316050b6616c80b710b52f8e67088d8969b2d344cd822d2a7e0c5c0a38be299c317fcb244b3185c60a620b0c77302c22cc260ec56f04312ece2df950a97630254048829a969b08b4363831b169a1c64ad34b4d845a266c18d82510e323fe2254d40b09512c762de950a95d715cc6134adf8d8202547174161aa02058251cd0011161278e6818ce519ea1f8468b48cd8bfe13cc8d14795a7aa2ea4b6580ee82c31dcc0b045cf8b7e050ca0d85cf038d033e0a580ce8a1b181c28645cfa1d228e21c3c3870ae615c46184387983e15bc60e4361a68e4b0c14e43219b1a34fa0b0c1611cbd083e39e82058d061c720b0c72d03ea1d241c380af176605841b08e61164e13c43688b2f0bfe10e41029239119621e419088b30c99081620585ef16490586057820f070e2ecc39681f50ea2058459488db10ea2c9c2789239131610040969359040a17bc46d88752b8e2c92102c8910e5a33842ff88cd0b9e0b9c65085ef00fa48d48018cd7032616cc8f18cdc82c3236c43a8bb3087e) (q (ReplayFast.packedGroup 6 0x370c6b7923b032a0e123d8c46d1d951b3e3d88cd08d1b006c236867d0d1a3fac36790c9036e43ba3d8cac91b6236f46c28d4f17bd1b3e5648abf157601bc56346b38d661b7ca6c46ab8d9e1dd435547478e8e0fbc9d94759aa0a1d623adcbcf1aea026c55d4759ae52245c4d68f9713451bde7ce900d00211bce1778fda8c57104431546cf97722a8c6378cf71a2232ac68c8d551a511ad63ba8d248d57374c6c58c9f1b6e2f945678dc31aaa3352353c99b18e5092e279824a876b06b40f283b48cf71dd467b40e38082038a339c3f30ded0ea638d87151d9a0fbc34184912d2203ac1d4466d8bae16046e0466787f6006a30ac6150072326c35986618dbe09a22acc7710ee6348c68785590f82340a32dc7730ee2395c67a8d171a06348c17784f308225bba31fc7711bad185e0b086171acd18d66b387730c6a1dc465446358e961dc46368d171a4619cc68782ef09ee17ecab595b88c2f1dc437e87731cce1b6c339448d8baa1aac417848d23a1183e35c91e48b5f4ebc074833c80e33bac8c7846700e103a6074826b1389092e208905d04950c9e2de86b9064d166e80b8ef68acb1dcc62f450da12614348cc8457232d143622884632341141e1fc921b2bcd12a638d84a888a7114c9cd8507237a115c8d844539d4a114c8dc84592359141e2318451239511d6b87829688db11b46cd840b081e3602236c40d081e35d222ec97304ae26b2166c2f317f60b3422e44698c5a52742088d8288bb1c645fd848b27c510f69bc88ba80bf540402f44378ee229521eac69707a90ffe3b88ae287fb1a544774369894a2e2203ac36900ea11d4234846f1e8d0fee2b289ef2b5e22821c1c60f07050dce4d58ed508aa3e740088373036e402a1c1c8d30a0e00e2100c46708b645a20acc159040241021b9d01d08aa407a1b4c07506d211ac2318f5e86d33d3423891bc86cf1a5431e4327897652240604197806a10b202fc05f06e254840cb405f8286017a13ec1ed216101d603a827d08ca119c7b0427d9eb611b48e9419780be050c0cb405f9e1e017a137c4db0be5094e1b38f20848326f45478edf1df501e6031842a80bf090402f4073a28644f4227914680bf01e402f86b507961c941b8826f032e051c193836907fa48740398f0704a60f841ed871b0e2a1c6417a96ed0cf60b6c3658ecd18721fdc05a883707de108413e432780f209bc0cb8139028e0dc402f955f07c20f6c36786cb08960dcc1938bdd11de0f521b9c0951fde536a193d3ab2766185c11b426f86e201e437a83e080f301e402f83cb06e251cc90e81471e6a0c9c7838e4d04de1fdc49284272e16108433d827c86cf44b422d913080f307ec03c43659e9610dc7aa407986e20c9c02f87f707c2536c03c86090d6e41949d94079864e017c3fb86db084e01e21a3c3fb0c9d0c9e02f8f35062b1b6c34a4075a37e46e42398f4880e70dcc3ac8715062d017e1b88075068e0dc40398725032e04e402f8147062e487438a87b10e32199c00d871b0796557c1f083db05b638a405a9029084e1084060921708ba09f40fa8b7f16da295c5c48b2116a62ddc2fe885484fb43bc8648feb13323d3202fc05f032f0dc44a483da80bf01cc18a83712abe0c4c09c812d04361bcc193923500be01cc79a82c106e2557c13e405f80e60c541b883db2abe04e4379831306ca5374392834700be03045ee81970ed24fda1b2c6d100e50d1e1b8834707c109f65a18ad516762ce458c8b4704fa262a193c371064e0f6a1a3c6f500e50c9e0f296b92a190ade07a9296856343ec7e28279224109061b88074841b2edc6da8da30ada35b20b2c93f0fc901ce03983cb060a059468541e9ac4e10b20b2c771170d01d603a832680e701cc1b8832700e601d61b8950e80e707a41b88075063a051c18b82f505ee1c6438d921d27ae01cc3a489251c52090431f90771256083460d87630b5e0592120c07300ea07a41b8831d028e0c5c0fa83cb04de0904213970b084224948778feb1e9a38a44cc90c884df0dc41f042418cc22492106c371063a051c18b82f5243a4f5c32d41e986e201d418e8147243a4f5c039968b07c22464120944902cb0834b50407580ea059411683712b46166c0f483de82cb01d41188229045a0dc439283e1124a0ac44a482e1062604e406980db18e60594ad19279068e1b920b2c07504620dc40398749124a252409c822d07c20ac417080f101b6035c0bb831324664b2c11483cb0e4a0c1431b86350d2a481cad1850d2a1a16cc41c96b9285608340b2843d047b1dc463f420d8ee240c45b58b7514aa2c7c3ad8b5082cb1a9c3fe836510461e4c0b289bd2dc228c20b2c8230f2620843ee881f0f725624955918f2dc2429203ac0732d160dc41f0892505622524189805f02720ffc1128853084e5a2c03a80798706006a03ac4270e4a006c060866509c501ce11e835b00e60c7418b871900ea051c0b2892b0c7e41dc3618a37056e0d6c18b87150e4a487438d826f06b60f841ad831705ea4f5c96f807882cb08f41ad8073063a051c15b823d00e63cd41ad93d700360c740968e4d1c5e15ac1068b6080e7086c03a8f35047a0d6c0b2892b06ce0d6c1f082c103f62b945c2807316410d9e03a823d06b6059449583e1124a0ac417080d32a1e252409c823118e60c4c11487252b4649e41a3c73d09c6) (ReplayFast.packedGroup 6 0x9c1798d5f04c60584496813906321b1411686a706cd0bde013829b05ee1b340b082f328ea02bc1fe801b106e109ca6e87b12362122497591b68913122421c8dbd28aa373a1fec02705360bcca3a869287af2b1c5618ab5157618ac56642f785ee009c179829b28ea1a3c1eb8161063319f418c43d785e651d403e892d04c6519432989c503560f0401a8f930036112418d8e371d52030218dc90701810bde013829b05eb01f4112892d28f614aa14dc29b0296009c1798d5f04a20bd42d780370412487487a818302fe2f04349801b08920fea17ac6cd04a10b9607489c68537009c03e914505e60a6c5728a5716a62db45c2809b015e2d841728397138a06ac01a923708922d1c20584391fcd0b965b08ae516a62db410d825505021ffc43b95c7168d0a6e355825084fb0bcc1cb89c5138d09464f386b2839748649fd4027a892009a056c6df0dba03ba013c027015a526c0a19473033e0bd4b0194a12afa08da0cfd49b02860dc4a3982f707c20f6c70a805b05c903463608794815b009c39280ad0ef6034401381cb0e7a067a0e5c027039605840568d57042e0a6a0e5c6cd0159034601380ad0e4a2eba056c027015a1cf4068819f82861c942df941b038e067c17b831b26260b22068c027015a1cf430381430e4a16fc27c850505ee2cfa056c0ad03961a3c01381430e4a13e413e80d1003612e49a390b1295603020e5c23f015b0ff459a850107fa009c0a187250b7e085ca8381cb038e0f5c056931304a2576401a871518450f5e33e868f05be109c3d890ef07ae45b2280c3fd004e1c942df84f9042e088c35b829a87fb058401381430e4a16fc27c82170c1e09f40e386b70d76072c2e794af21d215ac0c3835b0c2d09f69f5827d259d009ea808026879f4c2cb544385978237fc18d429b970a2c545908b8916c22ddc1b48ae50e6217fc27986a2841f11e49d94027804e1b441fe802710a61b6c107805f079d083e107802707fa214c36d850116420a6c02f852f07090a6e01383fd0db6214c107829b0a02017c73f429bad8e1b141168d4b139a56dcb54829b08ea0294720420f804e0ff44298725041e14b2297c7750a6a31ba107c4ff146a083a296c50107fa214c01386db019e1b8424a8e4d0e7a0ed429685590a5e370c64f8acf1b6e374c6c5819509ee0bbc39985fd2495156628083fd10a6009c39e83b50db61b8424a80cf0a5a14bc3ba855900be31ba2acc02707fa1b6c4298f0f0a6b0bbc33d8aa31a2234a468c87330bfa065427b924a8a5f017c379452d9b92333c5638dbb1b02065423e869721991406013805f087f1b6c0b043fd80be009c368802728921b6c0b0873d23de0ed41d4c2df15ca2e245908a57058a2ddc12b819521690c665a98b7716fe2e2423d8b6086272d745bd8b4f17023da45b4402780be009a09fc77116bd009e057813f004e0c4c0b0806f087e36640b08b89170a2c545908a57166a2ddc2ff82ef032a14d2189c13f06230584359413f804e1c9435d8fd700be0c4c18887250c1e04fc18c86cd0cfa2d845bf806f1b32189c1d4877518dd0ea6177867b08224a0c2fd86b486330c4c36686f28627017c36683a906261c94307813f06321d2c32d43a9862220da18cc3110d9a359a189c6cd0c7d0c46013822d0d9d04fe013872500f31aeca4b402780be009a037c06f191e1cbc64c406f8e621ccc6d84027804e1c94814806f0d0601e41888161166a1edc037807902c2009c0a5813e80f31fdc013c06f0d06207c037868306220bd438d86cd0cc20b7c347867d06320ea459a8ae5004e01e43db4027862602f401343a987520c4403786cd0d0616b21d4c319062201bc366867d0d1e0b7c17a86610e3601e418980bd004e285a03cc5bb0a5a0c74280807886330c4403786cd0d060d6c057852e8623017c11f806f0d06207c18c914500de0c4c18882f70d0606bc36686b30ee21dcc5508b05118d0c66392806f06321a0c40f43198e321adc1d481be80df017ca24872500de40a4410406f86320ff40a587250ab201bc30781608ab3390c05e84270d1a18d42ac8e4e87fb017c11f83fd2892207a1fec6cd07f91ace3ac8b8a87fb0c6436782290c121adc3598139193a0ff2367c6cd1be914be31a806e863314bc18c45ad8c6a1dc4582452fa8921b3c29786cd0b5a1afc489928d0d262a1a410c6cd103f05845728b771712295c5b68b15164235545a946cf847e16b6297881f0d9a02bc5728b7717122e1458a8b2106d257b42d686ce903f0dc4355c6cd02c114be1b8852f166a0dc429786ab015e1ede3ba86268a5f0dc4355835b0a5e101431a452f86e21aac1ad86350b0e16ec2979629063518d65da86348d570dc411f87b70d5514ae4eb852a8f6f0c6c11f87250c121adc35994970d2a41923acc77516691aae0b086aa8d9f17fc35145ad8dfe1b3c3978731191d14062808fa484fb09f49f54385993e36dc6e98da5070a0bbc27887330bfa4e221e7c6e10e7a17542d985ad16960f3a282c19f038d080679982010f6d0f1e282908e849f1d041e3413f85ea04fc12787588fcb19cc32046f399561dd466a46279ba236dc66a8da51b96327c1c284f10de50e165678cd51a56327c3138dc280df006c33e83850eea34846928d1100de34121c2cda51b96103c1c2451ba5fa146a1c2cacf1b6e33546958da5193e)))) (q (q (ReplayFast.packedGroup 6 0x5ac521422582d60c6439682710d7a052c39083410ea2236c43a8aef15da102c7eb8224868305ac198c56b0ae615bca818c1e863309c43668271015e0c64a80814b0e5a1d4446d881513ee21d45258a4f2b8e292218cc7490ad615cc18c95030b450c662b590d30e9227dc40983192a06083218cc56f0ae615aca818e2d1a9a23346a44271815e05ac0a5877104e2321c5fa8a8104fb04bc37e82f50ea2236c40a887504f90bd6643857318f509c6057877116be1cb4057877102d6052c17a8c2d04e2309c3a8840b11b621d421a95c71886404c61f42f585ea1dc452a872d029627dc40e88e30ea215cc6b58213015e1dc452a814b0e5a27dc40e88e30ea2204c9298318865317fc80443198ae615ac69b902d1c5a356483684f323c6065465d43118ee20b22185c12f2bd227da17ac749062a3c1a172cb5f13ee2952164d08115f90b1eb188aa6853730ec0ca8a6e84fb243c1859049190d09c65758c36849f56fc884422d84c60ca2115c2a507a20b1a114c52300ba0af20fdc6cd03f5084e0b086db0425089621a878115e9084e0b086cd02c207ee3a48df4839711d419c80d904e1069e69d839282d71d2409c414d8ae610d20a5c66f1e0e07d20a4c5b30b55051e0ef88328273009c4b380270e820dac09c947b077e504c90e93d30fde50444fc81a7040e051c10994f882730534368802703f605343688027029a1b64178836b0e821c940a490af029604e40a38317045a53b411283550a0e05dc0ba86cd039605ac11541cb804e1d04178836b0db253b41aa817502ee1c94114852107e6072a115cbc304510526013814d02921754366928d0d2105260a4814d05ea3e94164802705e21d0439286cd039602bc28742298d26199a0a4c725029a1af417a827d1fae009cad182f10e8208c41b586d929da35fc114829b23ca4bac05e814b05ca0d540ba81770a0e53640a4820d0422168cb6e8bc51a7232f42ca8d5a82931c940a686bd05ea09f48f2802705e21d040a5836b0db253b46bf8fd705ca0d540ba817702aa08a4118829b0a0e568c2fa85c7042205246b48cbd1aa6356c559872f0a8d05263b9814910b6337466d85471941053e2059248829b009c0a6814f048e05a42eb85811d7d053ea24872505ea093c1168027215e1d04178814b10a62f0c0a682250622053c07281390456006c27180c0829f009c8578139045608941b595a30e820bc4392835122ca1b6c1e2926d02ee05d418c86c7029e18446b282608633009c3a082f1215e04e40a5822b045a08943928bc309c6199a188c2f5049e08b434b424f804e0bc41b5824f035a0bd40a695a30e821c9418c8585066209f40a58139028e4cec36d831105ca1b0c1a0804f07510d0672583a9142e264c3b987710c7e095c6818cf50816455a198c3190cb2053218cc0272b460dac178824f035a0bd43a08351078a53640a686db13ce0ea2188c60705ca18ea109c50b068105360a6802703f70dac90893d6829b053473a82f481bf084c63980df04990536013836b2b461d04178872506a235fc1aa83c504fa052c0a3817702ea0c4434782f5029a0894283866707e637fc65686c703f50536013874105e20dac1aa8177028e052c7d2814d1c5a483a14dc6b705350c46013836b04fa1d04178835502ee38b401395a306d61d04178835504fa05d40bb8147029635fc39282f504520b94283869507f6269a17ac02706d64f5a172c6310ce50a6eb88861484fb42bc0134237ab72236c43a87730ee2278a067c6f5019d07ee04a814f8122034c598414d8e4a4e420a4ca97153e2a645488a9d1526216c21c814880fb47748268562804f540401381fb00f904f652b8b5301362b9203ed44900f9033e0868c2080fb033c01382f300fa5764a3d87250b7e05343bd8fa5027a009c179807d2bb2033c392814d0ef63e9416485bf042e506c2f3850f132a08dc90c90b10ed60e420a6c07d019e053439280270bd2183c0b08e7e829b009c392807d0b7e0bccaec814d2626050ca0d414d804e1c9403e85bf019e0bccaec947b1f4a09f409ec14f029a04f490788f324320e443b585f284fb009c179807d2bb2033c7d285bf27a6173c2f3818508560cc400d94210181033e03e957d00fa050c013807d05e65764ae5822d0e4a13e435b941b017242c406c943f0eda0e4203ec07d0bde033a130c139028e00e2067c07d0fee0c4203ec29b0da2009c14d827d0e4a0bcc39e807d019e09846af967d28f604e40a380390c220fe4b1040cf8e4a1b141168607019e349c3f2407d85361b44013829b04fa1b6c0b082f328ea01f4115827306320bd439e82e500fa0bcca3d86e1174a22d407780f11b32086c3928305003639343d8844321de411c18d8feb008a06ec70c83d68633009c13e82f328ea1a5a17bc883143d0b96179947b0e4a3e4c1c283f111d909f614d802705e609f46af82e51ea6009c179873d28f61c943e58139028e184438e920f006e1b6c2d742e58e7a009c17987250c0e0bdc38e87cb0a42516c0df85ae84fb0a6c013807d004e0bdc13e82090db60bcc17293ae85ef009c39e82f30e4a181c114871d0db64ebc07491dc8537009c179829b05ee357c0a5826302c20c641b384270d26006c41b94dd0f621c4c8d8436782961b0409c892d05e61c9411686a7243a1f940c187670be90c6617b814b0536) (q (ReplayFast.packedGroup 6 0x2dd45898b5116d62e1c2fe97168a472b2c66992d71b7d08663a481390431148600d857306cd10962ee8c7887ff098c84d8964870f0b4c1b6c7490296125a189c7490d250b4e189842504860b4c17b83ff0b42236c3b895b90ad6527c81642f78e9204e429042d386260edc6fc82432156171c21287490272052c36682d305ee0db410f93a115ae2b6c7ec8ae086db0edc1b642f795f617f41c382f70f162bbc5798af510aa2ba217bc2f717b2095c5fe847d18050e1e5c88a59172a2e5c42a8b8e862710942918313070e14b42dd852b07fd14b61ff821f0ee22d7c58f855116a114ae2d088db270656e210ccc3715d60862189c6d1015e148c1c3852d084a052ca80852b0bca1b34189452d85d20bac580452b95a22b6c520880915b10e1e212874902722bbc057874902722b9c3968af1043215aca81874902720e1a291c4250e9204e40a582d30a161b6c290877115c62c4c5c1821f1a6114863b88afc85a71b34169442582961094b51450b87660694a5f9547204206ac0198021006a531c13245098bfe0c1a1b6c36d06d61bd488344258e92052c21282d3027202bc57b8b1b14a22d64a80880916c9141e2b784f12b290b4e1d9906d297e1b44a91954705a60b6c507896507b60b1c37a94c70bea061400d94dd018216ec22044258296104e36696a2875b0db41d640798e4601e2206c2631ef20e5426c8ce2880730ac2088c34863f103400d42f5818206146094237915251e4ab08b5a84270be4a2e94b683f71d243b98f6b0ae2392a0a5c14b21a60bd44f3414b8296085c18f414b863e0d040b582f5029607ec1098413084a100ca2487710ee608dc43989e28a0b306c81b442586b6589211bc77113261dcc37e863f05fe305c6708d2282970c7c10b831f03f60bd40a584130b7e08dca248424846f28eca8584d90ad6177c11b441388260c7a27ecec10ea1028607c80a089c72de4592448992660d8c491444b8e561ca4506431f815e0c7a1b0ca110ae227820e5c05903950d5e2dd84fc863f0bd4109816b0896138c1b0831f06ae12243b8899319da1dcc31f8691182e33d46918d1705d617fc0ca895f106222dcaeb448986b61a443f744758e820efc7849410863f05ac17a844b06c20d5c271831f04261c843a490f521521de486e83fd09e21b6412684890ee61a44282887308e914169298501162e33845974501981237a4add8c0e89c70bd436689e688970bd4225895f05ea0d84b6e872104260c7c87a86d909c6093424482f502d6112c1b0814b0ee61a4442d8d01194a33fc60582ff17c61d42271c2f508961b344af444b85ea0d84b6e816b05ea0d840a5844b0e5613c43a888db10ea1dcc23a44898e820be41df9413219650e42ce81a688971dcc6068367152d0d8610983610806084c36b866c86c305ac1098ed3037e382c18f86c506c205a476d431f83f60bd4109831f0d221d243b88a171c96264c676877313c6340c67a8d1710f2102c04d847d28fd10965da8236880728ec2eb84dd08050c7e87a81fb04261b6413586bd05ea05ac34886d726ee19b4225831f07fa42a43a4877305fe2c8c5928475081621e4430877916562c94523842515a50d5e395872910b60d8c61e431f85ea5b740fd82f502d6084c18f814b0ee6216c17f875111b6237c46c8875112222cc43f847519f2336467d8d0119d233fc21c8df123c617fc2a4864d06ae456223ac5170a32553c0978a9108162a4a06fc7110e321c841a882bb02c6037a1fed0a90ade43721fdc12f0e090aee38b82ba87f3170ca25437d8b7e0df21f9cd271c890f5e0c08ec6878b35e431e43a982d2160468e436b86da0f7a18cc3b7106a2fa463c42f585ea59ac10942f586da084e0b5821306d60c42109c213042e084c39085bf2aae0f5c10983a902c20dac0b5814b06321dc4588816117ea1bf462c82f51bba56e409683c511b50f5e1eb856b06d6084c2df950b042e0fc63b8902c87af084c39083d70d8a13e21ebc77104260ea40b0814b0e5a1d4446d881506d605ac57e8b8726c60f1641485bf038e064c57196d306322c7a1d4c6b70a12084a1c2d50b20590dae209821286831b1428443318ad6542c1c343198b7e0eccaa385f71df2506c08482d7ac2e0b82138c771185908963b88c36842702bc1388b07044a05ac1888271044a0d6c109816b21a61b345228b1115ce2c3c7a2812f0bfe5404a688b09160213c4802898a84e308940b58311015e08940b5835f15e22bbc10986cd06be05ac1ad833102d6434c57c8afb0bfe1cb4a8094d115e62ba427882ef1196102c5764225844a02bc138856b2a062ce42b88b5484e3084c13882d7068202bc87a831885af0d0413890d3015e089464286bd149a052c3a888db169222f442e8b5b16ba2b642ff82d70802190451a953316ad0b5e884847d28922d5a112c2d70ade15cc112856b2a0631d21b3c12f06d50b5e16b822504e2434c0a5836706d604bc53c840b14ed0dae85b904b0ea10d9e1b388db0ea21bfc39489f314fd0d9e43a878114890b5e112816b05ae15cc5f542d782d608945f6834115f609c45328213029605ac8698bf30e521d4446d88bd0bfe1af43908367171a0b5c7eb82552a522fc21b3c14b02d6434c5f987290ea2236c43a885d17d6102c91d843522122fbc6ae8bf086831b3413843199a6a21ba112c319044a) (ReplayFast.packedGroup 6 0xbbe1888026827f16f4489928d2c62176c5de40278e92009c09f42e5880218a209fc23d05de0c94174872d05ca04fc0b0815706621dc43b985bd091a345c1a5854709ee10fc2c38d230bf613b4941881d0802243c096909e86971dcc3b88d0306ce15ac5e4433185ca04fc676432585ca04fc63b42ef85ca04fc72b42e5827e1aaa14dc3252b09099e1338264827f04fc11ec6810c36006a09fc749004e055c09f85c10e46481409f82e50d32055c14d88fd064a0bbc11e43258e561cb41d78ba2847b1dc409f82e502ae0a6c2e0823d07f61794571429b827e0b9434c815705360bbe9d2850a8537055c172813f11fa1dc4ac285c10bfa08f45cc8be1180a56e412b88db117a1a7a11ec6bf100e15ac3a88b0311b504fe09f81570766548c11e813f02ae08941c28157027e0894198423d864652342ee84de844b0ecca9190290e1202eca46413f82ae08f4112829b005604fc30d85208537055c11e802b086d089611e815705ca17f414d802b0c4208943968771180a0d2c61f429b82ae00ac3b88bf4847b0a6c0ab85bd05ca0bbc11e82e90bca2b649c18366847b055c11e85e5043e0bac50f8be713e108f627d823c85df0bbc17485e514810bbe52d8cb914e50a6e17285fd02ae18841bf958515ce0c9414d8b9317fe30c461982ef032a13dc204429b8bfa0a6c1778ae88537141c6008b9518760a6c2798409a71226ea1bfd58514ce29945368a6f06970bbc28342e582ae0d2c3638e2106960b940ab86c70b7a0c8c3b2870f0766523444a9231297a176c2978a0e85cb0d2c1bf82e502ae16f43b8802b1b422b2c669880906ce37646d942e58822055c36686210ee21bf41fd8409205a56e41b388db190e2054172440995722a3455e856f0a0e1024adc42718d8e16f426187650e1e1c2c138437f86fe2bea208c3b307fd0dfe366837e8697055c202834a875f087c37d434b8696055c1d78385870a10442de856b2a162efa208c771179a0d9c530438582ae16f42d0877111b61bf43a8856b07090ebe1a5837f82ae0cc61bf85bd06610dfe30d87712b7230dc46d907900350d2e1a5815706fe1b3458883af14be2f2c83683670ade2f421d7c72d0b7a168446d93830ea10dfe3668afa8697055c2de834b0bee15ac3668afb16221cb43a888db102a16844fb8bca8697186c00d86cd15f62adc52f8a8b081e276213ec83d26dd09c613194431c7e52d41d7423d94b60d9c5d041578c361d2409c8156829b103c0a64219806a06aa0abc49902ae0864b38816104e2081410d856505d21dcc24286db19e108661388157043209f41a58205043608f41748771144a361a13ec6db043209c40ab827d06970d7c11e427d840a086c11e82e9090a1dc46c1427182ae30940ab8271043308143a484970469055e3b98f830b3a055c1028749046a125c188415782ae0864102821b0ee209f439185bb046a01e41a588fd0eca0a3caa385b507f6121451283091b9a36cc6df8cd30a46204c39e84f7032a0e6c1bf43fb85d625aa13ec20504361dc411a850107f611a413e82e922f6289440c88ad0c5a104436d8da084fb09f464344699b3a325c51c846887f71dc4242949d05d222bc4588c8710f6207420883fa8433081410d8771046a086403c8afb1a6613fc73442198ee2140437e82188a031d2424b44ff91fa2f820abc15709331a0400d4157948602bc102821b02ae0d7c53d84112a0218b453e836d115d055e102821b02ae126453a415782ae12668bd8819115a0c7c316415794f6104424c862d14e622bc836887b02ae29f21b6c87b02ad0d2e39185bb287208d2102c77306da052c1028b2c8397072c796420582d60db41a584e304090d2e0578773040a168c1b6874902721d3c02790a913ce54041a586d1165d0d2e20885fb0f825b5470042d197d202b2102c0af040a168c027836d02961d243b98a9319d204e42908c08840b1d2409c80af040a168c1b684ff0ee6432c2e385010da21b3402789d519d60bfc42d8595069633fc68082d119f50d2e0978c1d069634322caca95183a2a5a280c7710ee6013c37e8e6713aa2ed227fc2050b46013c1b687730ee2302c60b89d50da2303442d8c1c840b02bc3b9820509fe168c027836d162e14045238595217222c440e9639164d16562088b268a03340454f8691082204bc6b08d14840b1dcc27f8afb0bfa168c1b68a6917f21d042808c0b11fa08146068855181d140657d804f28ce229c92986910a0113fe3b98594840b1c8c27f8a35040916561b685948b57161460a45a38ee60db42cec1610b2b1dc43668b328b0b1d24013436d86da06942acc35b2cd515469d68af686db1d2401381a506220db40d2835b0dae0f8416d8cb107b50c7e30d831e833f46d40cf45478ee63daa0b7c03502dd14d645581388a5f034c63c452b8206245217bc4cb1c4d0b4e2718b52855f0abc1ac41a582963e0c0d282f70a560b4c0a58f83034a1d24a8389770b0e14b400d8697084e31e426e82f48a5b1774858452b85a6052c7c181a505ee0f74170c2b305c204241c3c9771df2506a17bc76d21610b4e0a58f83034a541c32541a5ae560e1c169814b2d460bdc0d2877116262c7c52a8b510a5601e447e85b5170e2dac5ba85fd09ee0654afe88928a5729545af82e50822206418588ad0e0218920d2c2f7076641b40d283ff0ee2))) (q (ReplayFast.packedGroup 6 0x89c01c4437817a3052211c0bd18990abe3888719055e581a20ec0fb0101106e5c28b4714ae38f45b64357889e1e8c438879d108a4b1c1f2834d06ae105c32286e70c361a3a208c1ff1b125b9a206c7370d0e1d5a204c06300ba3cb2201c14302c10fe62df90030bce23ca138c3b304e20ffa1e4d4650e32039a064c0c908890f1606c80d707910ebe32b94dc8753132424e88e686af113c2d8434b8716530a19ac7b9109214fc2698f9f08fd0b4e021807b2dc203ec86a426f9f624862127c26f088503b6076931c832f00840cb40e981d206ac9d7423d80ea08443a98334846f2c6459b8b3b1686292442a8b3c82d71c9469640bd8a6a02f42ac873b02d505be22e8a3c82d712244ae41699af615b469c40df9a8e0dcc55d40bd817a1cec09c40bd8e76156405e80df02d60d0411b40df81be1b4439d855904a1037e05e816b0e76156411b86c506b6037c2c0816907520d5c0b78e450315037e39d8559047a0ebc05e816b046e1b141ad840908721cbc05784030ada13c412782d30cde013c06f8a5715fe1004097878110e621fc2a48155078a086c28e834b16410b4e12785590e7602bc201823d08121cbc1d78439017a1b343bc85ff00560b4c324841b2b8d093e2ac873b015e100c11e83af081210e40b58237017a0d6c1fe86950cf2037ca4784010e82093c1fc82d2846f3ed45bf40dfa91e1b1411b86430c7647b411780de881343745b64403a1522d8211bc6c50c76182c11b423d847a2e121fec9e717150e1637b89ab089e0d9677190a51dc63e8c80843538ada3fa2198c6f70c0611444d542df8d8a391476c86090395053e0a791ba849f10741c28423049d08de362863b0c861c441178236849f00e40b18d7f23da0d4a0a7c36508b6119c8d740bd82d60d6c05e8559029e16047da85e3163a052a0a7c559017a1d2486e872b049e0b7c2718331042e1b4485890a907fa0ebc11e85c70872053a198c16b0ab202f47da82df02964ef4939824f0e421d248a2874117d21b4436b80af089a51242879417243208cc03183af019e030216fc16b0ab202f411f8fb4849f02f42ac89e684272cac1b18af482772fa441a8aab1a5d02f62ac80bd0b7e1cec994821716da2d8410982d3027642c43d486cd075e171c5bb87792b8e4954b56413ba8921cec2ac8b8b017a085c5b0821305a616fc9948b6d049e0ebcae3840b10f22184af086db0275093e2ac873b171602f410b8b61042616fc9948b6d0eea100c6924213847e102205ed5010ab210241ad80bd292a2b9452b8b6d015e2d84a24823f05a61b3409d83af2b8e102c127413b894a1de205ec7410ab210241ad82df0e76295c1628b8b017a512409d83b5047e0b4c1d784e10eea1bcc68c8195217d04ee17c83bf0fe2084a05ec55908121cec11f8a5715ca0b4c04d8b8b058a0b7c1d7869509c23f4c8ba8a37017a4514abc813b0cf20cc4819440982d61cec5bf440399ce33dc21c8d1e87f3138423b43cd8d6e13e21d7d101168d093602a817b105502161268fb101090e1620e842312690dc660d84c082d71cec09c816b0e762bfc30d801b0e7605ac1ad966b070a02bc3668b610ef20dc4a8082592e090e160b5873b17161dd41ad816b0e7659ac59a437d85be0df21bfd0ed0c590df6726869722050dc6368883686971b4423a43319b3e04bc5644311825e2d8216dc0ab02190b36571821f15f90a6e0ca92da852b19d412c4249881e0922147cc550ce2313a133c56d2bb50966278856d2631092621c872f247221e445987ac82af1d040ab41e985f20efca21418d8d7e02a4243416b82d606320cfc6c7051e08120c6d72b031a1b444f3418d8c360d6c0cf8581091206344bb88070409067e11e90dd13ce07a40278749220253742b88439239a161c0cf90a8847b2cbc1b18af8846f35fc01c41e98e92186c18981a58da21a5a0cfc9b70d9a1de20c6c169006e06341e6893524ee36a20abc3bf13f1051604a82948283050c0b086cd09f6009c0a080b30286058430d87f302ad0506403861d0c361d2434b801b028605842c384c30b02009c35c8145033e050416681e92bb1067e013814302c21ae430d801b0e921a5c30e8581028a10042c3829b0ea2236c36d823682af1ae42e2920d098a0924a0d414584b2485c17a4143804e04dc0cf861b004e04dc0a183711b220504a509406826f08f40a2835b026e557c188413782ae05141ad80270b7e541c1ed83e112ee16041eb826705b60df4a5781e5030e2ef409b81a484cf0c440a241a587b653442e993c282af02bc1334145804e055c0d29715004e069439181570bd20cc41ee85c5279a40840a293f88663009c0d2872302ae17a49fc83bb028b17140a283f9038e12e428186f0864b0ecc50984df291909c62068e3682830504b0141a5804e055c2e2826701661b1c0e490b103ce069424382711e81099e01395070c36099c4e890b10baa176c2ee8f41015232c4177d61501dd099ea8386b92162177405680a924d6506c906824980c2122c21641a58b8a02cc0e486c70b4a48320abc027042e009c30d89770ad606942df85e70472082c1048e1f02ae086c30d95b91cd2236c454881504ce4b6431682490035099e57d862d293a1b6c2014037806e41c20d0c2670341055e3a4861b092e04fe11a81a4804f009c2d5858505de055c013835b027d) (q (ReplayFast.packedGroup 6 0x44c4266845901c63c840859125054a0a848949121051221ac43492c710b21e6c051912f07d2127cb2d8399090214fc859858d20e60e340d840a3a26203c406c86af068e27d487d8209287e0974139838d0a96028a1a3c49b094638d41f7912a8513116489880f11cf613942758e310936127c3739137068e44ba071c1d52262133422c80f101b6032c435889d09ca126c24f84a3225e44ac2c294828197116425c4003801a44b489a8003225e43440849125020e3c840369131226a133422c80f101c644ac065849b015212dc2728e2b10d20a94150885922524484b0596932165038e2668043093a3e2a065d12f011e43440ea8109224a041c790806d2262116406d80d90196448415087830a56191437386e52766006a065c05d225e43440849125020e116489880cb01c60a2451b88f307f218dc89b834f8dda2d12071cf2101c643ea065c1d500da44c4266845901e21e343c98797018e1f7c438855909d5000e86881d5021244940369131099a116407880030f1a1e5c3c8884910e2383406584e522420f8c24d8e34800743440ea8109224a01b489884cd08b203c473d800309ca13ac718849b0dce44dc1a391211c1a0d3c96380ca868f38d41a38ee4869f43440838f2108b20024b7b40cb88b244c40849125099a03c4272849b139613ac37390d103aa041c79080db01ae39ec21d88c90a6214fc32290731dca44844f6889f0b96163492d84910e3a00d43a08172800743440838f212262116407880030212449406d8e7b054a0a8489491210d5e032c24987691935032e0838f21069e44c2006d131226a133400683ab225e0fd40658fc5020e0424790912505420f1c890886b1c6a1e441a7c4b108c9032e89a800d075644bc89884cd08b2032c3ce87a30f2221c41e391250216142a065d135001a0eac89783f501a6032c790810b224a434415091211c6a1abc24d922f13ea24e42db90fb20565ac4104834e81970eac89780cb2262133422c80f10a061e343cb889b10e2139424d83a68b0b16342e5454b836e42ca281c45912990eae89884cd08b20eac43588690f2221643cd8503224a0424085850b1f89140e8988e7b054a0a8489491210a963f1424f89f521f608242c4912b00c6161428190d08b1322044f2858d0b1e06cc4a190b28b0b036c06983ed0072111c913865f1a4d152e22c810713d23c82232d6e122550eae22c913101e2139424f849d1f8a44ac08483ab224900368989135099a11640068fc5020e0424790912508ca38c41e39137225e066c1d4912a88cb3c84868913108b203c400143c788b244c407884e509360f1a001c06710d6219c3c88015000601ea1e3c56708b244c473d8e31226e195c4e583c710a100368989135099a116407880db01120034839806903be215c3d788671076139424d84a3093e44ac89785670b1a17242989430801b003486843ab9c621192006c089226244d4266845901b20eac298854b107a00540338001001a3c840859125242e44bc24f80a1090609cc13d82770d3243eca1f91208a97116489880f110ce139424f8523a42e44ba1d5d13503aa022489884cd08b203c41d5885729fa219c2c684e50936127c2c243ab88b20eac4ed44ffa05611be195912e88b344c422c913308c644ac22b912d08de11960cd913688b344c406d8e7b08b213fc89b847308ca3c84895810b020e0fb4a18939f224a3f1486884470a62154c2a591350dda075483980690b120a94150912922424ff41c485228b1344c4266808901e24db4a7e849b093e16342c2c567225d148e15091210db61e2227fc4592262036c0cd83af0cae14c42a684ff291244d40838cb71f8a43442a8879911361732290c1bb251e590222cd13104a644b422784592256141e89b810b224a01b489884cb21a2041c7e280890a0e1e646a091290a42148a2b8c17b20e514860859125020e3f1402b913121a2141c3cc87f50ae21e8c43884cb01e2075427486e70a4115c689880db0936127c897856587de38d4249842b22421a6431b94b121f5141e02b85510936127c89783ef0a0e10a4292902a8aa324e40c0902a8a43015c0838fc50112434408591252262132c0368551225e0fbc0c0817b205641cc08885070f3a1e643de8d4108fe1482283c50700ca18dc87d4551a262132c03681071f8a44c424f90d102164494078855121f6011c4fa827b0f3e1e8c3f587df10e248242acc2c303f1154631b818102f61a5c81590730b1206ec022893902224b443ce80370f6a4fca2a4c8f322410cae0d981b72166046c195454792e242ca291c76d2269148689a851d8eda44a2287d3372251142e4a68f208a0f10ac369849b0a0724e481544ff9e4244c4129846723ea44aa09bc0bd026e154227dcff318a913b6279812f2349138e7bc909b1fa10f3639083cc841f09541078598891b03ec949443d99ae301c66c848d152101d621e807489bf196473a44b98f22253224cca83025e32221bfc12f06fd125e00f802d122e27ec4c88a0902a61236097815889174644a6b918d01423f82244c5a52cd10a3e1478c4a890f0fb44774477836e3f821b1c235131a39da116c35b127908a605e822906c62672114c0bd18ba0d7c67340d58d8a18246308263037e08b406a822888eb1b143e1445d88ba5aaa234c0d70a5d117663083fe889b1a2c30c443f845e) (ReplayFast.packedGroup 6 0x1c5438d8459226203c406c8e7b00263c8403382d313a61e447e2810901c6029c05491251eae3234890912f09923832009c1b3000f00048958003001a43440b9913101e2042c08391251f8a27943cf87df0eda143a000d0d108b244c407880131e42042c0838057224a3f140009133273e44b403684cb000e02840c0902b038a0114066809d05121e62050d0d100263c8402b81071f8a00048998007021611643b6912521a244a41ef9320800f000c06b81b3036e06ec859902b281614947e3400180263c840838fc502164494001800d21a205cc22c913101e2035c08781b3036e0454859912f019a25bc26480a106f60e3c0008007110a4482087c0131e42041c7e28003001a43440b991312cfe1f8c438810f02be0fb41f7912d225e127c515410fa2624344001800d02e659fc3ed879b00263c840838fc5021644940788f3f013e043c24f83ef225d05ce0e981d122520d14839415f820e3f1400187150e36034c73d8047008a43ec815811d1131004e03b815f0026063a08ac1bb0229004e868815f20e6074403b8067000644c4078939f225a132c1cc8109224a06643c88e0d224208540b9808f011644bc8598127002505ce28e807721a24e7c89683990212449489884cb00ce35043c6827c82bf01dc03390d1001a000c22c913101e2035c1a2812302e644a417d815f2056064401f939f00f644b43c684cb073204240099125225e023c6a0415f8006003406b812302e60bc41a2912921a21164069806102ee24d4899815f0366382c20f801a82bf074c76e9130821f000c06c80d304e609ec13b90fb2242082c0318bbb04d1033600187190e2a1c6c06c8e7b04e609dc150400d800644c4298800d2256033479096e10f1a1e4c3cb88490f721f7c43883a5225a156c839815f101644a485981dd024e434451783a9036625c489740cd801a44ac298800308b203c406b810b020e03348928fc521a244b42a6855b226641cc0e885212056014c087879d0f3e1ef444587df101615d429c90b30a2206cca058fc6821f000c38a91311cf62794a0081b3036e09cc13b90b32242369c47840cd801a44ac0838fc5009244c42518531074a212c42c879b074d00362989131001a033426584c9225a44bc0cd855b226e41cc3b6810f22520fb422c9131021644941ef90d122d60f4437686d119c9043e08790d085433d5c890410f9e4209f43c687930f721f7c468880b145e043c72890b284fb3c840ccc459083900363b6800c82bf14c4001880b143a42ca006d0d12252057c790810b07be057c790810b224a0f4415281d3001a3f1422c8089135e0ada0afc1d3001a3f140448531000611640788067007a5934b7b878d0f261ee442b87df05520e7c4088a2f02be42cc0d99073071e5032006d131020e0424790912521a20f440e9800d1dae44ca006c54d071a44b2001c00d1e42434422c841d03323f148688109224a000c07887930fbe1db4916912883ef0f4428e4199a1a20034790803d0006116489896f70f1e1e4c3cb879b0fbe21c440890b3033244ac0fb849b093e0eaa0fbc459226203c406b8939013e139481584c908dd06660068f21007a1164b7b879710e21e3c3cd91310006035c25189e5075224e427f4115865640aa006c00308b244c407880d7020e3f14868800d2256128c08a81b3037606dc81590b306560cf4897858d099209f44404115820e3f14898800d2256128c868845901e227943cf87a30fbe21c427280cd2cfd0036006912d0006036c73d83ed22d611142aa93fc801b041c7e2808921a2042c892800d2266000c89880f1054244ac1fc849b093e44bc1f796910912163485981b7039e07dc4938199205604541f341f7899601b43e787bf0f8a21c43d587d9022e0b0c0fb43f9a262132c86881071f8a0034899800308b228ac4358869258e21643cd893920560e9c004843b0a6e0f9e0ba9072874f041c7e290d1127240ac07880d7013e0e9c0d981b70b1a0d1e19e90b2854343440838fc52262128c515886b258e2114b2e965520e605d4815400d8006003489682a11f8a0f9c1a3912b00da44c426584a30a3a43440859125011235043cc8550868f0f9c868810b224a0a847e280892262003489684cb00da000c078805707f2126c24f912f07de5a4424484290b1a42cc29281cf2056249c3df87ab068e32ca1fcc3e7021644941508fc52262003489684cb08b203c41fc90fb13ea1e8c43884e70dda141a1fcc3e70216449422c9131003618dc31c91370dda1be45a243e78006003489682a121a20e667e28f212262132c22c80f101961f74435839922561394408849b093e0f1e85983abad2a44ba1d3c0f101ae24e404f89c909fd0e6626584a309c90a8622c810702123c8489289e905421e321c6c5310a9e14f483942a1800600348688109224a44c489684cb00da1164144c51d07360f446a083df1365038e86881071e4244c489684cb00da116407880db01b2010ca0c807b0c8a1e343cb8791107a21c407186e70eda1b94894869903a6394c1f391210d5e44ba071d1310996116407884ea814744bc26484e4801b000c73d80db0a9a52ac3328442800744d4006912d00063f14868808900da44c4266845901e2036c0ea80a30a56005496487a710ce032c96284e51e42126c24f84a3021644bc895912500ae1bb42b291368147))))) (q (q (q (ReplayFast.packedGroup 6 0x44486885f503a20e8c0dd81b51f8a42cc0f389df0bed01664bb85f521a244ac898913308c600a4815851503222a940f58029205600040dd81b51f8a42cc02880b713be595c05040298002032c02c8061225600a489680cd20e604648988115293e05d479080e3020e3f1426684c90122503c5059135225e156c1fa88cf0b3503360aa80e1019a3c82070c05902dd00a6030912b00b244cc0658451005214442dd8529023e038483985372d0e221c42487b9066a596c40591350a8e44ba070c02900c201644cf8511225644cc22880cb0002413486890b302ea3c8402180fb00f61e3c3c988430fbe24bc408849b021d00a6065800101e603847e2940f005241cc08c8853141500a602c913300c244ac228853716760164899853702aa03847e2843300c244ac2b085d10bb200a48598149226103ce00080cb06723f14070d13100b244cc030912b08a2032c265811501f2041c2728f2110d605d4963965d20e5018602c80e101e644b407f8061225e12b42fa40ff81e644b402c913308ae44c2079c0e10b7a149c1f6963680c3032c00080e11c823f142d980592266133c1f480611e4205d4839853721a210ec0e880f503ba213c25f81b724461f7c85985412b120cf41cf81e52251018626780cb000203847208fc5129a1e5c438913101fe01840d484e481c701648998471129a1e5c43887930fbe03cc06584e5099a132489a912f12e2085485940e180b217da051d29d1e410186065913100020ce402c913301fe11c40514059819639ec0a9805901c644ac030852507da03849ad9637023a16f436188252e3a181c46940e3a262054c0c08f21020e133426491352d9244ba02cd1310002032c19c85bd281e054c02c857b0a4a1f9a02cc00101960ce42de940f02a60604790805922564d2408384cd2d9244d202cc1c1019601640a983ed01c2046c859937901c639720e0c00101960ce42de940f1cf64c4a0a9c1811e4244b48988253099603fc083912b0a4a070424d84e502a621aa0e0c107225603fc0658001285e58dc7e283ef129a44bc3cb849f2ab1041e06581152dc24c3c47340cb8366032c7e281c121a242cc0e78107225644c408181f30fba1e44b708f21173a060489941078b7e041c79081810bed041e0658fc521a2070485981cf036644c408181f30fba1e440008e7b020e5a7c87d931709f1028e24d84b10145041e03b822a819706cc065912b020e3c84868913104560666079894d03321e4c89a87df1edd08ae2df85f721624e7c12941e1a2623c8423882530aa644ca0eec1d10a7214dc0ad87d8820f032c083912a8197032c07a90d08197032c899818103663c844e991308197077483981e1019642cc235894d0f261f7c10ac81121a107de2b3855e83c343440498049036600040f0809f0f3e1f7c0f981d503a6057c89a41e1894644c20eec1b303ba1e7c4f2913083bb06cc3ef853921a1075e4a680f327cd071614f80ee8353127c7e2415b90921ee421d801702b50666081803d129a1e3c3c9879b0fbe027ca67881109360f1a0c7c1031cc905cea11880a82df01dc0c7415f973e44a20a9d3611e41052670983a4822b000424d84a3021f0ce47e2410780c200048ff40e3823241cc0eb811f023a0fb473d921f0ca223ac26384db089244bc89a85310b1e18ca070c0e100c24d6c1f68e0b17f6281c18b40e180c20fb4214935b005e025401680e111825c44a8891211c16111489b868700be2d34a3d824702c205ba066c00127b9032e0ba8f20814312f49a48786801b03e4757809e8007128c2d3400181423f140838f2100ce04248928001226a43440ea9131001a1334001845901e2035c0669121019609cc20e822b0f1a1e4c3cb91290fbe21c41a581f911ca42cc1618e32819b019c0ea84cd1c1a1e4420e40cb81423f140838f2100ce04248928001226a43440ea9131099a000c38c87150e3603c406c8e7b042a09a47ab8389216644a404586008143000489a90d103aa44c4266845901e2032c272886d0fbe07cc050902b21a2003406b81b3036e0d1a065d1310946032c89540a1a262000489a90d1099a116407880450376028489580cb2c46027a065c00d2262036c24d849f290644ba009d2ed28010036001858d001a000438d8148801b004c0d99131000244d4266800301ae049c71481a922520e3c0f09121001a3f1408381091e42449486889ed07a21f7c0f7400d8006004c0d98e292252049c06b81a9071e4484000913503c244c426680f1001a44940858f2100ce032c729400d8006004c0d98e292252000489a81e101e2434400687a48027004c86840a18946588c4f24013800244d40ea80f103e60036000913503aa44c4266845e800f226c2e5400180061164078800d21a205cc000912b000e3c8416987930fbe07cc000912b08b2001c79082d30f261f7c001800d21a205cc07880131f8a042489281f703f1004e000912b08b2001c79082d30f1a20f400990d1000644c406b81b7022a42cc897812703561634440400780260004868800301ae041c7e28007036e06ec859902b024e502c0d5805302a606044cf4013800244ac86884592262004c050810b020e44947e296bd094649ac3b6912907be0f4466b40a1836600048958003001a43440b9845901e23c8499182d2802706cc000912b0006003486881730e32) (q (ReplayFast.packedGroup 6 0x25c000800f815a1252005d13102363f148998479005240ac049813121a20754061810303e61f743de965f20e6078c090800b225612c404f8097000203bc08384928017040c0ea81f30fba1ed43ec809708f200a48158001270e002c007809f038a0052098c11b1f8a44c404980512266133404b8029205600040d98907093612c4895804d0a2a118c09884e510d64b1c3de88451116252cb2f8415083215e4896907307c6009c26a940d0aba24d41de4131a262040c86841078d320a7c02890e9007209cc12f81fd2242096c6228106818700a481583e307de0fd4895912d0a2a114429980c28253145422883d2823700a481580038006434207cc3f509aa485c91380f912e2386c0d540f987ea13549139489242e025c01980210252049c2b183831c2d03b6014902b000706ec00140a3a68e3f1204fc4d9225d024e0148190801b16ec2134003a262003408d8f2101464494001913708e60d3a001c0a3224a046c790800301f2018c014902b013e044c859811120e618dc04988d504e609dc2a440939e42018c04991311cf6094c23881e107da20348998449295e147c51440a3823600a4815809f022241cc001800d01da09cc051825303c20fb4a6f84448147046c0518f2081f3046c0068147026203b679080292056027c0889073022642cc001800d0132235412981e107da112422294af0e8a03b4a1e8e0f1ec5027e001800d226200a48158045013e44cc07c83ef022a046c79081d7129a235424d878f0f6604cc28893c5026309cc04c8001028e0ab4158411b82aa000a08bc3ef07d6159a08ac457022a44b207cc09f000600a48158045226244cc897849f01f2055479040f988e2075a04fc003226203e4014902b008a027c7908117225e127ca6781d70f3a094c3da87bd273e04cc89a85110292016208bc09f1e42000c08d921704a6028e86891310332000a04fc56b0006100489880f9005240ac02b90d102f641cc051912d013e44bc1f781d1008a0b2ca49849b0a89027e265806901f20114044849f07d2027c7ff879d0f321ed43de877d107a04c4b2082ed090614ec2a186051195028e868817b20e607448988029205605cc90b912f093e0b2a001d13101f244ac4e989e51e421e7c3ef800308c644cc0bd90d1002f14e48394003a26244ac4f2879d0f6a274c79080292056011405191330006144428980170262045c896817300b1045e4f2879d108a4b1c3cc84a3011201b40b783e5074a0d3420b87770e5e087433882ed2599005e014902b022215c2001c9e50f3a1ed407c80450006005c09940a393ca1e743da80f90a2a4e1c00b8002801b44c407c8029205601140a99133001a44ac231851513ca000c3ce801702b900360a991330dce44c4014902b008a000408b912f093e132400684710145045e08b83ed02a644cc3739131005240ac022811502b644d4266800d2a32126c790856700ae0faa0adc11702a600a47d5818a822f054c89986e7226200a48158045225a115c265800d093e44bc1f790d1099600a4815804508ae003424f912f093603e408b886d0fbe07cc40881d52166122489a41538dce44c407c8029205601140a9815b0a6205cc896816f2256046c868817b225e41cc24f96412846027a0b7c4cb02dd05ce07c8029205601142a68553226a41cc0a481110f761e6c3d989e5013e04cc895849b0a22015c9ca415b8dce44c407c8029205601140ad912d242e44bc24f84c920b6027a0adc6e7226200a481580450996056c895816f8946113c006415b82a60556000929c82a71b9c89880f9005240ac0228f2113a644ac0a9894d03ae1e5c24f8871225e046c90b912d099613aa0a9d1311e42274c89586e701f2094c239811507da44dc8978847299e127c82d4149805240ac29885532e1241ca0a3cf2121f61f1c892411f823e00040148146823f15f4a43411b87de14c4014902b02360454b648553226a41cc0ef92f10f76488c3cd8793129a3c8402b90d10afa13d449c411ba262046c790857d023d046e08d90d1005240ac0dd8198828f12c4a1788f5290d047ea438fc502360fbc89684cb0a6200a481580570852126c08f913321a224e49718a2a823f00a4815817b21a241cc49c81d102b61e6208dc3ef0a6244b4014902b08ae094c8998057101e15f42148fc521a205ec24d893920e61e743de9640822b000408d81150145046e0009135023e4a7408d411f87de485c08f85670b1a167c8988531005240ac2668149028e41ca0a4c0290aa60784a3680570851047e90b85310002126c2588fc5023e41cc94e81e0823f00a481581df25e21eec3cd893921a1046e79092170a6200a4815803f2166046c24d84b1226207847e280f920e606e40b9809e8237485cacb8566822b5b2489984712261043e25082ca820f0acc15f9125225203fe080933681e7252cae7938681c741cc070c11108fd0336299853f0ae244ca02ccecf00b1032e24d849f085201747e240a1805240ac0f581e720e6434485981b50a710166898912b00b2032c0e6912b226200a48159217225e127486882cb1f8a14b4770405980b244ac89890d10142032e79080610a45028690b8571225644c4897849d0992023c08180292056000403481d105963f140488ee103664a4c14f937080c35b8498783a880b300a4815912b22620004899805920e6) (ReplayFast.packedGroup 6 0x49cc75d8899019d01d605c814b200616fc8a285ed0b761b343a485d7005a574c35e87210df203740b093db0e82042c368813904de4ef44bf8ed9195a01d404940dd805a1af406186f8816b1db41ee402d8bae03740718139005e1b44069802d003e02e436695d30b8e1af439080b50eda086c11994472a461dec21187c305be23ec0488031003e10a424b80e71182206440e88b911c613f41b089370ee617fcb9c869c81cf4b64a7f40e38d7a1c84345959b0bda1d92066c05f2a85032e0b48d748187176c2ee8aaa81731af42de959c816f12645fb40b5a1a61b34610891302962e1451e89fb144e142450c40b38c161902051c07b135502865598cbd18524b5c6ad409f9eaa13447a740938ee610f203dcb8516da10e45a34059857209aa028c5bd17ad013630480e7044e08bcb89848f0071012e05e82c8807f2afc21c8ab280535b0c0fb40178cee0a3a00ad03d15f9003e4f382c5046a26341be400b86b65344211400787220ec40d54003996a2d4a000d0d1005240ac000800703aa44c407681031f8a00fc895800f093650bc0d981f30fba1ef4001912d0016038a001d13101da3f1401f912b0002003c24d942f00ba02e4001912f07da032c7b8842a801f03b47e2801500ce003a00ac0072262040c001912f09a207540478017002a4db43ec9340802f03b47e2803f2256017404880070b8e00a40008e7b053e012c839804d00a2002e898912d002e094c22b800a802f000c89783e90f224b1c8988103005240ac7ba8017224e3c82028c3ed26f2066c26e94210e86197c07785530aae0cbc38e817102da3a7c5dd820b060501360768fc5007e44ac02e8091000e44c408181d50b8e000c8978029205600043ee886b03e607e490481b3036a0b0c05a8e4121664494143828d0242413428293bb0b51012e003913102060754026804b0f7a1f749a0404b805240ac088803f2256012c003404d805240ac088803f2256001c8988103000644bc26884e910d61ef4025d64108fe14c4767912c807f03b47e29131000644bc030800e802f0334003400b82f644ca003c003225e001c2649130800f001c89a800b009a44a40e99135000644bc04780292056000400b8f21007e03ecb7b80510f260aa43ef80a10095014603380508017002c8984051a4f65bda026d135000203b47e28091173d005e07680a2801744cc014846308ae44ac89694050315001e89a8007001603b40518252801700a4815913500163c8401f80fb00f61e343e287b9000644bc003912d099e01b404780ed1f8a0134839811103a24aec42b801703ce07b4859912907424d3a026d13501da3f140488007225a00a4815800b1e4200fc07d807b0f1a00040f5801703a6057a00bc091000644bc267806d011e000442b829f1c49002e0aa800a801f4d1c790400ba256000c8978007225a133c014902b2262040c24e806109ca3c84434886d0f361f7c49c8fc51dc206cc0bd8016800f00a42a6939f09b611141fb91d700b1000e001811b1f89000e00184b5096639ec3b24003a1a2000c8958029205600048988103001603ac26384d7226a01440ea81f3036606d448380b721663c8401096e103561e342c68006801744c486880032256002c014902b0126003c298854d0a9e44b483984cb089e4f3c9129640801f0134049800b005239ec0078f21120e43a42f681c71a0e1694ae9400fa262000c89596e10f261f7c265806d012643440818097005240ac00080a101de0a7c04f90b30b4a003a04fc08b039e06d42464093a1a244c40818003225644d40ea805103e607e40d989071e42119c0c786ea80a31f64028804d000644ac3ee87912dc23c849639135019a0e9202dc9070ef643a2028c531000644ac00588490f720e94896854d029244d2026d2172259000e014902b009a000c7e2404d80ba000425880b729e60fbc2148f710385002e014811b1f8a024c028804d001644ac25881168017030c026811b1f8a024c028800b216644cc014902b000202dc258909f226244ac231851500b615d4298805880b700a4815811311121ecc02d9386809b046c7e2809300a2013489a9133005240ac000912d0a66027c05b849b096244c489583a51082595204fc04d226a44cc8968533005240ac00590b30226046c7e281b301e644ac08f9131022a2cea026c09f02363f1402680b3005240ac89984b1225614548988463213e002c8598aa5005240ac02dc1b521a10136014902b02363f1404f84b1225644c484f849b001642cc0898001009a030c05a404d805240ac8998515009a118c028805b1e4243ecb70878f10861ecc20c8135043e2b6204fc0292056027c89584d7001642cc08d8fc52266041c012805109223c842c6846b14364342083c09f2256046c7e28001016e030e0d990d1005240ac899800b2166044c0e783a32261027e08d8fc5000239eca7984ad1a0e59e2005c11b1f8a025c000800b226a16940f3809f036625c40d68021006a049c05a8803173e510a04fd1312266046c7e2800b226a135c2d29485225600a48158515009a027c8398daf21a1027e005913502363f14b2b917702363f1400591352cae43442d281b109ae52148958001012e44c48998051013e126c0618803173e0682061c463005240ac28a804d07c60fd420a912d108a21ac515409f801644d42d284d703ce))) (q (ReplayFast.packedGroup 6 0x1c6036843315da01c4100814f02ca090426981d5054614fc4c192b2813f1bd41ee4095a196058437a9546810b001c342802314a6001c34280750172052c10d868b0272008c02c8a4d00f60214021843900465404527408595522ab45358a7709e60ca203dc023000e02e403a814b0c6e010c3428003005a431c85592770dea3dec05e806d0866080403887fd029e059478982a30676134c0ea950104824a4c29f890880eb001c34586850086540403d4067805a3a3a021c043000e00b477483ae808700b405c86cd0086131c24a91cf256e13248e44043800e1a2c02180b90d9a0da400180070dea021405c86cd25d6010c342868b005a1b9c8b78f4f21e247148e180752e42019c8d4913f0c6e0a8c88a895b00823542033c06729f245644f68e0d0fbe1e440f780b107a2445493b919e810b021478881011e61021607e80fb21b101d635e872103aa076c0ef90a120d613e48264043810a01d403380070172052c31b802d0dce42c404a809f256e255426f8043235245a489c90eb011e0a8c0ea870724fa3f9c13991448087255495b804301425c848b891c321e60a8c04781d51aa1028689f80612281027e37a8006812b46bc8e280612391021605c86cd25d501d605c86cd25d6001c37a802d0006027c7a780070172052c31b8f431eaa3c443738f3102023d4424e84df09d23c94433806b0546031a02cc02d279100fe29f852080632b34561847d1569001e03a858b027201d4003858701721af4388863b2b6e024c01880950b161d041bc4031800e1d0436680750b0e02e435e80070e2218f431d9237012610a4018816107da56dc10d87150b16000c3908769027208cc211877b1db2061c82683930bc20212018c05f007d001e05c86bd00ea161c003863b012656dc04a8030807f557c93940318d7a001c31d80b900ea161c0498429006248dcadb863d007e05ac03a86bd000e00fc02c80b90b0e51bc2c587210e3a0ccc1bc4059805a1dba01fc02d0ede1af4003863b017201d42c3863d28de16042c58139017248dc001872100463b640c383450e39001e03a858701721af430680072c1200fc2df8223067e08ca01fc0750b1604e4303860d1ff601d4003800300b200fc8268187012a1c642c5802d06f249040f290cb035902562c380b90d7a582406686f880b301d42c380b90d7a001cb04860d0306025402f8058812b01d40c1817701721c8438c8587000e4fdc30385810ff61b3404a82bb02c1025603a812d0b0e02e435e9609043616042c5856b0006366404a80c1045240e46a3409580ea162c0658003018100fe03a858701721af4003960904361c8438c93f70c0e16043fd86cd04ea183430585f928de162c2b58003005a028404a80391bee05845c2806f018a032c18d837301be2b345618ab5007e11f420591a8819704e461440c5818a351c6ad8ab319ce13b463e40c586360dcc06f8ab515062afc20580a385d2099a04ac6070ff61c6446080a302c2112c05e84fd11b6205409c88fb02c202f44608095060a388c187839712ea23fa051c09113d60dcc48b40a18e321af4b04860d0c1651bc02f80a10072538c49490ab11f10286095817d00b3557c11940078c1a1c6436686bd0042001c321822f0046016491a80070046181c03a85810ff61b3405c85f90006030411b405981d206ba011c02d2161001e01690b100ea162c30380b900c6052c02e860b0b0e58dc01085810ff6183438c86cd0046241402c841b000e06ba011c0750b16181c05c80630296017430585872c6e16043fd80030046061c826841a804702e4031814b00ba182c03a85872c6e008430385810d7a51bc2c5802d0e4205f42f986f900460de43fd82af14ae028c0f296b8812750d431e4023804a007c011823104c254d431e4085873a028203ac02d0be9000e01680b90d7a1c8400180750c7a570438c871100ae4f249fb407580061af49a886f880b7430c23b90e4800700b405c86cd0d161a149a3805b0c6e4af49a880e501a617d49759501027206140bd94dd07c2108c001874106aa12a4126400382c2000a02dc68b0172052c9a3802d0be602bc2fa90b10302061418e805b253a4b0c91b80d707c25ae421188c714ad016e01685f50302061418e80b9015e42c4345814b0d9a1af49bb9347092e000c4318422805b177403a802d0bb62ea4610876d0a5e1c8435e86cd0172175c03a80e301ba1a14049813908461db43b386d90ef652ac337802d0b8e1d943e185ed010a016c07380cb01da0d647b28163021a0294639871d09de031407981030d52391c7ee41038ee6335a079cafb176e350c1b38aae818b03145c240ed8e321e2417e83372d6e3914483818881cf0be40d340cb8d7a032c1e7829881971c8448380a5042218dc9fb95b705b103166b68d391c8e356a02dc5ed0e421dec05c86cd0d7a055c062885f06a239143c4819100b65ada049c1390eda171c0b08379170a024c5bb87650f8617b46cc8221041a391c06540dd80ea00b435e80dc81c701d401686bd0d1603762ed85dd1f9501d622680750da22e142eb80b90d9a171c06e8d7b1b5636d472380af1b31037605c85c700ea1b445c280dd0bfe2d4c1838b7681bb1b3403a8b88812734a468c8d110a1233da03ac02d01761b340b080750172052c80185bf228a1d242eb802d0e42177409c8741277a) (q (ReplayFast.packedGroup 6 0x20c872810b22c603c406c93471fc205ec0c090832076074401f919500a6041c1e8876d22f1014e8b18fe104e609ec4819107041208cc9e994d8807f074401f402380524d1c7f091ff257a4a740299107230240ec08691950046462426980e10f3a1f74087919302f6420c70e90e51d6e044429f80f500ca27740f8884d22c609cc1e5829f05b9043e1f28128804704348ca91ff00a600ec94e92bd268e046c01181b30229008e8c0903b232614547f090e51d6e07541658f3f021e126c0118273231a159c3ae8f770eb5046e8ff80250b02508208ac029021a46548ff805320764a748c092bd220e00ec01293471fc2045422384450cd214c4000806b03fe046c8c9817b2106387487281112c821dfc3dd879b0f6624e420381328237441c7f08645000210448b191950ad643940c581d502ce3cfc5d59598821b47fc0298025021a46249ce855b1dd9045626e9189021b04348c840e1a58e1ef44a5919302f60384841410da53a46042278074820f4d1c0c08fe129ae1e8481d40b781822c52016d17b016e00b207bc31115fd023e1fd8106811b0d6c29a822d07b6108a025c35b240615acab4866f0a6a25142c1808d00962bec5798af104b22bda025c35d009502361ad8535084655a433780bd16122c1c5868259162100860d681ab00420432044c3b304e2098c4b280a7072a079c05640878d8202ac07b4051985e29c404d8b9a805300a43b98050809b01341a4405180a2251c01480891262021c09d8142811715bc3a8408981120052028c721011251240018a230a6a263c13f87c309f22814028891081131dc4014c029022a24c2014c0890052246a044c95b0112023404587d51002514400a8003128e258c14089210436046a045c08f011602240578941289a14d4490411b8b160dd4331408f823623da028c08b011e02244474029815e256ca24811b0116023c046811f0fa61f543e888171172494c4138127286e1664090870109ee1a844fe89a90afe014401486a51401049e4ad85352892046c08a890b137e26144ff812f204e1cec4cb411f8a6a512408d808b0112049c08f890b130a51344ff4127823604540458089120225e4a2689b8823f046c47b89410a6a09fc4ad871f01160224a2691e512fa1dd44c7811f0d9a2192090c5351301047e4c780031311046e4d0895a822f098c1ca83c301590456323895a80fb14d430d80c080531cfc36e83ff07861db403e80290791044e6a28296821b099410c8394820f0c2457e41038ec608e45d8410188ae180a07fd67d1e760a5a02ec427085a017412240fda2324444227911c81f702bcb6e80fb06425cac20140fb80060fc207bd645241903ce3ba8a4681db137498f40e98eaa540a071c0e309924dd2071d0f3099e43da025c04b1651037e53e8a7914f633f453f40dd95f607d450f40d5a852041407b8ed0819f1dc400a40cd8ada0922025c075164e2cb41248b2e802b001c599804b0a6a0052065c0bd19050136b88804c818f074c07f40c58c7e1bca060c137086d01be3a5806e81730c046f0409585ea114a042c17f2a1d01ee6f08568802b02e4003801515fa021452a944916ea2c4c04a8b6b11fa01445af8b5109e601ea04ac58b28922dd404a949f16bd025605c8b13000e005457e808514aa27dc097881b10f6025492e40b9800e2ccc3b9873b1715028609784f3032a228ca8f8654810b001c599804b127a001c04289a1008502161b7800707f9012e3b98b8a800f191c5c5853515fa012c00380af16bd001e0038b8b010a24ec5b54085800e2e2c278808514aa04bc39d8b1313ee206c43d809f8a3202562b68074810b001c4d08b8a800f02142888b6b205a001c52a8ab106ce21f4027881d13ee2c4a003c511205a1bf42df800703ea1d4446d8875112216fca248b752c661fa2042c5811c922dd40428a0314a90216097906d27d6319458f4007810a2e2c0038b7d0e421adc3b240858d3202145a8936b271d021639d8b131276162c5b5897709e2295403dc30b081601d2003c95702860c640038b1f05d60c1416684850db62e0a03ac075127a01d41bb8b2300e2253a03acb47056a01c6001801a80cf11f40ca92dd1032204c45c925323c61c0434e40598dae3f3a026c04d01a9010e09c8378805b0c3c34d80bd18b5008e24d8204800f0eb40a14003a892008c05c80750296001c001802d0d9a02540429145008642ac04f83bb11f2033a021c6cd005a001c03a8095004602e40a5868b027202149de81af00ce0164358914500e22bec31b8043086619bc0018161084601ec1b983671a850216366802d000e01d404a80710d1604e457d80b90296086c02c866f010a058421190c700f60e6c033836719864b5c6ca4085817201d40a580710d9a001c345813915f600b410d866f2156557c588835b0e5a45ec033959080e3019c003868b027201d402c86850cde00b40388729010a3d1405e90ab12a60d9c41640718d9a00b40038075012a1a2c09c80230172052c10d80590cde1dcc0428071017a42ac3a888db102a22440508c09181e302c6f495ba81434b641b38ca480e31b3403a8161005a001c04f83bb012a5bb434280b902963c6c3b9868b0272008c31b821b0086016433780030dce1bd436b8c21019e17d45de80f1228a0d6c13987512a0205f446d881500e24b6488f8be7061d) (ReplayFast.packedGroup 6 0x3144102821b0125025e047802d000a01743a0873d0e7e14d43b9895101271dcc0028093012e317c6318f6918d1025e3b9835f05d2447c242881b19e20db45b34093800a51246778d1318ce447c40d887b0fc2006a047c02d0006001439a804d8ee20ff2016c7352892023c01780970d6e000c39f873d00ba1d0438887150a6a1a544778f07012610043a3821b25e60d040268769011a00b440d887b0a3604bc52b4097805e1b3404b87350e7a2e1439f801b23ee19f421c80a30f62109ca6e91b0814700bc384860e812f1cd439f8b6c805f00bc047c767251900be3a08095011e006c04b87350e7a2e1401794490e7e366402e87270f6202ec64a80a31b59025e39a8741012a1cf45c2808f0e7e025c02e40bb8cea4a0c1748b1104b2323a04bc5351882312c57d8295185102560028160811f023c39a80031715023e11f873517121cd4a24873f1b321cf45c285350e821c9c57f85ff2892023c174883f117212947ca408fa892324c64085ff123a11f445f88c3116e225c3ba82eb18de549462d405d8e6a00fe5b08005018d00be2fd85ff1b91002e29a800a800f4d1c9a896b6800b00140018771000d0086060813e800b0014a249507004214b485885db18d6551c5e983dc8043001429a80c1027e00842df950707760f7416390208043585ca8390b10bb61db407780a9070d0016a248021012e02ec00283b307fe00bc19180052892008404b80bb07660ffc01787151c3e08141429546805f22d45a0400580421d2405d867d012e03fcb0b802f0dca036c41a84dd007e1d3400283e107ba1da41ad801b0a6a025494e8c472d064b4402e40058e9219f400d8535018200141ec83232d5500feb0b8021017600bc372883509ba1d2433e80ff003614d4102803f26a2030445d856b011d00be06180970a6a1b740178205007e5cd4635403f80421d2405d867d07c20f741ad83b70eda3a3c047402f8dba025c35d80c32c2e14d43a6802f18d603bc1ee82db296a02ac1db87690d5e00fc25e92d12dea5a0a017c02f003e040c48640c3812e585c05d802101d61b9435d83bb07b60d6c2f580210e9202ec33e8be90f8658c40a183210b7a023e102821b011d02ee28080978a6a03e40678097044a04fa04bc0cf012e23e405d80f90a6a4a3409f4005800a178204bc3b701fe14d4061802f003e025c11d820502a20322061c021048653745f490ab106a013c05e80ff003614d469780c3111a34fc084810b027e1ae4193920d188e12ba064d51306d50086b9580c90dc6512436d810d07662b0451085dd00410436a2481430db607d406486d10e7a03fc1da826d0ee22b146dc8ccd1b8e42645ed40c98dc21b8c0648535076e2fa423480ef005e007c081972d033e5472064c0c9020f1b841d98ac12a461092064c1430da254e436d86e10dc61cf404483dd0eda4a3410292a30191023e29a95b911b61dc440a808e81931b8439e8089251a08140a1853528920ed407f86d10dc6006c1f093c9084e231479581071db21d7c3b18293265217c4064818506e623a2083c535006e1cf469e86132a0250b207fc3130e92069207cc5350181023e0478afc8073182c304948f0d8a10fc01c84090c8503b627b8052818f1dcc593408383a60a9406387df010503866458c76819b32fc1b38a888117022cb95804f017a033406986d109f9034e36680fa819b022c36b86d10cd9022eb9580cd01161dcc3b8804f017a14d43a095b928922bf42b58d1701a623f45d9895f014233b2066c3ad009e02f406695b913aa034e0fd8bb4819b432c02780bd0d9a1b442eb80fb09f9022e3b9804f017a5cac0669501194e1cac04540cd815e3292010c1ab255e0082065c72107e5022616a8c6b0bba31c2014c0291a81020e01487aa80d300a442b40598d963c1c41b4053904e494c0ca820f2881012e78d80fe801314d457a8053001203a4a7d4009811214d40258f7d0106002433a8059293a22c440e806906b6490c5854069801201a4a6e853500963df430d82350106191c5b189450872441406680ca8113554c0298755127901660258adc80a714d40258f7d2ad20d6c00480830cea01a402986cd00b222c440e861b046a0c241738089223610e439c8b6281131cd438f80ec81072dc4034c6d100a5016650f8b728097014c015806900960164074873880b301a4025805900e31cd42ee85f50eaa455202cc0530d9a01642c5800916c62dcc2fb82590b762d5a034c05306ee557a025c0530d9a480c02986890012186c02592eb128a160c004861b084e014c34494dd0ffa4d1c65a8d771ae254f46be405b8eea2dd2029cb750eea191c5954009801201c45a240498ee6303a01fc2450409008e1d9808909c500267d687750e6a25a2002d3471fc2008c06980d901ae036c078810b2322458c01f808300a606040ba800504e609ec481910704124bcca1f88f3090e0982002c02921ca420c0e880691fc23a9c00281b300b60cf407c858d231a132424f80090fb621a43d3958905864822004c8590f3612040048c52800b074479f8539000a01243ee91810f7a3814a1840538046020c01f90e5021603c406c93471fc240ec0298eb713ba1e7c3ef80e10a72420a070cfe1207627743cf87df232205ec8c9967f03aa4654a028fab2302118c245403fa312464401f919300cb115c03a403f8046)))) (q (q (ReplayFast.packedGroup 6 0x3934753402980321d847ac803b00523a7432b94ad0be500a600c801300ea3a4475081050dce1d8439087230ebe01b4265844f1d36109c02b842d093617cc72a83ef09d21304433891f00523a6201dcea100323d64751804100763a72020c19b1d36118c03a403b80ca3a82012c01b08d9008600c83e100b9004e00986d10032004c03e8f588027009400c87210e3e01843228013002a00846f28e851cf25c0495892a70f1a020471d803a80431c7c00a801300c2191401280190e421d7c3928021046a34f40fe80412e02013474096e7254e1e340408e3b0d2e3af2026c0750e421c7c34b8c4880831c8438f8041002900ee34b8e9680271c9402692f504125074031803b0e4208d41398061004a006438f80150026035402c8def1baa37ac3769401094637cc1ab86571bd901663af8761098a1c84391807700b1021e00d80f680ef191437680771d6239f417b86571d5501de32296e10f1a1e3c424879b069a500470886571c11004e00c8e951bca380c74980132dc1013600c87210e3e0084b7e8e4d1d2d008638f80150e420084020cdef0dda0132010c71f004a005439080211d021bb434b8e828043018438f8015010e010432287212dd21fb4953879b0f1a594c71d80770d2e3af401096e121463ac2043c645004a377c7318e7105ee1bb473686571ced00be390871f0e461c94017406180321c8438f868f0cfa3a5c75e86ef0029009600c87210e3e1c8c3af872500c21a3c33e94f9004a39dc14b802e804b0064390875f0e4a081c01240778e421c7c34b8c4680c319a40308659188e01d2030c015003201843748e9480c3018400a86ed0cd23acc230807480c337bc3768014804339dc00c8e970e421c7c3af8725053a3844007898d0042126c4fa404d8d2e37ca012cd3d0469006601280870e421c7c41b8e4d00321b2c0fa8ae4804b1c8438f97032df2009430f804d00c1009602696f90e161c2403b897b285a37cc012920080ef0134b7c87210e3e537434980619d6a37cc9a3935101250136b7c8095242e1d843af804d01222092026c04d12f65be404a9217010e1c8438f8723084e0184726801915ad018675c8ebd00c23ac2026c97b2df2025490b87210e3e1c8c24d8427009a00647268fc2809b1c8c38f807512f601dc390849b084e1c9411a804d01321c344c680c1040a023c3b096352835025603a87210e3e025475984732e063ad204ac0750e421c7c391872508b6118475e8697003208d40178e70810f1c843928273046a021a048d0a30975021e1398087009b25ec026405988423ab2026c07500b23af47089347188e37cc851804c80b301d4390871f0e4a393402c81f5131a37f473893471465021e4bd827301220254391801b010d0256b7c87210e161c2438f866f1c9a20dc36594c70f9215da049c0750ec21c84391875f1d7a37cc2278eb1084e065c220805706e102463b096f90ebe026439087230122109c412809300ea4b0c04a845b1d1609e473840959bc609e46ef409181325be43b0875f0122028c41280950125028e390871f0e46025e00d87b0812b024404c87610ebe131403a845108aa09cc3b087210e3e1c8c3d88205012a09e473983d71bbd02563b08e8d07ae378a049ce6d04f23a22048ce6b04f23a1a047cea71d4211cc6f340878e421c7c392836280fb1c8438f869280bb1c7c3928422809b119c758402f8036263200ec091014e045c0ce80ac8037033c00d9449000a000c026808b11be22e402e8773003a244cb92896d134a270c4b089b52a56270200ec0050036013404588db00ba1dcc59388e110f6236492988df11721b645f4804f0dae000c2df9449140642c407780d30b8e00bc366801d0da2346c95c8ca3175a54c4679401d803a1fa4689405d8db22fa436b80030b7e14d4068877b15be006407785e7014e1642026c6cd012900bea2486cd0319006e00280c7010e000c03e808b11b6013c026802f000a14d400d8773153629742d08a68803701743108773010e01f4001808b11b621d4027804d2892001429a80d306ce3044607814d0035021e03e808b11b6013c026805d0a6a0014017823f01c101f603e80270826025203ec04d0a6a0014a2487490006392c3b8877318ee395c676895f1a2e04bc2b99526809b00143a48535017a009c0268fb480bb08140178535019e000c11a402f8a6a00bc05e808b11b601f40f4808f00ba001463b820504362054043408fa89200bc02e800500fa023c26182d10156022c46d88750d76481c2008bb50ee62c9c17f8516811f175c94680050a6a00bc03e81e900ba022c46d8815017a081410d8c77010f4b6431f407d80ba00bc04588db102a013c05e80050e9214d44af8c7719da0d9cb1c80fb13aa031202ec5350006017448997350409017601786d9005a1b5c36680030116236c40a88a917d2013c05e9449000a14d407780870da2081410d94ed00fa1dbc9f580e70b8e034c3b98b2700ba346c96c92b9019901f6102821b0006022c46d88151152013c05e80050a6a0efc3b685f50ad61dcc593805d25b20d9c542405d81ba3042017c0950d9a009cb518003019d00b601685350e6a2bfc002802f005a14d43668c76805b1cd4016800500ba0136001804c80bb00b43a0805d00fa1dcc0028b2c80fb01f40a0405d811e00b4017805d0e821cf439f8709012e) (q (ReplayFast.packedGroup 6 0x16401b80032892001423e8031002e0c7c218405b80b6031c018c00315fa041c018405b8d8a11d4016800315fa01643229449009a22d45a0803080b302e40018afd004600c63ba8084804b114c03a401b85d60ba4039400380b6001c03586cd000e5124002803708fa000c00c86d1100a031c45f88a500b1004e03a8013004a23f40309449003600dc02e8005081e28fc03e856b1639009600980750c3614d4a2486cd0da223f43108005006e031c012867507022f6405680a5147e0dfc2b58bb30061004e00986cd00c301d430d88fd0a6a512436d801b000a031c33e840f2ac222bc43d84352be615ac5d980970191004e009805d0c4201f202ec07511fa006ca248005006e11ec33f83fc802700dc10d80750c3614d4a2486d111fa00140638675002618840128381014a087c054401380ea1b4406386752892001447e873f0bae4fac01b861b0d820174009806100f64c34012842720fa3dfc12a86f5052d025e3ba80be80372c9c3ba801a80fb02643ba809c80b337ec03a4013819a0f0c06786c1009a34cc03e80210006025c06880590e361c54179801280b30e5c8ee80590d25034606680cf0cde000c00c825504c641f401b40cf8d821be2066c0030a6a0f0c36b8adf1751006600c8b7e80a300640284031803200c2064c01909f5031e00c8b84818b00644c640c3803204f2060c019058902fe00c86d481770064af640b980322642059c0191b6d02c600c8c40815b00646ba40ab80323202054c019178d029600c8c2e814700646bd409d803233da04cc0191b15025600c8a56811f006455a408b8032298a042c0191831020e00c8c6e80ef00644ae40738032316a038c019164101ae00c8b5280d300645ea406580322db2031c0191735015e00c8ae480ab0064538404f80322bfa024c0191669011e00c8b14808b006455f404180322aea01ec01913a255f45bf403b8b7e51240268a1501521b2201bc019171100d69a3935100aa4bea019c5c500ed00ae0578341004e10841a080af004e109c4d085bf04e606cc1e5805d1c9a1a5c87780bf005e1f743ed87910f3600aca0d8feb01ea0274023803d222602147a6402ba68e01041488f4d222602c48b6401f803a0af200dc01b1b49001e2c58006801b087c1874007805600d40199203003e01c4a2489a10356001c29a80af100e382c51b8075001a000c01b955501e6005201bc365020226aa015c033003e480ca8189a100e202bc403842900ae00aa019c01f0336566a00fc01f2b3617d401985d7075d007eacd801f2a020eba00fc8070bee16fc2dd85f50bae007ca2480352cd200dc00390e924061cd40bf80490eda019201bc00721d200dc03a401f800e381c2fb85bf100e43a49018071003e14d4b5c817f008a0124059878b007601d2024c33100e90116a2485f70b7617d42eb88072cd2480c03896b90b7e001c874807502fe0cc401b403b81fa00ec8878451222d00ee22b8463221900de5268a4f06a6292a00fd59b000e1cd429a93bd24e608d431b803b0bea00cc2eb8ee7009d001e003858b0a6a007c01d80370bea175c9ce403b881a17d42eb94dc800f001c00f858b2b3614d401980630c6e00dc40385f70b7610ba019c21100e9001e00f858b2406566c13994490e6a14d40728055100e17dc2fa8e070b7e16ec2eb8907011608e4001840d0c5e18dca6e807526a24af400380cb0e7605e406c80330eda1172019c0f12b3619bcaaa8987078a09741c2850d03b200ec0228049006601a489d8451228101a622b8463227100ce03582ab00660cb47c484631f1d012653c8a8109c2037a022c159149500ee039806b055601140199025206a416401d9054808b3f547fb8fb91fea00ee26480828067011404e8f3f0f32038c034401f8b1600cc00f810b01b6035c2fa89770bae00aca6e9431013100ae03a85f70b76201c29a8211246e35cc3fc8188803f00cc159858b2aaa480cacd82e300e2000c92886d701d200ac5d48ddb29ba01d400f91ff042100ce019809524b100ce2c5920324b21d8c14b814500e200cc05585db0be900ce2c5920324b201c43b185bd0b760a5c2df89070146512439a80d9014a17d42eb8049011e02b482687f90066048c092866b0d5a00ea056d2590b7a16fc2dd89070b16028c05280490311023e0478188809317d42eb9203120e1cd429a8a0b023a0122047c5f50bae480c39a8345009301d4024808e81570ae407740a3881a109c04cc0752b36195c10840958ec60a72006c807001a17da049d4490009004e00981128123004c127408f802608f2045c01304dd02060098bc280fb004c7eb407780264d32036c0130c45019600980b880c3004c8f2405d80261dea02dc01320510166009864e809f004ca0b404d802613e2024c01327ed010600993128077004c38e402f80261d92013c01321c5001601389a1000900a633c8074804f00145bb8217003500262708074800b002402d80048013000c5b7802700122dda002c0051655009e00d8535000a084c01480270116013c46d8405040a086c024881511525604184812d0e060b9446e40298ee60014689800329a5008600991e6800b00143238b76803302bc00d401181960042009c01300321d7c0148021268e0a72014d6f5002500860098021030a00bcb6c8e728043008401487210e3e1a5c38f80290e42) (ReplayFast.packedGroup 5 0x42012c00307660b840184011805a0042005c0570eea00a40058021000614d401280c50092019404983ad0766017c27b804700e6243c2e3881324a65494b568479006e0c54648402980060b04aa380c0804b1dd400580210092019404983b300be01cc18785c71032204c400925305065ab4061800f006d000603880230002000c018801a8047000c12840218006008483683fc804341b400b401f812613dc001805f001a0f3404a81950136014c3e881bc801f0f3400740178eea0122007c535009a004c0008003002e003c001801d8db6003200bc0030d920132009c0010d7200f2002d501017500060138013282600140c9874105f201641a08019000217f4001801f2195004e013801321621dac1e183c1068216fc2eb85db042e541c07780a71b1e07241c5808112ee16fc6c78003012206041ea40138056009c00e82550682006400085fd0a6a005c001869f117e230c44b8021032600140118013004a19743ba84f70165009605595ff0145008e041809d2e2e008a010c3410032000400e8535002e000c1c987150ede171c010805d005e0a2cb5e40218bfa095434f88c3112e0084009807d0eea0c1c059402181060274b8b87cd0041008eadd8020803f171c2cb807c803b0e4438a8395000a064c1a08019000217f402686c70ede171c2cb806a8003000c29a834104e606cc01b86bb0db6007c0f48263003a19f4025868f2e6a002c0118043000245447f082a704064c9401a8f3c80432c9c9308b288037031c34a8029001a08fc362802b00be024c3e1802d003600943b7948d0776018401084d920a23dca012c00d0bba176c05a8c6b059e5c44372401b801a1b143e1802d044614d4a47823f0056032c6cb87190c12006c2eb85ed00fe112401292310c62072a00dc00d0d8a00ac29a87c3005a032c30485f90126013ca47823f00be42ac3b7948d145a006c1dc81cb00721b9410d811909ba0c34b028813017601bc3c24021a0ae417c2c79014801b016c010800c80f314d4027405b803219f400680c70bf6017c035809300b6092c01f405b8a6a013c049807911fa00dc03283072e2e171c8558046801b14d402f8019018e17ec33e80c5293a22c440e80c50032015c027800d061a0ba402d400d843e3e6c006407b8bb6315c177407581d6035c2ee807480bf02bc03d805f0c8e021c04a407ba16204b4a0d807b021202d203dc07b0056176c658407b800600ac16b83dc805300a400a407598ae01ce3b793c9005901b62c6849480c316340d640058346001202ec5b90009016e05e80b68047000c0114031820e00c202cd4e3064900c636d806c802f008402d8019014a))) (q (ReplayFast.packedGroup 4 0x2840224003804e000cabe80332a0e00ec03d4009800216f4001802f00621b0c0064001800600540018535001200dc0058017009e003c362809300561f0c00d802d0dc2181c03680cb00d600b401f809308fa00ac02f800106f600440ca80a1201e02340f28060802300ac04a400f8a6a002c00b804f001200dc00080030126017c015800d00d6025403b873d0dc2019c044901a8017005c00485350016013c049803700020bac0358057011a095c1cd91eb2a2a517a005c009006e002c01b80790002095c02f809325ba206445c91eb00d5002e02f8093000214d403180a925ba11f440c881300ce22e4929808b0d3a1c04b198592801300240018535001e015c0058422801f002429a80010db6013c211806b2a02007c032400980460024001800b8db6006a004c02300120004001805f25ba204c40d87d70db600341e6882701260004005839b27d6004404a800f00a613dc0344011811e03b4051400f80be024c1a180948017024c000829b01290026001801d00be024c29a80a500c600041bd83cd00aa01440ca81bd0faa218400484ab094e100418f847908fa006401b93b3207e06fa000c00100e201ac00180150042000c29a87750016021405895470766017c04984f700e6171c01280c7001a391c01b800f0d6e18244d880510f86) (q (ReplayFast.packedGroup 2 0x2bc29a804f0046000c00480710002002c17580030126001494685c7011a0e6c92b81950129002e0078003004600b400680930022002a007c00300460104000805f0126001494685c71145000e0118001001e009cb9588f9216201d4001401180be4b7440d887b09e2027a007c0130099003631080008017) (ReplayFast.packedGroup 0 0xe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38730 : (runProg 6 (evenMask 217) (s38730,get4 s38730 0) p38730).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h94 h100 h104 h112 h119 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u48 := (R u112 Z2454 112)
  have u55 := (R u119 Z2825 119)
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
  have good : Claims4 f s38730 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3531,(R Z7048 u104 104),(R u1 Z3 1)⟩,⟨(R u1 Z817 1),Z4575,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1712,Z5331,Z1712,Z1712⟩,⟨(R u57 Z2521 57),Z6054,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3718,Z7250,(R (R Z166 u12 12) u20 20)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4963,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1893,Z5462,Z1893,Z1893⟩,⟨Z2680,(R Z6430 u104 104),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z342 7),Z4071,(R Z7517 u104 104),(R u7 Z342 7)⟩,⟨(R u121 Z1280 121),(R (R Z5088 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2117 121),Z5613,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2945 57),(R Z6764 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z587 76),Z4275,Z7746,(R u76 Z587 76)⟩,⟨Z1461,(R (R Z5183 u20 20) u84 84),Z1461,Z1461⟩,⟨(R u112 (R u76 Z2275 76) 112),Z5741,(R u112 (R u76 Z2275 76) 112),(R u112 (R u76 Z2275 76) 112)⟩,⟨Z3324,Z6899,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3583,(R Z7076 u80 80),(R u65 Z21 65)⟩,⟨(R Z885 u20 20),Z4638,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1756,(R Z5355 u100 100),Z1756,Z1756⟩,⟨Z2570,Z6138,Z2570,Z2570⟩⟩,⟨⟨Z270,Z3756,(R Z7300 u80 80),Z270⟩,⟨(R u7 Z1132 7),Z4988,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1931,(R Z5509 u100 100),Z1931,Z1931⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),(R Z6550 u104 104),(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4127 u20 20) u84 84),Z7568,(R u65 Z424 65)⟩,⟨Z1343,(R (R Z5113 u20 20) u84 84),Z1343,Z1343⟩,⟨Z2171,Z5641,Z2171,Z2171⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6808,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z631,Z4362,(R Z7777 u104 104),Z631⟩,⟨Z1564,Z5212,Z1564,Z1564⟩,⟨Z2332,Z5783,Z2332,Z2332⟩,⟨Z3378,Z6926,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,Z7146,(R u1 Z38 1)⟩,⟨(R Z938 u20 20),(R (R Z4904 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1790,Z5388,Z1790,Z1790⟩,⟨Z2611,Z6226,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z305 7),Z3806,(R Z7357 u104 104),(R u7 Z305 7)⟩,⟨Z1182,Z5033,Z1182,Z1182⟩,⟨(R Z1974 u104 104),Z5540,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 Z2813 126),Z6713,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4151 u20 20) u84 84),(R Z7613 u104 104),(R u76 Z477 76)⟩,⟨Z1376,(R (R (R Z5133 u20 20) u84 84) u100 100),Z1376,Z1376⟩,⟨Z2208,(R Z5667 u100 100),Z2208,Z2208⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z6851 u104 104),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z683,Z4440,Z7815,Z683⟩,⟨(R u127 Z1594 127),(R Z5250 u100 100),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u126 Z2391 126),Z5833,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3428,Z6956,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3675,(R Z7173 u80 80),(R u65 Z70 65)⟩,⟨Z1054,Z4934,Z1054,Z1054⟩,⟨Z1828,Z5433,Z1828,Z1828⟩,⟨(R u119 Z2652 119),(R Z6334 u80 80),(R u119 Z2652 119),(R u119 Z2652 119)⟩⟩,⟨⟨(R u71 Z326 71),Z3863,(R (R Z7448 u80 80) u104 104),(R u71 Z326 71)⟩,⟨(R Z1231 u84 84),(R (R Z5069 u20 20) u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2042,(R Z5593 u100 100),Z2042,Z2042⟩,⟨(R u127 (R u119 Z2868 119) 127),Z6740,(R u127 (R u119 Z2868 119) 127),(R u127 (R u119 Z2868 119) 127)⟩⟩,⟨⟨Z519,Z4204,Z7693,Z519⟩,⟨Z1401,(R (R Z5155 u20 20) u84 84),Z1401,Z1401⟩,⟨Z2237,(R Z5695 u100 100),Z2237,Z2237⟩,⟨(R u126 Z3205 126),Z6879,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4500 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z5307,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u127 Z2439 127),Z5978,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3473,Z6999,Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3546,Z7059,(R u1 Z7 1)⟩,⟨(R u65 Z843 65),Z4584,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1718,Z5341,Z1718,Z1718⟩,⟨(R u121 Z2538 121),Z6074,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3726,Z7270,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,Z4968,Z1108,Z1108⟩,⟨Z1899,Z5471,Z1899,Z1899⟩,⟨Z2697,Z6466,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z363 71),Z4087,Z7532,(R u71 Z363 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5093 u20 20) u84 84),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2125 121),Z5619,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2949 121),Z6772,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4291,Z7752,(R (R u76 Z594 76) u80 80)⟩,⟨Z1484,(R (R Z5188 u20 20) u84 84),Z1484,Z1484⟩,⟨(R u76 Z2284 76),Z5748,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3333,Z6909,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3591,(R Z7090 u104 104),(R u65 Z26 65)⟩,⟨Z899,Z4679,Z899,Z899⟩,⟨(R Z1760 u100 100),(R Z5361 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2584 u58 58),Z6162,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨Z288,Z3776,Z7307,Z288⟩,⟨(R u7 Z1143 7),(R Z4994 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5518,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u119 Z2749 119),Z6574,(R u119 Z2749 119),(R u119 Z2749 119)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4132 u20 20) u84 84),Z7588,(R u65 Z431 65)⟩,⟨Z1352,(R (R Z5118 u20 20) u84 84),Z1352,Z1352⟩,⟨Z2183,Z5648,Z2183,Z2183⟩,⟨(R u57 Z3020 57),Z6815,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z646,Z4383,Z7797,Z646⟩,⟨(R Z1578 u63 63),(R Z5223 u100 100),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2342 u125 125),Z5793,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3385,(R Z6933 u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,Z7152,(R u1 Z42 1)⟩,⟨Z943,(R (R (R Z4909 u20 20) u84 84) u100 100),Z943,Z943⟩,⟨(R Z1815 u100 100),Z5405,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2634 u55 55),Z6254,(R Z2634 u55 55),(R Z2634 u55 55)⟩⟩,⟨⟨(R u7 Z310 7),Z3830,Z7375,(R u7 Z310 7)⟩,⟨(R Z1205 u20 20),Z5049,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1981 7),Z5557,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2821,Z6718,Z2821,Z2821⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4168 u20 20) u84 84),(R Z7625 u104 104),(R u76 Z481 76)⟩,⟨Z1384,(R (R Z5138 u20 20) u84 84),Z1384,Z1384⟩,⟨Z2213,(R Z5672 u100 100),Z2213,Z2213⟩,⟨Z3071,Z6859,Z3071,Z3071⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4456,(R Z7824 u104 104),(R (R Z702 u80 80) u94 94)⟩,⟨Z1600,Z5268,Z1600,Z1600⟩,⟨(R Z2423 u48 48),Z5858,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3445,Z6972,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3690,(R Z7193 u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1070,Z4939,Z1070,Z1070⟩,⟨Z1832,Z5438,Z1832,Z1832⟩,⟨(R u119 Z2658 119),Z6366,(R u119 Z2658 119),(R u119 Z2658 119)⟩⟩,⟨⟨(R u71 Z330 71),Z3875,(R Z7457 u80 80),(R u71 Z330 71)⟩,⟨(R u57 Z1239 57),(R (R Z5074 u20 20) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2054 u48 48),Z5598,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u64 Z2895 64),Z6745,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R u76 Z529 76),Z4239,Z7705,(R u76 Z529 76)⟩,⟨Z1421,(R (R Z5161 u20 20) u84 84),Z1421,Z1421⟩,⟨Z2241,(R Z5700 u100 100),Z2241,Z2241⟩,⟨(R u127 (R u119 Z3255 119) 127),Z6887,(R u127 (R u119 Z3255 119) 127),(R u127 (R u119 Z3255 119) 127)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4507 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1672 1),Z5314,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u127 Z2444 127),Z5994,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3495,Z7012,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3551,(R Z7063 u104 104),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),Z4608,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1729,Z5346,Z1729,Z1729⟩,⟨(R u121 Z2547 121),Z6094,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3735,Z7276,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1118,(R Z4979 u100 100),Z1118,Z1118⟩,⟨Z1919,Z5485,Z1919,Z1919⟩,⟨(R (R Z2715 u84 84) u100 100),Z6494,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z389 1),Z4111,Z7542,(R u1 Z389 1)⟩,⟨Z1316,(R (R Z5098 u20 20) u84 84),Z1316,Z1316⟩,⟨Z2136,Z5623,Z2136,Z2136⟩,⟨(R u121 Z2955 121),(R Z6786 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z4308,(R Z7761 u104 104),(R (R u76 Z598 76) u80 80)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5197,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2313,Z5758,Z2313,Z2313⟩,⟨Z3353,Z6918,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3596,Z7121,(R u65 Z30 65)⟩,⟨Z910,Z4688,Z910,Z910⟩,⟨(R Z1764 u100 100),Z5373,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2596,Z6182,Z2596,Z2596⟩⟩,⟨⟨Z292,Z3783,Z7320,Z292⟩,⟨(R u71 Z1163 71),(R Z4999 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1957,(R Z5523 u100 100),Z1957,Z1957⟩,⟨Z2764,Z6622,Z2764,Z2764⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4139 u20 20) u84 84),(R Z7592 u104 104),(R Z461 u12 12)⟩,⟨Z1361,(R (R Z5123 u20 20) u84 84),Z1361,Z1361⟩,⟨Z2189,(R Z5657 u100 100),Z2189,Z2189⟩,⟨(R u57 Z3033 57),Z6832,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z651,(R Z4422 u100 100),Z7801,Z651⟩,⟨Z1582,Z5238,Z1582,Z1582⟩,⟨(R Z2347 u125 125),Z5809,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3412,(R Z6938 u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3649,Z7156,(R u65 Z62 65)⟩,⟨(R Z968 u84 84),(R (R Z4915 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1820,Z5412,Z1820,Z1820⟩,⟨Z2642,(R Z6298 u80 80),Z2642,Z2642⟩⟩,⟨⟨(R u7 Z317 7),Z3839,(R Z7413 u80 80),(R u7 Z317 7)⟩,⟨Z1212,(R (R Z5059 u20 20) u84 84),Z1212,Z1212⟩,⟨(R u7 Z1992 7),Z5579,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 (R u119 Z2856 119) 127),(R Z6726 u104 104),(R u127 (R u119 Z2856 119) 127),(R u127 (R u119 Z2856 119) 127)⟩⟩,⟨⟨Z486,(R (R Z4176 u20 20) u84 84),Z7650,Z486⟩,⟨Z1389,(R (R Z5145 u20 20) u84 84),Z1389,Z1389⟩,⟨Z2223,(R Z5677 u100 100),Z2223,Z2223⟩,⟨(R Z3095 u58 58),(R Z6864 u104 104),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4469 u100 100),(R Z7835 u104 104),(R u7 Z710 7)⟩,⟨Z1614,Z5281,Z1614,Z1614⟩,⟨(R u112 Z2428 112),Z5866,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3451,Z6985,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3696,(R Z7210 u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1075,Z4950,Z1075,Z1075⟩,⟨Z1836,(R Z5443 u100 100),Z1836,Z1836⟩,⟨Z2667,(R Z6382 u104 104),Z2667,Z2667⟩⟩,⟨⟨Z334,Z3923,(R Z7468 u80 80),Z334⟩,⟨(R u121 Z1265 121),(R (R Z5078 u20 20) u84 84),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2086 57),Z5603,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u119 Z2905 119),Z6750,(R u119 Z2905 119),(R u119 Z2905 119)⟩⟩,⟨⟨Z538,Z4247,(R Z7713 u104 104),Z538⟩,⟨(R u76 Z1432 76),(R (R Z5167 u20 20) u84 84),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2250,Z5709,Z2250,Z2250⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6891,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R Z779 u12 12),Z4524,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1694 65),Z5319,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),Z6018,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,⟨Z3503,Z7018,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3568,(R Z7072 u80 80),(R u1 Z17 1)⟩,⟨Z859,Z4616,Z859,Z859⟩,⟨Z1738,Z5350,Z1738,Z1738⟩,⟨Z2556,Z6118,Z2556,Z2556⟩⟩,⟨⟨Z247,Z3741,(R Z7295 u80 80),Z247⟩,⟨(R Z1126 u94 94),Z4983,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1923,Z5501,Z1923,Z1923⟩,⟨Z2719,Z6534,Z2719,Z2719⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4122 u20 20) u84 84),Z7548,(R u65 Z415 65)⟩,⟨(R Z1337 u94 94),(R (R (R Z5103 u20 20) u84 84) u100 100),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5630,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2962 121),Z6800,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z621,Z4340,(R Z7771 u104 104),Z621⟩,⟨(R Z1499 u125 125),Z5205,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5766,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3372,Z6922,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3611,(R Z7132 u104 104),(R u65 Z34 65)⟩,⟨(R Z914 u84 84),Z4714,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1773,Z5380,Z1773,Z1773⟩,⟨Z2605,Z6202,Z2605,Z2605⟩⟩,⟨⟨Z296,Z3789,Z7337,Z296⟩,⟨(R u119 (R u71 Z1171 71) 119),Z5018,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z1969,(R Z5528 u100 100),Z1969,Z1969⟩,⟨(R u126 Z2806 126),Z6666,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u76 Z469 76),(R (R Z4146 u20 20) u84 84),Z7605,(R u76 Z469 76)⟩,⟨Z1372,(R (R (R Z5128 u20 20) u84 84) u100 100),Z1372,Z1372⟩,⟨Z2200,(R Z5661 u100 100),Z2200,Z2200⟩,⟨(R u121 Z3047 121),(R Z6843 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z657,Z4431,(R Z7808 u104 104),Z657⟩,⟨(R u127 Z1588 127),Z5245,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u126 Z2384 126),Z5825,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3422,(R Z6942 u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3663,(R Z7163 u104 104),(R u65 Z66 65)⟩,⟨Z1044,Z4921,Z1044,Z1044⟩,⟨Z1824,Z5428,Z1824,Z1824⟩,⟨(R u119 Z2646 119),(R Z6318 u80 80),(R u119 Z2646 119),(R u119 Z2646 119)⟩⟩,⟨⟨(R u71 Z321 71),Z3858,(R Z7437 u80 80),(R u71 Z321 71)⟩,⟨Z1224,(R (R Z5063 u20 20) u84 84),Z1224,Z1224⟩,⟨(R u119 (R u71 Z2019 71) 119),(R Z5588 u100 100),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R u127 (R u119 Z2860 119) 127),Z6735,(R u127 (R u119 Z2860 119) 127),(R u127 (R u119 Z2860 119) 127)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4182 u20 20) u84 84),Z7667,(R Z514 u12 12)⟩,⟨Z1393,(R (R Z5151 u20 20) u84 84),Z1393,Z1393⟩,⟨Z2232,(R Z5684 u100 100),Z2232,Z2232⟩,⟨(R Z3119 u128 128),(R Z6869 u104 104),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4476 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1637,Z5290,Z1637,Z1637⟩,⟨(R u112 Z2434 112),Z5962,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3469,Z6993,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3712,Z7232,(R (R Z162 u12 12) u20 20)⟩,⟨Z1082,Z4955,Z1082,Z1082⟩,⟨Z1871,(R Z5450 u100 100),Z1871,Z1871⟩,⟨Z2672,Z6406,Z2672,Z2672⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4052 u20 20) u84 84),(R (R Z7481 u80 80) u104 104),(R u7 Z338 7)⟩,⟨(R u121 Z1274 121),(R (R Z5083 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2097 57),Z5608,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z2930 u104 104) u128 128),Z6756,(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨(R u76 Z580 76),Z4263,Z7739,(R u76 Z580 76)⟩,⟨(R Z1442 u84 84),(R (R Z5178 u20 20) u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R (R Z2268 u12 12) u48 48),Z5722,(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,⟨Z3318,Z6895,Z3318,Z3318⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),Z4547,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R u65 Z1701 65),Z5327,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2507,Z6038,Z2507,Z2507⟩,⟨Z3521,(R Z7029 u104 104),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3533,Z7055,(R u1 Z4 1)⟩,⟨(R u1 Z823 1),Z4578,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1713,Z5332,Z1713,Z1713⟩,⟨(R u57 Z2524 57),Z6058,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u76 Z178 76),Z3719,Z7255,(R u76 Z178 76)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4964,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1894,Z5465,Z1894,Z1894⟩,⟨Z2683,Z6442,Z2683,Z2683⟩⟩,⟨⟨(R u7 Z343 7),Z4080,Z7520,(R u7 Z343 7)⟩,⟨Z1282,(R (R Z5089 u20 20) u84 84),Z1282,Z1282⟩,⟨(R u121 Z2119 121),Z5614,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2946 57),Z6765,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z588 76),Z4279,Z7748,(R u76 Z588 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5184 u20 20) u84 84),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u76 Z2278 76),Z5744,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3326,Z6901,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3585,(R (R Z7077 u80 80) u104 104),(R u65 Z22 65)⟩,⟨(R Z887 u20 20),Z4639,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1757,(R Z5357 u100 100),Z1757,Z1757⟩,⟨Z2576,Z6142,Z2576,Z2576⟩⟩,⟨⟨Z271,Z3757,(R Z7301 u80 80),Z271⟩,⟨(R u7 Z1135 7),Z4989,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1937,Z5510,Z1937,Z1937⟩,⟨(R (R Z2744 u54 54) u61 61),Z6554,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4128 u20 20) u84 84),Z7572,(R u65 Z427 65)⟩,⟨Z1346,(R (R (R Z5115 u20 20) u84 84) u100 100),Z1346,Z1346⟩,⟨Z2173,Z5644,Z2173,Z2173⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6810,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z635,Z4364,Z7778,Z635⟩,⟨Z1574,Z5213,Z1574,Z1574⟩,⟨Z2334,Z5784,Z2334,Z2334⟩,⟨Z3380,(R Z6927 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,(R Z7147 u104 104),(R u1 Z39 1)⟩,⟨(R Z940 u20 20),(R (R Z4905 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1791,Z5394,Z1791,Z1791⟩,⟨Z2612,(R Z6234 u80 80),Z2612,Z2612⟩⟩,⟨⟨(R u7 Z306 7),Z3808,Z7360,(R u7 Z306 7)⟩,⟨Z1191,Z5034,Z1191,Z1191⟩,⟨Z1975,Z5547,Z1975,Z1975⟩,⟨(R u126 Z2815 126),Z6714,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z4154 u20 20) u84 84),Z7614,(R u76 Z478 76)⟩,⟨Z1378,(R (R (R Z5134 u20 20) u84 84) u100 100),Z1378,Z1378⟩,⟨Z2209,(R Z5668 u100 100),Z2209,Z2209⟩,⟨(R u121 Z3058 121),Z6856,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z685,Z4448,(R Z7818 u104 104),Z685⟩,⟨(R u127 Z1595 127),(R Z5255 u100 100),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u126 Z2393 126),Z5835,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3430,Z6957,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3677,Z7174,(R u65 Z71 65)⟩,⟨Z1058,Z4935,Z1058,Z1058⟩,⟨Z1829,Z5434,Z1829,Z1829⟩,⟨Z2655,Z6350,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z327 71),Z3864,(R Z7449 u80 80),(R u71 Z327 71)⟩,⟨(R Z1233 u84 84),(R (R Z5070 u20 20) u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2049,(R Z5594 u100 100),Z2049,Z2049⟩,⟨(R u127 (R u119 Z2869 119) 127),Z6741,(R u127 (R u119 Z2869 119) 127),(R u127 (R u119 Z2869 119) 127)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4207 u100 100),Z7695,(R u76 Z522 76)⟩,⟨Z1407,(R (R Z5157 u20 20) u84 84),Z1407,Z1407⟩,⟨Z2238,(R Z5696 u100 100),Z2238,Z2238⟩,⟨(R u126 Z3207 126),Z6884,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4502 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1659,Z5308,Z1659,Z1659⟩,⟨Z2440,Z5982,Z2440,Z2440⟩,⟨Z3475,Z7002,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3547,Z7060,(R u1 Z9 1)⟩,⟨(R u65 Z845 65),Z4599,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1723,Z5342,Z1723,Z1723⟩,⟨(R u121 Z2541 121),Z6078,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3727,Z7272,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1112,Z4975,Z1112,Z1112⟩,⟨Z1903,Z5476,Z1903,Z1903⟩,⟨Z2703,(R Z6474 u104 104),Z2703,Z2703⟩⟩,⟨⟨(R u71 Z366 71),Z4091,Z7537,(R u71 Z366 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5094 u20 20) u84 84),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2126 121),Z5620,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2951 121),(R Z6774 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z4300,(R Z7754 u104 104),(R (R u76 Z595 76) u80 80)⟩,⟨Z1485,(R (R Z5190 u20 20) u84 84),Z1485,Z1485⟩,⟨(R u112 (R u76 Z2287 76) 112),Z5750,(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,⟨Z3337,Z6910,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3593,Z7097,(R u65 Z27 65)⟩,⟨Z907,Z4683,Z907,Z907⟩,⟨(R Z1761 u100 100),Z5368,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6170,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z289,Z3778,Z7308,Z289⟩,⟨(R u7 Z1146 7),(R Z4996 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5519,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u119 Z2757 119),Z6602,(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨Z436,(R (R Z4134 u20 20) u84 84),Z7589,Z436⟩,⟨Z1355,(R (R Z5119 u20 20) u84 84),Z1355,Z1355⟩,⟨Z2185,Z5650,Z2185,Z2185⟩,⟨(R u57 Z3021 57),Z6821,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z647,Z4384,(R Z7798 u104 104),Z647⟩,⟨(R Z1579 u63 63),(R Z5235 u100 100),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2344 u125 125),Z5794,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3386,(R Z6934 u80 80),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3644,(R Z7153 u104 104),(R u1 Z43 1)⟩,⟨(R Z964 u84 84),(R (R Z4910 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1816 u100 100),Z5406,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2635 u55 55),Z6262,(R Z2635 u55 55),(R Z2635 u55 55)⟩⟩,⟨⟨(R u7 Z314 7),Z3833,(R Z7378 u104 104),(R u7 Z314 7)⟩,⟨Z1206,Z5051,Z1206,Z1206⟩,⟨(R u7 Z1984 7),Z5564,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u119 Z2852 119),Z6723,(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨(R u76 Z482 76),(R (R Z4170 u20 20) u84 84),Z7636,(R u76 Z482 76)⟩,⟨Z1385,(R (R Z5142 u20 20) u84 84),Z1385,Z1385⟩,⟨Z2217,(R Z5674 u100 100),Z2217,Z2217⟩,⟨(R u64 Z3088 64),Z6860,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4458,(R Z7825 u104 104),(R (R Z704 u80 80) u94 94)⟩,⟨Z1606,Z5273,Z1606,Z1606⟩,⟨(R (R Z2425 u48 48) u63 63),Z5860,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,⟨Z3446,Z6975,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3691,(R Z7195 u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1072,(R Z4940 u100 100),Z1072,Z1072⟩,⟨Z1833,Z5439,Z1833,Z1833⟩,⟨Z2659,Z6370,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z331 71),Z3881,(R Z7461 u80 80),(R u71 Z331 71)⟩,⟨(R u57 Z1242 57),(R (R Z5075 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2055 u48 48),Z5599,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u64 Z2896 64),Z6746,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z531,Z4242,(R Z7707 u104 104),Z531⟩,⟨(R u76 Z1423 76),(R (R Z5162 u20 20) u84 84),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2242,(R Z5702 u100 100),Z2242,Z2242⟩,⟨(R u127 Z3256 127),Z6888,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4508 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1680,(R Z5315 u100 100),Z1680,Z1680⟩,⟨(R u127 Z2446 127),Z5998,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3498,Z7014,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3563,Z7064,(R u1 Z14 1)⟩,⟨(R u65 Z853 65),Z4610,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1731,Z5347,Z1731,Z1731⟩,⟨(R u121 Z2548 121),Z6106,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3737,(R Z7278 u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1121,Z4980,Z1121,Z1121⟩,⟨Z1920,Z5486,Z1920,Z1920⟩,⟨(R (R Z2716 u84 84) u100 100),Z6502,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z392 1),Z4112,Z7544,(R u1 Z392 1)⟩,⟨Z1322,(R (R Z5099 u20 20) u84 84),Z1322,Z1322⟩,⟨Z2145,Z5626,Z2145,Z2145⟩,⟨(R u121 Z2956 121),(R (R Z6788 u80 80) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z599,Z4318,Z7764,Z599⟩,⟨(R (R Z1496 u94 94) u125 125),Z5198,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5759,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3355,Z6919,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3606,(R Z7123 u104 104),(R u65 Z31 65)⟩,⟨(R Z911 u84 84),Z4710,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1765,Z5374,Z1765,Z1765⟩,⟨Z2598,Z6186,Z2598,Z2598⟩⟩,⟨⟨Z293,Z3784,Z7322,Z293⟩,⟨(R u119 (R u71 Z1165 71) 119),(R Z5000 u100 100),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨Z1959,(R Z5524 u100 100),Z1959,Z1959⟩,⟨(R Z2770 u125 125),(R Z6634 u104 104),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4140 u20 20) u84 84),Z7593,(R Z462 u12 12)⟩,⟨Z1368,(R (R Z5124 u20 20) u84 84),Z1368,Z1368⟩,⟨Z2194,(R Z5658 u100 100),Z2194,Z2194⟩,⟨(R u57 Z3034 57),(R Z6834 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z652,(R Z4423 u100 100),(R Z7803 u104 104),Z652⟩,⟨(R u127 Z1583 127),Z5239,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u126 (R u112 Z2377 112) 126),Z5811,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3413,(R Z6939 u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3651,(R Z7158 u104 104),(R u65 Z63 65)⟩,⟨Z969,(R (R Z4916 u20 20) u84 84),Z969,Z969⟩,⟨Z1821,Z5413,Z1821,Z1821⟩,⟨Z2643,(R Z6302 u80 80),Z2643,Z2643⟩⟩,⟨⟨(R u71 Z318 71),Z3840,(R Z7416 u80 80),(R u71 Z318 71)⟩,⟨Z1217,(R (R Z5060 u20 20) u84 84),Z1217,Z1217⟩,⟨(R u7 Z1995 7),Z5581,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u119 Z2857 119),Z6731,(R u119 Z2857 119),(R u119 Z2857 119)⟩⟩,⟨⟨Z491,(R (R Z4178 u20 20) u84 84),Z7654,Z491⟩,⟨Z1390,(R (R Z5146 u20 20) u84 84),Z1390,Z1390⟩,⟨Z2224,(R Z5678 u100 100),Z2224,Z2224⟩,⟨Z3106,Z6865,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z713 7),(R Z4471 u100 100),(R Z7844 u104 104),(R u7 Z713 7)⟩,⟨(R u64 Z1616 64),Z5282,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u112 Z2429 112),Z5869,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3454,(R Z6987 u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3707,Z7217,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,Z4952,Z1076,Z1076⟩,⟨Z1837,(R Z5444 u100 100),Z1837,Z1837⟩,⟨Z2668,Z6386,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z335 7),Z3963,(R (R Z7469 u80 80) u104 104),(R u7 Z335 7)⟩,⟨(R u121 Z1268 121),(R (R Z5079 u20 20) u84 84),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2089 57),Z5604,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u119 Z2908 119),Z6751,(R u119 Z2908 119),(R u119 Z2908 119)⟩⟩,⟨⟨Z545,Z4248,Z7720,Z545⟩,⟨Z1433,(R (R Z5168 u20 20) u84 84),Z1433,Z1433⟩,⟨Z2256,Z5714,Z2256,Z2256⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6892,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z4539,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R u65 Z1695 65),Z5322,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),Z6022,(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128)⟩,⟨Z3505,Z7020,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3569,(R Z7073 u80 80),(R u1 Z18 1)⟩,⟨Z864,Z4627,Z864,Z864⟩,⟨Z1743,(R Z5352 u100 100),Z1743,Z1743⟩,⟨Z2560,Z6122,Z2560,Z2560⟩⟩,⟨⟨Z267,Z3750,(R Z7297 u80 80),Z267⟩,⟨(R Z1127 u94 94),Z4985,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1924,Z5503,Z1924,Z1924⟩,⟨Z2738,Z6538,Z2738,Z2738⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4123 u20 20) u84 84),Z7550,(R u65 Z418 65)⟩,⟨(R Z1339 u94 94),(R (R Z5109 u20 20) u84 84),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5638,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2963 121),(R Z6801 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z625,Z4356,Z7772,Z625⟩,⟨Z1553,Z5206,Z1553,Z1553⟩,⟨Z2323,Z5777,Z2323,Z2323⟩,⟨Z3373,Z6923,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z35,Z3613,Z7135,Z35⟩,⟨Z915,Z4715,Z915,Z915⟩,⟨Z1787,Z5382,Z1787,Z1787⟩,⟨Z2607,Z6206,Z2607,Z2607⟩⟩,⟨⟨Z297,Z3801,Z7339,Z297⟩,⟨(R u71 Z1172 71),Z5019,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1971 u104 104),(R Z5529 u100 100),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u126 Z2807 126),(R Z6674 u104 104),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4147 u20 20) u84 84),(R Z7607 u104 104),(R u76 Z470 76)⟩,⟨Z1373,(R (R (R Z5129 u20 20) u84 84) u100 100),Z1373,Z1373⟩,⟨Z2204,(R Z5663 u100 100),Z2204,Z2204⟩,⟨(R u121 Z3048 121),Z6845,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z663,Z4434,(R Z7809 u104 104),Z663⟩,⟨(R u127 Z1589 127),(R Z5247 u100 100),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z5826,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3424,Z6946,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3670,(R Z7164 u104 104),(R u65 Z67 65)⟩,⟨Z1046,Z4922,Z1046,Z1046⟩,⟨Z1825,Z5429,Z1825,Z1825⟩,⟨Z2647,(R Z6322 u80 80),Z2647,Z2647⟩⟩,⟨⟨(R u71 Z322 71),Z3859,(R (R Z7439 u80 80) u104 104),(R u71 Z322 71)⟩,⟨Z1228,(R (R Z5064 u20 20) u84 84),Z1228,Z1228⟩,⟨(R u71 Z2021 71),(R Z5589 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 (R u119 Z2862 119) 127),Z6737,(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4183 u20 20) u84 84),(R Z7668 u104 104),(R Z515 u12 12)⟩,⟨Z1394,(R (R Z5152 u20 20) u84 84),Z1394,Z1394⟩,⟨Z2233,(R Z5685 u100 100),Z2233,Z2233⟩,⟨(R Z3120 u128 128),(R Z6874 u104 104),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4477 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z5300,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u127 (R u112 Z2435 112) 127),Z5966,(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,⟨Z3470,Z6994,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3713,(R Z7233 u104 104),(R Z163 u12 12)⟩,⟨Z1088,Z4956,Z1088,Z1088⟩,⟨Z1873,(R Z5451 u100 100),Z1873,Z1873⟩,⟨Z2674,Z6410,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z339 7),Z4060,Z7491,(R u7 Z339 7)⟩,⟨(R u121 Z1276 121),(R (R Z5084 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2102 57),Z5609,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2939 57),Z6757,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z581 76),Z4264,Z7741,(R u76 Z581 76)⟩,⟨Z1447,(R (R Z5179 u20 20) u84 84),Z1447,Z1447⟩,⟨(R u112 Z2269 112),Z5723,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3319,(R Z6896 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R (R Z784 u12 12) u48 48),Z4548,(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨(R u65 Z1703 65),(R Z5328 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2509 57),(R Z6042 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3524,Z7037,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3534,Z7056,(R u1 Z5 1)⟩,⟨(R u1 Z827 1),Z4579,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1714,Z5337,Z1714,Z1714⟩,⟨(R u57 Z2525 57),Z6062,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3722,Z7265,(R (R Z190 u84 84) u100 100)⟩,⟨Z1103,Z4966,Z1103,Z1103⟩,⟨Z1897,Z5468,Z1897,Z1897⟩,⟨Z2693,Z6450,Z2693,Z2693⟩⟩,⟨⟨(R u7 Z344 7),Z4082,Z7524,(R u7 Z344 7)⟩,⟨Z1288,(R (R (R Z5090 u20 20) u84 84) u100 100),Z1288,Z1288⟩,⟨(R u121 Z2121 121),Z5615,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2947 57),Z6766,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z592 76),Z4283,(R Z7749 u104 104),(R u76 Z592 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5185 u20 20) u84 84),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u112 Z2280 112),Z5745,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3327,(R Z6902 u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3586,(R Z7078 u80 80),(R u65 Z23 65)⟩,⟨Z895,Z4640,Z895,Z895⟩,⟨Z1758,(R Z5358 u100 100),Z1758,Z1758⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6150 u104 104),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z285,Z3763,(R (R Z7302 u80 80) u104 104),Z285⟩,⟨(R u7 Z1137 7),(R Z4992 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5511,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2745 u55 55) u61 61),Z6558,(R (R Z2745 u55 55) u61 61),(R (R Z2745 u55 55) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4130 u20 20) u84 84),Z7578,(R u65 Z428 65)⟩,⟨Z1347,(R (R Z5116 u20 20) u84 84),Z1347,Z1347⟩,⟨Z2177,Z5645,Z2177,Z2177⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6811,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z641,Z4372,Z7780,Z641⟩,⟨(R Z1576 u63 63),Z5219,(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨Z2336,Z5786,Z2336,Z2336⟩,⟨Z3382,Z6928,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,Z7149,(R u1 Z40 1)⟩,⟨(R Z941 u20 20),(R (R Z4906 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1813 u100 100),Z5395,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2613,Z6238,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z308 7),Z3809,Z7370,(R u7 Z308 7)⟩,⟨Z1197,Z5044,Z1197,Z1197⟩,⟨(R Z1976 u104 104),Z5549,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u126 Z2816 126),Z6715,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4160 u20 20) u84 84),Z7616,(R u76 Z479 76)⟩,⟨Z1379,(R (R (R Z5135 u20 20) u84 84) u100 100),Z1379,Z1379⟩,⟨Z2210,(R Z5669 u100 100),Z2210,Z2210⟩,⟨(R u121 Z3059 121),Z6857,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4452,Z7820,(R (R Z699 u80 80) u94 94)⟩,⟨(R u127 Z1597 127),(R Z5256 u100 100),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u126 Z2394 126),Z5855,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3441,Z6961,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z88,Z3679,Z7176,Z88⟩,⟨Z1060,Z4937,Z1060,Z1060⟩,⟨Z1830,Z5435,Z1830,Z1830⟩,⟨(R u119 Z2656 119),Z6354,(R u119 Z2656 119),(R u119 Z2656 119)⟩⟩,⟨⟨(R u71 Z328 71),Z3866,(R Z7451 u80 80),(R u71 Z328 71)⟩,⟨(R Z1234 u84 84),(R (R Z5071 u20 20) u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2052 u48 48),(R Z5595 u100 100),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u119 Z2874 119),Z6742,(R u119 Z2874 119),(R u119 Z2874 119)⟩⟩,⟨⟨(R u76 Z525 76),Z4211,Z7698,(R u76 Z525 76)⟩,⟨(R (R Z1415 u12 12) u20 20),(R (R Z5159 u20 20) u84 84),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2239,(R Z5698 u100 100),Z2239,Z2239⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6885,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4503 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1663 1),Z5310,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u127 Z2441 127),Z5986,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3488,Z7007,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3548,Z7061,(R u1 Z11 1)⟩,⟨(R u65 Z847 65),Z4604,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1724,Z5343,Z1724,Z1724⟩,⟨(R u121 Z2542 121),(R Z6082 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3732,(R Z7273 u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,Z4976,Z1114,Z1114⟩,⟨Z1905,Z5478,Z1905,Z1905⟩,⟨(R Z2713 u100 100),Z6478,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4092,Z7539,(R (R Z386 u80 80) u104 104)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5096 u20 20) u84 84),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2128 121),Z5621,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2952 121),(R Z6780 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z596 76),Z4302,Z7757,(R u76 Z596 76)⟩,⟨Z1487,Z5193,Z1487,Z1487⟩,⟨Z2295,Z5755,Z2295,Z2295⟩,⟨Z3351,Z6911,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3594,Z7100,(R u65 Z28 65)⟩,⟨Z908,Z4684,Z908,Z908⟩,⟨(R Z1762 u100 100),Z5370,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6174 u80 80),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z290,Z3780,Z7309,Z290⟩,⟨(R u71 Z1158 71),(R Z4997 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1955,(R Z5521 u100 100),Z1955,Z1955⟩,⟨(R u119 Z2758 119),(R Z6610 u104 104),(R u119 Z2758 119),(R u119 Z2758 119)⟩⟩,⟨⟨Z440,(R (R Z4136 u20 20) u84 84),Z7590,Z440⟩,⟨Z1358,(R (R Z5121 u20 20) u84 84),Z1358,Z1358⟩,⟨Z2187,(R Z5653 u100 100),Z2187,Z2187⟩,⟨(R u57 Z3022 57),(R Z6824 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z649,Z4416,Z7799,Z649⟩,⟨Z1580,Z5236,Z1580,Z1580⟩,⟨(R Z2345 u125 125),Z5805,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3388,(R Z6936 u80 80),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3645,Z7154,(R u1 Z44 1)⟩,⟨(R Z966 u84 84),(R (R Z4911 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1817,Z5409,Z1817,Z1817⟩,⟨Z2637,Z6266,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z315 7),Z3835,Z7386,(R u7 Z315 7)⟩,⟨(R Z1207 u20 20),Z5052,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1986 7),Z5574,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 (R u119 Z2853 119) 127),Z6724,(R u127 (R u119 Z2853 119) 127),(R u127 (R u119 Z2853 119) 127)⟩⟩,⟨⟨Z483,(R (R Z4172 u20 20) u84 84),Z7641,Z483⟩,⟨Z1387,(R (R Z5143 u20 20) u84 84),Z1387,Z1387⟩,⟨Z2220,(R Z5675 u100 100),Z2220,Z2220⟩,⟨(R u64 Z3089 64),Z6861,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z705,Z4460,Z7828,Z705⟩,⟨Z1611,Z5274,Z1611,Z1611⟩,⟨(R (R Z2426 u48 48) u63 63),Z5863,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,⟨Z3447,Z6976,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3692,(R (R Z7197 u80 80) u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1073,Z4942,Z1073,Z1073⟩,⟨Z1834,Z5440,Z1834,Z1834⟩,⟨Z2663,Z6374,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z332 71),Z3899,(R (R Z7463 u80 80) u104 104),(R u71 Z332 71)⟩,⟨(R u57 Z1244 57),(R (R (R Z5076 u20 20) u84 84) u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2056 u48 48),Z5600,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2897,Z6748,Z2897,Z2897⟩⟩,⟨⟨Z532,Z4243,Z7710,Z532⟩,⟨(R u76 Z1426 76),(R (R Z5163 u20 20) u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2244,(R Z5703 u100 100),Z2244,Z2244⟩,⟨(R u127 (R u119 Z3257 119) 127),Z6889,(R u127 (R u119 Z3257 119) 127),(R u127 (R u119 Z3257 119) 127)⟩⟩,⟨⟨(R u71 Z751 71),Z4515,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1689 65),Z5316,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u112 Z2481 112),Z6002,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3500,Z7016,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3564,Z7066,(R u1 Z15 1)⟩,⟨(R u65 Z854 65),Z4612,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1734,Z5348,Z1734,Z1734⟩,⟨(R u121 Z2550 121),(R Z6110 u80 80),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3738,(R Z7285 u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1123 u94 94),Z4981,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1921,Z5497,Z1921,Z1921⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z6514 u104 104),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z398 1),Z4114,Z7546,(R u1 Z398 1)⟩,⟨Z1328,(R (R Z5100 u20 20) u84 84),Z1328,Z1328⟩,⟨Z2151,Z5628,Z2151,Z2151⟩,⟨(R u121 Z2957 121),Z6798,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z609,Z4328,Z7766,Z609⟩,⟨(R (R Z1497 u94 94) u125 125),Z5199,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5764,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3357,Z6920,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3609,Z7124,(R u65 Z32 65)⟩,⟨(R Z912 u84 84),Z4711,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1770,Z5377,Z1770,Z1770⟩,⟨Z2599,Z6194,Z2599,Z2599⟩⟩,⟨⟨Z294,Z3786,Z7332,Z294⟩,⟨(R u71 Z1167 71),Z5010,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1960,(R Z5526 u100 100),Z1960,Z1960⟩,⟨(R u126 Z2800 126),Z6646,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R Z464 u12 12),(R (R (R Z4142 u20 20) u84 84) u100 100),Z7594,(R Z464 u12 12)⟩,⟨Z1369,(R (R Z5125 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2196,(R Z5659 u100 100),Z2196,Z2196⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6840,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z653,Z4428,Z7804,Z653⟩,⟨Z1585,Z5243,Z1585,Z1585⟩,⟨(R u126 Z2380 126),Z5812,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3415,(R Z6940 u80 80),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3653,Z7159,(R u65 Z64 65)⟩,⟨Z1023,(R (R Z4918 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1822,Z5415,Z1822,Z1822⟩,⟨(R u119 Z2644 119),(R Z6310 u80 80),(R u119 Z2644 119),(R u119 Z2644 119)⟩⟩,⟨⟨(R u71 Z319 71),Z3841,(R (R Z7418 u80 80) u104 104),(R u71 Z319 71)⟩,⟨Z1222,(R (R (R Z5061 u20 20) u84 84) u100 100),Z1222,Z1222⟩,⟨(R u71 Z2016 71),Z5584,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u119 Z2858 119),Z6732,(R u119 Z2858 119),(R u119 Z2858 119)⟩⟩,⟨⟨Z493,(R (R Z4179 u20 20) u84 84),(R Z7662 u104 104),Z493⟩,⟨Z1391,(R (R Z5148 u20 20) u84 84),Z1391,Z1391⟩,⟨Z2226,(R Z5681 u100 100),Z2226,Z2226⟩,⟨Z3117,Z6866,Z3117,Z3117⟩⟩,⟨⟨(R u7 Z714 7),(R Z4473 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1623,Z5283,Z1623,Z1623⟩,⟨(R u127 (R u112 Z2430 112) 127),Z5954,(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,⟨Z3455,Z6988,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3708,Z7220,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,Z4953,Z1077,Z1077⟩,⟨Z1838,(R Z5445 u100 100),Z1838,Z1838⟩,⟨Z2669,Z6390,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z336 7),Z3967,(R Z7472 u80 80),(R u7 Z336 7)⟩,⟨(R u121 Z1270 121),(R (R Z5080 u20 20) u84 84),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2091 57),Z5605,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u119 Z2911 119),Z6752,(R u119 Z2911 119),(R u119 Z2911 119)⟩⟩,⟨⟨(R u76 Z574 76),Z4260,(R Z7725 u104 104),(R u76 Z574 76)⟩,⟨(R u76 Z1436 76),(R (R Z5169 u20 20) u84 84),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R (R Z2264 u12 12) u48 48),Z5715,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6893,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R (R Z781 u12 12) u48 48),Z4543,(R (R Z781 u12 12) u48 48),(R (R Z781 u12 12) u48 48)⟩,⟨(R u65 Z1698 65),Z5324,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),Z6030,(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128)⟩,⟨Z3517,Z7023,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3570,(R Z7074 u80 80),(R u65 Z19 65)⟩,⟨Z873,Z4635,Z873,Z873⟩,⟨Z1744,(R Z5353 u100 100),Z1744,Z1744⟩,⟨Z2563,Z6130,Z2563,Z2563⟩⟩,⟨⟨Z268,Z3753,(R Z7298 u80 80),Z268⟩,⟨(R Z1128 u94 94),Z4986,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1925,Z5504,Z1925,Z1925⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z6542,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4124 u20 20) u84 84),(R Z7557 u104 104),(R u65 Z421 65)⟩,⟨(R Z1340 u94 94),(R (R Z5110 u20 20) u84 84),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5639,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6803,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z628,Z4358,Z7774,Z628⟩,⟨Z1554,Z5209,Z1554,Z1554⟩,⟨Z2325,Z5780,Z2325,Z2325⟩,⟨Z3375,Z6924,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,Z7138,(R u1 Z36 1)⟩,⟨(R Z916 u84 84),Z4716,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1788,Z5385,Z1788,Z1788⟩,⟨Z2608,Z6210,Z2608,Z2608⟩⟩,⟨⟨Z298,Z3803,Z7341,Z298⟩,⟨(R u119 (R u71 Z1174 71) 119),Z5026,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R Z1972 u104 104),(R Z5530 u100 100),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 Z2809 126),(R Z6682 u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z472,(R (R Z4148 u20 20) u84 84),Z7608,Z472⟩,⟨Z1374,(R (R (R Z5130 u20 20) u84 84) u100 100),Z1374,Z1374⟩,⟨Z2206,(R Z5664 u100 100),Z2206,Z2206⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6846,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4438,(R Z7810 u104 104),(R (R Z677 u30 30) u46 46)⟩,⟨Z1590,(R Z5248 u100 100),Z1590,Z1590⟩,⟨(R u126 (R u112 Z2388 112) 126),Z5830,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3425,Z6947,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3672,(R Z7165 u104 104),(R u65 Z68 65)⟩,⟨Z1049,Z4924,Z1049,Z1049⟩,⟨Z1826,(R Z5431 u100 100),Z1826,Z1826⟩,⟨Z2649,(R Z6326 u80 80),Z2649,Z2649⟩⟩,⟨⟨(R u71 Z324 71),Z3861,(R Z7440 u80 80),(R u71 Z324 71)⟩,⟨(R Z1229 u84 84),(R (R Z5065 u20 20) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u119 (R u71 Z2022 71) 119),(R Z5590 u100 100),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R u127 (R u119 Z2865 119) 127),Z6738,(R u127 (R u119 Z2865 119) 127),(R u127 (R u119 Z2865 119) 127)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4184 u20 20) u84 84),Z7671,(R Z517 u12 12)⟩,⟨Z1395,(R (R Z5153 u20 20) u84 84),Z1395,Z1395⟩,⟨Z2235,(R Z5693 u100 100),Z2235,Z2235⟩,⟨(R Z3123 u128 128),(R Z6875 u104 104),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4491 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5301,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u127 (R u112 Z2437 112) 127),(R Z5970 u80 80),(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,⟨Z3471,Z6995,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3715,Z7241,(R Z164 u20 20)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4957,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1879,(R Z5452 u100 100),Z1879,Z1879⟩,⟨Z2677,Z6418,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z340 7),Z4064,Z7502,(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),(R (R Z5085 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2112 121),Z5611,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2940 57),(R Z6759 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z582 76),Z4271,Z7742,(R u76 Z582 76)⟩,⟨Z1458,(R (R Z5180 u20 20) u84 84),Z1458,Z1458⟩,⟨(R u76 Z2272 76),Z5727,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3321,Z6897,Z3321,Z3321⟩⟩,⟨⟨Z811,Z4555,Z811,Z811⟩,⟨(R u65 Z1704 65),Z5329,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2512 57),Z6046,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3527,Z7045,Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3545,Z7058,(R u1 Z6 1)⟩,⟨(R u65 Z840 65),Z4580,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1717,(R Z5340 u100 100),Z1717,Z1717⟩,⟨(R u121 Z2535 121),Z6070,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z194,Z3725,(R Z7267 u104 104),Z194⟩,⟨Z1105,(R Z4967 u100 100),Z1105,Z1105⟩,⟨Z1898,Z5470,Z1898,Z1898⟩,⟨Z2694,Z6462,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z361 71),Z4086,Z7529,(R u71 Z361 71)⟩,⟨Z1302,(R (R Z5092 u20 20) u84 84),Z1302,Z1302⟩,⟨(R u121 Z2123 121),Z5617,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6771,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4284,Z7751,(R (R u76 Z593 76) u80 80)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5187 u20 20) u84 84),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u112 (R u76 Z2281 76) 112),Z5747,(R u112 (R u76 Z2281 76) 112),(R u112 (R u76 Z2281 76) 112)⟩,⟨Z3328,Z6903,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3589,Z7088,(R u65 Z25 65)⟩,⟨Z897,Z4644,Z897,Z897⟩,⟨(R Z1759 u100 100),(R Z5360 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6158,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z287,Z3775,(R Z7303 u80 80),Z287⟩,⟨(R u7 Z1141 7),(R Z4993 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5512,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u119 Z2748 119),Z6562,(R u119 Z2748 119),(R u119 Z2748 119)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4131 u20 20) u84 84),(R Z7583 u104 104),(R u65 Z430 65)⟩,⟨Z1349,(R (R Z5117 u20 20) u84 84),Z1349,Z1349⟩,⟨Z2180,Z5647,Z2180,Z2180⟩,⟨Z3018,(R Z6813 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z644,(R Z4376 u100 100),(R Z7787 u104 104),Z644⟩,⟨(R Z1577 u63 63),Z5220,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2339,Z5791,Z2339,Z2339⟩,⟨Z3384,(R Z6932 u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,Z7150,(R u1 Z41 1)⟩,⟨(R Z942 u20 20),(R (R Z4908 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1814 u100 100),Z5403,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2623,Z6242,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z309 7),Z3823,(R Z7372 u104 104),(R u7 Z309 7)⟩,⟨(R Z1203 u20 20),Z5045,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1977,Z5556,Z1977,Z1977⟩,⟨(R u126 Z2818 126),(R Z6716 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z4167 u20 20) u84 84),(R Z7623 u104 104),(R u76 Z480 76)⟩,⟨Z1381,(R (R (R Z5136 u20 20) u84 84) u100 100),Z1381,Z1381⟩,⟨Z2212,(R Z5670 u100 100),Z2212,Z2212⟩,⟨(R u121 Z3060 121),(R Z6858 u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4454,(R Z7823 u104 104),(R (R Z701 u80 80) u94 94)⟩,⟨(R u127 Z1598 127),Z5266,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2401,Z5857,Z2401,Z2401⟩,⟨Z3443,Z6964,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3689,Z7179,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1067,Z4938,Z1067,Z1067⟩,⟨Z1831,Z5437,Z1831,Z1831⟩,⟨(R u119 Z2657 119),Z6362,(R u119 Z2657 119),(R u119 Z2657 119)⟩⟩,⟨⟨(R u71 Z329 71),Z3868,(R Z7454 u80 80),(R u71 Z329 71)⟩,⟨Z1235,(R (R Z5073 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2053,(R Z5596 u100 100),Z2053,Z2053⟩,⟨Z2878,(R Z6743 u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u76 Z526 76),Z4223,Z7701,(R u76 Z526 76)⟩,⟨(R (R Z1420 u12 12) u20 20),(R (R Z5160 u20 20) u84 84),(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨Z2240,(R Z5699 u100 100),Z2240,Z2240⟩,⟨(R u127 (R u119 Z3254 119) 127),(R Z6886 u80 80),(R u127 (R u119 Z3254 119) 127),(R u127 (R u119 Z3254 119) 127)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4506 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1666 1),Z5313,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u127 Z2443 127),Z5990,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3489,Z7009,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3550,Z7062,(R u1 Z12 1)⟩,⟨(R u65 Z849 65),Z4607,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1726,Z5344,Z1726,Z1726⟩,⟨(R u121 Z2544 121),Z6090,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3733,Z7274,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1115,Z4977,Z1115,Z1115⟩,⟨Z1914,Z5479,Z1914,Z1914⟩,⟨(R Z2714 u84 84),Z6486,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨Z387,Z4108,(R Z7541 u104 104),Z387⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5097 u20 20) u84 84),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2131,Z5622,Z2131,Z2131⟩,⟨(R u121 Z2953 121),(R Z6785 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4303,(R Z7760 u104 104),(R (R u76 Z597 76) u80 80)⟩,⟨Z1490,Z5194,Z1490,Z1490⟩,⟨Z2310,Z5757,Z2310,Z2310⟩,⟨Z3352,(R Z6912 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3595,(R Z7102 u104 104),(R u65 Z29 65)⟩,⟨Z909,Z4687,Z909,Z909⟩,⟨Z1763,Z5371,Z1763,Z1763⟩,⟨Z2590,Z6178,Z2590,Z2590⟩⟩,⟨⟨Z291,Z3782,Z7311,Z291⟩,⟨(R u71 Z1161 71),(R Z4998 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1956,(R Z5522 u100 100),Z1956,Z1956⟩,⟨(R u119 Z2761 119),Z6614,(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨Z459,(R (R Z4138 u20 20) u84 84),Z7591,Z459⟩,⟨Z1359,(R (R Z5122 u20 20) u84 84),Z1359,Z1359⟩,⟨Z2188,(R Z5655 u100 100),Z2188,Z2188⟩,⟨(R u57 Z3032 57),Z6831,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z650,(R Z4421 u100 100),Z7800,Z650⟩,⟨Z1581,Z5237,Z1581,Z1581⟩,⟨(R Z2346 u125 125),Z5808,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3390,(R Z6937 u80 80),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3647,Z7155,(R u1 Z45 1)⟩,⟨(R Z967 u84 84),(R (R Z4912 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1819,Z5410,Z1819,Z1819⟩,⟨(R u119 Z2640 119),(R Z6294 u80 80),(R u119 Z2640 119),(R u119 Z2640 119)⟩⟩,⟨⟨(R u7 Z316 7),Z3837,(R Z7404 u80 80),(R u7 Z316 7)⟩,⟨Z1210,Z5054,Z1210,Z1210⟩,⟨(R u7 Z1990 7),Z5575,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u119 Z2854 119),Z6725,(R u119 Z2854 119),(R u119 Z2854 119)⟩⟩,⟨⟨Z485,(R (R Z4174 u20 20) u84 84),(R Z7647 u104 104),Z485⟩,⟨Z1388,(R (R Z5144 u20 20) u84 84),Z1388,Z1388⟩,⟨Z2222,(R Z5676 u100 100),Z2222,Z2222⟩,⟨(R u64 Z3090 64),Z6863,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4462,(R Z7834 u104 104),(R u7 Z707 7)⟩,⟨Z1612,Z5275,Z1612,Z1612⟩,⟨(R Z2427 u63 63),Z5864,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3449,Z6980,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3694,(R Z7200 u80 80),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1074,Z4943,Z1074,Z1074⟩,⟨Z1835,Z5441,Z1835,Z1835⟩,⟨Z2666,Z6378,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z3903 u20 20) u84 84),(R Z7466 u80 80),(R u71 Z333 71)⟩,⟨(R u57 Z1248 57),(R (R Z5077 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,Z5602,Z2083,Z2083⟩,⟨(R u64 Z2898 64),(R Z6749 u80 80),(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z535,Z4246,Z7712,Z535⟩,⟨(R u76 Z1430 76),(R (R Z5166 u20 20) u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2245,(R Z5705 u100 100),Z2245,Z2245⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6890,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z761,Z4523,Z761,Z761⟩,⟨(R u65 Z1692 65),Z5318,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u112 (R Z2501 u104 104) 112) u128 128),(R Z6010 u104 104),(R (R u112 (R Z2501 u104 104) 112) u128 128),(R (R u112 (R Z2501 u104 104) 112) u128 128)⟩,⟨Z3501,(R Z7017 u104 104),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3566,(R Z7070 u80 80),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),Z4614,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1735,Z5349,Z1735,Z1735⟩,⟨(R u121 Z2551 121),Z6114,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3739,(R Z7294 u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1124 u94 94),Z4982,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1922,Z5500,Z1922,Z1922⟩,⟨(R (R Z2718 u84 84) u100 100),Z6526,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z402 1),Z4116,(R Z7547 u104 104),(R u1 Z402 1)⟩,⟨(R Z1336 u94 94),(R (R Z5102 u20 20) u84 84),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5629,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2961 121),Z6799,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z620,Z4339,Z7769,Z620⟩,⟨(R (R Z1498 u94 94) u125 125),Z5200,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5765,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3359,Z6921,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3610,Z7130,(R u65 Z33 65)⟩,⟨(R Z913 u84 84),Z4712,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1771,Z5379,Z1771,Z1771⟩,⟨Z2602,Z6198,Z2602,Z2602⟩⟩,⟨⟨Z295,Z3787,Z7333,Z295⟩,⟨(R u71 Z1169 71),Z5017,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1968,(R Z5527 u100 100),Z1968,Z1968⟩,⟨(R u126 Z2803 126),(R Z6654 u104 104),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u76 Z467 76),(R (R (R Z4144 u20 20) u84 84) u100 100),Z7595,(R u76 Z467 76)⟩,⟨Z1370,(R (R (R Z5127 u20 20) u84 84) u100 100),Z1370,Z1370⟩,⟨Z2198,(R Z5660 u100 100),Z2198,Z2198⟩,⟨(R u121 Z3046 121),Z6841,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z654,Z4430,Z7806,Z654⟩,⟨(R u127 Z1586 127),Z5244,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u126 Z2382 126),Z5814,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3417,(R (R Z6941 u80 80) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3661,Z7161,(R u65 Z65 65)⟩,⟨Z1032,(R (R Z4919 u20 20) u84 84),Z1032,Z1032⟩,⟨Z1823,Z5421,Z1823,Z1823⟩,⟨(R u119 Z2645 119),(R Z6314 u80 80),(R u119 Z2645 119),(R u119 Z2645 119)⟩⟩,⟨⟨(R u71 Z320 71),Z3854,(R Z7427 u80 80),(R u71 Z320 71)⟩,⟨Z1223,(R (R Z5062 u20 20) u84 84),Z1223,Z1223⟩,⟨(R u71 Z2018 71),(R Z5587 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 (R u119 Z2859 119) 127),(R Z6733 u80 80),(R u127 (R u119 Z2859 119) 127),(R u127 (R u119 Z2859 119) 127)⟩⟩,⟨⟨Z512,(R (R Z4180 u20 20) u84 84),Z7665,Z512⟩,⟨Z1392,(R (R Z5149 u20 20) u84 84),Z1392,Z1392⟩,⟨Z2230,(R Z5682 u100 100),Z2230,Z2230⟩,⟨(R Z3118 u128 128),Z6867,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4475 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u64 Z1626 64),Z5289,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u127 (R u112 Z2433 112) 127),Z5958,(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,⟨Z3456,Z6990,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z141,Z3710,(R Z7222 u104 104),Z141⟩,⟨Z1079,(R Z4954 u100 100),Z1079,Z1079⟩,⟨Z1839,(R Z5449 u100 100),Z1839,Z1839⟩,⟨Z2671,Z6394,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4051 u20 20) u84 84),(R (R Z7474 u80 80) u104 104),(R u7 Z337 7)⟩,⟨(R u121 Z1271 121),(R (R Z5082 u20 20) u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2095 57),Z5606,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2917,Z6753,Z2917,Z2917⟩⟩,⟨⟨(R u76 Z576 76),Z4262,Z7737,(R u76 Z576 76)⟩,⟨(R u76 Z1439 76),(R (R Z5170 u20 20) u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2267 u12 12) u48 48),Z5717,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3317,Z6894,Z3317,Z3317⟩⟩,⟨⟨(R Z782 u48 48),Z4544,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u65 Z1700 65),Z5325,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),Z6034,(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128)⟩,⟨Z3519,(R Z7027 u104 104),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3581,(R Z7075 u80 80),(R u65 Z20 65)⟩,⟨Z882,Z4636,Z882,Z882⟩,⟨Z1746,(R Z5354 u100 100),Z1746,Z1746⟩,⟨Z2564,Z6134,Z2564,Z2564⟩⟩,⟨⟨Z269,Z3754,(R Z7299 u80 80),Z269⟩,⟨Z1129,Z4987,Z1129,Z1129⟩,⟨Z1928,Z5506,Z1928,Z1928⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),Z6546,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4126 u20 20) u84 84),(R Z7559 u104 104),(R u65 Z422 65)⟩,⟨Z1341,(R (R Z5112 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2164,Z5640,Z2164,Z2164⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6806,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z629,Z4360,Z7776,Z629⟩,⟨Z1558,(R Z5210 u100 100),Z1558,Z1558⟩,⟨Z2330,Z5781,Z2330,Z2330⟩,⟨Z3376,Z6925,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3627,Z7145,(R u1 Z37 1)⟩,⟨Z917,Z4722,Z917,Z917⟩,⟨Z1789,Z5387,Z1789,Z1789⟩,⟨Z2610,Z6222,Z2610,Z2610⟩⟩,⟨⟨(R u7 Z304 7),Z3805,(R Z7348 u104 104),(R u7 Z304 7)⟩,⟨(R u119 (R u71 Z1175 71) 119),Z5027,(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R Z1973 u104 104),Z5532,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 Z2812 126),Z6694,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z476,(R (R Z4150 u20 20) u84 84),Z7612,Z476⟩,⟨Z1375,(R (R (R Z5132 u20 20) u84 84) u100 100),Z1375,Z1375⟩,⟨Z2207,(R Z5666 u100 100),Z2207,Z2207⟩,⟨(R u127 (R u121 Z3056 121) 127),Z6848,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4439,Z7813,(R (R Z678 u30 30) u46 46)⟩,⟨(R u127 Z1592 127),(R Z5249 u100 100),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z5832,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3427,Z6952,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3674,Z7170,(R u65 Z69 65)⟩,⟨Z1053,Z4933,Z1053,Z1053⟩,⟨Z1827,Z5432,Z1827,Z1827⟩,⟨(R u119 Z2651 119),(R (R Z6330 u80 80) u104 104),(R u119 Z2651 119),(R u119 Z2651 119)⟩⟩,⟨⟨(R u71 Z325 71),Z3862,(R Z7446 u80 80),(R u71 Z325 71)⟩,⟨(R Z1230 u84 84),(R (R Z5068 u20 20) u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u119 (R u71 Z2023 71) 119),(R Z5592 u100 100),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u127 (R u119 Z2866 119) 127),Z6739,(R u127 (R u119 Z2866 119) 127),(R u127 (R u119 Z2866 119) 127)⟩⟩,⟨⟨(R Z518 u12 12),Z4202,(R Z7680 u104 104),(R Z518 u12 12)⟩,⟨Z1398,(R (R Z5154 u20 20) u84 84),Z1398,Z1398⟩,⟨Z2236,(R Z5694 u100 100),Z2236,Z2236⟩,⟨(R u126 Z3204 126),(R Z6876 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4499 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5305,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2438,Z5974,Z2438,Z2438⟩,⟨Z3472,(R Z6996 u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3716,(R Z7243 u104 104),(R (R Z165 u12 12) u20 20)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4961,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1883,Z5461,Z1883,Z1883⟩,⟨Z2678,Z6422,Z2678,Z2678⟩⟩,⟨⟨(R u7 Z341 7),Z4068,Z7510,(R u7 Z341 7)⟩,⟨(R u121 Z1279 121),(R (R Z5086 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2115 121),Z5612,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2941 57),Z6762,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z586 76),Z4272,(R Z7743 u104 104),(R u76 Z586 76)⟩,⟨Z1459,(R (R Z5181 u20 20) u84 84),Z1459,Z1459⟩,⟨(R u112 Z2274 112),Z5730,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3323,Z6898,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z814 1),Z4559,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1706,Z5330,Z1706,Z1706⟩,⟨(R u57 Z2518 57),Z6050,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3530,Z7046,Z3530,Z3530⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38730 ok38730)
