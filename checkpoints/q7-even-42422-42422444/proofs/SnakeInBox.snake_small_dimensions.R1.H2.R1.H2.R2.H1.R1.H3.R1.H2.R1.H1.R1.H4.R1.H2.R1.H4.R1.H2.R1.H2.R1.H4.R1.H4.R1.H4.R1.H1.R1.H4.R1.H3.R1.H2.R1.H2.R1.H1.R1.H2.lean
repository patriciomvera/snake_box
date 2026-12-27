import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s31955 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211569) (lf 90117) (lf 90117)) (node (lf 10847144907794593103878) (lf 123154631360608) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14161633475) (lf 1026940568519524424) (lf 14161633475) (lf 14161633475)) (node (lf 15772442787) (lf 6493929535256949604372) (lf 15772442787) (lf 15772442787))) (node (node (lf 79174032212100) (lf 3359067) (lf 79174032212100) (lf 79174032212100)) (node (lf 130303739125925) (lf 125356808634426) (lf 130303739125925) (lf 130303739125925)) (node (lf 58829979623499) (lf 1117015860944175200) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129454227529) (lf 693636808134836246) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 12013707411) (lf 13691314252) (lf 12013707411) (lf 12013707411)) (node (lf 31339638464533) (lf 85769423749148) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750395977) (lf 693629111553441800) (lf 53331750395977) (lf 53331750395977)) (node (lf 974899) (lf 7674737332057157451802) (lf 974899) (lf 974899))) (node (node (lf 1279039888305586188) (lf 1116991671687872519) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105015911276699) (lf 9150639001836842729524) (lf 105015911276699) (lf 105015911276699)) (node (lf 136354475983060) (lf 6272568601973985820684) (lf 136354475983060) (lf 136354475983060)) (node (lf 3318163) (lf 8560118009296671146032) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597573) (lf 3473723) (lf 1597573) (lf 1597573)) (node (lf 11879637129) (lf 136347495825419) (lf 11879637129) (lf 11879637129)) (node (lf 117111747289283) (lf 128650377510984) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108474179749) (lf 828743699054985236) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 95117487743109) (lf 3424615) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288719403) (lf 125358016593996) (lf 3288719403) (lf 3288719403)) (node (lf 8634058124478226456714) (lf 1103509461987557396) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407546245323) (lf 6494001593950499291158) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 117110136283283) (lf 15436144742) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339772698647) (lf 1008900880974020652) (lf 31339772698647) (lf 31339772698647)) (node (lf 6107603027) (lf 7674584199774221926408) (lf 6107603027) (lf 6107603027)) (node (lf 2040053) (lf 891817184522125344) (lf 2040053) (lf 2040053))) (node (node (lf 4228112407) (lf 119856096297032) (lf 4228112407) (lf 4228112407)) (node (lf 12685058205) (lf 8265105215404137693238) (lf 12685058205) (lf 12685058205)) (node (lf 14698504347) (lf 8559982881516640485388) (lf 14698504347) (lf 14698504347)) (node (lf 3326221) (lf 8560172060188781084734) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630585349) (lf 3227975) (lf 4630585349) (lf 4630585349)) (node (lf 1044936280432230564) (lf 11543314476) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 47834058006599) (lf 8265123246295321624660) (lf 47834058006599) (lf 47834058006599)) (node (lf 108203214782563847118798918) (lf 6494001592850987663380) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1187979) (lf 3359091) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 14362214486) (lf 16040452267) (lf 16040452267)) (node (lf 121509793849485) (lf 6493884492663606050824) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906676909) (lf 8560172038198548529174) (lf 15906676909) (lf 15906676909))) (node (node (lf 118209782145171) (lf 1053928084040663068) (lf 118209782145171) (lf 118209782145171)) (node (lf 7010591510958326464662) (lf 8486529189186280128556) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 186922681647124) (lf 7010591485112017682440) (lf 186922681647124) (lf 186922681647124)) (node (lf 2023639) (lf 8560081973902582349860) (lf 2023639) (lf 2023639))) (node (node (lf 3422871587) (lf 1008918476045942860) (lf 3422871587) (lf 3422871587)) (node (lf 1564855) (lf 1035930175722291258) (lf 1564855) (lf 1564855)) (node (lf 15101255887) (lf 7231871351402665394188) (lf 15101255887) (lf 15101255887)) (lf 3244315))) (node (node (node (lf 13221798021) (lf 3490125) (lf 13221798021) (lf 13221798021)) (node (lf 8633913991695816810634) (lf 128654940913716) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 44535120453701) (lf 8634103164865969160278) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143297191) (lf 7231952420594004721684) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11879456909) (lf 1105931) (lf 11879456909) (lf 11879456909)) (node (lf 3691421747) (lf 15435956326) (lf 3691421747) (lf 3691421747)) (node (lf 7449747535) (lf 7453151213295266594824) (lf 7449747535) (lf 7449747535)) (node (lf 16040911055) (lf 6789149501329412243482) (lf 16040911055) (lf 16040911055))) (node (node (lf 120407060603027) (lf 1008900880973791243) (lf 120407060603027) (lf 120407060603027)) (node (lf 1515701) (lf 98963563282484) (lf 1515701) (lf 1515701)) (node (lf 1761491) (lf 5682263784414951669772) (lf 1761491) (lf 1761491)) (node (lf 1941693) (lf 8560118003799113007142) (lf 1941693) (lf 1941693))) (node (node (lf 10773348923200854310916) (lf 117657073221718) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12752191664) (lf 1053954470104891464) (lf 12752191664) (lf 12752191664)) (node (lf 15101305041) (lf 7305739392490930634764) (lf 15101305041) (lf 15101305041)) (lf 3211559)))) (node (node (node (node (lf 155655) (lf 3326257) (lf 155655) (lf 155655)) (node (lf 12282290339) (lf 125353654616164) (lf 12282290339) (lf 12282290339)) (node (lf 42336097181763) (lf 1117012562409111624) (lf 42336097181763) (lf 42336097181763)) (node (lf 55531981545509) (lf 8781325800401094754324) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 352267) (lf 3490139) (lf 352267) (lf 352267)) (node (lf 130304007577765) (lf 13690830920) (lf 130304007577765) (lf 130304007577765)) (node (lf 99740291233317385855918090) (lf 1053967664647323748) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13282196226605860044872) (lf 6493947550754970746902) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 14161207443) (lf 14227767307) (lf 14161207443) (lf 14161207443)) (node (lf 1387139475112755220) (lf 963856089681149980) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 12396644407632502292552) (lf 8559982879317617229832) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1666396739890462770) (lf 828752495148040224) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 846763051944411276) (lf 1035927976698888203) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 855787295844221082) (lf 837769593765707830) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16644833492) (lf 7674521151578461880332) (lf 16644833492) (lf 16644833492)) (node (lf 3383707) (lf 7674728336952530599984) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597575) (lf 3211583) (lf 1597575) (lf 1597575)) (node (lf 15637733513) (lf 100066027552796) (lf 15637733513) (lf 15637733513)) (node (lf 117111747289221) (lf 963882477960216652) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003056068993060733092) (lf 936830091722489876) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 95118293049477) (lf 3391851) (lf 95118293049477) (lf 95118293049477)) (node (lf 3154468903) (lf 119860995244116) (lf 3154468903) (lf 3154468903)) (node (lf 44535388921869) (lf 1103490771497566246) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411962027) (lf 8560036930209727168534) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 117110136283269) (lf 15704612970) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107957927) (lf 9150503889449974857772) (lf 101717107957927) (lf 101717107957927)) (node (lf 5839151123) (lf 7674593206973476683784) (lf 5839151123) (lf 5839151123)) (node (lf 2023543) (lf 909835981346619424) (lf 2023543) (lf 2023543))) (node (node (lf 12819095703) (lf 125353654517832) (lf 12819095703) (lf 12819095703)) (node (lf 11732412989545260630046) (lf 9150566945342316298294) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14832853197) (lf 828739301008474124) (lf 14832853197) (lf 14832853197)) (node (lf 3260687) (lf 8560181070686570725444) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483200005) (lf 3408201) (lf 2483200005) (lf 2483200005)) (node (lf 1044936280432214152) (lf 123156845821996) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 98531217785703672605851654) (lf 1008922872280514644) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608643271) (lf 8560036929110215540756) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1695889) (lf 3506547) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 126458467762266) (lf 1450033) (lf 1450033)) (node (lf 130306155323533) (lf 7453115184498247565320) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856929895) (lf 8560226081394077073430) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 963870385950048390) (lf 1116978478823964700) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651826838) (lf 1035922479812231212) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14295916693) (lf 8560117987306438590472) (lf 14295916693) (lf 14295916693)) (node (lf 16577650871) (lf 8560172045895129923620) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013838499) (lf 112157702848523) (lf 12013838499) (lf 12013838499)) (node (lf 12819325111) (lf 918836586081779770) (lf 12819325111) (lf 12819325111)) (node (lf 1794263) (lf 8781397853597086302220) (lf 1794263) (lf 1794263)) (lf 3391773))) (node (node (node (lf 319495) (lf 3244369) (lf 319495) (lf 319495)) (node (lf 26941055131685) (lf 112162400469046) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120453641) (lf 1117010363386036310) (lf 44535120453641) (lf 44535120453641)) (node (lf 8781695141208057757862) (lf 8560117993903508357140) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14027202705) (lf 10470088732) (lf 14027202705) (lf 14027202705)) (node (lf 3691405347) (lf 16643981424) (lf 3691405347) (lf 3691405347)) (node (lf 14027448523) (lf 5682272789415183171592) (lf 14027448523) (lf 14027448523)) (node (lf 62129856913489) (lf 6789167515727921758234) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 6862900449933387776138) (lf 94565516541963) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1531963) (lf 954862084565925940) (lf 1531963) (lf 1531963)) (node (lf 1761431) (lf 6272559594774731063308) (lf 1761431) (lf 1761431)) (node (lf 2023615) (lf 8560172046994641551398) (lf 2023615) (lf 2023615))) (node (node (lf 125906229436579) (lf 1026940570868416602) (lf 125906229436579) (lf 125906229436579)) (node (lf 5033730115) (lf 981901273039798344) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 7305793435686459179020) (lf 7181492323) (lf 7181492323)) (lf 3326247)))) (node (node (node (node (lf 286739) (lf 3473717) (lf 286739) (lf 286739)) (node (lf 15503646887) (lf 1053968763756265483) (lf 15503646887) (lf 15503646887)) (node (lf 55530505183301) (lf 1117015860944044104) (lf 55530505183301) (lf 55530505183301)) (node (lf 13134550210374361710628) (lf 6493947549655459119124) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1400971) (lf 3375461) (lf 1400971) (lf 1400971)) (node (lf 130303739076749) (lf 15033172040) (lf 130303739076749) (lf 130303739076749)) (node (lf 129206509478091) (lf 1117021358502314090) (lf 129206509478091) (lf 129206509478091)) (node (lf 16712016101) (lf 891795194289324054) (lf 16712016101) (lf 16712016101))) (node (node (lf 1220629) (lf 14630838362) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759972) (lf 1026906484464451612) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709085556881) (lf 891787497707929608) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007219) (lf 828753594659684384) (lf 2007219) (lf 2007219))) (node (node (lf 8117414155484147122316) (lf 102262098051083) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548475) (lf 1008906378532159542) (lf 1548475) (lf 1548475)) (node (lf 190221619118106) (lf 6051225687487578062860) (lf 190221619118106) (lf 190221619118106)) (node (lf 3260681) (lf 8560226095687728234544) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (node (lf 12416491657) (lf 123155772080156) (lf 12416491657) (lf 12416491657)) (node (lf 954875284410613892) (lf 9150593979034708475980) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61029942616135) (lf 6789140490831622602772) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7527046280383705464964) (lf 3539307) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468967) (lf 128657088397396) (lf 7449468967) (lf 7449468967)) (node (lf 1495239061920104460) (lf 1103509465611436106) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1071986469458690218) (lf 7674638250666331865110) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 954862087049461892) (lf 16643981319) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101717107859607) (lf 9150539918246993887276) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295916691) (lf 7231889363602151653384) (lf 14295916691) (lf 14295916691)) (node (lf 7986798679) (lf 6789149506826970382372) (lf 7986798679) (lf 7986798679))) (node (node (lf 1297089471455674396) (lf 7516782603) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 1432179319744348190) (lf 1053942375879884854) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 15101304989) (lf 936825693675978764) (lf 15101304989) (lf 15101304989)) (node (lf 3227925) (lf 8560226106682844512324) (lf 3227925) (lf 3227925)))) (node (node (node (lf 10000343173) (lf 3162443) (lf 10000343173) (lf 10000343173)) (node (lf 58827831877675) (lf 136350985551916) (lf 58827831877675) (lf 58827831877675)) (node (lf 127007486173379) (lf 9150639019429028773972) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407277777063) (lf 7674611227969055965204) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1302663) (lf 3408249) (lf 1302663) (lf 1302663)) (node (lf 167133284016174) (lf 126458870415456) (lf 167133284016174) (lf 167133284016174)) (node (lf 8117504253868195217548) (lf 666607513789169672) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 110620845065368920025317422) (lf 792718200034033690) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 50031738724379) (lf 94567328710700) (lf 50031738724379) (lf 50031738724379)) (node (lf 171527639580724) (lf 8486322028001467220020) (lf 171527639580724) (lf 171527639580724)) (node (lf 121510330671253) (lf 7453367386077380771848) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130793) (lf 8560226089090658467876) (lf 16712130793) (lf 16712130793))) (node (node (lf 15235080355) (lf 1008922874092453972) (lf 15235080355) (lf 15235080355)) (node (lf 12819292319) (lf 1008908578629353530) (lf 12819292319) (lf 12819292319)) (node (lf 1761487) (lf 7674611223571009454092) (lf 1761487) (lf 1761487)) (lf 3178785))) (node (node (node (lf 1368199) (lf 3424597) (lf 1368199) (lf 1368199)) (node (lf 1351106279510458404) (lf 125356540198966) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 57729259970569) (lf 1053962167089184858) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 7674728321559367811092) (lf 1908841) (lf 1908841))) (node (node (lf 1812111379) (lf 11543085067) (lf 1812111379) (lf 1812111379)) (node (lf 12148170899) (lf 8486322014807327686684) (lf 12148170899) (lf 12148170899)) (node (lf 13893198023) (lf 6272568599774962565128) (lf 13893198023) (lf 13893198023)) (node (lf 62129856716849) (lf 8781415875692177211418) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 8043618172539877081226) (lf 918833285130780683) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1414164371814629418) (lf 9150548929844295155764) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14430134471) (lf 7231790286609372577804) (lf 14430134471) (lf 14430134471)) (node (lf 991329) (lf 6789194546121779052586) (lf 991329) (lf 991329))) (node (node (lf 12148056197) (lf 119854284357643) (lf 12148056197) (lf 12148056197)) (node (lf 97322144410151951708749891) (lf 1053958868151468104) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15504023779) (lf 8560181039900245147660) (lf 15504023779) (lf 15504023779)) (lf 3309867)))) (node (node (node (node (lf 1106053) (lf 3309881) (lf 1106053) (lf 1106053)) (node (lf 12416508069) (lf 128650377510923) (lf 12416508069) (lf 12416508069)) (node (lf 55531042021381) (lf 1117018059967332424) (lf 55531042021381) (lf 55531042021381)) (node (lf 128108474425509) (lf 7674539170375017906196) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 9887652997285959254020) (lf 3506533) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8707709976289488486540) (lf 917576) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 129206509461699) (lf 1103509461450686476) (lf 129206509461699) (lf 129206509461699)) (node (lf 1630363545429098570) (lf 7305649325995941199894) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10182981046450943836164) (lf 15033171979) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1499191) (lf 819749697698054188) (lf 1499191) (lf 1499191)) (node (lf 123159329751184) (lf 6493992579054663139336) (lf 123159329751184) (lf 123159329751184)) (node (lf 1859795) (lf 891813885987192864) (lf 1859795) (lf 1859795))) (node (node (lf 2214846487) (lf 112155286896651) (lf 2214846487) (lf 2214846487)) (node (lf 1548469) (lf 8265096208204882935862) (lf 1548469) (lf 1548469)) (node (lf 14832853147) (lf 6789095450437302304780) (lf 14832853147) (lf 14832853147)) (node (lf 3195149) (lf 8560172056890246201400) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1089541) (lf 3227973) (lf 1089541) (lf 1089541)) (node (lf 15637881009) (lf 10469900316) (lf 15637881009) (lf 15637881009)) (node (lf 1026937276964839556) (lf 1117004865827897420) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 56631493189671) (lf 7453223277486374420500) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 385055) (lf 3342703) (lf 385055) (lf 385055)) (node (lf 12819243183) (lf 123159664394326) (lf 12819243183) (lf 12819243183)) (node (lf 130306155323595) (lf 5682227753418909384712) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726117) (lf 7674674279463350894614) (lf 15906726117) (lf 15906726117))) (node (node (lf 10256632915856606773254) (lf 837755296490422283) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015642742935) (lf 9150566939844758159404) (lf 105015642742935) (lf 105015642742935)) (node (lf 8043744303020015894674) (lf 6789194527430081380360) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130791) (lf 7674611236765148987428) (lf 16712130791) (lf 16712130791))) (node (node (lf 1335331) (lf 954875276826345483) (lf 1335331) (lf 1335331)) (node (lf 12819325087) (lf 963872580610621498) (lf 12819325087) (lf 12819325087)) (node (lf 8265136760400524181660) (lf 7674584201973245181964) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3277079) (lf 8560226109981379395658) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074117765) (lf 3375437) (lf 11074117765) (lf 11074117765)) (node (lf 102816082665643) (lf 117659824472116) (lf 102816082665643) (lf 102816082665643)) (node (lf 1035941177349128326) (lf 9150566962934502342742) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407143526567) (lf 7453277320681902964756) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695903) (lf 3187075) (lf 1695903) (lf 1695903)) (node (lf 11879686289) (lf 126459138850916) (lf 11879686289) (lf 11879686289)) (node (lf 8707854109071898083468) (lf 6789068426640514777096) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943847) (lf 6789140494130157486106) (lf 16040943847) (lf 16040943847))) (node (node (lf 85232590957989897410068490) (lf 963864887317676076) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416639157) (lf 918833285130944564) (lf 12416639157) (lf 12416639157)) (node (lf 65426780905495) (lf 8560181037701221892104) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007277) (lf 7231952430489609371686) (lf 2007277) (lf 2007277))) (node (node (lf 29140078338083) (lf 116557561593940) (lf 29140078338083) (lf 29140078338083)) (node (lf 12685090993) (lf 981896874993221704) (lf 12685090993) (lf 12685090993)) (node (lf 6510223393) (lf 7674638245168773726220) (lf 6510223393) (lf 6510223393)) (lf 3293473))) (node (node (node (lf 1188989884648439812) (lf 3359063) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 97318390292645) (lf 12482838586) (lf 97318390292645) (lf 97318390292645)) (node (lf 12101532530700077006856) (lf 1035951067114553440) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 66528037642343) (lf 8781541973183208931348) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3422740499) (lf 12214951990) (lf 3422740499) (lf 3422740499)) (node (lf 12550824099) (lf 918820090991411228) (lf 12550824099) (lf 12550824099)) (node (lf 16040714439) (lf 7305586267904576503816) (lf 16040714439) (lf 16040714439)) (node (lf 7583965233) (lf 8560117997202043240474) (lf 7583965233) (lf 7583965233))) (node (node (lf 15944730714125) (lf 1035926877187244043) (lf 15944730714125) (lf 15944730714125)) (node (lf 11584834533905444192282) (lf 9150593965840568942644) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15101255893) (lf 8559955859918876213260) (lf 15101255893) (lf 15101255893)) (node (lf 3195139) (lf 7305793452179133595690) (lf 3195139) (lf 3195139))) (node (node (lf 8412526040113556504708) (lf 1053965465221333003) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15235326147) (lf 1026938369496236104) (lf 15235326147) (lf 15235326147)) (node (lf 15772475619) (lf 8781695091172493295628) (lf 15772475619) (lf 15772475619)) (lf 3457325))))) (node (node (node (node (node (lf 155653) (lf 3244337) (lf 155653) (lf 155653)) (node (lf 10847144912192639614982) (lf 1117015862219309152) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15235375299) (lf 1035947767908483144) (lf 15235375299) (lf 15235375299)) (node (lf 8634112179769926238370) (lf 7305586274501646270484) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1138699) (lf 3391835) (lf 1138699) (lf 1138699)) (node (lf 103915460059277) (lf 126456320278586) (lf 103915460059277) (lf 103915460059277)) (node (lf 58829174300739) (lf 8634112179761805312100) (lf 58829174300739) (lf 58829174300739)) (node (lf 66527500738633) (lf 6051225692985136201750) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14161191059) (lf 13690830859) (lf 14161191059) (lf 14161191059)) (node (lf 1387139475112869924) (lf 1116978477548503068) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 62127843418185) (lf 6789095448238279049224) (lf 62127843418185) (lf 62127843418185)) (node (lf 811091) (lf 8560181047596826542106) (lf 811091) (lf 811091))) (node (node (lf 86322065875085) (lf 1116991671687872523) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911211163) (lf 1116991671688364084) (lf 105015911211163) (lf 105015911211163)) (node (lf 15034138836) (lf 6493929530858903093260) (lf 15034138836) (lf 15034138836)) (node (lf 3416479) (lf 7305766433879904206896) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1138823) (lf 3506491) (lf 1138823) (lf 1138823)) (node (lf 15637815463) (lf 136348770959472) (lf 15637815463) (lf 15637815463)) (node (lf 125907840311491) (lf 1117021358502264904) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307497435301) (lf 855765297221861396) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 95118293082253) (lf 3457383) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719399) (lf 13691125836) (lf 3288719399) (lf 3288719399)) (node (lf 8634058124478159274122) (lf 1103475377529241626) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407546245291) (lf 6789149499130388987926) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 99516339626117) (lf 15436177510) (lf 99516339626117) (lf 99516339626117)) (node (lf 30239992635415) (lf 1026915279751938092) (lf 30239992635415) (lf 30239992635415)) (node (lf 5704933443) (lf 6789149491433807593480) (lf 5704933443) (lf 5704933443)) (node (lf 2007269) (lf 891820483057057824) (lf 2007269) (lf 2007269))) (node (node (lf 10671579287) (lf 123151745351691) (lf 10671579287) (lf 10671579287)) (node (lf 12684992669) (lf 8486466144289054965814) (lf 12684992669) (lf 12684992669)) (node (lf 990912328639266970) (lf 8781343810401557757964) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162383) (lf 7674737351848366751806) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409392645) (lf 3260743) (lf 1409392645) (lf 1409392645)) (node (lf 1044931881714614408) (lf 112161729380396) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 56630151028807) (lf 981901274516242516) (lf 56630151028807) (lf 56630151028807)) (node (lf 108203214782563847118798886) (lf 6789149498030877360148) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1187975) (lf 3391859) (lf 1187975) (lf 1187975)) (node (lf 12819226791) (lf 136353804124246) (lf 12819226791) (lf 12819226791)) (node (lf 130305886871693) (lf 6789032397843495747592) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906480301) (lf 7674737329858134196246) (lf 15906480301) (lf 15906480301))) (node (node (lf 118209782210711) (lf 85769423388683) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925158) (lf 8634103141776224976940) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1531270608053633044) (lf 7231952413996934955016) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023607) (lf 8560145024297365651492) (lf 2023607) (lf 2023607))) (node (node (lf 6644097059) (lf 1026932871938015243) (lf 6644097059) (lf 6644097059)) (node (lf 1564847) (lf 1053944574500208698) (lf 1564847) (lf 1564847)) (node (lf 1843415) (lf 7305658327697637818380) (lf 1843415) (lf 1843415)) (lf 3277083))) (node (node (node (lf 1105927) (lf 3539277) (lf 1105927) (lf 1105927)) (node (lf 8633913990596238000266) (lf 12080513076) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57729259987013) (lf 1026938370301657174) (lf 57729259987013) (lf 57729259987013)) (node (lf 135805189808295) (lf 7305739396888977145876) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14026940557) (lf 98965106622475) (lf 14026940557) (lf 14026940557)) (node (lf 3959857203) (lf 136354877866086) (lf 3959857203) (lf 3959857203)) (node (lf 5302214727) (lf 7674512142180183867400) (lf 5302214727) (lf 5302214727)) (node (lf 16040911023) (lf 7305658335394219212826) (lf 16040911023) (lf 16040911023))) (node (node (lf 120409073885339) (lf 1026915279751708683) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711622837) (lf 1116991671688036404) (lf 16711622837) (lf 16711622837)) (node (lf 14430134471) (lf 666609712812425228) (lf 14430134471) (lf 14430134471)) (node (lf 1810621) (lf 8781478932684030279718) (lf 1810621) (lf 1810621))) (node (node (lf 12148056227) (lf 1117010364392734806) (lf 12148056227) (lf 12148056227)) (node (lf 12617973936) (lf 112157702848584) (lf 12617973936) (lf 12617973936)) (node (lf 1859683) (lf 7453313345080875483148) (lf 1859683) (lf 1859683)) (lf 3227943)))) (node (node (node (node (lf 155659) (lf 3375413) (lf 155659) (lf 155659)) (node (lf 15503515811) (lf 1117018060974129252) (lf 15503515811) (lf 15503515811)) (node (lf 46734143692867) (lf 1026943867054456904) (lf 46734143692867) (lf 46734143692867)) (node (lf 57731139018789) (lf 6051225691885624573972) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 614411) (lf 3539291) (lf 614411) (lf 614411)) (node (lf 103915728511117) (lf 14227767368) (lf 103915728511117) (lf 103915728511117)) (node (lf 99740291233317385788735498) (lf 9150639028225121796196) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136904835916005) (lf 6789095455934860443670) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 12013756563) (lf 14228217940) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 981870488190664732) (lf 99517816152213) (lf 99517816152213)) (node (lf 12396716465226540220488) (lf 738665108095631368) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 2023669) (lf 891802890870751264) (lf 2023669) (lf 2023669))) (node (node (lf 990878240020267148) (lf 100063074762763) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 855787295844155546) (lf 918834384642572342) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1794139) (lf 8559964867118130970636) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 8560172052492199690288) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204363) (lf 3244351) (lf 1204363) (lf 1204363)) (node (lf 12416589989) (lf 10469572636) (lf 12416589989) (lf 12416589989)) (node (lf 125907840311429) (lf 9150548943038434689100) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003074083391570215076) (lf 1071938082556870676) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 112711552966797) (lf 3441003) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228243499) (lf 123159530176596) (lf 4228243499) (lf 4228243499)) (node (lf 42336231399437) (lf 1103490773510832196) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411765419) (lf 8781397859094644441110) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 810733704834072708) (lf 1106032) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107957911) (lf 7896161321232462676012) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430150867) (lf 8560036922513145774088) (lf 14430150867) (lf 14430150867)) (node (lf 8121147495) (lf 936857579513495584) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302679) (lf 126450682888203) (lf 1302679) (lf 1302679)) (node (lf 1432179320012849198) (lf 1008906379606097974) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 14832853149) (lf 855760899175350284) (lf 14832853149) (lf 14832853149)) (node (lf 3293455) (lf 7674755369545411149892) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630683653) (lf 3424585) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 125355869110316) (lf 1400875) (lf 1400875)) (node (lf 98531217821735768226848774) (lf 9150593983432754987092) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608643239) (lf 8781397857995132813332) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1302667) (lf 3539315) (lf 1302667) (lf 1302667)) (node (lf 167129056133164) (lf 14630649946) (lf 167129056133164) (lf 167129056133164)) (node (lf 121509793800333) (lf 7674476113383164837896) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856897071) (lf 738675003700281370) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 963870386419851398) (lf 810742494416699403) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 9076653868811560468630) (lf 1053936878321745964) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832804037) (lf 7305766411889671651336) (lf 14832804037) (lf 14832804037)) (node (lf 2039929) (lf 7674737337554715590692) (lf 2039929) (lf 2039929))) (node (node (lf 15235063971) (lf 1117004865827602443) (lf 15235063971) (lf 15235063971)) (node (lf 12819325103) (lf 954865383100809274) (lf 12819325103) (lf 12819325103)) (node (lf 14698602655) (lf 6789167508031340363788) (lf 14698602655) (lf 14698602655)) (lf 3440925))) (node (node (node (lf 581639) (lf 3342673) (lf 581639) (lf 581639)) (node (lf 26941055131661) (lf 116560447045686) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259986953) (lf 1008926170815397978) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076843046387410583718) (lf 7674701299961603538964) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 936845489248239752) (lf 10469212171) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12282405043) (lf 8264916049926136627228) (lf 12282405043) (lf 12282405043)) (node (lf 14027448519) (lf 675614713043927048) (lf 14027448519) (lf 14027448519)) (node (lf 62129856913457) (lf 7010528444612839030810) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 8043492070650799079562) (lf 1116987273641295883) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 34638576115739) (lf 9150539922645040398388) (lf 34638576115739) (lf 34638576115739)) (node (lf 16577650887) (lf 6493920523659648335884) (lf 16577650887) (lf 16577650887)) (node (lf 1958079) (lf 7674737338654227218470) (lf 1958079) (lf 1958079))) (node (node (lf 12148121765) (lf 1026940568519524363) (lf 12148121765) (lf 12148121765)) (node (lf 5033746499) (lf 1008922871206674504) (lf 5033746499) (lf 5033746499)) (node (lf 6913024067) (lf 7674728317161321299980) (lf 6913024067) (lf 6913024067)) (lf 3162411)))) (node (node (node (node (lf 548883) (lf 3506485) (lf 548883) (lf 548883)) (node (lf 127005875298467) (lf 126451354222603) (lf 127005875298467) (lf 127005875298467)) (node (lf 42336097181701) (lf 1035953265466703944) (lf 42336097181701) (lf 42336097181701)) (node (lf 1603336999258325028) (lf 6789095454835348815892) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1663115) (lf 3391845) (lf 1663115) (lf 1663115)) (node (lf 6936768500368374268044) (lf 15301640264) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 129206375243971) (lf 1103490769484300296) (lf 129206375243971) (lf 129206375243971)) (node (lf 136355080093924) (lf 1044917583901622294) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 29139004465157) (lf 14630469643) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002857885867424759956) (lf 1035913683719208988) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123159329751244) (lf 936823494652723208) (lf 123159329751244) (lf 123159329751244)) (node (lf 2023651) (lf 891803990382395424) (lf 2023651) (lf 2023651))) (node (node (lf 990895282651824268) (lf 102263910432826) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12685107381) (lf 100063074910262) (lf 12685107381) (lf 12685107381)) (node (lf 1558295504352788506) (lf 6125012663782550487052) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293449) (lf 8560145035292481929272) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3547567) (lf 1597587) (lf 1597587)) (node (lf 15637880997) (lf 125354795368476) (lf 15637880997) (lf 15637880997)) (node (lf 1026932878448541828) (lf 8634103159368411021388) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 61029942616103) (lf 7010501419716539875348) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 7527046286980976582794) (lf 3162479) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449600047) (lf 14227996756) (lf 7449600047) (lf 7449600047)) (node (lf 1495237412451287052) (lf 1103509466014089296) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1071986469458493610) (lf 8560081966206000955414) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7822230220957683957892) (lf 16644104312) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802102669479) (lf 8265105209906579554348) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134467) (lf 7674611221371986198536) (lf 14430134467) (lf 14430134467)) (node (lf 7986798647) (lf 7674593222366639472676) (lf 7986798647) (lf 7986798647))) (node (node (lf 1297089471455674396) (lf 9329049672) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 11732412989545260630046) (lf 1116992771199991862) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14832804045) (lf 6789140486433576091660) (lf 14832804045) (lf 14832804045)) (node (lf 3277077) (lf 8781695121958818873412) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074084997) (lf 3195211) (lf 11074084997) (lf 11074084997)) (node (lf 90067113590792198824411146) (lf 100067638165556) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 127008023044291) (lf 1117009263874408532) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805324288199) (lf 8560054943508725055508) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1433735) (lf 3449251) (lf 1433735) (lf 1433735)) (node (lf 11879702701) (lf 128657893703776) (lf 11879702701) (lf 11879702701)) (node (lf 8707800064226900869260) (lf 6051198663690790535176) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13503521126143666798638) (lf 828746997589868570) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 50031738740763) (lf 918828887084204043) (lf 50031738740763) (lf 50031738740763)) (node (lf 1405189058262908980) (lf 819754095744565300) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 9003002017000365523092) (lf 7674728314962298044424) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130745) (lf 6789167522324991524902) (lf 16712130745) (lf 16712130745))) (node (node (lf 12013887651) (lf 1035944469373550603) (lf 12013887651) (lf 12013887651)) (node (lf 12819341497) (lf 1026922977138868282) (lf 12819341497) (lf 12819341497)) (node (lf 1761439) (lf 8560054939110678544396) (lf 1761439) (lf 1761439)) (lf 3211553))) (node (node (node (lf 1630343) (lf 3473749) (lf 1630343) (lf 1630343)) (node (lf 1351106279510458380) (lf 128655075131446) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 57729796874249) (lf 1117012562409291866) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454243941) (lf 8560172037099036901396) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3422724115) (lf 11543863340) (lf 3422724115) (lf 3422724115)) (node (lf 12550856883) (lf 819740901605031964) (lf 12550856883) (lf 12550856883)) (node (lf 1695947) (lf 6493929528659879837704) (lf 1695947) (lf 1695947)) (node (lf 7584161873) (lf 7305703371390492999706) (lf 7584161873) (lf 7584161873))) (node (node (lf 1286173) (lf 954862082686615563) (lf 1286173) (lf 1286173)) (node (lf 1414164371814629402) (lf 981883682330198068) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16577650887) (lf 7305577262904345001996) (lf 16577650887) (lf 16577650887)) (node (lf 925793) (lf 7305703380186586021930) (lf 925793) (lf 925793))) (node (node (lf 15369412773) (lf 1117012563684425818) (lf 15369412773) (lf 15369412773)) (node (lf 13356277955) (lf 116555749425224) (lf 13356277955) (lf 13356277955)) (node (lf 15772459235) (lf 8781541968785162420236) (lf 15772459235) (lf 15772459235)) (lf 3375405)))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 1138821) (lf 1138821)) (node (lf 11208532105) (lf 128652189499498) (lf 11208532105) (lf 11208532105)) (node (lf 97926090784102505085681668) (lf 1053968763756265544) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 125909316706469) (lf 8781343814799604269076) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 9887797112474035109892) (lf 3539301) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8707709974640019669132) (lf 16643981384) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 129207314768067) (lf 1103466581033435156) (lf 129207314768067) (lf 129207314768067)) (node (lf 1630363545429098538) (lf 7674584207470803320854) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10182981059645083369476) (lf 15301927012) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 31339772796967) (lf 918828887084433452) (lf 31339772796967) (lf 31339772796967)) (node (lf 123159329734800) (lf 6789140484234552836104) (lf 123159329734800) (lf 123159329734800)) (node (lf 1859763) (lf 909828284765110304) (lf 1859763) (lf 1859763))) (node (node (lf 4228128799) (lf 116553870278667) (lf 4228128799) (lf 4228128799)) (node (lf 1548461) (lf 8486457137089800208438) (lf 1548461) (lf 1548461)) (node (lf 121510733373595) (lf 7305604284502109274124) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244301) (lf 7674737348549831868472) (lf 3244301) (lf 3244301)))) (node (node (node (lf 872488965) (lf 3342661) (lf 872488965) (lf 872488965)) (node (lf 15637815433) (lf 136349911810076) (lf 15637815433) (lf 15637815433)) (node (lf 1630279) (lf 8265105231896812109908) (lf 1630279) (lf 1630279)) (node (lf 65428391780423) (lf 7674584206371291693076) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 647199) (lf 3408241) (lf 647199) (lf 647199)) (node (lf 16040468655) (lf 125358687682646) (lf 16040468655) (lf 16040468655)) (node (lf 114912724082829) (lf 630578716770140168) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726093) (lf 8560117995003019984918) (lf 15906726093) (lf 15906726093))) (node (node (lf 10256777031044682629126) (lf 918820094950866972) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135802505322663) (lf 8486511174787770613804) (lf 135802505322663) (lf 135802505322663)) (node (lf 1744981) (lf 7231916385199915925512) (lf 1744981) (lf 1744981)) (node (lf 16712130775) (lf 8560054952304818077732) (lf 16712130775) (lf 16712130775))) (node (node (lf 2617548835) (lf 963882479772155980) (lf 2617548835) (lf 2617548835)) (node (lf 1564859) (lf 981886979388538938) (lf 1564859) (lf 1564859)) (node (lf 15101288663) (lf 8560027917512914272268) (lf 15101288663) (lf 15101288663)) (lf 3293463))) (node (node (node (lf 13221601413) (lf 3391821) (lf 13221601413) (lf 13221601413)) (node (lf 129205167038635) (lf 123157382692916) (lf 129205167038635) (lf 129205167038635)) (node (lf 1035945575395639430) (lf 8634085150467459645526) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 127008828350631) (lf 7674638249566820237332) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695919) (lf 3219847) (lf 1695919) (lf 1695919)) (node (lf 11879686289) (lf 15301738596) (lf 11879686289) (lf 11879686289)) (node (lf 1695823) (lf 7010429355525432049672) (lf 1695823) (lf 1695823)) (node (lf 131407411994831) (lf 7305649328194964455450) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 87421711769747) (lf 963864887586111532) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416639157) (lf 954862082686779444) (lf 12416639157) (lf 12416639157)) (node (lf 1540295949585891398) (lf 7674755336560062316552) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 2007261) (lf 7305739406784581795878) (lf 2007261) (lf 2007261))) (node (node (lf 55528894275619) (lf 1117009263874179083) (lf 55528894275619) (lf 55528894275619)) (node (lf 104466222612656) (lf 1008918473160097864) (lf 104466222612656) (lf 104466222612656)) (node (lf 1843421) (lf 8560081960708442816524) (lf 1843421) (lf 1843421)) (lf 3195173))) (node (node (node (lf 1188989884648439812) (lf 3408215) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 97318390292621) (lf 116560715481146) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 9150621011627589025888) (lf 1663051) (lf 1663051)) (node (lf 62129454243913) (lf 7674755343157132083220) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 5570224147) (lf 12482723851) (lf 5570224147) (lf 5570224147)) (node (lf 12550824083) (lf 954848888547246108) (lf 12550824083) (lf 12550824083)) (node (lf 1958095) (lf 7453160220494521352200) (lf 1958095) (lf 1958095)) (node (lf 13577312605488242360368) (lf 7305793443383040573466) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 18143888187405) (lf 1053941275965161483) (lf 18143888187405) (lf 18143888187405)) (node (lf 105016045559979) (lf 1026919678603984948) (lf 105016045559979) (lf 105016045559979)) (node (lf 16711868629) (lf 8781316788803793485836) (lf 16711868629) (lf 16711868629)) (node (lf 3227907) (lf 7674728333653995716650) (lf 3227907) (lf 3227907))) (node (node (lf 1368103) (lf 1053965467436007520) (lf 1368103) (lf 1368103)) (node (lf 13624729795) (lf 117655261069384) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 5682272796012252938260) (lf 15504007363) (lf 15504007363)) (lf 3506477))))) (node (node (node (node (node (lf 286725) (lf 3260721) (lf 286725) (lf 286725)) (node (lf 10847144912193109417990) (lf 1053967664244621323) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8338874188302428700867) (lf 1053962166686400584) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 7453160227091591118868) (lf 1876069) (lf 1876069))) (node (node (lf 106507) (lf 3440987) (lf 106507) (lf 106507)) (node (lf 130303739125901) (lf 12483166266) (lf 130303739125901) (lf 130303739125901)) (node (lf 99739700883462732043010058) (lf 1035953266137808996) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66528037642313) (lf 6125012669280108625942) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10403111059) (lf 13691347020) (lf 10403111059) (lf 10403111059)) (node (lf 1387139475112869908) (lf 918820093407363100) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 62128917192781) (lf 7305604282303086018568) (lf 62128917192781) (lf 62128917192781)) (node (lf 811059) (lf 8560199061995336056858) (lf 811059) (lf 811059))) (node (node (lf 103914386186381) (lf 1116991672963498036) (lf 103914386186381) (lf 103914386186381)) (node (lf 102816351084699) (lf 8264979114614571089974) (lf 102816351084699) (lf 102816351084699)) (node (lf 16644751572) (lf 7231799293808627335180) (lf 16644751572) (lf 16644751572)) (node (lf 3482023) (lf 7305793455477668479024) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204359) (lf 3522875) (lf 1204359) (lf 1204359)) (node (lf 12416508041) (lf 94568469331996) (lf 12416508041) (lf 12416508041)) (node (lf 125908377182403) (lf 136347495825480) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003074085041039229124) (lf 891794094777696276) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 112710479126669) (lf 3309929) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228259887) (lf 136353133035596) (lf 4228259887) (lf 4228259887)) (node (lf 1679437) (lf 134703462531104) (lf 1679437) (lf 1679437)) (node (lf 130307900137643) (lf 7305658333195195957270) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 117108525670533) (lf 15704580202) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638307581975) (lf 7822338316140471222316) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107619411) (lf 7231871349203642138632) (lf 6107619411) (lf 6107619411)) (node (lf 2007253) (lf 936856480001851424) (lf 2007253) (lf 2007253))) (node (node (lf 12819095707) (lf 123154631229512) (lf 12819095707) (lf 12819095707)) (node (lf 1564735) (lf 963870383332311094) (lf 1564735) (lf 1564735)) (node (lf 15101305051) (lf 738667307118886924) (lf 15101305051) (lf 15101305051)) (node (lf 3211535) (lf 7453376426261984362564) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483134469) (lf 3293511) (lf 2483134469) (lf 2483134469)) (node (lf 1044936279761125512) (lf 116559775957036) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 56630687899719) (lf 9150566961834990714964) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214755541699262988326) (lf 7305658332095684329492) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1302673) (lf 3424627) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 123159932829786) (lf 16040452263) (lf 16040452263)) (node (lf 130306155323589) (lf 7231754255613330292744) (lf 130306155323589) (lf 130306155323589)) (node (lf 1067481769849749676) (lf 8560181045397803286550) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 819742003734659206) (lf 85771236016156) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651925142) (lf 1026915280557473836) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 186922681532436) (lf 7305739390291907379208) (lf 186922681532436) (lf 186922681532436)) (node (lf 16577781975) (lf 7305793448880598712356) (lf 16577781975) (lf 16577781975))) (node (node (lf 11208532131) (lf 1035940071326973963) (lf 11208532131) (lf 11208532131)) (node (lf 1564831) (lf 102262098165818) (lf 1564831) (lf 1564831)) (node (lf 1843407) (lf 7674593209172499939340) (lf 1843407) (lf 1843407)) (lf 3293467))) (node (node (node (lf 73735) (lf 3178833) (lf 73735) (lf 73735)) (node (lf 8633913991695749628042) (lf 136351522422836) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 40136939708425) (lf 1035945569556414550) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266394310) (lf 7453313349478921994260) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11879456905) (lf 112159246352395) (lf 11879456905) (lf 11879456905)) (node (lf 3557187619) (lf 15704391786) (lf 3557187619) (lf 3557187619)) (node (lf 7449731147) (lf 8559955857719852957704) (lf 7449731147) (lf 7449731147)) (node (lf 1076488969238724782) (lf 7453232287984164061210) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 102815008776339) (lf 1053936877918584843) (lf 102815008776339) (lf 102815008776339)) (node (lf 16711622837) (lf 918833287546896436) (lf 16711622837) (lf 16711622837)) (node (lf 14430134423) (lf 6051198665889813790732) (lf 14430134423) (lf 14430134423)) (node (lf 134156258083004) (lf 7305793449980110340134) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 15369281699) (lf 1117010363385823243) (lf 15369281699) (lf 15369281699)) (node (lf 1597507) (lf 1117004865827602504) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 8560117989505461846028) (lf 6913040483) (lf 6913040483)) (lf 3260711)))) (node (node (node (node (lf 286731) (lf 3391797) (lf 286731) (lf 286731)) (node (lf 12282355879) (lf 1117018059967332363) (lf 12282355879) (lf 12282355879)) (node (lf 55531042021443) (lf 1053965465221333064) (lf 55531042021443) (lf 55531042021443)) (node (lf 1603338648727339076) (lf 6125012668180596998164) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1155211) (lf 3318163) (lf 1155211) (lf 1155211)) (node (lf 130304007577741) (lf 14362001480) (lf 130304007577741) (lf 130304007577741)) (node (lf 113813212455107) (lf 1117018059967430756) (lf 113813212455107) (lf 113813212455107)) (node (lf 15638257893) (lf 7305604289999667413014) (lf 15638257893) (lf 15638257893))) (node (node (lf 14161240211) (lf 14362402902) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447573) (lf 1008892085954936860) (lf 103916265447573) (lf 103916265447573)) (node (lf 12396716473473078771784) (lf 828737101985218568) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 2007267) (lf 909817289648668704) (lf 2007267) (lf 2007267))) (node (node (lf 990895282651873428) (lf 1026922976333217803) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 846779546229620890) (lf 954863182198407222) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 190221619183690) (lf 8781325796003048243212) (lf 190221619183690) (lf 190221619183690)) (node (lf 3211529) (lf 7674737344151785357360) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335435) (lf 3277119) (lf 1335435) (lf 1335435)) (node (lf 11879620745) (lf 112160655638556) (lf 11879620745) (lf 11879620745)) (node (lf 125908377182341) (lf 981896876469731404) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003074085041038983332) (lf 6272631656766815633428) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 6346382602072256233604) (lf 3457387) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468971) (lf 125358553464916) (lf 7449468971) (lf 7449468971)) (node (lf 44535388872717) (lf 1103509465208782916) (lf 44535388872717) (lf 44535388872717)) (node (lf 129207851638955) (lf 6494019608349008805910) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 954848892909928580) (lf 917515) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015777091751) (lf 8265096202707324796972) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698586323) (lf 6494019600652427411464) (lf 14698586323) (lf 14698586323)) (node (lf 8121147479) (lf 1044943972181000224) (lf 8121147479) (lf 8121147479))) (node (node (lf 1564831) (lf 128649974579211) (lf 1564831) (lf 1564831)) (node (lf 1432179320012849182) (lf 9150593966940080570422) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 15101305045) (lf 882782497342226444) (lf 15101305045) (lf 15101305045)) (node (lf 3326223) (lf 8560199085085080240196) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630814725) (lf 3457353) (lf 4630814725) (lf 4630814725)) (node (lf 32438747504683) (lf 126455380754476) (lf 32438747504683) (lf 32438747504683)) (node (lf 98531217821735768159698950) (lf 1026937270790029396) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726957799) (lf 6494019607249497178132) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1433739) (lf 3252619) (lf 1433739) (lf 1433739)) (node (lf 1369155862660497452) (lf 136354072559706) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 130305886822541) (lf 5534689829625983565832) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503521126143666995278) (lf 747682203089240090) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 7896026205551422750854) (lf 837764098019508268) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1515577) (lf 1116987273641852972) (lf 1515577) (lf 1515577)) (node (lf 14832803989) (lf 8560145008904202862600) (lf 14832803989) (lf 14832803989)) (node (lf 8121147497) (lf 8560181053094384680996) (lf 8121147497) (lf 8121147497))) (node (node (lf 11476983971) (lf 1117004867103031372) (lf 11476983971) (lf 11476983971)) (node (lf 12819325087) (lf 963872582355566650) (lf 12819325087) (lf 12819325087)) (node (lf 1794255) (lf 7231889365801174908940) (lf 1794255) (lf 1794255)) (lf 3473693))) (node (node (node (lf 1122439) (lf 3375445) (lf 1122439) (lf 1122439)) (node (lf 24741897609229) (lf 117659958689846) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874309) (lf 9150593986731289870426) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 7305793440084505690132) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1204243) (lf 10470121500) (lf 1204243) (lf 1204243)) (node (lf 12550840499) (lf 774704905331245084) (lf 12550840499) (lf 12550840499)) (node (lf 1712335) (lf 6051207670890045292552) (lf 1712335) (lf 1712335)) (node (lf 7584211025) (lf 7305676349792728727578) (lf 7584211025) (lf 7584211025))) (node (node (lf 8043618172539944263818) (lf 1116987274916986924) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 34638576050203) (lf 8265105214304626065460) (lf 34638576050203) (lf 34638576050203)) (node (lf 14430036119) (lf 6789068428839538032652) (lf 14430036119) (lf 14430036119)) (node (lf 16510730430) (lf 8560181054193896308774) (lf 16510730430) (lf 16510730430))) (node (node (lf 11611185285) (lf 1035947767908483083) (lf 11611185285) (lf 11611185285)) (node (lf 5570617411) (lf 1026937269984591944) (lf 5570617411) (lf 5570617411)) (node (lf 6913024035) (lf 8560172032700990390284) (lf 6913024035) (lf 6913024035)) (lf 3195179)))) (node (node (node (node (lf 548899) (lf 3522869) (lf 548899) (lf 548899)) (node (lf 8486322024707295297670) (lf 1117019159478976523) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 55531042054213) (lf 1053967664244621384) (lf 55531042054213) (lf 55531042054213)) (node (lf 1603338648727093284) (lf 7305604288900155785236) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1155085) (lf 3424613) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486564) (lf 15435874376) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 129207314784459) (lf 1103496267042521096) (lf 129207314784459) (lf 129207314784459)) (node (lf 1925227) (lf 6272631657866327261206) (lf 1925227) (lf 1925227))) (node (node (lf 46732801187861) (lf 14630871130) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857884217955877012) (lf 1053928082228723740) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1008921229322190992) (lf 1044909887320227848) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023635) (lf 891806189405683744) (lf 2023635) (lf 2023635))) (node (node (lf 1302559) (lf 1116994970222805003) (lf 1302559) (lf 1302559)) (node (lf 12685107373) (lf 918834387058524214) (lf 12685107373) (lf 12685107373)) (node (lf 1558295504352788506) (lf 6272586616372495335436) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326217) (lf 7305793459875714990136) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597603) (lf 3457347) (lf 1597603) (lf 1597603)) (node (lf 15637717129) (lf 126454307012636) (lf 15637717129) (lf 15637717129)) (node (lf 1026937276495052932) (lf 1035940071998275660) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 57731273252903) (lf 7231862348601457147924) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7527046286980775231620) (lf 3285391) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702699) (lf 136353669906516) (lf 11879702699) (lf 11879702699)) (node (lf 1495239061920055308) (lf 5460866824533992112136) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1062978719843958954) (lf 8781442895090918227990) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 954862087519248516) (lf 16643981323) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105015642841255) (lf 963864885774172204) (lf 105015642841255) (lf 105015642841255)) (node (lf 14430134419) (lf 8560054936911655288840) (lf 14430134419) (lf 14430134419)) (node (lf 7986667575) (lf 8560036937906308562980) (lf 7986667575) (lf 7986667575))) (node (node (lf 158336117121054) (lf 136347495497739) (lf 158336117121054) (lf 158336117121054)) (node (lf 12819325111) (lf 918836583665827898) (lf 12819325111) (lf 12819325111)) (node (lf 14832803997) (lf 7305649320498383061004) (lf 14832803997) (lf 14832803997)) (node (lf 3162391) (lf 7674755370644922777670) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221568645) (lf 3244363) (lf 13221568645) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 12080185396) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 127008023109831) (lf 8265123247394833252438) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108608413863) (lf 8781415872393642328084) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1695879) (lf 3473785) (lf 1695879) (lf 1695879)) (node (lf 1450159) (lf 15033303136) (lf 1450159) (lf 1450159)) (node (lf 8707854109071898132620) (lf 6124985639985762959368) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13503521126143398363182) (lf 891797393312579610) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 85231410240267290920763402) (lf 918828891312324652) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 171531867463734) (lf 9150404814656219037748) (lf 171531867463734) (lf 171531867463734)) (node (lf 1761367) (lf 8560172030501967134728) (lf 1761367) (lf 1761367)) (node (lf 16712016057) (lf 6789194543922755797030) (lf 16712016057) (lf 16712016057))) (node (node (lf 15235113123) (lf 1053958868151468043) (lf 15235113123) (lf 15235113123)) (node (lf 12819341489) (lf 1035930176393625658) (lf 12819341489) (lf 12819341489)) (node (lf 1008926177661403294) (lf 6789194529629104635916) (lf 1008926177661403294) (lf 1008926177661403294)) (lf 3244321))) (node (node (node (lf 1122313) (lf 3490133) (lf 1122313) (lf 1122313)) (node (lf 1351104630041640972) (lf 12214730806) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12101532530700077023300) (lf 1026943867859796064) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 66527500755045) (lf 7674737328758622568468) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5570207763) (lf 12080734260) (lf 5570207763) (lf 5570207763)) (node (lf 12282388643) (lf 9150404801462079504412) (lf 12282388643) (lf 12282388643)) (node (lf 16040714443) (lf 6789077433839769534472) (lf 16040714443) (lf 16040714443)) (node (lf 7584161841) (lf 7305739400187512029210) (lf 7584161841) (lf 7584161841))) (node (node (lf 18143888236565) (lf 1008905279020367883) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414164371814563866) (lf 9150566944242804670516) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14430036119) (lf 7453151215494289850380) (lf 14430036119) (lf 14430036119)) (node (lf 3162371) (lf 8560081977201117233194) (lf 3162371) (lf 3162371))) (node (node (lf 15369281669) (lf 1026943867054456843) (lf 15369281669) (lf 15369281669)) (node (lf 13624713411) (lf 1117009263874179144) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 8560226075896518934540) (lf 15369789635) (lf 15369789635)) (lf 3391789)))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 1204357) (lf 1204357)) (node (lf 15637733541) (lf 1117021358502264843) (lf 15637733541) (lf 15637733541)) (node (lf 97926681079912863791333380) (lf 126451354222664) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307766132933) (lf 738671705165398036) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 9887797121270128132100) (lf 3359079) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8707709976289488437388) (lf 116561923440716) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8043708269824413548682) (lf 1103478675661520916) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1630363545428901930) (lf 8560027923010472411158) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 99516339626131) (lf 15301640203) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638441930791) (lf 954857684640268332) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728595) (lf 7231862342004387381256) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 936849882931986464) (lf 1728691) (lf 1728691))) (node (node (lf 2080595991) (lf 116557561364552) (lf 2080595991) (lf 2080595991)) (node (lf 1548445) (lf 954863184077553718) (lf 1548445) (lf 1548445)) (node (lf 14698569931) (lf 7453178237092054122508) (lf 14698569931) (lf 14698569931)) (node (lf 3260685) (lf 8560181064089500958776) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1409359877) (lf 3162439) (lf 1409359877) (lf 1409359877)) (node (lf 15637880969) (lf 98967589650476) (lf 15637880969) (lf 15637880969)) (node (lf 47833655337027) (lf 963886876006727764) (lf 47833655337027) (lf 47833655337027)) (node (lf 61029808136231) (lf 8560027921910960783380) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647215) (lf 3457393) (lf 647215) (lf 647215)) (node (lf 11745452199) (lf 126458199326806) (lf 11745452199) (lf 11745452199)) (node (lf 121509793849541) (lf 6051162634893771505672) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906726061) (lf 7305793441184017317910) (lf 15906726061) (lf 15906726061))) (node (node (lf 10256777044239291965446) (lf 1008892087766876188) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 135802505322647) (lf 1008900882047959084) (lf 135802505322647) (lf 135802505322647)) (node (lf 46734814781461) (lf 7305703361494888349704) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130743) (lf 6789194542823244169252) (lf 16712130743) (lf 16712130743))) (node (node (lf 2885984291) (lf 981896878281670732) (lf 2885984291) (lf 2885984291)) (node (lf 12819292335) (lf 1008908577555415098) (lf 12819292335) (lf 12819292335)) (node (lf 15101288655) (lf 6494001588452941152268) (lf 15101288655) (lf 15101288655)) (lf 3162395))) (node (node (node (lf 11074183301) (lf 3440973) (lf 11074183301) (lf 11074183301)) (node (lf 6862972516324592599178) (lf 125356405981236) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1035945575865442438) (lf 1008923971792142422) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 135805726941383) (lf 8560081965106489327636) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7600842271574581133446) (lf 3416479) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1450129) (lf 136354743648356) (lf 1450129) (lf 1450129)) (node (lf 5436465227) (lf 7231790284410349322248) (lf 5436465227) (lf 5436465227)) (node (lf 16040943823) (lf 8560027925209495666714) (lf 16040943823) (lf 16040943823))) (node (node (lf 102815008792731) (lf 981879282806915083) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515703) (lf 1008905279020531764) (lf 1515703) (lf 1515703)) (node (lf 1540295949585891350) (lf 8560226073697495678984) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 2007229) (lf 7453313359374526644262) (lf 2007229) (lf 2007229))) (node (node (lf 55528894341157) (lf 1035945568885194763) (lf 55528894341157) (lf 55528894341157)) (node (lf 12752224440) (lf 1026932871938015304) (lf 12752224440) (lf 12752224440)) (node (lf 15101305041) (lf 8781442889593360089100) (lf 15101305041) (lf 15101305041)) (lf 3227941))) (node (node (node (lf 145140366778374) (lf 3424599) (lf 145140366778374) (lf 145140366778374)) (node (lf 103915460059301) (lf 117660227125306) (lf 103915460059301) (lf 103915460059301)) (node (lf 50033081294923) (lf 1053965465624068192) (lf 50033081294923) (lf 50033081294923)) (node (lf 66527500755017) (lf 8560226080294565445652) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10134659219) (lf 12483387450) (lf 10134659219) (lf 10134659219)) (node (lf 6863008549520194945170) (lf 981870486714122268) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1712209) (lf 7674521149379438624776) (lf 1712209) (lf 1712209)) (node (lf 974947) (lf 8560172040397571784730) (lf 974947) (lf 974947))) (node (node (lf 1279039888305635348) (lf 98963563118603) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 103916399583387) (lf 1035926877858742324) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711950551) (lf 5682272791614206427148) (lf 16711950551) (lf 16711950551)) (node (lf 3252619) (lf 8560172049193664806954) (lf 3252619) (lf 3252619))) (node (node (lf 30239724199971) (lf 123154362925152) (lf 30239724199971) (lf 30239724199971)) (node (lf 14161600707) (lf 1117010363385823304) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 6124994653782087483412) (lf 15504007331) (lf 15504007331)) (lf 3522861))))) (node (node (node (node (node (lf 548869) (lf 3309873) (lf 548869) (lf 548869)) (node (lf 88859811120685952352403462) (lf 125351842578443) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1613893) (lf 119854284357704) (lf 1613893) (lf 1613893)) (node (lf 57731139264581) (lf 7674521155976508391444) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 221195) (lf 3473755) (lf 221195) (lf 221195)) (node (lf 97318390243469) (lf 136351925076026) (lf 97318390243469) (lf 97318390243469)) (node (lf 99740291179273090748661770) (lf 9150621013826612281444) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282160193960349040712) (lf 6272586621870053474326) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 12013723795) (lf 14228185172) (lf 12013723795) (lf 12013723795)) (node (lf 1387137825643986964) (lf 954848890426392604) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 62128917192777) (lf 7674539163777948139528) (lf 62128917192777) (lf 62128917192777)) (node (lf 679987) (lf 8560226083593100328986) (lf 679987) (lf 679987))) (node (node (lf 103914386137229) (lf 954863182198259723) (lf 103914386137229) (lf 103914386137229)) (node (lf 855787295844221098) (lf 8412553067204515938358) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 16644833494) (lf 7305586270103599759372) (lf 16644833494) (lf 16644833494)) (node (lf 3514795) (lf 7453367408067613327408) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335431) (lf 3162431) (lf 1335431) (lf 1335431)) (node (lf 15637880999) (lf 98966515908636) (lf 15637880999) (lf 15637880999)) (node (lf 125908377247941) (lf 954875278705459276) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074085041039229092) (lf 909808493555613716) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 112711552868493) (lf 3359083) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449485359) (lf 117661971955796) (lf 7449485359) (lf 7449485359)) (node (lf 44535388921925) (lf 1103483074916057126) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411962059) (lf 7674593214670058078230) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 117110136348821) (lf 15704342539) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424633159703) (lf 918828889500385324) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839151171) (lf 7305658325498614562824) (lf 5839151171) (lf 5839151171)) (node (lf 2007221) (lf 1044942872669356064) (lf 2007221) (lf 2007221))) (node (node (lf 1302683) (lf 125351037042699) (lf 1302683) (lf 1302683)) (node (lf 34638576148527) (lf 981884781841825846) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832853205) (lf 765688905285763084) (lf 14832853205) (lf 14832853205)) (node (lf 3244303) (lf 7674737355146901635140) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630618117) (lf 3342663) (lf 4630618117) (lf 4630618117)) (node (lf 1044936280432230536) (lf 117659287601196) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 98530627489893313900199942) (lf 8634085149367948017748) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777123) (lf 7674593213570546450452) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1433745) (lf 3473779) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 125358956118106) (lf 16040583343) (lf 16040583343)) (node (lf 114912724033677) (lf 7305541231908302716936) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 8781541974282720559126) (lf 1957999) (lf 1957999))) (node (node (lf 963857191810515078) (lf 1116978477548142603) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9076626847213796245654) (lf 8634112148975479734316) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14295916741) (lf 7674674271766769500168) (lf 14295916741) (lf 14295916741)) (node (lf 16577781943) (lf 7674728330355460833316) (lf 16577781943) (lf 16577781943))) (node (node (lf 11476967587) (lf 1053954470104891403) (lf 11476967587) (lf 11476967587)) (node (lf 105015911309471) (lf 1116994970222919738) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843359) (lf 8560036924712169029644) (lf 1843359) (lf 1843359)) (lf 3375389))) (node (node (node (lf 188423) (lf 3211601) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 12214403126) (lf 1417261) (lf 1417261)) (node (lf 57729796874311) (lf 1053959968065929302) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266394278) (lf 7674674278363839266836) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14026940553) (lf 117656804573195) (lf 14026940553) (lf 14026940553)) (node (lf 3959873587) (lf 136355146301546) (lf 3959873587) (lf 3959873587)) (node (lf 7449731143) (lf 8781316786604770230280) (lf 7449731143) (lf 7449731143)) (node (lf 7584211049) (lf 6494019610548032061466) (lf 7584211049) (lf 7584211049))) (node (node (lf 120409073868947) (lf 1053936880133685292) (lf 120409073868947) (lf 120409073868947)) (node (lf 2039993) (lf 8265096207105371308084) (lf 2039993) (lf 2039993)) (node (lf 1761479) (lf 6124985642184786214924) (lf 1761479) (lf 1761479)) (node (lf 2023663) (lf 7674728331454972461094) (lf 2023663) (lf 2023663))) (node (node (lf 125905692565667) (lf 1008926172627337306) (lf 125905692565667) (lf 125905692565667)) (node (lf 4765294659) (lf 963886874261880904) (lf 4765294659) (lf 4765294659)) (node (lf 7181475939) (lf 7305766414088694906892) (lf 7181475939) (lf 7181475939)) (lf 3309863)))) (node (node (node (node (lf 548875) (lf 3424565) (lf 548875) (lf 548875)) (node (lf 15503581351) (lf 1117018061242564708) (lf 15503581351) (lf 15503581351)) (node (lf 46734412161093) (lf 123152819290184) (lf 46734412161093) (lf 46734412161093)) (node (lf 1603338648727339044) (lf 6272586620770541846548) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1269899) (lf 3514795) (lf 1269899) (lf 1269899)) (node (lf 103915460010125) (lf 14630469704) (lf 103915460010125) (lf 103915460010125)) (node (lf 120410416455883) (lf 1117019159479058534) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712016103) (lf 828744798566613014) (lf 16712016103) (lf 16712016103))) (node (node (lf 7748434236364146507923) (lf 14362001419) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 9150593952646429409308) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085573325) (lf 882780298318970888) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007251) (lf 1044925280483049504) (lf 2007251) (lf 2007251))) (node (node (lf 990895282651873420) (lf 1035930175722176523) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 855786745484361882) (lf 981884780365283382) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 190221619183642) (lf 693631310576697356) (lf 190221619183642) (lf 190221619183642)) (node (lf 3227913) (lf 8560181059691454447664) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597579) (lf 3309887) (lf 1597579) (lf 1597579)) (node (lf 15637815461) (lf 117658213859356) (lf 15637815461) (lf 15637815461)) (node (lf 1026937276964839618) (lf 1008918474234003532) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1892455) (lf 6493992585651732906004) (lf 1892455) (lf 1892455))) (node (node (lf 7526974222789667537028) (lf 3506539) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243495) (lf 126458065109076) (lf 4228243495) (lf 4228243495)) (node (lf 1495239061920104516) (lf 1103496271203270726) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1071986469458690250) (lf 7305703369191469744150) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 954862087519248530) (lf 1138800) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 105015777091735) (lf 954857686519414828) (lf 105015777091735) (lf 105015777091735)) (node (lf 14295916739) (lf 6789167505832317108232) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 1044949469739221024) (lf 8121147447) (lf 8121147447))) (node (node (lf 158331889238044) (lf 9060614216) (lf 158331889238044) (lf 158331889238044)) (node (lf 1432179320012783646) (lf 1035927977370370102) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 15101305037) (lf 891789696731185164) (lf 15101305037) (lf 15101305037)) (node (lf 3195157) (lf 8781560013969997512772) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9463472261) (lf 3490121) (lf 9463472261) (lf 9463472261)) (node (lf 32438613270563) (lf 11543642156) (lf 32438613270563) (lf 32438613270563)) (node (lf 118211393151171) (lf 1053958868554301524) (lf 118211393151171) (lf 118211393151171)) (node (lf 131407277777095) (lf 7453250299084138692628) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1695883) (lf 3375481) (lf 1695883) (lf 1695883)) (node (lf 1369155862660497452) (lf 125359358771296) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 8707854109071898132676) (lf 5682263782215928414216) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13503521126143666995246) (lf 765696601867157530) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1269787) (lf 94562832187403) (lf 1269787) (lf 1269787)) (node (lf 66524279136309) (lf 7896026217641687826484) (lf 66524279136309) (lf 66524279136309)) (node (lf 14295802005) (lf 7305793433487435923464) (lf 14295802005) (lf 14295802005)) (node (lf 1693419988264484920) (lf 8560199067492894195748) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 12013854883) (lf 963886877818667092) (lf 12013854883) (lf 12013854883)) (node (lf 12819292335) (lf 981886980865081402) (lf 12819292335) (lf 12819292335)) (node (lf 1794207) (lf 7305676342096147333132) (lf 1794207) (lf 1794207)) (lf 3490077))) (node (node (node (lf 1237127) (lf 3391829) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 123157516910646) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120437257) (lf 1026940569324912730) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870067985174806694) (lf 7453367392674450538516) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1543675923) (lf 11543830572) (lf 1543675923) (lf 1543675923)) (node (lf 12148170915) (lf 810733702350274588) (lf 12148170915) (lf 12148170915)) (node (lf 16040730831) (lf 6124994647185017716744) (lf 16040730831) (lf 16040730831)) (node (lf 7584210993) (lf 8560054946807259938842) (lf 7584210993) (lf 7584210993))) (node (node (lf 8043618171440365453450) (lf 98960878764043) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 32439015923739) (lf 963869283820683316) (lf 32439015923739) (lf 32439015923739)) (node (lf 16577650839) (lf 7010429357724455305228) (lf 16577650839) (lf 16577650839)) (node (lf 991345) (lf 8560226090190170095654) (lf 991345) (lf 991345))) (node (node (lf 15369347237) (lf 1053962168901124186) (lf 15369347237) (lf 15369347237)) (node (lf 6644359235) (lf 1035944469373550664) (lf 6644359235) (lf 6644359235)) (node (lf 7181459523) (lf 7674737324360576057356) (lf 7181459523) (lf 7181459523)) (lf 3244331)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277113) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879637157) (lf 1117019160754192486) (lf 11879637157) (lf 11879637157)) (node (lf 55531042086981) (lf 125351842578504) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108474425541) (lf 7453178241490100633620) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 42334217805837) (lf 3457381) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707655931444491223180) (lf 15704342600) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 120410416439491) (lf 1103463281961631756) (lf 120410416439491) (lf 120410416439491)) (node (lf 61030076604459) (lf 6493992586751244533782) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10182836931262867980292) (lf 15033491552) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9002857885867424645268) (lf 810742498443296812) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 114912791199888) (lf 6272631650169745866760) (lf 114912791199888) (lf 114912791199888)) (node (lf 2023603) (lf 891809487940616224) (lf 2023603) (lf 2023603))) (node (node (lf 2214846491) (lf 1116994971498381370) (lf 2214846491) (lf 2214846491)) (node (lf 12685107357) (lf 9150503894947532996662) (lf 12685107357) (lf 12685107357)) (node (lf 14832853195) (lf 6493947545257412608012) (lf 14832853195) (lf 14832853195)) (node (lf 3178765) (lf 7674728341350577111096) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416589961) (lf 128653330300956) (lf 12416589961) (lf 12416589961)) (node (lf 8412670172895966150788) (lf 1053954470507790412) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029808365639) (lf 7305649324896429572116) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 385035) (lf 3309935) (lf 385035) (lf 385035)) (node (lf 11879702695) (lf 119861129461846) (lf 11879702695) (lf 11879702695)) (node (lf 114912724082885) (lf 5534653800828964536328) (lf 114912724082885) (lf 114912724082885)) (node (lf 1071985919098699946) (lf 7305739397988488773654) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 47832446984211) (lf 16644137080) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015642841239) (lf 981879284283686956) (lf 105015642841239) (lf 105015642841239)) (node (lf 14698569875) (lf 8781415865796572561416) (lf 14698569875) (lf 14698569875)) (node (lf 2040055) (lf 6789167521225479897124) (lf 2040055) (lf 2040055))) (node (node (lf 158336117121052) (lf 136348770959432) (lf 158336117121052) (lf 158336117121052)) (node (lf 12819325103) (lf 954865381221662778) (lf 12819325103) (lf 12819325103)) (node (lf 14832738461) (lf 7453223273088327909388) (lf 14832738461) (lf 14832738461)) (node (lf 3227927) (lf 8560226107782356140102) (lf 3227927) (lf 3227927)))) (node (node (node (lf 10000375941) (lf 3342667) (lf 10000375941) (lf 10000375941)) (node (lf 90068884532267569981440010) (lf 116560312827956) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 963883583311200390) (lf 981902374027870294) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131407143526599) (lf 7305703368091958116372) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1433759) (lf 3539321) (lf 1433759) (lf 1433759)) (node (lf 1450157) (lf 136354475212896) (lf 1450157) (lf 1450157)) (node (lf 8707854107422429315212) (lf 6493920521460625080328) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503516619794991923246) (lf 936833390257373210) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 85232590831888008332066826) (lf 954857684640038923) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 171531867463732) (lf 837768494254080052) (lf 171531867463732) (lf 171531867463732)) (node (lf 47834326425623) (lf 7674737322161552801800) (lf 47834326425623) (lf 47834326425623)) (node (lf 1121531563521933496) (lf 7010591501604692099110) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1351717) (lf 116555749425163) (lf 1351717) (lf 1351717)) (node (lf 12819308721) (lf 954875276826345544) (lf 12819308721) (lf 12819308721)) (node (lf 1843297) (lf 7305703363693911605260) (lf 1843297) (lf 1843297)) (lf 3277089))) (node (node (node (lf 145136138895364) (lf 3539285) (lf 145136138895364) (lf 145136138895364)) (node (lf 1351106279510409228) (lf 136351656640566) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 12101532530700077023240) (lf 9150612004428334268512) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 57731273498697) (lf 8560181044298291658772) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1812127763) (lf 12214919222) (lf 1812127763) (lf 1812127763)) (node (lf 12282388627) (lf 837755300114546716) (lf 12282388627) (lf 12282388627)) (node (lf 1695943) (lf 7231799291609604079624) (lf 1695943) (lf 1695943)) (node (lf 62129454063665) (lf 7453313352777456877594) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 18143888236557) (lf 1026919677798285323) (lf 18143888236557) (lf 18143888236557)) (node (lf 1414162721943142426) (lf 1008905280094470196) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16577650839) (lf 7674512144379207122956) (lf 16577650839) (lf 16577650839)) (node (lf 3187075) (lf 8560118005998136262698) (lf 3187075) (lf 3187075))) (node (node (lf 125906229436549) (lf 1035951066443415563) (lf 125906229436549) (lf 125906229436549)) (node (lf 14161584323) (lf 981902372551442504) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 8781587004781436207116) (lf 15369789603) (lf 15369789603)) (lf 3440941)))) (node (node (node (node (lf 1335429) (lf 3440955) (lf 1335429) (lf 1335429)) (node (lf 12416589991) (lf 1117021359777448042) (lf 12416589991) (lf 12416589991)) (node (lf 97926681115943860034904068) (lf 1117019159478976584) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 130307766132901) (lf 765693303332274196) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 86321394720901) (lf 3408231) (lf 86321394720901) (lf 86321394720901)) (node (lf 1433647) (lf 123158993305676) (lf 1433647) (lf 1433647)) (node (lf 8634004080183119200394) (lf 1103489670777962516) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1630361895557480490) (lf 8781388851895389683734) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 117108525670547) (lf 15301959780) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638441930775) (lf 981879282807144492) (lf 34638441930775) (lf 34638441930775)) (node (lf 5839167571) (lf 7305649318299359805448) (lf 5839167571) (lf 5839167571)) (node (lf 1108019663920054450) (lf 1044936275599491104) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 4228112411) (lf 117657073008712) (lf 4228112411) (lf 4228112411)) (node (lf 12685058221) (lf 9150539923744552026166) (lf 12685058221) (lf 12685058221)) (node (lf 14698569883) (lf 7674539165976971395084) (lf 14698569883) (lf 14698569883)) (node (lf 3293453) (lf 8560226100085774745656) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483101701) (lf 3211591) (lf 2483101701) (lf 2483101701)) (node (lf 828759099600830600) (lf 100067101294636) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 56629748359235) (lf 9150548947436481200212) (lf 56629748359235) (lf 56629748359235)) (node (lf 65427854647335) (lf 8781388850795878055956) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 9961593105864873558022) (lf 3482023) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 12819226795) (lf 128657222615126) (lf 12819226795) (lf 12819226795)) (node (lf 112713566560397) (lf 6272523563778688778248) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676941) (lf 7674728322658879438870) (lf 15906676941) (lf 15906676941))) (node (node (lf 84023517546408279781031942) (lf 1026906483658555403) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135801968320663) (lf 9150593961442522431532) (lf 135801968320663) (lf 135801968320663)) (node (lf 186922681647172) (lf 7674638242969750470664) (lf 186922681647172) (lf 186922681647172)) (node (lf 2023655) (lf 7674638258362913259556) (lf 2023655) (lf 2023655))) (node (node (lf 2886000675) (lf 1008918473160097803) (lf 2886000675) (lf 2886000675)) (node (lf 12819292319) (lf 1026922976333332538) (lf 12819292319) (lf 12819292319)) (node (lf 1843419) (lf 6789149493632830849036) (lf 1843419) (lf 1843419)) (lf 3195163))) (node (node (node (lf 13221666949) (lf 3457357) (lf 13221666949) (lf 13221666949)) (node (lf 8633859947400709554314) (lf 126455917625396) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8486466157489704943750) (lf 9150593984532266614870) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805726941351) (lf 8781442893991406600212) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 9731940489) (lf 3383707) (lf 9731940489) (lf 9731940489)) (node (lf 1466419) (lf 128658296356966) (lf 1466419) (lf 1466419)) (node (lf 5436465223) (lf 7305577260705321746440) (lf 5436465223) (lf 5436465223)) (node (lf 16040943791) (lf 6272640667264605274138) (lf 16040943791) (lf 16040943791))) (node (node (lf 102814874558611) (lf 981879286095626284) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711622839) (lf 1026919677798449204) (lf 16711622839) (lf 16711622839)) (node (lf 12618104419007622332438) (lf 5534689831825006821388) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1941725) (lf 7674674288259443916838) (lf 1941725) (lf 1941725))) (node (node (lf 10773132750418740527108) (lf 117656804786262) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12752224432) (lf 1035940071326974024) (lf 12752224432) (lf 12752224432)) (node (lf 1843409) (lf 7231952416195958210572) (lf 1843409) (lf 1843409)) (lf 3162407))) (node (node (node (lf 9731907717) (lf 3490135) (lf 9731907717) (lf 9731907717)) (node (lf 95119232770189) (lf 123157785346106) (lf 95119232770189) (lf 95119232770189)) (node (lf 50032947060803) (lf 9150639026026098540640) (lf 50032947060803) (lf 50032947060803)) (node (lf 66528037642341) (lf 8781587009179482718228) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10403094675) (lf 1105992) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 1026906483658915868) (lf 1482805) (lf 1482805)) (node (lf 62128917192783) (lf 8559964864919107715080) (lf 62128917192783) (lf 62128917192783)) (node (lf 974931) (lf 7453376403172240179226) (lf 974931) (lf 974931))) (node (node (lf 1279038238836817932) (lf 98965375549492) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015911276715) (lf 1053941276368257076) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711950549) (lf 6051207673089068548108) (lf 16711950549) (lf 16711950549)) (node (lf 3260675) (lf 7674737340853250474026) (lf 3260675) (lf 3260675))) (node (node (lf 10846928735012479320070) (lf 123152819290123) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15235342531) (lf 1008926169741606984) (lf 15235342531) (lf 15235342531)) (node (lf 15772442819) (lf 6272568606372032331796) (lf 15772442819) (lf 15772442819)) (lf 3178801))))))
set_option maxRecDepth 524288 in
private def p31955 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f8e15780690fc51f163e287e6a0bf0c8483847e3833e0db482f83b30fc6233441548579062215a3dec8d90f791e7e151905f04d61e7a88fc0ef0271447627d9100a16f42dc12b4fcf81223f3a82dc0551fb102fe05f86f120b5446e137905c840301a410047a98f5202fa88cc0e909d6037288bc0e909da037288ad0850139444e16a80dc8f6722d43d9511180ca4202887c6f10a151e8e03987a2a21b0224855510ba0f61e2a884c0710caa1172883c267059544162528516a2071904461889ea19343240da50e787d6439a844d089017d43ee154905ea11720fc429c8db10a5401e04882b501b9128604984a08f4715b40a3407b80ca02fc3d188d90f1601ec0029062908302fc845813a907b401c41e47a7817e1e8c3d388d9119a1e2c42090fb088d128e04984a2a20301c415b80dca1ff11bc28450fd80ca43ee003807aa1f30c9483850f7864a42aa87ac03b01391fbe85787eea1e7138c87150ef89ba01941f590eea1e30194877c46908911e3e3c788cd21db200c168486590ca142a3d6c7ad017d43ae05f87a311b21e2c03d50e980ca04ea873c697091543968578868a1c711ac3bec0650ef9438613482caa1bf1e8c05f505ba0b60b42831d0630401435e86b80be9187237446187088f3f02643cf87e6a1bb019486e407d80ca01f286ec03f00ed436e1519070a1b30194020847100f141c60329093111a1f9c0ff8011000a41c2849c0650f261eec8495089a112081286bc7a9105b22d44165077802e02fc83b87788fe322343f850d580de06ac2b481469073233441c48479062211a3e2c88d0f89434e82690bca10b421405f47a58f4a02fa83cc36d017e41e40aa47af807a01940ba80790f5e045a868d0b1035d433e857879aa19b03dc09c42538112094a40ec8dd1039432e0328199035e04e4864c7b70fa9431e43588310f411e7e446879ea14302340708287214128de5308ab1022a28da83ad0750365220e46e88828f571eac05f486f91ba21ba862c2e30609430e17183728fd71fac80382caa1830d741ed50bf842e0d0a85ec2e306051ebe3d788db0f1942ee27780dc8fbf037c3ef50b982a242a617190a8a16f02fc83b87eca16b23643f550b3919a1f8a858c7d5215f23343c750ad82ea06ba852c069214942ae03380bf211604fa854c303208a0dca40dc8df1035429e3f6908f0599429601e80768f33236c3cc50a38c1e419e38490671121428602c80aca13f236c3f65089a1121f8a84ac069212942760cb8177213702fc04d90858f4623643cb47df811a013c0564781809e01440c847778fbe1f9c3bb87810f16211484250998f4e02fa3bec0bf0f461e9c3bb877d0f162104842d08500f5425e4668840a12b06fc100509380ee000c09c42cf859e02fa848c09905961e64847c8db1001423604984e901b9421e84380be8f6f23343db508b8f6e422646687a6a10f1ea47fd8138859f1eac16788078f02201a842c00708911ed646c87b4a107019c01f908180ee416605f90590f151f0e45a87c2a0db41b43ef507f833a04e283ec8d90fbd1efe46d87bea0f7236441e50798f7e41de46d87a4a0eb02fc82c87d082db023c0b6507381fa05123dcc7b9116a1f92838c13900ee41be3da906d91b21e2a835c7d320d3236c3d7506791be2302830c09120c13fd60498ff4a0cb1e043f348a991ba22a2831c7e7017e1e043d55061857e09820b8c08f02e1417e0df81fe82e304140b8505d859602fc82dc7ff20b323643d148bd845e0f8a3c2c7851179415e0f9900aa0ab023c0b85045a08a206a829c1cf03a21c7a828c39d203d413e05284d8a09b2344406c8dd101941263939048a0971cc4222855aa0930bac1895047839200da822c8df1015410e2908540918b231438450418f9621c6469887091031cdc3b647838b1e220c3c1887b0ab91e263c488810b1940fe2c78373207b22244478822a07721b481cc8df110140de1b383dca06b16c40c750338b1e40c6384888511a62312817c55b205b21b443cc8df10f140ae1c4838b05f2097a814c3050f0f204c3c388750a81409e811871e901f234c40750258a4a163a811c0310066180a80fc5b7203d40860ea82c104bd407e052818e9fa71c347e9501d873a1d9280dc2bf04b9406615e825e8a3716cc35f8427099d144e28980c90a35405e28f853ea02b00740198430a0270e241c68091038e0afc12f427d838e09f412e501187760e22807c5750ae2043a7f1c3fb1fc5403604984f107f6128a805c72706c20e6418850098fbe401e46c87fea00b0e541c6500389ee06ac2ba85d4904f2364413500187361d927ffc07308b21d1422b4ffd90863fee45a87b89ff30e4c17683108397033c06a8036839307240e5871e9fef01cc27884569feb13cc2514ff38eaa16227f8c4fb01b93fbe2d784d49fdb01b40404feb81fa04b27f4c5af09b13f9e36187649fcb13b428c4fe3812613c424e45dd8bba1d927ebc09307ea3f5a7f0c4eb1fbf01cc1f984589fbb13ac28c4fdb80da13ac22c4fd980da039c0404fd7896e13a424e4fd589d6115a0f4c1f703d200da7e9c39d1fa316dc3b24fcf858209827e6c1cd04b9224e46e88929f9716bc3b24fc98902164a7e3c6611f813f16086816a9f8714bc29880369f83073415e82149f7f14942c64fbd8a023eea618c5030a0e30c27ddc44508e9) (ReplayFast.packedGroup 6 0x478e3da8796a3c30a941d451df8bf21aba8eec2a5105d476e2d88192a3b3010423291d7889247568858078a3a716942d7816b003a02ba8e8c04f015d473e04785c50b7e0374012816aa39b167c7e251cb8e821db28e4c31f027144de08582ed02d142a60d181448bd7066c868452383420c9409c411ba26e0aa40df8065011200f485280ef0f161e343ba907d216a41a487d909504ae1ccc1908323064a17ac85483730236207c29188b2a24b1ae489250a784d206f485351c7807e01e2895c6012255195e32b865d0e3d4716317845ca387180c38f51c18b6a1d928dfc3ff07fa1c7a8dec847088d41e604482ab20f146ee1d08310a16f0224155836d216d46e607288d8a36f41b410051b589d611628d9c131236316d40c751af8376437483681fea35b13e422c51ab85d60c428d4d12704e1469e0158144a34b1dcc51151a382e606ba1ecc3d90ec9468601d846f095a01e4867809aa33f06ac0a2519d8d761ad277bc3211ded466e2f98624a333006c7f647e3863a1f8a8cbc2ad213146562c5815882ab0db40cf815487730ee406e5193857206b488b5191835a460a8c7c0e51fd94636096813502020c428c5c5f90d6946261f38446a30f1e643e95185803a3fb241ac32120fd0fc61f88834a3070b1c7f851818f621e6a8bfc177035d45f685881b0a2f70fcc8bcc56722ef13dc22b514da29a43ea8bac8170fc945ce01d8076a27b00ec0bb913ca2e30b8c1b8516f895a026a8b6c4350d7e3fba8b5c56708ad1e3e3c78078a2d300d421951678fae06ba8b2c7210ec921964478864a2c700c40fc51618bbe14628afc1a90f6715a40a540178f66005a8aec80705a1456e2d98764a2b307240fc5157a15e01e28aac4f91fbd44de1508269226d454e3bf880aa2a31bc4168514f87ce1122839c1a920e545363f2881706a1452e163829789f20372149c2970ec20a4a853c2a1214e09528a4c32121f61ee483f51478c4210d243fc87f118145163da907ea28742bc03e5141a15e01da89fc3f3086944f60cb90d0a2771e4c89cc807059544de0de803f04aa44be3f78076a23f1af414c47eb811209a43f5511ba0de01da3f5c1bd0fd544661fc83f70e3d445602c8291099a02c287ac291225d43ce03b906f20fd43c61ce818ea1d30a8c841c04504de420a873d07d0ffe0a8c86fc26f05954226844878aa1b7014c7f643498ada115a1a0c3410e2e0d22848c7ff2113209c1d847eb85421faa841c08521211e7e042879ea0c7021488d48df810a445246ec06920c5236e034908891b301447f648d3811643ca3bbc06b0eed23360cc908291970a9416848c98116439a3d7c0f10f5d231e0cc911e918b01cc88c48bf833243a245cc19921b522de26f90f0916b021487a407780ca01da03cc06500f10556043815483ff01a40ff409d810a027212ac08904a9055e043815682b3021c0ac444980d6112204cc0850131121e0458486888f01ac223444d80d61132225c06b0895080e0348202840f01a4103420580d2081209fc067027d04ee033813a827b019c09e413980ce04e2242c08b0909122604584888137021404d42578112095a245c08b091522ce46988c49143234c450487d91a621f2425c8d310952256469889490b7237442d47f591ba1fd23e4c8dd0f911dee466877a8fbb23343ee47b1919a1ec2447c8d921bd1dd646c877490a32364459483391b22142412c8331049205641988148ffb20cc3fe4889911e222243fc88f10fd21d6447887490c3223c430484f911e213a3e7c88f0f9d0fc645f83f0915b22fc45648a3917e228a42fc8bf10bd213645f884c912f22fc44b477f91be1dfa453c8df114d227646f889c906320c445c486b906221aa41dc8311075223644688b6914b22344524819911a206240bc8b5102d1f5e45a87d68ef3236c3bc483791b620da3edc8db0fb51c264658708918323243844835918e1c223bfc8c10e110fc641a83f0802f1dfc00b477b8ef6005a3bcc779002d1dd63ba8016a1a30194868513586da067c15583a8a26701940cb803d02ea434287dc06921f541fe07b806720fd44b60cb912ca21313ac88450218122408280cc0912031406e048901a84fb024413e4fd580e63f52898c0e71fb91276049849c816b023405a40b1811a02c2313c7230c4d0c5639383149f8f01c47e3449f8126127a10ac07104290996048826484bb024412e425f8122097a130c09104c13f360488fcc84c70244131445980e611620a2c06f0289052e037814a829b01bc0a640af811a02ba056c08d015902ce04680b2829301bc0a4414780de051a312c7230c4918b6391862c8c531c8c314462b8e4618aa2a9c7250aa50c4e3938312862f1c9c18b43118e4e0c423abc7210ead3f160478fc482d7023c0b54169811e05a20b7c08f02dd116e039845a88bb01cc22e445780e6115a7fcc7271ff13fde1fd8ff69f8301c47e0512f851e1d92868d0d100ed41ce0379072a25b021c078817502a944ae2ff8036a2531aec3b2512790221fe645f87f8a24b17cc35a418b8d7e1d920c4c18b0ec60622847c2a505951fb684787ec9053021c0cf836d055e06fc192882904ad448e36184cea19b067c034832521990206027806d01be0202890c7730369435e31084328fd71fac12a482fa1ae0eca414c7ed11b620a41d9445f80e6117a3f3c88d105d)) (q (ReplayFast.packedGroup 6 0x6c048808f0312063c8f783dd02221d7c2188515074a24144a2895f12ce25444aa85011c4525163b989450a421504436881b06e2094450d4945812226844de89ef0a02103c1288f7a927b0e74046808f2361093e12792990af6267a127c24f127a1dcc4a2424f9da2044c6c988f9234e00ac00d895b025a093c4fd499f819e032c2ea495b8226364c8d3808d005e006c2e4895b139e267c6c789bb012e103c2188dc09b1f16a46c74dc19b0a377c1908dc093f7023c0468a091d9a4a3419089fb1bf54a7e94f8d89094e361294fc4a909563afa81ac3211a4d3b462aa8dab819e032c6d585d49d0316dc6c74daba532160a6c9c0cd005a08546c98d9d8e721d5a6c9c0cd005a1a3c10a4d8f819e0304049808d005e006c6c780cf0182024c04686bf2511363e28c843509a124be3b7892e9367024c0489125011a00bc00d86bb136528266cc8d7d0642364a460c8c112ff21d429f49418b6e1352479ce211c2605dc6b6411386ce24dc089894112fe23ca4d9c43509ad25fe16b839b069a0234048829905261af436081d70ede282450d85e706c225fc85e8811112e183c34189b29327225c408494186ce264c49b492985c20c12089c11311f923d61ce808d011e40d2089c36102260e748d9411386ce24dc94f802b00360d84095826701260234048802d011e369c12881131d023b4449488f5224a07e448f890b83ba3642089c367126e0d84089802b003604ac6d38251011a0db46d583d707a6093c9518928849f054448a424d9c3a05dc6b241138056006c0958da7049e093412891a701260234048875f02260db44a08dab120b1dac35941138056006c0958da701260234041808f1d02242c2d98ed11b3a35f46c7924100ce066448288f502264a9494c8914a54b11f423f90769da309ac136817b1da208ac7654e81811a023c6b0826b04da38441158e0a93f705ec7404941928216944fd52a38126024404785a30e321adc950c76b07bd3b3e40690bc9c3f179c3074da781223b3c6d3817702f2387a6d3cecf011a02446b481751b4d4a7e3b78944a5071dbc5044941a506250294ec4810b194a66049808f0b4e4a62485c8ed11ea0454485502da05a150294dc81510ed46ce046802b0036023c8d98188a53314b42d152978a4a3f228d3c0cb234d191e323871e9d9b02340478ecd1c1a05ec6c952958736023404882d705314a4e12883770d3646964568820940746945015291912e1832947c25102a23bba767c08d0122023c6ca8ecf02f6383a8f2c4e323c925e62908979103d4a0e0a889ee93f71dc44fd525d8ee21dbc5004e23881e49726d5d2831c4605e46d5528d811a023c7698d9902f6384a509c72714254a2e8a087d4a513146426a528782f605d46cf52858ec60f8a4c9c76f13254a0e0ba81771add4a068378138a4ff016c058527d8dfa1c0c2ad527b83a6075438f527981120a843d5508ba4360e8c057448b89c60fac226908b091549de03481bb0ee949d627283eb0c7a1132939c0e104f602c2938c1a5070605a2937c4f908b949b62758516a4d70ad413c9269838e0972933cde5008639a2932c6830cfe3072931c6790cfa19d460b52618bce184a92fc4a9094e35c292ec4811f5547568ea84469d8f3b1476386331d49496e26f846923aa112a92cc2a3054e392a92bc03b0952026a92ac05d0261494e3308214a4a31ba460e524f8f861e7404d524da2821e6a925c6970da5492604882bf01b9491e35d86b0a48b042c1c092438b924152920c0ef01ee358291fc10b20a948f63bc878c9083019c42047ef8fde094a91dc26b247306fc129523780c200da91ac2db07361b0c05382988fdb0a8416587ed04a5095615081bd04d20952919c4e70c621122918c1a3020a0532917c567245b13dc22e521d89e24872915c38320351f3604b84b50f9a05fa914c28d244f03840585225876a0bcc1c352238b6e02ac0c952218bca183a851c51f0a8104d62f290a2825f04d400e812ea43f0b0413e521d87f6116221cc60d112a22aa217c42f004210e290dc0e3016148663898626a42f20541815215910e217c259521385da0e32908c86f11261834381853ea41f14b42a9520d884e154a900c39903e60c5a509c3990ec928461cc831293ef109c31549d38be61aba4e2c5f7006d26ae043808b23ea1484442897990e215022cac5f70bea00da1bcc595142648041bc89f68b2b284c4e98887115a217c04580850d8e48345088595135627122caca1313a6222c412920113ee16bc35d8087011216544bc87648b2b1c842ca520d8116022434e49ed872a1d924e9d20113ee274c2df89ec935712c428189aaa41704540bf49dd8ffa09d24e9d20113ee021c04591f50b26274c292857913b9482612d86b0a40f17cc313520584b60e1a4c7c85f110d25e61c88399131e25e4901c2e306ed48063b98a12a3ff022c0428a14a3fb022c04491f8a3f70b5c1ed4a158a0a12c24c4c76907110de61bc87370b2b1dbc50a4379810e022c044876d0b7e170c1d283c1077627b44ee8989131e14941738379207a16528fcc5e70d3d47de1b38756a3eb14842c947cd90be1f328f9c069108a425c83291f1a132003410051ef8b6e41441ce80dd011a063a8f6c7610ec6133a8f5c3f308ad461e0d79187013147a602d80aea3cf128425183f51fd147961f5846b23ad) (ReplayFast.packedGroup 6 0x1cc66f8e771cc61d540388e45126615642ddc5c30b09156647080630af2109c486891b0e5a1d3c46888cf112621e493e855b0c22149c294803f037648f486e43ef9202140c49543ed81aa030c8b040f981aa030c07c846908d60fb48b08e7c87db4b2448b80f908ca11ac23483ed0bbe399c3aa8e2900e2391c0378e07121a238449984450aae1564220874f119e03ec0e082b1055e39fc3b58e6a87db15e42aa8c9f00de00a400c85bb0bbe381c7389147243e10c471d8cbb1c52386407b90dd038741bc45f40f981f24b242e1891681f33bac036807119aa01bc6668cd901aa33440cc85df19c64a3495184df08ce11843aa80f9088a155c2ac81c307da0704042808b010e32d46708ccf0b4231921f6c06d00e23354151823919ad070e0368cd90eaa01c466a81bb038603ec6698891119e1884308874f141507060cc88dc81f7070c0e0877e81f301b40388cd500de333403188e713c60fb41f782af064a42648559097002603e407d844d0c7e18e496543ef80da336c67343ed8c7a0ac484c9097089a004c1f783ed21560c9c19192cb8e9e1dfc4674cdb8ed6336a421c843212e3fec84c800b02754b262eb8eeaa58f0e7409552c588c6354a961c5f10c4d4b06012801902623f4609687271fa14afe15180630f4a3a043bc863f0c7203e407d877f119e1d3c499509d810e4272336c2af21f119a633687130cd14af63619000993f00a400c87250e4610d464f52bb9f364ae62328f96a28f00a400c9146a56f152c3b2518182f6460276ad2b71daa05e46d752b782f605d46cd52b58f6a04e2906c5b324194ace24a86aea5631b0c05584d8a55f1a4c11c82330c5e34ec68e92ad83763a02680c3eb090932ee068802502d6286c82a4cb99972334465a8177199d32e665c8cbb02f2340265cc17b02ea32e2955c1dd0c29460604d918102314aa69498d44a54f01cc0368d4508ce3522951c07300da33942338cdea3af005400291d699ff01cc037806d19fe119c67c5029872e40a294fc5e50c194a4e234846f1f294a36039928d1cdb11a42378e6ca51b01cc036922599be118466e52238f1641ec223521f8052006430e8434a42f14243b9850aa3c31b0480051d98e7a0d7c3ab51b786c646c639b8756a34f1cdc8fb518b87ce47628a9d153060525264a49220a2db009400c812d074204c209fc2070f7204fa8abc3a3244540a62d5816303193ba67748434a03f2484774891a9fa30e847e84f8187760e441ef4ef18b561d92777c92111fe11144864eeb92561dcc48b4ee980e601c4773c5f10cd53b7e3c8884308d243f42234edd8d561ab43324ed183364782766d06f02793a0615188dc8eef1ddc1004e23821604040c64ddf872a0e226e0c1a30f4536ae0dd8d93856208026c7c5091947455c4344c7990722152633c1cb08b1319625f8c5d87ea1272511c7430ed9287e2cf905494370e5c7e84a178a66283e201871e941316847f14a018c7a022c4fec1bf11b92786216805d0c55277e1d1818f23b625b607f90548e5322b444346fd8e561cb439787290dfe1bf43b8876f141222bc44489fd0b862e944ef89e118ca0f042df85c70b8a1db462b86e30db2163c2c680dd18ce053c23d8481185225b45848151141e2f324feca0113fa31e45d58c5d078217242e985d10eda31ac37186d90b1e163406e8c7d029e12046179051161a05445e88a0f85e60e441c44a09941228044fe8c79175631741e085c90ba617443b68c6b0d8e1b8c36c80dd18fa1a6434d8481049630bc91a8b3d04a2280c5e84a098b862e944ef89e118ca0f042df85c70b8a1db462b86c70dc61b6406e8c670d321a6c240824b185248d459a8251179a280e1c892248c0f202c40a877f11ae181c3a749fb94ba28cc08a8aac93e701bc0a3802b01b927be51f80971451279e1c8876493b314ac3a4871e93a310544e7c5e70c191c0637f8701205127363b083de9383063c0c68057016126f62f99125243e1aba4ddc49509ad26de33b85e50c1a269625789a190c2226221cc5e708721a624cfc6c90bd21a624c2c3a30d8602ac14c496d8b5e1444052901f0ec213524b3c05b0169257e04980912315256e6918f5908ca3d6a4aac5e70c1e252690b889a922b023404882d703d60a4a482d1b700f123e67bb8de504d63e02011c8fd11f2008c48288f511da044c6c988f5234e24540a8802b003615fc09689fa928b024c046802f003645b426849158b7e2452482c02311ea23e44978113234e25b44a48945120a25b451185af11ea252417380cd012200b4047815112aa287c1288ee91d0e0c8418f8edf1dd608544ad8eef0ca2088c77886ef1dcd256e048808f04a2328c37a86e71dce4a4c1ea85e70eca1afc50749558b5e25b4049801b012200b404791250d7626cc50786b50e4a17e43b289b7142e1a4c1cc8677130a07e40ee8edc928b469c0668093011a0244016808f139a025c4a28251143e16fc4f98151141208544a8c5f90db21ada4a2c08d0122023c6ca8151120b16fc4f94023925e008c501424f87320c42011c8f90226469c06780c1011a00bc00d8d93049e24f46d585c91d021454218802313a226944f389c10a42103c29f8dc110da40e42c684a9253e3d9c1908f968047093c49e877313b2044c6d585c911f2093c49e839d05ce033c06680cb00460304049808d005e))) (q (q (ReplayFast.packedGroup 6 0x1c4037801908de11cc474811b1d6e3a946c38ec5015a099c11c8eaf122244ec852411b804a05cc068804d082611bc23988e902d605ec1478073018601c400c811b1b863d9405784cd00e601c46638ca90ec9046e0cc804d01de05cc012841308de11cc474817502f600f403980630f0a37846f882391bae244485288b921f21e2c3c683270646379c3da9271117e373c044811b1202223c29384830bde0fc2663c029003216a42a58430992716a426a4785851e0fb42098c930186006405780ad0d860344012816b0b5201cc25f87850ec9324e0618019015e02b436180d1004a05ac2d484cf01f21d92488c073004a0a8c15782a91f0649c47b948e982ea05cc03980c300e201bc03180191daa3b8c77a8e8d1df63c0c0578199097e3bfc11c808b09ba3bcc85282a320b10a3e1f68413009a01cc061807100de006477588e9192605cc0ba8cc708de244476a8ee31df602bc05684bf05060a3c77f8eed1db6022c26e8e8d05522332663c0731bde0fbc7804c938826013477585d7007a01cc037891100ee1e443eb81b10332065c74649118b7e2442474ceeb009a04440688025012a05ec4748397031216fc82a43ef81a2030c0128019030a0fbc05645e1807a450223bc5e11c8d104e039806d009a351423b8d111dd6175c036807300de33e40cc80ef02761edc3ea8c9301a2030c00c81b1082605cc0bd8175198e341405780ad23a63f9a4f1c17b0135240604481bf0ef1110e01480190b5a110a23bc06d00e611dc8be85d70aaa35140268d11082624042bf8a0a920301b40398c930b0a24043aa85af212a278c3b2441380da01cc0378cf9033203bc0388d27082606c43ea87b70a460f4c6a5441380e601b40bd8cc701a2030c039806d004a00640b98175082602b223bc47700da01cc6ac8d4519aa24cc3a9892b0cf61a0480f4901920e01cc036802900322404218840f1a9d3356039806d19aa3562657c043230111de338806d00e613f46a28755195e11da91ec625243f1c642a9517d80da01cc6a2855506ce161a8b6c5890b0e16cc2958552a12b01cc036906f1a9e355c2368d58a0df343c6aa84611ab939ae9388d029c8f1d9406a80c30992145a6adc07300e21d143354d3180de01b467b8d1388c233f2687c4672589339e19288b899b745f403b4cd784de027266ac685125532ee2f88624995f21344998cab91aa237a64fc2391f1132563aa8a0b926627a63b7892a92b30c6446d493b837607fa488c0d1004a41541cb816a91cf336473184691ccd237e37e874e90030a8c44788410f16000c03b4785995e11bc6554611932618522acc2a92129110e2d78430882734141f7c39502d10c3e3ed8800861b0a8c0dd826f11be0274221879b216608020e0c199036903ee36c876c81f300a400c87250e4610d2026ceeb0bbe03e477580fb061a0c3c2ed804d08c201b4014801907de07043088d4287df01c403680290032184469241c18826070400084df018601bc036801907de355467b8d0f0eaa066495786bf0d82187c0588d1d008a3312209c06f00da07041f78d5519ee343c0cc875509be01b403184131a620224154888f0f2e156495780d5018601b401480190d7e1b0430f80b1093e34746628d5104da12a404e45598d724aba209c0d300da009c209825f0d721a94957808b1aa1104e3608285255e021466243ef8a9e278a0e0c1c10e4e0fba0e0c025003204c409587252039013677585db01f203ec0368025003232546a381c1061a03ec03680f91dd6351c1878d5d0ab2153c6a983e70af201bc67e8d1303321d540388d2901a6009c20986c30d76097c11c82331a6634fc6908089037e09a402692bf08822562209ceeb0b7e104a2adcd5b0956332a209c0fb00da03e4775830d1a8e0c3c6ae85590a9e354c68980d5005212746ad855b120201b406a8029093a356c045806f19fa06640388d290186018c00c8411082612ac6658183245202c46838d3f05221b0407b82a31a4227a40dd92a48ab7034c06880c300da00648e780af1a0e332c0bb84ab127515663aa85ba861f01b4014801908ce118c3088d52861b03ec07c807300da00a400c8d57061a11b43088d4e861b0c3c18680fb00da01cc6a28d590eaa24cc396874f119e21e42ad85251221155e93e8640861f3bac2e1890c861b16fc77540fb9dd603e496480fb08e2119418685790afe24cc486872d0e9e233c43c855b0a4a16fc488430d88ca11bc20385df00e601bc012801925763b0c098812d1e560c3c0b981990ab23d2a07dceeb01f2177c0398029003203ec30892931f2d03ee07c8eeb2592177c47385db004a006464f87250af215fc2a7890d01f607063b2830d258d03ee499872d11c201cc038806f14163e9c75f8f6708d6111422085570e9e2354467878501f6070415882a30df624aa505c72d00e611a42398fa90e9e2344467889310f249f4306891b0c3e282a64fc07300de009400c916d026204b4393830f02e61d944f18cbb08d23af464f8f44997701bc75f8f47193f06642ac4a0b81a6030c00c80270d7e1b0435c8901125602c4477825f0a0637ac7bd826d1e8d278e0148019086a1afc21848e780e600a400c86110c7f3c8c2348f248c23153c21a84310d7e4b022acd17d21b90fbe186876481f33bac07c807300da337c1f68e7508e611bc94683ef00da) (ReplayFast.packedGroup 6 0x15fc4ab496f8d02021404481dd04ea1fdc3f98895114e18548fe84150ede1dcc4b786bb143a27542bf89f892df26e44df857f1395020e4be896f010625c435f86bb12ee25ec34091fd115622544e889730ede1dcc4c1857f12e9020e4b7897d010625dc20889b68107022c042896f12fa140c2588859114e1ae4041897a936f022c28189b706f21dbc64a898292971a3c8d848e38df212c2041c97d010622ee04580890dde1a7237dc77312f9020e4be88e30106022c0428089143e25ec65286fb06f222ec34e91fd0d3e1b1c4bb85e30e7e1b0434686670cca1db410783ed09ee06b406e8f7501c2374a45dc8b10ffa22ac44a8ca5143e25ec042808904e6252c36086c312ee25c42f38c9e8df7329450f897b0116021404486c9133e22c445487fd11761bec139894b0d8625c4281896e994b287c4bd8085011232944bb86c10d7e252c4b882730116021404487f30ff6229c430869d0dd212c2652c6710ce619fc1bc8c871305287e04280890d7a252c1398a1f0fee225435d89710d7225dc64a83790bca19cc64fc60d082225ba64ac68f190f1ce48fb4c1387761db250fc76f1305282e1e08a22922f0e4c1c349118f4e000400791d492031c6c33548ef8be61ae431348e981c602ca472c269211d238627a82c10d561b923bbd1d70eed1fbe56d87dd9546105c55947858d0219ec3428c868ef711a41454779953619e454a475396be2fb408a8afe8c7f19cc340867f183d18e660c9263182517be0868a1e8bc301b406f91828a4f06ec15781fe8a47037c8e8448380d201ac77144438bfa00da220c3f31fa910fe1f484a70909104e05c817704da01148c343ef8c9e46b21f6c1cd20310df635d85ff09261aba191c1c504290a0e12d829483fb09ec08dc05b015903e602a8fec81a318f46c940638b6e064a024c0491dd501360bd83228093177c037806d03fa034408d802900320fb42098cfd19fe08e467980490c3a10cc26686c3046632dc1418cec809307f408d83ed01f2110c80081fd0826046c1f680f9088601bc0368cfd01a233fc026823919e601c4677823319da06ec3b280490546137c0318cb7050709bc47740d38f361f740f0406381a6030c037806d00c600641f780b119d212fc0788cfb19d60fac0cb907681a7034c037806d004e0224042808719e232dc674828306fa0972209c11b03fa01bc068846908d63b243aa81fd023611ac03784691d920344499841304723ac2209c8e103fa01bc08d846900e23a9c2358ec9009a00f40688063054642943c5823320fa3a6c0dd91af04021cbc21f86390e9e1dd446880f501e6230a1f6c06f1a6211942348ebe83fb046c0398413088211941f6863f01a2046c220846508d211ac20983ed1f6201c47b3804d00c607f464f44778b66154a220ceeb0826034408d806d13d224cc3aa85df20dd104e0688c95082510f6290853e88274b24068811b0052006448b8a0b0ea615f42bf8ee91ddd10260b9927087e3162c2ea42538472094a1bdc5a102d509f61bd827c83fb066407790a505461e2c85787b520fa22fc222844123e103461f8806d07da351c953811b09be01340378cf501de034c06880c300c6343447081992592245c20487b7118e04ec21e81fd0f521f5c0d8817302ea473c68141fd91c201b40378cf501de01c46918063054607f469c877b009208bc68d440980da01bc67a819900e2348c03180250faa42640d882af055205cc0ba8d411cd634ba1f8c04d007a01dc1f6804d00de23843c587b50f1a046c234803d00e2018c78e8eb91ebe231c0cc80ef027610f4220877903fa223a191c26f01310a2e145846f08e23eda145cfa708e63ea2129c22b0c4d046e209804d00e6046c78c83231e2e094c241828b07e210240398ca501aa030c2398f2b08ee14521f8c07307e1120e03980c3003202c41f8c3f1081308e4796425380e601bc74880ef00e23c4c01e8063005200646d7808504a617843cd809b094a08ac78590dd03761e343bc906908120464791853b0861094e0398daf00de3a440388f13007a05cc76a82531e42102e0d0866c84a70094068816906d201cc9388f1504a609b41158f0a84a701c40398f13037e0aa4897825286470134039806f02363a4407780711e263c6420980d1004a4294151878b216a1ed42918f21064605cc2058daf1daa49c40b48f1506d248ea205c04d0826046c0398f19064605cc0388f13214a1e4c40382a30186006488380ac87e311cc2388f2b098e3c8a191c07300de3a44077811100e23c4c852878b0f6a148c790878d0fb641a43cc803d023214ec1918f2b07e23c8c238840f08163cb404d8daf04663c2c93b808b11ca12ec79443f180e600a400c8431094a131c04d8dae864701c40398f1301a6030c0148019004e13f423784730c7e3cb48a38431086a3c2c25286050376026c0f08daf04ce09a426580ad1e2a097491583970319046e026841300e601c4037811b0646066475292c9214a1e44193c7d7036d0c8e209804d007a4b2466d428f8332434208dc3ed0826013406880c300e601c40378025003205cc0bd817502363dac7618def1e020664056816904ce0da414790a104f63d2c7bf90dd03760aa43f7428f804a03440b4836900de01cc76180711ed6244485290f90f163e8c85a927124723dfa08dc04d02f605cc20980730186)) (q (ReplayFast.packedGroup 6 0x23c048838aa1af14ac6874fcd82be3e0a6c3c3971b0e057c1cb8d871f9a05740a350b78192175217cc2f905f600da854c08f011a0642845c38b0712024484550a58ee62ba2682cd0509ad422e38b908aa1430eec1ee5095856a097a827c1a7209d423e3b78ad4a1170eec815838b20f30b043b650778e5a1cbc5d04fcd85e60f243a18fcd06951a761c3869d0e3d41ae08c906b036141be1fa849e94df0d3c53750698e460be42fb871e99e314743838cf10aa54166335866709f2115a827c0d7035a40aa820c7230d7e286a4b0c3b514061d241ae8960a043408433f86851829408664486831841407e02b80aca0330ac446e501180ae3f9e07080ac9f9b0fb41c34f83871a0e2415f825e9ef70d3c5384f738e360e1a794c11112513c862fb81e50c4d3c5e3a2871e91430c7445588a10c853c56030805d0aa52cae2928b2a9e270bcc1c74f0392fe273a77fc41513a225fe4bf88989df719c48d84ef58e6640c2779c5b7209d3bbe446884497c3105c20a8be09ddb105c9084ee98062097a771c24b23f13b6e45288449d734ab46b34d39822a34e49304d319a62226275bc73d06be0d0a5a8c2e10e661dfa4e2c72b16a110ae316862708562712753c2e1060525861f689609d231c844f34e8d83ba0c0a735c4b31342184a723c80f112a0c0c307834d0ce21d5a715c0590169379e170834f0605283e2008a0e9b9f19c48fb4dc1860a34c44094daf812e12ca6c9c70f0ec9361e17983b50711352e02c80ae9a73226444d881510ea34e41834d4183de0a5269cc7070a8534c643a85449a5f386c71581771af5346e20b90169a2341048514d0f8e821c7a686c7390cdd2e1e862830505c22e1a677c39b19dd341625184e909b1249e04980370256249a681c67f0d02308a67fc35d068133ee1cd916498a740f41bb4c4998921dcc3b78c4a989331243b88c5299e700cc010813099e304441824cef85ae0a72675c533006d33a620184a299b741148b84cd78a86335643a8898995313d41608ca8998f1cfc3374cb788060fd43124ca984ca00d42514ca591a220344378305193f1c1c2a04a1f8d1632ea502c7551a19280601b82fb13f314d438f49f58a4247d481d853e93d71c2c3b249e3a406411485e4641888a19024efc415202d277622b866e93b31dbc63e49d58d0227424e9c1cd057a09924e4c0ff0265271e0f6829c93870b6414e49bf8ce625224dec2a1140126ee2d889de9373018486b49b7833e41e24dac19f216d1e7e034879e8ef713f43bd45e1811a1782141c6bd050526ce0228cd6936311ac68749458b5e25124d6c761137916a62d489ba934f1c944ec49a38cea49924cdc1a12391232627188c8887f137421f4999834e0dea0fec0e103f9263602189e292f716dc95849778b5e26ca4bac1051b8125ce339922092e30b14929496f81c6422a4b2c1052151258e1b09200918f019c463495d8722404248bc2ed122d254e35c89d28bdf069c2f7427d857e09f2377c1a723991a76354902086eb0af47e642739efe3dec2328d3281071a7413986b9140e020c1ba80850116022435e896903ba09d437787fa929f01640fc492787ea154a471c63d0eed22c61dd83de90c7021c04492028d3b09cc50c808304e61a72381c4fb0582037234ec3750e061294043808b12d21b1443188870b221a744f848638116021404487f910be22b413a84b30d3e075c20385e30bd218a434683788d3b022c042808911622884471885910c6229c3fe869d0d3e09d436385e30bd2075c1bc87390d1618a48bd866491c722c4510808b010a12cc25888e313ae103c4d848e38afe26c428089fe91631dc42df89fe8e07022c04286c1140e47f445786ef90c212cc20889b084e7020c139808701161bbc2c8888710be1c0a377c6b90d7a020c04280890e06218c3fe8773123216fc37788bb12b91c0e04183750d72021404584b323fe246425885030e06238c458876f13b51c0e1ba91ff0e062462139c273124d238e20b891c9177077413a470384e60dd404580850afe1c0c35c88bb0d7a253c4a98503082212c442e889511c5254e3b789b4929f1a0433f89b491c718540ee896491771dbc50647038ede2872377c96f13e909ce1ba8273010e022c04280890dde47f434e899f0d3e1b1c1bc85e30e0622ec3b986ed13ea12c42df885913d640e42c948bb8e7e1b044b2868b0eae199c33284f70ace47ac10c86288ddf0dd40458085115e218425885030ede09cc37789b50116021445788610962140c25991ff134622c62bf89a7082e266a377c6c1129d09ce045808501121bbc34e88b1115e1ff443088e304e51bbe042808911761bbc13948bb811602143fd88610dda12c21bac3750d7e27243b789cb0fe71a448d3437592a61d8404380850112270c36186bb12c6281c50287f304e60b2445d88b1104a1dbc506836707b60e941dd837513191fce043808b01121fcc81c88a70d3e1dcc38189f50b2625be2df89ea92a70214044895312de272435d8a1912d247f40ee89dd116125be36189c892a7254c4b8896f0d8626624b8c953010a02240ee82750fe6229c8fe89990d7626b24b7c953129d25963b7896a92c30bcc1a1495392de258435e86bb12a525864b786810ede1dcc4b086c3138e26fc4e591fd115622544e8857f137125864b2896b12c247f4455889513a2) (q (ReplayFast.packedGroup 6 0x103416f84190a42163c442880f0ede2dfc7468b4a88331dbc638440d802e0e5c1dd83df211605741c382b504be009c47a85c516d90e3629c876f0bce005c1cb85c321161bf46c3814f02c60e3416f82ed081a2ce48198b62881b2cbc5ce8b69188630f40ee840c871b005c1cb83bb07be422c0b1815d0b86361c29c876f11ea0e1c15a825f004e00d45aa841916722d8c1c68a630c0e2e547fa8b1916ea07742038c5496c72dcc3038ba688332cbc5ce8b6905c2077420c4b55872e0eec1b083dc9673148428f8c5696630d741ee46078bce181a4eac917062126063b78c4e8a7314e462d8711002e16c41cb92e5002e170c17982ed0e2e0b7c4ea8981002e23d41cb85bf21160eec2e383df0eda0f7436382bb069a2b9c0a785e716622ecc969858f08f62214438843d080e24cc5ba4b31967231645d481dd0a3e1cd48a94981802e0bcc16f8c3f166231445cf81dd0bce1cd41cb85bf077631141ee8bb3130127565b58b8117062dc45aa85e70a3e1cd43bf889113aa2d8a634c01b026242a262dc397077640da320c6c90c81311e3628a128a73311c29c4c5599aa10f2623c5c3002d310610e8346975b0d8c1ee49618bce077417092e08a730e244b080171f9a0e5c8c385b121160eec1ef8387056a097c00f8027006a14e46208c4724e6064c5d6870b25c9311e0a785c509462dd42038acd1766163c4428871087a2ad21e6d06712e50e261cb83cd02ba0e2261dc41718752eb61dd8bad0e4e04c2620c7210e6e2eb261dc41517b12cae2908b2a976714842928c3e975b1a743b64ba1879641e41c34b758b62143c26880a50b8a0372287c5110a1e03724b0c5bf002d1ca63948fc8917b3dec52e4017802e1c5c45e8b7512c12e66975830296eb1c6c38b83970776422c3b6808f02ba17441ef83dd05761b9416e82391ab603725b6c2dd01b922f62e488bc92c30e5c1dd908b257e1db200bc0170e4a0e5c4b088bc881b149420648bd917a161a5b3c7450e3e110e2fd84428c0f1cbc3034b338bfa082c33549d98842154a4b0c52b07761d0434e91ca922f078c0f880368833092c1c183dd07be0d3416491a90605005e93b80170832245c3b78c74922f1dc420cc017117a49dc63b87731919005e1cb80170b922d9c20c89172116053c599896113b2179c3b78c6b0dfa2ddc5d5852105c240ca20cc0170b922d9c3a088bd072e31fc59f8c6d23a60eec8458419029e2de44b0858f03ba2eb444282e1101e0c0c1a683dc96cf1dc445e8a51122e005c1dd8b670a4222f45998397211625840a7858f110a203c3b98b8303ba0f741a6830305c22eca5b3c8bd0b9249f2599c5c9072e0bb484583bb02ba413a596c6f1054e0b3a48bc8bd18911066176872721160eec0a7876d122e1b1c34e824b0a3a4b6c394858e802f0e5c84581631b0e005c20c8b2d20ee4b045b38c5b16662db45d08c550bce0774170834f0a42454a5b3c017165a1dbc63e801708322cb43b792c116ee147c6c390770bce2eac303c2e1069e1dfc4608607119e0c0c305874e965b005c45e8ad688330e5c8458163002e361c45e8c4718962cb461d8c411732179c83b852525822d9c0ee840d85c20d3c8a940179b0e0e5c8458163029e22f40b987710ee610349608017083231a24c0c34d22a510661cb908b02c6053c573851f0bce31cc812888525be2eca206c7711569005e5b88b75130626045c08b550a3e40942f3873524421e0c442840d083204dc43888b3002e428a960c397211605740b183bb05da413e48b92c1038e402a45ed277117a391e567877315b522f697788bc96bb4a6c2a148bda5da2b4c976904f117a0e5c2f385c9158a1cec84583bb029e22043638b5d155614842c78885110e225445692db04960e1c16f8e4703ba2cf44ea8b2096bb2d745bb52eda5da4bbe2bd904ea5db0e5c845904f029e17243b98acb1566488420a8a98a09f0e5c8458163209d4ba69748898a5d7264c93052e990ea10f266accd524c112be4c784aea5cf1e2444852e58d8a1d925aecb6716ba1484971c6811dfd3f361cb80311f994b863bf88911c3d4b7e170873511654b760a7818c917b1cec1cb82ed06c60c4445e8756a5b7179c34d52d983ba255296bc4fb11014b5627985d4a5a747d43948698852f01cc14b52d1806a14e2953c54319aa273a910d2a724413b8e24084ae93eb0774753438d8902105c21e89f510e6053c4568ee307194b3e8df845ea59b105c78152778fe649da964c503095d4b1e0c6818f258b015c09852c18776245c12f92bb81b60b0495d52bf82ba13ec2ea52bba39617524d7c5331a1d012602489aea56340e40a79200a55f1d5c39d8582a54f2214952c87108794a8e2f4840f11814a3638b8756a1170eec845528989e6127a8c0c40f202d0ba63b89180802f0ba400b8116a4fb1dcc6395277a11e49968528ad6a11f1dc48475263838e4252929c5f10c5148ee468874ea473217c43952218a42163a900c5211f9147c600f803508612e6e397872b1735475e2fb81e50c55474e63685211895474631e8e80a39f023404980c1019e4a228e6c04911fd472617c8386a35f115c3345187811e00b47c1504f8776220427d85d50196413a8c1c4f3094146063b78b76a2fb17a4364869a969f1cbc3968b4ea28f0f7411583dea25f1dcc612510787120e2c04882f8a1f3) (ReplayFast.packedGroup 6 0x153c9a783e307220e6c1cc876107c246a42bf80c9018e01b42eb879f0b7e1da43b58009137a09747008c5d144e37fc0bd804315ea06da513c06703322cb46fd808502ee34bc7088e191c1e13849a949bd8bae1c9429d81b920a6072493d8a2703322cb47008c5d1bf605dc6978e0d1c2238647078e151dca13844de4e018b5a3fbc9a88b629bf728ec3b78a38965b06640bd804320d5289e0428dfb02f6010c513819720d52bd63ea87b10231002604283e10e4a03b40088e0120a60724004479f810a015407c80e701be03948bd85470a9e4d3c1f1839107360e641f091a900da2bd407680110ed638043cf8375038e00260048dfb01e2289e7458a271d0500260048085165938060608725006e1da41e08dfd85fa44623cfc00901da021407280e7018201b439280350ed24c14829879f165b066407780f71c22386470d8e0b09c209bc596479f8022000c0428dfb02f603c47438e890f3e3a1257ac0f901ca0f843b585ad01f2039c06f80e50afe151c2a78055269e2bd41f1839107360e643b083e123520324036872523ce406c3b4927a9bf7381c7018e011bf638246fe84df24b2065c31e88dca3cf16b49a885bf23cd4d4e1358b2ca6a31ac438d8601021e249a57ac3e307220e6c3b083e12352031c2eb84d50ed60f040ea8e051bfe05ec579876f15e94d3e1f1839123520314864c5bf02d938160cc90c89bff381c7028e011bfe382425486f104d62c9a864d0c902714d3604482a104d241729a5c2a105a13bde0bb804501353b9677b8ee4907720ec3d05041820a4102513c30102f6289a9a4c051026146160a58149018a46129a3c4f107f6117a9a2d1f308924d0e0079341802a2372944c3f525114c6635c9318a65717c4995533f873647ea99ec081047d4cee07e8148a67304544944b299df62ca43b78b26a66f1374285528d80c207e277dc3671df548661b281f3251a0c443b09218a66b17ec229866aa6671724998c4f3093945d635d916486a745d41a9532f8a32124426b532d877e0f8290cd2190ead46ae1cc91aaa6571a343135329992a0d9c34891d91f820902993c359209146ae1ac91aaa07b0184746458fa07a163a992c5730ae249ea875c06521d54c8e32a8fdea6430c8487d531f81220af406e531d89c60fac223531b81e2065c0ab41d584c209740ea86aea3c704144cc48c7931a478c463480181ce177c40053198be61ac298bc86f10913a4e3aa8e92931317e48ee455d8e2e058c1cb89888a5303bc294855ca62b1aac24f50b1835e42c403c531388ca3ec2988c5b5203948161ca9204975317c4039807117514c3e360921f0c5548268ee825b1ee5477635e9208809b010c0264edf89be3b7a8a8c2a722a126062d5898099531aac65449f78d7e27da2f0c1ad0bc10a0e1ca82828b531aec2d44fcd87263f32186c06b0619421e03390869087066c8ee44d380ce210a268c4d30ebe1342986c31d0a4d388e0cc8e22a61711bc984c04100f14c1e3f2879100ee001410051d59dbe11a47fd88bf0026000c8ea530580a6411a981c2db05a60372980c05f202a04b297fc3bb07be0b6c84552fd8bf6115a97dc39f03d60c4297cc73f0dc61db297bc11521894bd61cf8764a5e7017c21852f18eda0b045d0838b021605aa977c3dd25db0f141e180dc939b0f0c3b682bb139942861c890a0a5d70a7414d82d304c9270e05189c2a5c31ac41ba866ea5bf023404984d6a5a70d1410c834aa5831c5438b810ea57f1d1c1089058a4fb037c05852778bea109431252558682085c31391d38e361c4c1a251af8cbe1c7a8d4c39d23b5461e2908542a2df0aa43bb51538a5a14c482a50798326063c07f92549ee3017c09841f78a6610120f4c1f703d109c6128827091af205446b874e9e6f1094297855293f31d144fc4dcb9ee23cdc1378dca9d1b024c74646118c2246ba83bc2b504b9413e1288370a083068c0a35037808e45ba819c1c704c53f3617683129ef7069482a4e8d87ea00da711c0ef0275361e15f82649ab7100424e41e9874207a269fc4f708b1056e0ad818c99ab34fc7c484651f1905862d5853702c2323e94485a283d307a462d811d062531fe1a38c7182121c7a636c46708e63512635c74913f131a608e8036830b06143b24c5b85de0bc401b4c5985ea3162195c32b0e3d316617b8036900313b428a46ff80d2200229fc6ff0a7d315e093831698a31d2429a82f70e3d311617e871e922301ac4884c438ed606ac1a04c3f8b62459261ec10102061c7a5d9c6bd0ec92ea634587390cd52e7e17b8342970b0b8c1708b8497071d547cb4b81837e26d25bfc0a3031d26ee06e80a313752dd6711871e96e30e8c2f986bd04b61ac45b881630ed60e2a5b8d0410be61af412d86b10d6a13d424e83f503de18aa5b6c5b10ec90ee62928592876f0edc1dc4b5596aa3fba5b1c4d516ab479c2468ff4967300ac63446118e8a199a1c6c611060501261c68017072e0eec1ee834d00922d8c59c438d96aa0e325b5cebf19ee11a475e4b55802e15fc4998b5516c71c5c00b88f5072e422c1dd876d02ba0f7c2e282bb16d92d5600b857f12662ce61cb83bb07120f7c1c385c505ba401a024c76f009126060b185a28c0f0fcc22d45398bce1a6220cc24721b60902206c677191d0e3629c838d16aa26041cb908b0776053c0b183dd069a))))) (q (q (q (ReplayFast.packedGroup 6 0xe2a68bc5df1fc90e4e048808f0726484a65fccbf1a2e09bc6964e5b8e7e17e472d442b8d7e10aa841d21d236a1352837c03500660bf2769c6bf0c493a4e2d98427243e27da747ce931d1d123e1d18ed285a71b0c16993030a1e123c7f7506b8122024c892506784b60e5414190638536038405741e78bee079c4fb4bab8ee21dbc5d5502f8ee62b5a45ad0cf1169294e5298a6b022a28a280cc4910d5d3cce0dd82029def12d44d086149dcb1c141814ed3a6060f7a763c25b14053ad62f28eb3a0ce1832758c76f14c53abe151820097eb2fcc3b78bf49d57131c8f44ea98ee63042752c68115353a8653281dd15b93a7e52c8a2f022a2a9a74dc2e304a20dda74cc5b322e93a2e1b190a09d1317e4743c6d90d613a1639283a323813a0e2b38ff6880310042ce84a29cff0e6c1e091fa9cf30eec1ed4e77874a0dc272fd27b04bd396e36c86649caf007c8b44e4b8db2282a722c1ef0d82189a720c4fb09e6477a71fc73f0db2199a320c67b0c810c3e032806700d633e20efc2a1037a00fc13482cb061e077a71dc2a5210538de3af8761031d38ce89d90dc9c371c942d387649c2b464c4404e118b4a16c40b54e0f8ebe1d8c14c4c7987d2121c63c841c9c1b013c93e4e0980b2486a703c5210bce105c306848125cd380e80b851f205d3806292929c9bf71af412d838b070e1c6c08589990d69371e6fd8dc702f23b4a6ffc6bf0c5937f62da85529bf705ec6e34df98c6a4d126fbc26706d20972599c74516664cd401b48e389ce238a6f9c4fb0dc9377616082649bb313ac22e4a23882218321dec809077a288a6e4cdc91ae5375e11087d89b9338940bb8e149b8f36a40ba8d9881a7011413780d3136500262a78008900b1f5c4024dc3806204aa6dec02f0865368e01d80989b3f03dc09d4d9b987a04aa6cbd27b04b9365627985a118b906de94581b69b1f39f42348e769b1b13cc62e4009801202548d4857f1bf5362e93d901a8013177c0044d8987d6138c2244d7d9a5e2a6a0e0c1c11a5f1dbc54c4ccf818a036428b49bd821205320e0c57f15350066274906e801315fc0e08a9b001205dc0bd85ad22f6153c69787250afe07044de8173012a24cc00c49bd93ce26f2596c09714a126f60bd917b02ee26f46978a9a838300240bd85ad0a9e45ec0bb85d70e4a07044f39001137a385470c8ccf1a5e137c01d8a41012e363a4dec173034e43220e0c54f0af245ec0048b2d03811e0e0b48327803a0c9a0e0d1cd02f605dc0b980950bae16fc00c8ccf1a5e00ec5468079151e1cb43c885250f061f5c0e040198b8a171c2df876102da05ac1dd801900620bec1c38d7d011e42544de4d7d8066007435d86b9086534be70a8e1908d2333a596c76102f605dc0b9834d07ba06b43b78a270b7e05b470a8e19199e11a454c4af585ce0dca513c34d214100a61a78a628033069c04786c10d86006421980290066289a00cc1a7011e006400e8a2782d616f498189bd81d60edc1ef48098356052a3ecc33906620f82004c0f901ca15e4004918509070d740aac3c107c1002607c80e701be153c8d4917b01ca175c29d8009044a08f411881550cd2120c40489bd0fb206647598eb11d5e3a8431a846724a11f6604287d91cb638bc72e8e411cae137c0dd863520311f660bd87d903663acc7578e971d421f5431a90b31b5526f675a87d91cbd202640489bd00d20a8c5138b2d15ea39e2596c17b0fb243a474f4af59cfe38fc26f9062944f0a8c0348085144e18f42738e81017e418c0088e9b165a38ea513c2a300d2289c0bd87d921d23a62513ce371cea138483149bd937a289c72287d91d49289e153808500d6139c83180bf1e6526f675587d91c9502fe15380be901319a405d819915ea26f48a886f1101234bc4358a270a1a119c7544d2f8cd2380c763817b162526f60cc80b91d3626f47034af5833202e474f8e09137b05ec84144838cd2120c69782a315ea26f40cc8d891b1a362c37884670c7a3072697cdc51b8e370c6e48c938de22d8e2338a98937b26f426f84e71bed2bd66f78df11be61bc43198ae0937b26f46fa8df9144f1bc431e8ae0937b18d41bc9345255a119c6dc44839b06375c6ec8ddd1bb636f40cc84df08ce18c4158934482ab03e4073800901be153c8d480e50192031406381550ed6120a3f6c1bd04d21fb2414cd6b1aca1fac6b447d981de2cb2241c055046208f41ef876107221f640b681690b42324c193c033086505562d680f901ce015400480c7019208c411e836106ba153c07280df0bae1c9441489e70eca120c1e987d90b7e1d9c3cf8433094a3fbc5b18ca90d2a0c9c4de819702ee06cc3e987bf0f32026c77b80031c5a055471949bd9c22383c3f58e0a864f05ec4c683270f3920a63b092a0890716b407c80e700aa002411280c7019245ec118823d06c20d7406f854f235215fc072872513ce1d941e985bf0ece1e7c3ec84331fde2d8c65486951052289c6cf84831afa365c6cd8d911b2a066426f934c905335bc6af8d611ace20a46b447d9a656481c372479f806a00cc6fe400981f2039c06f854f235215fc07285d707c24d3c004876b0f3e06640da87d9100e26f45138d6b1aee45446bd4a2782ea37ea4decd9f1b2e45446d1479f9b1235f46af8d831b1a05d43788a38801314ec02a80f901ce037c072917b0a8e) (ReplayFast.packedGroup 6 0x20643ea937506a206bc1d680870f520a949cb43ad82fe1f1c40d9203075944766b1819900d604e400592410f52023c0d382a5056635ac6bd80e522394e6e6b181990fae17640da5399863e06ec15781ff0fca42cc7fd9099001604e29cbc2211ad54e56238939388b20fcc6b85391a296424a973c2af0761496e15283b0a2971f9c1d842079b4e18d43198d73229635ea09fcd7b0de21384317829f01b6155492d8d5f00ce06840088d67057a35a49739278802306840338325027e426485590b30022081a09fc00b001a04fa9c7c6f1053e0b0c15f8d671ad24d5c6b2855920124d6292dc453069141b62b38d729d9b06640cd81d19abe0ce46b741bd811219846b9806b0ca235e406480c5018e03040de8cb501ce4e0c6bb8d631ad6137c37b82a104d24db416741bd837a075c3308d730ca235e431780c9007e11ac03c91e50f161e343c98d75216a07443ed88071ad60a84134825503c20b3434a860b0dee0fd46bb84b7093d07460748d7703a2137c2708d730cc235ea0e8cd6301d235dc01f862f01123b346b9925b0aaa41b415581d098e3041c638506d80ca23344478d5f032e066c6b08d6f067248c2766cd6301d235dc064803f0112198432a8d7b1af20ab423988cd00f2357c2ba862f03ae1e2c3c9907d114a35fc6b386610caa35ec6bc84730dd21a1c8f5860a9aff06f415482008ae741b403c41cf81ca32d401f8d6301d235dc06381992722359c0e784dd09be15cc6ba8d73042a4d1c18c85551d9a01da0e7c0e5196a03a46bb8d632722359c0cc803f011203240638c971afe35cc0e78215063201dc466878b05561ed46b7813d066a0cec2aa92ce9aff358c0728cb50332022403280e91aee11a48e3878b215e223c9ba81d1855a4e3a0e7c0e5196a03a46bb8d632722359c0e781d1006a032464b8d7f08bd15ce64b84dd09be35d46b98573268d4e4604481990552233433684e1271f35bc9c6c76b1af54e2e0a28d5ea7130a841348e32889741ec3da844b06320ce409e8d5e88973f1c7e08d730c5e1944225846b1af13d0e1c185ef192e07344e983750d7a4e244b88fc123be400450485b71e854e2627b8c97066a0cec38f865b0ace4b3a9c3c3d71ad94e160088200a70701b407280dca7030c641b483c9075a35ba9bfc4690bbe35da05bc087016e00046b083a921624df61b4937b82e605a29bcc19b054a223a9bbc46b22171124885807ca6eb02241559098a6e743ec6b45237a23248da9b8c071192e437403b8d65007207140208037223235c23c7c06b09ba022c11d8d6b26b61e3c9b7d09926db06640cb8d5f1ac24dae08290d4a6d306ac0a3478f8f1e4d9e11a8d648f1f42cc3c74eb9a45e18bc32a8eb88f1f08f4114878f1ada359c6bd930d26cb1dac6b7535b85464d6a9b1c2691ad14d8601f91e4a6bf193431e884520ca36aa9aec23b1ad54d6e1148d66a1db1bdc286478fa1da1e3a9acc26905993b6e3188d710c16118c9198edb0d0d1006279840093fb02244fe4fd98f16001403b405380a63f6200ac01501a14d5e6498d7926a24d5611a8cb4a6a30ac4806c46911c53e0e6b88019896e0062368c5a120190dfe31985590fd220c41bf86950d2e35d49a8900c86ff1bac31982a30d9d09f6151806911ba1eac95682cf037206fc4468d6504ce35a4368827d2456406c34a837f1f054d466b1819726a14d4e0cf93518b42358203dcd770c5e0a8c4828da700ea0b2403d84df09c235cc6bd80731ac603ac8c88d6f19ce357c2ba8ff6920b00040068904a69f3a0c6ba53458116137403d5337834225d46af5335832a06640cb8d5f1ac204142d091e320aa0e5c031478f8f1e32d2982cd6b054e1bc426f84690f1e35e498290fd908a1e4c87e9232a60b18c4973c88d0da91e3e153846911c6359c378821d1aca00fc3c750ed854e1bc411482351ace359431e8dab216643b24b2cd63032e25946b0504981a235ca74bcda70dd21bac6bb8d6b05722312326c63d07ce139c22646478c9a191a6e3c3a30146064a6c1c3112092017409648f39b8e23ca6bfc56b0ac61c7a2b9c5710ae6414a25ec32304910f6625e83d8947b28f413682691b0528f66bf826b1d2d28965228a25022a28f292fd25f1ce139ee9738e7b095635da973c4ad094e35d296fcca3253b129c99b50c7a18e142a94cc3f50869492e156924aa51721042698013088d49f66ad849d20de1c7a7a1c1a70b3205b279ace9d1e6a0c947a15259821605a2928c0e711b140fe0a8903e9aab11a42308d54a43f14ac78b5213824e484a3c3c787060d486e1088246a4270e842da90a8a40f1afc9034da7925e369a903c5b3084e4b7a8fdc08d0122447a8f3c47308e239c2476c08d011e06244764e2f84da09ac717495f8d7a257a8e0c7170e36199248ac393122a008a802c6e51415382e04b84b49b4f3bec49b428b8ce211ac14548ed9b4e23b2126c24d1c153b2e6d28ecb02f2387276ac0cf01964a642bf857b0ba93726048808f05e6401268cd1c1219d330676a8dc8997f32fc68c8cbd04d2330268cc26b04da3462867c113219d47061dd82d70045240638b8900a33303048cc460b9aca182c6b851938122023c1e48f12a2d305dc0d850e98a9e10d284ac7472129433e864933f00454326048808f1a594256108866b0e360d0a089c091011e0d740898d2d8722)) (q (ReplayFast.packedGroup 6 0xac012801d05f24ec4086876b071f377c1f6838ea763359c9d0c2af1ade0ac49c6539985624d9e27d8d7a838f00c40a1938b0c5e071c1058d66838f4d840dc802d02860ac49b38089011635a46ba82b5038e13c46b29383196a4e06100907d26f71e2c86e5367856213840dc88dca6c306646b1530d89c2139c2728d771ae635d404988c4a5cf358c03a80eb03320c640a190930fce4e0486881391ff61e4403e90dd26c245e66b2821d1af143460cc80ed000649049bd90d0a263050c1118d791b4e45e416e910081ef0684857806726ea35a43c5907b0016004c00180f7111e0abc1528d671ad6088465a91311f82087c6b68319075a358a8bcc4f90d0e35ca1d6c791102e1e2c41381a10bd60eb41a851318c5e198445b8d72a19b088c6bc5089807e1b327edc4e10566426275cc63d089137de11d82210cd120d641a89b58446359a41ac23b196a18bc26f806b028618f46bd84fb05761b943b586951ade1f6c80380dd1ad2023c0df89b51ac11f6e157806f1abe068482f93a08f7313b4073916089a7134c2234611a2f21ee46bc8611047635ac1fd8d75011635dc26e8d6326da3ae49b347b9a2f20fec6ba83f31ae200bc27b8d6300da050c3088d7709a239ec26e846d245e4db431787b901ca44049c190071ace0a7c4fe8d688f7335dc6b586f717c518462ef913082874e6465a81431ae603640628fed004245aa101d17b1ae107867418d72835321ac2844143828642220cac4612311050e0d48d7709be050c6b38195035a069c6b78d6124820abc1928087210d06a60f086111ad61ee46bc9399196a050c6b380c5046e08b46b68d65261a06ec6b781a91abe0c841018fdb0c1700847f641e18c2235ac9cc8cb50286359c0ca87e51ff620b40f08d5f046e35b441a83211ac206949738d6e83c3050c6b381a91ade0abc0d18d61273232d43088d6b045a35940dd87e5105a1f843ed87b91af2065406280d7046e35b482d8fed063a1f8c305801f00720ea46b48df703c1184606c80c50a32333c2d781431ace0a8c3dc8d79273232d406b905b1fda436c3058dff003e008401c8d6503763f6c10087e10fb6078413382691ad2097c35d84d70d561ab46bd86110dd632127edc62f0c6a3f6c6b947b9a112069c6b081ad1ade050c6b38325219a1ee46b781431ace4e6465a82350a4e35929d4c04121014e8611c8d6ca73b49ec13253998286359c0ca81ab035a357c9c8c66d1add465613284a306d246529b0c47108d635c46b986611fc1496e06c80c50a31050e0a18d6d044a089c92d414382861ed40d68d6f0356069c6af92411335496e9d48d78a11306ac6af4143832a1e2c3e887ff028632d46b181b50bae4222870c2a121c142261148d79044235ac84488cb26c1422606c80c50dee14646bb4323854e4e720a1c1431af208749d041438286036406b90d900fa43746b8846b1aca35cc191866123d635ec2b690891abd050e10893b1196a050c10e8d7924b61e2c86c807d1ae211cc23593911aed496e0a182171ad60c640ca88270f6a4e6492d8d6e82874ec465a83191aca00fc03b878b0f6a4e640a153919fc235ca0a1d3b11aca4ecc6b582231af2087c6b68cb5007e0c640ca8d63272201dc6af879102861f5c40b81b506aa4ed62eb93aca7674ec465a803f0632065403b878b104e1ed49cc93af1add4e660d481a52732357a9d7c2a51c660ea41338269275d4ec6112822126594ebe6b4836906e938166b180f720fe38143dd85d710320d549d6c74b0b0d4eae10e8d64a75306ac0d693911abd4e8e2d68552a38b47146b9509189ce13949a78d72a11306b40ca8d6f056642241148221044a35e46b58d6d0dd60c7c84882d0a11332d46b782b3032a4e446bc8227043a35b46b290dd063e42229c8d3911ade4e8c65a939b1aca00fc87981a71ac14e9e330926ea73341fc6b05391a73235ec65a8d6f032a035c6b582a5274a0c649c853a5996a35bc152939b1aca00fc719826704d235a40e68fc71f82097c6b9862f0d5647946ba5399996a35bc9cc8d6b0dd6232c401939b215e4e8686e8d64a73332d49cc8d6f27424e8e18f939ea74335bc0ca9390a73f087c6b6539d8dd60b429cdc21704320f829ccc2b326c306b46b74fd9a3d635c21bfc88f1fb1081e0398da701ba492416182b91ad2359c6b58089037e081c1bf8e80a3f313e422f510b855a35ec1508d6b037a073a453c46b017a0a7c0388da707d6229c3178fc1042a0c8c6b480311aca0a8401f8d6b00f21e2c83d84470aaa05346af81cf232105360d4814c914f11ac1f580bd22151b566d3829f01d2440446284ef09d235cc6bd8d750c62088465a821726c23592366c2171ac91a1e26f803f08e601e43ca886b0f2622943c5885120f613ec6bd86e90c6248cc285868721de0f9c2598859114e1b3436a82ad23f10eae27e8229044608743288cb51ad6359401f93991ae611a403c878b0f2642d441387b5100e13ec6b582c50dca1a5412a8d691f820c649cd8d5f067235bc15283ab05960da41338374a73701c483f8d61034e03ac98f5399807e194427e84f91fbe4e646b8869508de01e43c590b5106609546b488e11aea39ec1f4c4dd07d2121a9ccc2c509f21b9276dcd7107ce3b6a9cbc221045235ac6498d78a23b01ac6b1819909be4e646b3831f273644743dd87b70fce) (ReplayFast.packedGroup 6 0x546af819d010e117c6b981bd063e35b411290e319691efe96091c10cca1c6408747b3a12235ea354c32526c9196e6b792491ad1117e27b803322d50d2603c800503fd0c7648288da85f31f0485981bf02130c940ff401580660d246bd8109002a38146b94015802a0d246bd82c51ace0be41608d69037e06f415d8d6b040218d46bc82c71ade43ec18e8d6d020a35841b682330fda359217cc015069235ec1628d6700d204146b082c71ade0b046b4836d037e0be406d8087037a03b401987e12166427c3df909904ae056427186950cb5042600a83491af60b146b382c11ad206fc1638d6f01b604146b08109020e06f464b862f0cae35cc41687c504010d2600a83491ad60ad415b8d691ace1aa43f0845f0c5e156222fc6a90fc200541a48d6b056e359c15a8d69037e412400a8105020e036c019900f08bd1aa60828d61002a0d246b582b91ade0ad46b4836d056e359c0df82f901b606f40768033213e1efc12b81590d2a1a5c32dc58b094635d21a4c6a91ae60d2432d8d668d530d246b386a9196a01940828d61002a0b0c6b782bd1ad20db417c8087037a139c3d588070fda0c8c8bc46a9820a358400a83491ace0b0c6b782bd1ad20db43f6821b1ac90ef631e92ad1aca4d5c029c0531aed0ea602093928693424417c81051ac2021c0de801501b600cc0a183491ae618f446d83190f650be600a80c7020a3584012802b033e35bc8c88569077900566b186a91af61f640828d61032e0ea45c08d750d5235ec00a82f91ace01a404381bd01da00cc01887a90f561f0c44689fd0dae35a434a919487530ea46b98b811aea18bc2b6934687531aa46bd83a91ade0be46b381051ac206f431e84e712b1377e34a86d697031aa46bd83a91ade0be46b381051ac206f42728b811ae618f44accd63032e25625c0c0150066115c0828107201d256604388db0632457a354c3a926c900560828d61002a065c6b1401589b60be46b38069020a358404381bd003a1eac84c9065212e13ec6bd895909e213a46b98d770c7a005406488b70d5125660828d61010e06f426d82f91ace01a427d8d7b2132425c064801d1aea13dc2768d731aee18f487786a99fda32d21d4c95909f6377c3e18959020a35841d282f91ace04240838031192e1aa431786571ae620b41d48d68905b067c0de80ed006606fc1b689fd0ab2056427187e10b1635d484f84a30d2a095a1d4c6d907511aa60198959020a35840de819f05f2359c08381091bee377c41683a500621aa41d48d6906da0eba354c069192e1a543b3871f0d522e046b44df7992e38146b98df709c635d2702c57523f1377e0198107021225640828d61033e021c0de82f91ace01a43d484db0fca0e940188c971bbe35cc2718d751bee18bc2ac8d690d560ea26fbc6e50d4f1a9c3b3871e9bbf325c32b91ac92b335ec0828d61033e0be46b38069010e06f46ef8df72132425c4ac85550ada35cc31e9341089925666fb803308b635cc40482f91ace18f40828d61010e06f40cf89589bef041c08284e709ca35cc6ba900f268d377e0a18ddf0e8a1d1c0a54ddf8c5e35ec0828d61033e0e9417c8d670212041c0de8031192e1c7c2fc83a91ad227f43ecc107020a00cc27084e71aee35cc8078fd4875309946ef825e85f3196c6b9806b020a358417c83391ade067c0838109192e0cfc38f8319010e06f46fb8d7b0fb235dc26f87ab0fce067c0de8031226a0ea46b483690d5237723ecc1051ac20be418c83391ade196c6b98df71af60094015814309de037407487d89bef01ac0cf8087037a139c3d587e7033e06f41d8477d89ce4e5c65a930508d2088c3be86311af1196e17c81070212325c19f871f028200cc32d845a98d7196c331871e879335ec273806b0876021c6fb82291ac635ac6bc81970f56201c19142f982861eca0dec29f037a0be46bd803127620f2436c821496c708840738d6b1aee1bdc5b146d59aee039c65a846b00f90f2617b831905f235ec0de93b1192e0f246b582a1054a35a46b786a906720cec1968c6b0e3e357c6b6810d1c0a35821e4c143042e08841118d65196a35e489886d51aed0be617c8d73276202f41538d6b079235d41f58221044632d46bc863126ed0f261538d6b05f206f49d8829f00620f2410a82231cb50f260de82ad1ad21ab41538d6b056635bc9d88c9706320bdc19c833b0e3e357c0868d61042e08846b28cb5007e43ca17cc1bd2762325c17c8d751d2e0f246bd4e97806600c44b886610d4e0bdc74b43c980560a7c012814305f235d427880dd054e0b746b542f9a76202e407682f906324b7c6b783390792357c3b58d7b055a0a9c6b48d6b24d635941108cb5223700fc88d8138a5bf0bdc0de93b10066325c15982ab1af635a433086a91d2f31ac8fc43c987920be623d81bd27620a7c019801d004a00ac0188143192e08544b885f923be19543318d7b12a61adc35d86bd1af20acc153825d1ade35ac17c8e97118a085c110871f1aee359465a8fc308e600fc96f84371ae106f69d8829f004a00ac0a181bd1af60ab41538d691ad60fb413c8d6504460b641108d7901ba32d436a8d770d0e46be27b8d72837b13ec9d8829f004a00ac018814301ba46bc1328d69054235ac37281bd0d9946be015829f004a4ec4019801d192e0be49d986e50cb319648d753b38066))) (q (q (ReplayFast.packedGroup 6 0xdfe008801521aa357a0e8c2051ad635b46bc82f91ac6039c65a84ef03a2359c1bf83bd8692357a1bfc32111710d2600890d483a335ac6b180c70ca208743728d650d2a4374414878b1f82209c18c8ecd25ce4ebc0e842f989de4582102c4ef01d245820dec01102861e8a0b3d0551ac105660a18071263e35a43c588511b4e037488082c51ad635ec37584e52495005665a801526ca02ec03880258cda359a00ac02502860054086c2bb222d0096008802d003600bc0498da71aea35e42718d730c9e319a00acd63196a35ac00a84db028603740128d670ed64b9c65a8015017a4e949cd8d791aca19447198fc126c500966739364802b0b141638d6719ce35ba008cc970066117c6b981591ac2042c086801109b6139c2718d7b1aea168435384a2802300440128d7b02ce081400a8d5f037a03b46b181991081009622f8d73004a359c31e8205002a357c0de936105f1004610280251ace117c6b980151abe06f41a4837f1af618f40088d6f05720afc6b58d69271e15646bb87e9108e49d43268d751fae35c21bfc205004a359c00a8d5f037a03b416382c11ade35a40d0832522190d2610280251ace05646b080151abe06f407685a11aea022c1a48d7b058e35bc0d090f6869305646b085a11aea162c10280251ace117c6b980151abe06f431e8011091635bc34b82bf1ad1081600a8d5f26c200946b3845f1ae608146b7834905720afc1638d6b1ad235ec04481bf23a10d261a4816706fe35ea1a4c0251ace08146b7845f1ae60d240128d6702b2358400a8d5f00ce06f401889fd11ba35a40dd838324563594935826720ba35aa1a4c63d2719081622f8d73002a357c0128d6700ce06f41928205077a35ec0b39099215e42cc1e48635088a35e4293834926aa35921e4c1bd004a236c6b343bd804a359c22f8d73037a18f446d837f88be35cc0128d670c7a1b1c0ac8d610066022404583791ad235d427985a109461ab46634205804a359c0ac8d6108be35cc01980db040a02240458d691aea0b042d084a31af61ab431e8cc706f108160128d67002a357c03381bd213242cc1028d7b05824dca102c45f1ae606f431e8204804b009415e8d69058a35ec04481bd002a357c03382c31ade06843d6885706fe223c3e880db01da050c6b18841034215542ea83b38bae06d21bfc1591ac2117c6b9858b0b4223246ba402582b23584086810b002a357c0de80ed0062325c1bf80251af619640b38215063242ac1d8c1a126c900961bf802508be35cc00a8d5f076232d48ea8d6286ff00940ac8d61021a042c00a8d5f037a03b40188c9706fe32d46b18199076235ec32c8167042a0c6484343b188be4e5c6b9437f88be35cc00a8d5f0aaa00940de80ed00620ec49b0837e8763117c6b9846902b235840198143011600046ba807909e6168424e87950baa129443585d70a110dfe03390870f5a444418c8847000e085431788b6804b05646b0845f1ae600546af8067037a00cc012802b028635dc2768d6301ba06640738cb506fe15542ef85d50b1616846ba808b07d61e94447911110a61e2c020803f090a1b546b88d65094a26e46bc437f82b2358422f8d73002a357c0de80ed1082244404584651aea35c42d08fd682cf05646b08033006202240458d691aea13d4355826502ce128a17cd1f3268611320acc15906fe35ec1d88d67002a357c0ce808708be35cc0de80ed004a00ac0a182bb05f203740748d7709be1aa484342f986fe4d9a0acc0151abe0ec46b38159064a0be20accd6b02b20be66b7837f271905660ac83b11ace00546af819d010e019c0de82f922961eaa17cc45f1ae600546af80250056050c26d84df01ba35dc0738cb519ce358a0acc37f1af60ec46b380151abe067422f8d73037a03b401980db058e0b046b78d69064a0db417c87c502b2138c2c58d750dbe128a1bfc45f1ae6139c1d88d67002a357c0ce808700ce06f43d59065076635ac1de80d106fe32d21d9c0151abe0ec46b383b3064235b422f8d7309ce06740de808700ce1eac832863d045636ac6b243b388be35cc27380151abe06740de80870762359c31e88da87630ecc1e480151abe0674043845f1ae606f41d88d7b0a6e0af41618d691ade1f1418f8d6d044e08946bc8cb50c62438a29bc3b11af6021c00a8d5f033a06f40a783b30792117c6b980ed0062050c10a831905ee1df4855810f1aee155429b87bf89da177c2ea43b1810e00546af819d037a019c1d983c90f561f9c01882c5042a0c643b583b11add0f2622f8d73002a357c012802b0062050c26d84e709be35ec6bb82c5222e085406e80e725ce32d21d9c14f002a357c0ce808708be35cc03381bd076635ec3df83c909ce087465a888f26f635921d9c76b002a357c3178d6f076635e43288d7b0f82019c22f8d7309ce06740de80870f5622343e28d690fb20da46ef89d28fb300546af8087033a06f4033882e8f8b00546af8087033a06f403387ab0fce44d23e0c0151abe0c7c1138d6c876735bc0a7845f1ae600546af80250056050c33887bf058a0ecc26d84df01ba35dc36a80e901ce1e2c6b587b520fe0c649d243b3802a117c0a786710f7e0b143178d5f033a021c6b98067037a009401581430f561eb444787e7108e1e2c3e084fb01ba1b54233844907d635d489a83b31ad20da435589d28f83) (ReplayFast.packedGroup 6 0x4c141d58d7a837b0a849ac40d58caa48ba013cd6b004e01cc0e581bd1af2050c11782231aca359c06a878b20fa35fc6d58d691af613e480340d580a6437465a4027837a35e44da81bd004e070c6bd82b11ae6139c06a81cb00a632d43bb937f0a31009e6b981cb1aee009c6ba8053196a43bc423879508d201f2013cd7701aa050c04991011ace35cc0e581bd1af2014c65a82131af60aec06e8027052e35a4355826507761f6c6b7429789be014c65a846922dd084e158821281ab35cc0e581bd01a9084e029900d1969035606d80d5019e35e40298cb5028608bc1118d651ace00fc27d8d7b1b5641f43c58203222e35da101c46900f1072e317814305aa072c6b984f70405072e0de81cb1ace0b541098d77106a35e2101c07304060372109c62f0286070c6bd863d1ae613ac4628203805e11620e5d0cd037b014c65a81431b4e06f431781cb1ace01c419482171aca48bc6b986311af604341aa41cb837a369c0a186330c6a35ec6b981c785760a5a0dec1bd1242014c65a81bd00e635cc23580711ace01bc3388901038e0c643a3834704563594799803f0ae5071e0de80711ace01bc6af81c71ada0c8447b41c7837a0f5c0298cb500e2359c0378d5f081635ba0dec2b51af6369c3388053196a050c16c81c71ace19a4158833f01ba0ae46b781cb037a357c0d0832521220c720e5c053196a11c410141c785b20ad46bd8da7028644040e38d73042e0dfc6b241c789b60adc6d380110286231422884551aee0ea401c81cb0426071a1d4c053196a0adc6d38143118a35dc23986e900f21e4c3ca88a510d61a249da850c85b3369c0298cb505b2359c19482171aca0dfc9178d7286ff014c65a803f23ca35d427483558d0e35da16cc2b51af6014c65a814305620cfc8038d690ab241f43c583551ae6139c16c435580a632d49ca8053196a0ea403c433f8562014c65a84db235e0b662358776856b369c0a182bb1fe10516153909880d3051c6af405380a635ac1108d67028a35e46d38143056a4e0c9cc81451af2369c0a180531ad60ad49c19367028a35e46d3814300a635ac15a938309b608846b38069045a35946b186331b5642cc9b78d791ace18cc363808b06f235d42788668856b014c6b582211ace05146bc8d63053e0aec15c82b51af635bc6b48633033642444fe40538c22014a10dc31903670c949c5406d85b205a2029c21b1aee039c0a28d791b4e358c0368011028635cc19f835500a635ec27780dd058a0b041638d671ad235bc04481bf0ab2066c74087e52166138c3eb88031aea06cc47281731aca26641188d610fc635b2029cd73043635dc0a28d790dd6014c82d8eda80a7086c0294355843635dc6b981451af2416c6b8846307ce0d546bd8323107a48ca1aac5d701ce0cca19fc0e7028a35e46d3806d028618d43188d671af60b1485d433389de146210dc6111ae60ccc6b382250692357c6b6821b1aca05146bc8da700da324c88e8d7b1ade2d8c8c84333877a0a8c0a28d791ac606641998d7309be119c6fc43339ac606641518069028a35e437b8333067e45743d5433f89ba4d3a199c08b269d05166b181451abe019c0cc87b91aee08ec1148235047a35ac6b38d651ada4d6c190893b0fca42cc8328ffb0fae200c09c81b505a2002c27f87aa828b19c41998555028a35dc11a81c31aca35ec2b6905b1ae608a46b8935f1acd0ce69b68d62828b0ccc6b180110286325c0a2819b032e35bc6b085750aee35cc3c78d7509e64cd42d0849d20aa0e0450b43338022050c0a34145a6ba0514198c1bd1ae505166b1878f1aea00440a28d7100da015474684df00d6050c64b8235028e35942b78565269a49ec6b4414589be4d6c008814308c20f9c11a8147028a35942aa8319088e2114832893b1bae359a195c4df08c2453a068cd731ace0cac6b281bb09f635ec06890b310064542195d35726cd0ca60a180b722010b661b48ed0839f3b3418c8d6b0022050c0e78d6f06560b64196833106660ca46af937121a24a02196cd6b039e0f82195cd6f1ad2023c6b08f1306da23f20e7cecd00220ce4196833b066a073c6af832b26e20844491432b8632050c3c583b50f6a434409c42f9874a0f8216ccecd063200441b482f31da220ac3f390af21264dc419f8d5e839f35b4766831900220ce419d83351abe424c403881906aa073c6b488ed26e21e2c3c887b50fae41fc0d784091ac1073e9a590e10cf245e205bc2171aca004405b8fc11ad2073c8cf8d5e816f43340748d771ac63b3418c82171aca0194008814308e601f43c590af104e0b646af83391ade02dc7ed91311af50b660748d7708e6085c6b2807d0f161ed46b1821f1ada0c6401f81cf20fe35a46b083ad039a35bc16c922a80f713f415180650c5e4d144828d75111e01ec2708d790c9e35ea102c5f30c55074601f82a711c601e46b3878b00e242d40a182a704aa238c6b4931f1acd070e6bc82051ad6074417c82271ace08cc0738cb51aca00fc15180c71ac613bc0088143192e1d541bf83ef1ae60f240e1862f00f21b94349878b0d2a17cc85a832b04aa357c6b488cd089b23840458d7487df193c7ef83ef0dca1a4c1ff86b90c55070e3aa82a30022050c64b83c90c5e111437286930be60cac6af88cd21ba002c0e1432b828e05142b2856f06550f260dd82a32701)) (q (ReplayFast.packedGroup 6 0x21c6b48d751ac207341c19271245641542cd8dc680030d246af80191ad600043c887930fae201c6b182d103324482000c053196a01dc19c8001003235ac1a48d5f000e03240298cb500ca223c84c90810dfe1e2c85980050aaa01f410084452389006600583491abe014c65a8d630332417c9c3400b80a632d41a48d5f1ade068401280190692357c6b781a100a632d4032800b111e1e2c0068d71004e00e401f8d6500d3071400380c7018603040298cb50022085431780371d1a0fcc6ba821d1ae6234c6bc40278692357c6b781a100a632d4032800b210100360298cb5008201a2005cd6f0692357c000800b001a009c6b280690f161ed483e81091ace08644cd8d6c80d3014c03b8cb4804f35bc6b18053196a021c6b080010692357c0d08011028617ac86e81730f1605a44138369075d00661a48d5f1ade068400380c300a632d40088319004e359c00c80890116002c6b48d75039a01a46b8903d22363592034c0190016000418c83491abe06840038053196a01a46b580e91aee11bc940807880d300640438d6100160c641a48d5f0342014c65a80110286358c09c90cb0f7605cc3f3806c80330c641a48d5f0342014c65a8065111e42643e887b700320d246af81a1000e014c65a80650022050c6bb80e91ac635ac83f88431ac24df40d7401980a6001c27e80eb0032001a013c3491abe35bc0d080530cda32d200cc053196a084405b4007800e35cc27b80071ae6009c00c8d6701a201a46af81a11ade01bc0a1819d1ac2023c03991911af6081c6bc807b1aee1bc49248d69054603543c5879320fa201c99093591ada08cc6b240d581aa01ec6bb80071ae6014c65a930b1fb10356003906c81a301ec6bb806f000e35cc03980270032359c1518053196a00440a180d11ad203546b8804108de4c2c875878b0116003483e8d7503fe13c418c9249036635ba06ac0071ae60fcc0688d69012201ec6bb80071ae601cc013814301aa116492480dd08ae35bc160813e81ab01ec6bb806f000e35cc01380191ace13e42788d7b1aea1bc4045815308b618bc06a827d1add054e01380191ace0a8c0298cb500ca01bc0038d7309e235d404587ad106201ec6bb84f91af61bc4167826701b603446b48c970da61a542b1856b1cbd034603d8d7700de001c6b980270032359c1518053196a019404489fd24f24264317888d215e4c2c6b883f3243a46b46ba8d7b0d2e1bc4369407b80de001c6b98073004e00646b382a300a632d4032814309d601ec0e18da701ba0b046b4808901a242644fe90af0c5e43647f08d7081a301ec0038d7300e613ac0a181c31b4e03741638d6f033e4cdc6b0407b800e35cc0298cb502a618bc7f08d71008201ec8a0885480f7001c6b984eb02a618bc22c83e500f635d46bd814300e6056406892491ad21a5c0379105090d054e03d8d751af6001c6b984eb028601cc0ac80d1249235a434b80191ace06fc0378027054600442ac87e1213e214c12b83690a2e1294244858b02a6059a0acc07b1aea022c0038d7309d601bc03980270032359c151814302b227f406a865a82b3009c00c8d67054601ec6ba808b00a632d4032806f000e35cc3178fe1275235c206ac06f004e00646b382a30022050c10d88da81a335bc0cd8d6280f7001c0f0406fa12235ec0348d5f000e35cc029917b0ace35c403780151aed01be0298cb5008202ec0038d73004e00646b384dd08de01e46ba878b00f64d1a034c331000f001c68b8d76800f10ec01380191ace0a8c0298cb502864d44068846909be35ec3bb862f000e35a404882c101ba01bc6af83b1089a01a2003c0191ace014c65a93511af6001c9b2406980ca223c3c5807c800f00646b381bf0112137c0298cb508d2009c15180650022050c00390990f4e42cc2aa81ff064a01a2003c4df00a632d423480270032359c1518011028606846af80d503fe1fa483e878b00f2001c0a38555237903560d08d5f0632259200cc0270592014c65a80d5058a35ec00c8d7702b24c146b94159803235dc06a82bd1ad20a7c06d802700a632d40ac93231ae2010423781ca82b3035401380191aee0af46b4829f00a632d46bc8473037a083c6b2921d02b106f601f8269227601e200cc0d5057a35a41628d7b004e014c65a81d11af21bac1098d65214e06f434a8697100635d4857801921b235c2109c02701aa07446bc815900a632d41628d7b041e48746b9832308d6201c87e4159838a014c65a80d5057a35a41628d7b01b6033403880111aea1a5c0ac90d91ae2018401b83f307f235cc35b846b0c62083c60d41d181aa0af46b482c51af6009c0e88d730caa48741098d7483a3035415e8d6901120b0c6b782c51af60a7c0138053196a019427381d1052e35d400c83f5096e3f5c34a931908664d4c03087ab1aca1fc412a429781aa0af46b482c51af6009c109c2c90d2e087441441d181aa0af46b4829f004e014c65a8d71008211940e5c053196a087403c8d650f2609a489c40d580e2050c06a8d77211a35d40e881cb1ae5074606a8d7700e2050c27580dd005e369c6bc86552369072e06a8d7700e2050c276931f01ba35a46d381c31af61a5c6d381c31af635e4276802700a632d428c937f03a24eaa06ac071004e050c06a8d791b4e037427b8d7319264d9a06ac0d51ae6009c1648053196a) (q (ReplayFast.packedGroup 6 0x21c4821477d91ae43123bbc6d923bd180662c80370c02269a39cc01b1b791ca604682928e13148c14946ff805604aa087c141021d163e2c78af48dd70b2c40281b48dab2ad451d811514c905a692c902702d11b4e0778cae8d9f088c4e982928d9b0c9c2a942ab855e0aac7a946a9a5360c1a353c7170e221c749ce414d820e053234cc32d0b451a2687c902a888f065c8b443c98bf2111a00bc3c9002d1a1e2338d548cf31c9490f4675872a37ea336c4e1221d19961ce89c280931814024461181ae1842330c4e31a010fa625383e88cbf03a419942078b5e081a0cac4df032906f63a281bc8cb716cc4ec465986ba39fa32ac5f91c7d193601d80788c7f05d498d41a38d72466a0b8c1a302e118e634892188c6b038c755463387964bc2318c2f718fd185639c89dc8c230f0c95d45eb8722422a2cdc3f307fa154a2bbcff70882135209ec5a1027915ce02e9046833b06746cf456f84d6368a2b2c05b07ea12fc219456387aa1d922abd2a91f3511de2f2867508ed005e00b86c31435151638e859f12b914de1c892fe8a4f0e741d4447788ee405a27fcf2f0eaa3c7227cc47713bd13c610682110dc912be08892dc89173fdc8914489842233fa242c6c313d911de948887288e3029c5aa445f8d820e6c16b8d4088ab04542a2444d8c1e264c204444b8b9a173c06e44478db2477c35b86bd06e910ee02f90e886470c8c51e8d80885341bc8df440d86ce4282205c05f0a9e4054098440985c60c1a1fcc69123b10fbe11f82c3858608521f6c4810e521a620b3c3c102cd0f2635d8a1a840b1ae410243bd872239e21d8c2e711850ebe023841b1076026a1d6c1dd11262034772860e875738f47878dbb1d3a3d3c7a884a9118d0ea616e83e2871b137c8ea437f833206c21aac56910110d262f287310e110cfe171838c86730e645d643358cea2522198c73110f222742ab415989e60562196c1a702d10ca66a984a91aa10c961d08c3e8647025451e8e9504de3ab218ec09504d6372a18cd1bf08ad0b6600f803102590b46091811d08850b3634791d8857b28d4557811514bd080e10184df24450ade0c7805703190ad6128917c8207040c675429b8d3646941b842978d7a33ea13ec36525f5095e07f816a84ab015c057421ba37e116a100c6b5053613d4632400b80161e1410086830cfa3212100c78504023232109c6bb2565081e38592bc840318143c2840c83ff00d412e826305820df20f0c04702ee493c0ab41d18b2a18a20e7c6bd04b60e5414d41cd86ba0d120e5c6290c5a1c6c3b08314838b105c30641c3885211da0dfc3a3031906f62fd84530cc906ce7c98f7706da3be20d0c6c305260a743b18395195213520b3c39905d646ac1ac90bf07b505661fa84a282a700cc010812a802b00546ed8dbb04d2374a0a1c76107b504fe1c883dc827b069c96a4109834e415207bc22307c103561ce83dc81a317e42f98692818712042578e00817b03a47f240bb85c6077474d8251117605e418340b98e4e4bd205bc6c10c5501ee341861480df1af412d86b480db12548ce406981c602b2029c71b0e260d0a013c6c103de4caa012c17b1c7500661ce83de802b00547ba826d1e810056137826b1e7500460d28188801b0e64993400b8c72268c31f8c24800f016c746400589221aec8ef4003897e49fa000c3491abe00040028d670016000c6b782a5063e4e7c6b54003800e0b740058319000a359c0298cb5000202f40038d6b01d60a9c15080031af635a46b981c31f82229c338862f0cbe35d48c58edd1f05002e0028d670692357c0298cb50002001c0088143001a35ac07582a705420a940018d7b1ad235bc6b981c3039a11ac03e800b0f1645146b0400d800a359c00083491abe001c0068d6922161b32006c00d1ade00146b383491abe014c65a80070022050c0e6800b1ac24224879400d800e03a46bb80051ace0d246af8053196a000405e80b9056642246bd80770f1603dc95a400b870649c491590550b56371a002d3a10001000e00082a51ade0a846b482a71af60a8c6b380bd0172001c06480c100a632d40088c970cc23f1c19a833b259e15549b8844b0f15000600080530032001c07580051aea358c0058d730692357c65a80151ace000c3c587b520fa3fdc90e85550c5e4e1445f40058692357c02984e50009000e6b180151ace0d246af8053196a006400380eb0002002c6b98077001a000c6b88fe1088218bc2aa93071ff622fa00ac0150002002c6b980251aca07144b887b2804b014c65a80191ad6437401293891ad100963c988070f16214400c8d6b002a00040058d731f823f1c31786551af635e437582cd04ce0fb434a86ce8033000405d83491abe001c0638053196a050c074930d1aee35ec00c8d670ed64e4200ac00101760d246af8053196a0c6400a90711acd005618c800b1ae602ec1a48d5f000e014c65a80151aca00646bb80e91ac6437488d9093039e1e2c92088070f6a04f42aa91091af200949d38d7a804b001c00c8d7701d235ac0058d730dd6232c7a18d6e8033002c6b984e11af619849174015842e08646b18053065a32d2005c3491abe014c26f84e71aee001600a8d7a80030d246af9361001600046b380050692357c0298cb500ca420401c8003008200fc8438d711aca0c640344005800e00440a180890116) (ReplayFast.packedGroup 6 0xe946c585d1171a09f45f382e7104a14941a4427d8d661abc125871b22e209f45ad4365855e2a4c20b882b180e307429085e5087a21cc4368897253e19c48d891d906ca2e4c5a88b6090570abc54984171056270c601490b97ee15f4474c77317fd20ae15789a915251f7616b83e28d4b105c5dd86a5178911f6038876306ce11f2157c2ad0eb61d7c157873f0bf21b643bb871f0eda1ac47f191c11b16331c113822310550abe4dc82ad17ea1a4c005842f1336105c77e89b5055e2f14612815116021dc42d88c0e8c77268c20b8efd055f11fc0a887730ede30442d88b02855b0ab423d82af0e421cdc279849d08061c7c16f8c950c762f645da8be317ae2f745ef85210ce6179414b8b1b089a1a845058b8b1dea1632226c76514260e745ac8af903ba0454226463b89e612742018021006a1cdc39080930c762fa45db82970fba1a84505927d06c61b5a3eecb1d17da1d941ce8a1315f602d45ad81f90ea7025c0a8890a8c7711ec31d8c01180e300c61d87fd113221842598095052e2c7c04b90f115f918ee23d863b0d5b105c290843d0f1221b231dc4f3093a100c01080330e6e1c8414b81330d4223a4505927c82672c8c3b28a13073a2bfc3a98133016a210a157c9b9055a3f8c157863b0bf23f8c36c8cc71cb6089c04986b109e61b5a31dc5f90db2331c72d8223044e20ac1ba436fa54a2172157c2ad1fc626d45fa82af0d26002c21785210c762f146128c1d182e1f7439585e51dfa3df41b78eb28c7714841578693001610bc4cd84171dfa3ea47be86ad06de054431d89d38ede307a31dccad0bca3acc4ec863b0eca1a847d946ad882e1a965e0863da5d21ff2157c6ab0d5a1a945fa8693001610bc29082af184a307460b87dd08ee17943958cad17f63acc16f8d0e855f1a4c005842f1336105c6568efd1f523ecc15783751ed218f45e0815113b21d92157c417195a4002156c2af055a2a241b6c951052e0db46008be9180e300c61d89c38ffa22643b9887517fe15f480b8bf686db25441b68a8b13531cdc20b89a9183a10f443988971b9e4a7a4d4c43d10e6225c3fe8a9493274ba494f436d93522c8c60b836d0ee6302c1b3878491d3305c4d483630ee6302c3c2c5c50daf01c43b0847d87524bba1b6cbed177e1c843b28a13073a2d7c3a98aff012e054490587850f950ab615789b912a210bc4da800b0d26266c5fa86950a42105c7be8efd1f5a11f423f836d06de3e843b586b71f66178c2ff82ad1d6634fc7d4863b0dae362223fc417178e2f043b88477177a170c5dc42af93260abc3908737110249ec36f829704b90abe4dc8993138626d407d8693001610bc157899b02e611fc5db8b1d02a2025c77e8f051b42129c4748f0688ff148420b8fa11dfa05444ea836a81f71cfc07d42af885e002c349899b17ea0dd434a8521082e3e8477e8fad1ed211f423f82af06d627644e986a30eda3ecc3a0922d1f5218f475c86d79dde1b5a1b5cbc5184a30741b5872b1d6927663b7839d160527563b78bc693a732b43b249c393720e6c35e842f17661c3435786d90dba002c3498cb1195a12ac2538c991966038c28b4993857e264c3ac86bd0ed2365a4dccbe50ede2f8a4dacc0713471dbc604499b98321dbc60b4993857e264c3b581d493274004386876b0d5d01be12d8f7300dd262621689e10aa525c605a896700b208124b2c1dd137d256652a81dd1525252617d82ed025524ce038912a92571b644c4492580e22752491c6df0ed9248635f8fe8923701c40918c68922331c40a3490d8bf21af435b83751a190ca61948cc4920f11947b346418bd21902482d229032524061f3841a91ff1aec2d78a1291ef0e741f148ed8e4a16b43b240719dd627a4499857d121a15fc47f892b120e147c4768ba900e2246c971892491db47341a6857f120e46c433888ff124213e4348891a89f310542f284f891cb025c13b48e38b4e483a46ec6c11d09236e1d180ab0d860a72469c8730ce6179494848cd824e0e846fe88c98e3a0c4a039c111208501c60398071118f17e436c8cc68ffb1794339860c8177224444d881b0ffa205405d43858e3e0e146cb48c58e7e034436c91770cdd22e63b88c0e916f104477b48a78a4a40fa343c6871aba4c4c7db477b8d5e1ad41608d968d0f1dec3438d58914b1dbc5e8488d8d7e109c2d9923c90f31c8c8348a0090a3018c2db876109b10936428824c90af215c0bc81771c51215e00081751b6121568108c8b1a063242428cecb02f605d46c840bf89c202fa423cde502f63c7a422c7fd04e1210e04b8000908309a46d946a98d7e4b0a22ac455022a1aa2269cdef1f6a12ac7d3400fa516003c269483d8b3a13cc6ad483b8ee231d241ac897195520c67e18552905f1dbc5e4482d87360f7a415c39b07c520a603784f523b9209e20892c89033111466048058bbe144a401c39504b6447a3f8c4f526291c0e04887028c63435431883548fdb3ce46dc826b1e7d1fa6869874e8fcf1c948ad438787760e441c346979f663df434b8fac87573cd41d547e59472045453147e19c5e00021cfc39f03d60c5a3edc0890542426228cc0e90a311f661dd801886b30f041ac83dc8f8b1c5c38d86668f83135408d84ce8f77405c98b84748f6719dc2f28a228f5b101c67847ab863219ba3d3d29b20851e3e0d3816c8f0b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x285e1648a1694370bb41b092fa942f0e9400c4a018a422d74862417d82fa00240bf458f82a214942c749fd85ae4cf4677439f86c20e7a30ac61523bd0e3e17981ab034e0e3c1a546138bce207c41088950ff222b430988bb09561a7a366cfc502d6095c36649e98b92161a4f0c72526211136240852502a2314c2c941c18752264a039ca99089a070403947ad8f5a230a4efcdf30ed9277635d87e693b314ac4bf491192220d021bec6d906fa115c72d49d580b648a24e9c7030ed9270e0ae88c49377174406e455b81d62302194c3290ab6129c2568cc893730a847a949b58782008c46049af8b8e41524d4c39d087126967bd8018934741548784855878621523d5c48d0a311e7e3cf84328cff1b647e74241848a090402a918e8cd719ac82c8561a0de0c6228ec7190e3a1eaa146c081051a090a039c073081a147218ac67f14550b6616c83148a3b16ec28e8560933b432448bc2dd122d1bbe3b78c0e8d3b1bbc0b582fb0d39266e1b090a090630384059407180e220c2381c0710e05264e03892ee90f301c443c460180e218022b9c0710ae5112e038844a83a301c40e8410380e2040a221c071088525fe0388b6685a301c4168400780e2001a4acc071246d249e038903c821b01c408642d380e20b4a247c071091d16560388594922f01c4889490d80e23852485c071166523a603891c8918b01c498148c180e24bb245cc0711d1907a603881e8876f01c41db48b380e2316a287c0710a1d21b60388c5890ab01c44dd484580e2245a415c071220d10ae038842a8f4f01c4493475b80e2401a3a9c07124911d3603891908e1f01c488b40dd80e2037201bc071006d1ab60388fc28d4b22a444f467f822a295231ec5ff135d18ee20b8a8881731b0c05c46159fee19ba1e6c5e50e620f32304c251053501ce0398a910ee62a622b0cea9184914763b788b886e33bb491d40738b7e01ca1a4c81506910db61328ddd057e1db20b3c5f925c101ce5458a9900e62a3a099c6bb1d0d01ce099851d14f201cc0b3844d06da290452a8a2b12b204543d3840886db148406a83c106d9059e1b38d7c80e704cc6be851d14f22a4c1b183990e6e059c1ee83a50e4201cc58f8b8f05ce0dc460286bb1f9623a21b8c5e704a20a6c3648c95180501ce1b183990e6e059c1ee83a500e6113429085af0afa45d453382e7151a28ac54b873502a2179c459881f15e901ce290836307321cdc0b3802307ba0e942db91750c12160c30a82e70ee62c84606825106e2207c2b0887100e518563b98b908c130d8c1cc83dd06db0db4533456180e20e641ee83c5142248fc82885d125d914766be81330e421b0c1cd8fcb089911f61e083dc889b1dcc548436586ca387a21cc3c116610fb61b083990fb90db603883c3078a0e942e2858f029e47ba1b5c74f0fd22344304921086cb211444d435987320d62156c481087104ce0998a8884fb01c41ee83c526060f8a099c13304fa2a4c1568be9180e30ec602877317fe32546038c030afa19cc5fb851f1e050ab6549813304fa0dac1b285e706da26745f9877317d60ab457d815107da14942be8be687db0fb47e486c7111622045058825074a2bd45c6436d89021ab21b2ca93026609f45f88be1192a0db2156c0710b8a1cdc390839d187e1b144e6836505590db6610863d18350dae64a836a84fb26e45fa813304fa266c20b836d180e308461285210bce381c3a68c551182075c16f82e320162d821b6c9a300e204cc217899b082e0db46d388550cfe12043b98c110b8a128437986f50dce3eac7c38faf199e04321b6c41706da12044e784390dda26921b6c76f18450d960d389ba855b01c42e285b120022dfc15b8e3725da48a41ef427d97862efc5dd8bc5178e148433f92cc826704cc13e8721055a0db423e8be317ae2f745ef86730bca469c28e8365089a0a5c58d451d97c6023c3aa87730f0a2f6a23eca8b026609f41568a93082e11f46038c030ffa226443a8d1b121511f654984170266053c910436d826609f4156836b17690ab639b87210bf217bc0d3923f0e3d09f6099827d0db217e439f876d035a17bc7bd923f00661c7c99887590d5d09f64dc8bf50016266c13e8417180e264c60e427d93a6105c3fe92e9134504ce13e870f0e2a1c6438e82ad107a04cc36c8777079203ec4a8890d0d7a406c8df932509ee1852099ca8904fa1c64156883d02661d7c35a80910d5e1b7423e4133855a0dac13e883d0e1e0db40998be917da0a5c2b08b1d0dbe1a8c934825d0eca284c00f839d16b602d43a98afa82670ab413e851d0266105c31d89a9180625fc3fe463b82660ab44d48c06826709f4156883d06da1c3c14b81330ac3220480d856108ff00c496841338dbe1a8c12e801f006204ca1b5cbbf0d4a2eda156c27d0e3a1c6438a870f055a1b64157883d079219bc8df857111890abe72d86551fc60f22156c9b917ea09f400586930e32147421782ad0ebe266c20b8efd107a18ec357836b0ed63e82156c27d00161a4c156851d085e266c20b8efd055e309460e836b0e5617947d08eb307820b9c5c942af93a63bf43fe876f1132302443a81510a862764581811103190ab65df847f176d09f61578c95055a09f41b2cbe30ee6176c5ed427d855e0ab41b28bed17de26745db8be90e6e1d6c3af847d0dba4b5c27986b31416) (ReplayFast.packedGroup 6 0x1de2304c3631d1646c41cf8639192a18245f6851f25c62fa45258ad90d4a2a02304c60917d91a9635282b48c130d8c8d88e8b140a0e645358a7b07ba0b9c1d28363192a0e7c5578a450bd21b2430449d1882a34c44e84bed97da2fbe31c807297db2acc56083632362281474583990a3e19c45428a7505ce1cd477f8adb0d162e0457092a315452fae2768bc697b7140461c4bc78a320f8a569d29308c2350a55fc311062601747f54ab185761b9250dc6211722093a358c6b115c91e1691784048d631ac43c247bb978e0c5a3c2c77315a51b3e69887fc873f0e6416b839f143607ac367918c8d632b942bf8ab10c721e1464a857d0d6201cc34087bb157d1e162bf8a05122a0d8c1cc87270f0a3f2a3ddc4f915bd1ac66418c3318c23054358867b0a06103c3dd4a0586c60e648d5800d05d61cf45ed91d901fa31022caca051a29079e2ca886d134d01c67499207084e16cc35f8f371a0a016403881e7015a032407184a30a352fa656d864115b10b16162876c8abf1914190855e97cf109c4714be183860c4a5efc52d191d2f763608b6c83d32334909842503d12dfe092811f0b29056e01381ef0d82056a101c3e704052c7e8118d0e8fcb1f9455949b58ba626ea358cc83088a30520adc295053a3f0499e41498292056c0a543c793ee481c58f8e9283871c740e14165805605921c7c3c7071d040e1c981028cb70eec4da442b87362dfa211c337085501be1ca806e82c300cc0b043378bea108a0a6c337029914be297865a840308043584bdb85d6360a319c0d70c650c36022830c840711a4101431d85920c725ecc6bd20cd23a687c88e88c831cc432041e983d229a25ebcf991f3a11847cf4bc780be4632508d33b02920bc45084bc18d1a494a354c68d0d51189e35f86268a3b1c5428e46cf80ae0144367823e893f1d1438d8bc111650d1e1a385a3093d10de02f843693b310542088a9c8dc31b844c9435b93b20bac3a3835b04220f041a149d9922a0e643b78b8f13b12f0e28f82e725950e861d08c569783114c337484594ce211418b41c385de299c0e188b295eb1cfc49283610e4e402c508871f03e22bd2492c36107321c74298852f12492efe16b8248977b472c460c5d111812eee1dd89de977316c48d480ff21e12ede1cb8192975b0f2c97c46e38e7e1b8a5d1c62d050f0a1c9134b8f86c207062e281c08dc71b8c3334a8d8ede2a325bac6c3161b16cc800482b8ee22dda12cc2e1171105961ca8033003a23a4415825902ca037225ec4bd048d271639789c48e5b1cac3964a95835a0f7248dca6903e2078c48d4a69874246ec18b81231165246e1d0891b11660c4a4f7c9ef14d10b6617782d88ef30b9c304472d8e5a1cbc5d14685a47212ca33ec5ad200119ae5868294889b04546e041cb889a072c3a58778889b19f43428ae1039734bc0e580270831090636187e68417090492941cb971e072c5db8a950e4a2e3c5da81cb975a2e3c54a85ad0e4a11341ce92e503962a543928b8f0b5a2eb4226839d25ca17c40298da70ce21cfc2e285790eca19ac36b820b0432494c21684250d5a2dd401b444d952a10640e58a950d0a2e3c5d6805314c629d451c8a4f15460b845728a8504a215e4560844d0b7e2b2a5dbc5c5077617ac3ec815d13392ed61c8873f077617ac2df876d0d3b069c34e4bad8ce22a5420c8ba98be22d6a0e5cda70396258c82b8b91884a0bbc5334b8f8d0a27663b88ad493631c944ec428b851626c46a7846d1aad2e366368d4708d63e6a5c5c0e31a952e0639186bf1f9504b602f812c8d5307cc3544a958ede1d2c3b88a948b771d2c2dd4a179022202c3fc881b04e2285c8b84a958b762b52341c12f000116962d2869888331a143418ada8283031c107841880a7369c3388a950e461d0c0a080530be61ae40d19277085a21b438f8f210d59014e1e080530e8619c44ef876d018e083415d835d0831014e54a872300a51de63bc8a9896cf171406e442388463b4a0a0c14116c71d2c2c24b5fa632449436e849c96bb30f4096482d918a20b2316c05900ba064a179c5f11dce0fcc82c4141952a369c33882f316ba0504216842510da269c30d862c96bb170c5acc74b0b1118b61ae8a8f0782472c278824082832d6454a86710c5a189438d85f51b4e2c843a1814107824b4a5adc4271da52d663b08438839707cc0e54b338a622c82598c5b120392c8e16b88f687ef2d94530848116e50bce3a487231b4e19c42f986b911de068c58d8e451e422c84493895907ee0bcc3bd4b2183ea079401b41cb9b4e19c431481cb163f17d42fb8a66963b0f4c3b24b1b8e4617cc6284b0d9a960a62581ca331542025c5254aff8b4a1d9257ec01d0161168e279834683ab075435943478a5a169c34c80ff0b450cbe197834695f71c94296871e95f301442a9432f85d60cbc0a380fd0625299e0948a668cd319a433384f725f92bd60908442952f06b406e4a9594f218c6341807280a70d741088747078212240298630951f13ec5054a8d8ee22c3253cc76f15b5299e090803694830d74511c2dd07c104fe1da813e891f13ec247483b8ede20ea3c3c51f022a1e1a168c3952411040e1b08fcd05da402c0f181f114361c9c0818a4112fe0b442fc8121144529060818f16947b14cc4bf4a2385da0e44805836103e2404c7e680ff0259)) (q (ReplayFast.packedGroup 6 0xe6418b81f1122a0c4c45983c9043a06f42d1c76b07b90f261cc8313064b0c941ee4311801a0d8418882ef061608fc33783c907da198a1e4c71b0252245445984530a9e07dc17680c901b20f242d191828cdf0b0c1f0466386220bb41b0830b047e04a4124891511661c6c00685130d1a114c039854f03ee0dd42a785c909421a541548cd504e61fac7a38bf708ca3d2a188c121025224541b0800d07320c4482b89b103c61416349868688871d14221866e8a031eec6f7449f8a9e4c0224ccf2f08d23cb2228ce6d1ce2119473a442188de11a47c2439fa44a338a1b1ce7b24be39ba0efccbf06c611bc2348f851ef2077c7a24363997e335413981df0fd90d4e0a88a868677133c90e828a865f00cc21a43258ed6127a006c00d065e0cec1cc8363073e160c210836301aa23d42db8a691ff246ec38e871b064a0d4c87884cd098632543c2439fa42629b4466433b801a0cbc1b1833b073e23dc2d88399062e2e8c8d4439f801a048c197833b06c60e7c210d1b1045e23da1cfc36301aa23dc7fc91bb064a48a471b8353834a16fc91f433b801a0cbc2c185b507320d8c0938a13119a2e3448286b0865f00341cc872706c2161c47a85b111ee161409388cd03262e345988a6d24510ac6909812714d505066128be50a0a3042006c3610019034654c8a890a0a2a42006c39f073200341d48abc801b0e7c1cc8141065e0504210839f03e6078c06889150e72003447f86bb119103460688399073e05040f183530562091c5c684210d4a0fcc19d8e5b0d0d0cee01983990e4e0bac19d895886a72e3404983f50d490ac64cd839f0842050415889150732078c5c686a50bfe49ac35a86b70dba1b5a158c141073e153c006414181a20d4c210839f0732068c0a091ab049e0c5c1248245122a1c74177807302520b5416e86a5042a11447fb84990926145c145414181a20e640f182b102820d64343433b86760f6a0a0c0d10562091c0f181f108420d4c1cf83992436050448a89250d4a11447fb8e5a88a317e4393840518d6198c9d382ed1b2e1ada158c42105620e641cf81e303e2024c352849901a2068c7fb849305ba145c1df42b185ba0b540f181f101a20d4c210839f07320d6448a89250d4a17fc20284510562266c83b44518bfe10141cc8451152a03721a9c1eb177d0346210839f01a20d4c1cc85870a9e23fc4b1873903810d4e068839f073212e4197c54f062d0aa62808ad50a062a7a068c421073e0aa4068832f040a1a4c1cc824f05de0c5c09491ab122a1a9438b871d1ff2153450986bd06a608fc83b8c0d080a1a84337435384460f8a197c2a903e60cbc1cc8915171e161a154c421073e0e6417f874b192a18e474c84b92356093c7fc83171422245438e871b05de04a42a6857f0a261a94607829722ca088c914907705620aa403942b19fee301a154c4050aae205c48386a105620c845fb82a906a624ea25cc22f0d61108621084b907da46ac1c9839903812b4e6028d2294cf0c8440bcb6b17d22d7225cc39f09720fb421080610b5a0e642a7800d06260e4c4598a6d1426109436243938726008a25cc39907da10841cf85ad102e04a425c835914ce07cc0f18af50d0e284c5a68ad295eb0e641cf84210b5a205c1ac891506162bd25a6cff7077d299e1ac839908420fb439383e307ba0ae40f98915078a2d322a8cae90d022b7225cc39f084215fc1cc84b9122a070225cc1f3065f1a4c10e832e88430e641cf8a67049e0bbc18b812907da46ac7fc80230d4a12e45c885510842311a25cc399073e299c12782ef062e04a41f691ab1ff2008c352871b0e3a1c9c2c3854d0eca12e431c8aaf181e1b1426882dd091a264a5aecd1319f112e62898bc7097213ac20242b18562241a533c58714ce08bc8d84a678d62161a352c8b30d4914062808507154523262a88421239e299a40bc8c90aa50e7e1cc872706c20e7c40b824f062e1c5c38d805116b9205e1cf836106af0e6411683e285630d5c40b879105622fb48b98c02873f0e7c1b0839907c5305635e8cee8f770c844f7439f86c20e7c1cc82dd05ae0b5460a91ab05b21eec1028c17042a091434985830672171432d4c17992a161260ac585045e46da1e4c20f01ba12641e44c0f992a2f82606cff70c9e1ada605c20511724492603d26f0d6d30167ad84691ebd300e02083211b092fd6160825c8d630e641b183e286a3017c21a42b1a29a0d4440b879122e637342378dd085530aa41588d36873f16141cf86b0920f241c5fa4c018ede1dc463e46538ca60c625ffc76f17292d362ee850f0d890efe145807284f309e4931432f87320bac3a38343077e0bac3a3832e967f2d343b98b3e97ef347c69084611a392fd66948d2508c2349a483c90708de11a47b24907920e3daa5f8c03d007600025f7cd3b08c234f2343c24705860f6a145c28b0d0d2fb61ab88170f2201da5f4c46f08ca3b0a5f0c3ef07b52e3602f8061062d2b4e3628fe709a100260048f1e957b436c7f68129062d17f65c685fc955f0ea405645578aae2b4c95c8d4694db153c535c42117c1281621385128fcf06ec8738eae8ef31afc3f345fd9a923e7c2348f9c8bf71c6c2fd85fd0d4b299c189439f8b060e7c2c246098cf62b621cfcbef06c646c47458bed140a0e6464a839f07ba0e943048abd148e29b453e85e90d92) (ReplayFast.packedGroup 6 0x29841a78a72878f216c5728a4f1b5e12045654253962e0fdc6d7423d847a094c1e385c90b721ae439189e706b50f1e11e85c9047a0814212842d0a5617cc83587230e82435c43c85fa84a7170c11ec23d0e9616fc2c3423d847a0d6c1dd83910d7217cc850825307bd08f610287230d724adc006823d069a168c12ec7710ede2eac1a78b76847b0e4410288ef078e25c400685ff047a168c308825d006205bc546854f11e5168e1c88205084a0f1c35c85f30e460bc41e18547065a365a178c3c71b1a254c36e83e105ba171c3ad423d8d1a0e4421683c70d7217cc178840712e2094c11e8d8d12a61b7c12e8031025605bc9d6866301d6171c2d146638e5a1d3c46a884d11a2216c27e876f149e199c6608e0b0cc5199e5848b131f762c02331cc35185211145f14201872a096c1004647916a45ca31dc2a50dd518e63b1829c839f2f6402d81ce8bf71c8c38e87170be61ae43bd8b5f093a036c6cb435b8d7208142f991f1202a17ec36f835b04ba302a1bbd20306ee0b9c5a9461597922f445e68bd51f7a2f122ffc67111de072a2fdd31912a6097406d8c5c8b97191c32b83be8973446425c45c188fe414a1b0c36104c50f4635f8d0481af1d0c06b83d113bd169636c93188b4741ac24f456b818a42da2b1cacd09022a922add21d235a1aca2a8c8d111bd14163b78c2e897307248e1449f8dbe1b7406e428780b20a1a24dc77116790db693d836c89330f0c97c449782a22b32249c37723ea1236125847b224911de3a7876f11a22f2c7768bc880e32f9c03844538b5a3cda227c4951359110e2ad83de8843184493443598d7a0d64157441999aa10845f7440594662b6440c8aba87db143c7f743cf803e02b2193d289064e16921e4c6b50d5e1b7c93443c796be0fd489243a19f820052162c535163d085610a82c305890e6671588310fbe02cc05a8243018e007c10a43939f9e41843b6436184ba406c49143138d460c4a1adc021003e1b7c36e825d093a1ad21acc7770bf21cfc36c82270c2a331c229933281a30aa406840699a0a015c03480ad099e032467443578e82161219cc7e11c590cb63b393310d5d0c5e2928316824724cc0918036864b1d0c1e7820d06850c5e0a885928627362c3b642ff8e7e0bfa188c72b0e5e1dbc5d7430b8466086432a41c5882e335c0e24237846e1c2217fc5f9248e0dd433342f1a43a455435742ef95ba105455a42eda5323fba175ca8b0c762a4a16cc9cf253e2b7a158c7630ec24cbc26c424f832602c4062905483ff17fc091c1ff0245085e2ab8a67120d07de831829483e71a3c14541eb8d7646745fa86ae828330c40a041e98d763fa20f1c4190aa1077e01985a709361a62094c76f0fde2b045708ab308ee2b6a093c2d507c1048e249919c801b0d84006410385260a7435e939c801b00341ab8102823b3b042308ec482070e641f1800d073246e418b400d86b2040c1b080d5035a040c1b0811d11ee035415c800d11ea0e641d485c101b9047648a811d02060d841cc891b03d60b5c01a83a103e5047608e863902060d8408e81e90b110476081839906c2077c1898127001a078c081839906c2077c1898123023a04a41c9800d0d621c9c3498a3d1235077e0ef81290d6216220f9cc0f0b11077e17682f1020600341cc85b5024e06340d39242825304a40ef8361001a08bc0f1c5890e761d5a0efc10306c20e642da8127119a2e3415882870325070e2088415164906f67b38ebf06422e0a094c361020600341c983a10b120b7446083388243159c14541038206170c006410386c200341cc81030e7615ec3ab812123560bac0fb4121801a040c19c83c3078a1ac448a82dd1375040e1ac8589020606f4006852b06c20e64393891514da15ac8b681210252070c2b9830b237d070e1b08399049e0f1c17786930d0e0b54221412988a60f22081c1bd06c20e6448a8a6d020604a40f981e30d261a1c16e8fe5077d04a61cc8361122a29b4006852b049e0f1c38d82ef038601cc34984050d0e1eac1454103837a0d8448a839914da45b40908129001a14ac39382ff0d52040c4bf83c90bf601cc177830b080a124c24683ed06b6098c10b81df0a32088c14541df80e62fac55781df167d085e48a8399064907de55f8c40837b0d640fb8361037a003439d84b90ead07de1b081bd001a15ec1cc8317231a006c16c8c0f05ba07c62e88992837b16240de891505ba07dc006839906c20c440f181f1042e1a92188c00d03ee06f416e891506c20e6418b824f025222cc10bc44f132507de2c48311037a0b542898361073207dc22181f3042e0c4c039849f0515085e1cc8361037a0b5418881f70886078c48a81f10d4a00cc0f9800b042e003429582d70a261c9c38b871b05da0c2c6cb8073051617f4493854b065a168c35b86c50ac6125c6c7849922660aa478344979a6a34ac68487e31a99110e127824505de08520fbc00d05ba0b5448a8399045e1a4c18b824f143604a438d8205116607dc8c184970b960372188c91506c200341cc831108a616241e4c5fb0cf20bc417788448623162448a81bd06c200341cc85fb0cf20bc4177884500420c4410b822f12150c461cc8915001a0d842fd867905e20bbc4228021037a0b7428983170a9e2f04039828b04461b8422141bd8b120d84006839906220c5c4b181e30a0a))) (q (q (ReplayFast.packedGroup 6 0x34188842505821bf43a788d111262b944e782c715450c4e0068a6286230b0437e8a6324760b6616083ad149d0026006815f0ede003409f87e514c60c6c004839b05ae1bf41ef83bb0efa11da004c311027e0034531831b0fca04bc00482d91c6207740398b2f13a22d2a16cc00d0fca04bc16c8391176a0eec650823907bd0c4609f800d00120c44189895f0736070218dcc4d07262c42189c13f001a002418882d7050616fc1ac431186220eec07d431194c60b663f286fd11ae0c4a004c00d02be04fc53c800906361094006876f06221d3c468889306e229d416c8ae5080e0fda1b8c5790b7e0f1a18dc00d027e237c468880d10de0c6c4fd876f0abe2dea18dc00d11be2344406886f0ede1f942af8b6906e22d92004c009001a057a160c02914e900262dd82c1027e1d2c349807307323794402922f00122f5a189ca4f061207745c342c1827e0c4c2dd8725001a1d2c34983990636171c1aa876b0b8a1d9c16a83df0722185400a88e11f820b046cb854907561dbc53181dd15b50c6e09f874b0d260e642778ccf0a2e1dbc16a80e7149e0e8412142d585ba0b5468c80dc86270c4c16e82d507ae433c2e38b66862704fc3a58693073201cc00685c30b0a16b418d8725078a0eec58e86c50b7e1da491686cd0c2a00542028549062518563b78a4e880b1cb43a788d1080a0eb4758431b8b5a00343b685bf07be1d8430a876f063518563898715065a1abc01a803300421e9a309c605058d077e29681de8bf3169c5ef41338bf204ca13ec39b04f90a36148828c8a7f00348ac44f983ba184a1a5c68109f107860cb81e0843f087c1a5438f951e1d0c1cd8ec71b920e3c46288b0885b147c9654347812a46a2193c52d064e0d1a212c725084901be12d806f1a5a0b4427a89c2884b1af433e4371882e14fc1b842c7882201ca105c2c707bd079e8378a0e82ab41ac1028b1b02a9057638c8b7f1bf90556216842503cd04fe09f815d02aa282c15d820b1be518462da81250325102e57e82f0876b16c41ce89c084170d74346821104150d1e1a388e2864b0f04860415582ba0c940aa435b876a361a1a2cb9f26d20d02192c35d02b9049e1e08a0b024e37ca178c5b11772268a11ec35d0e261c6c1e0832513bd04fe11e815d0be60bc4102842520d610b443689a7027e0d741e0874314162d7c1a2856b03561c0a11ec15d20d608142f982f1085a1094436823c85e31d2c09f858883a30e74778413f8be60814835815d027e1094216886d03a208f63a18afa83a308141ae83c105e104fe0ae865902ba0d7409f85bf06b50576006815d02bf057c3b78a7482bf1dbc014415d8cc6057420582f3175505762058bab0ede198c2ff800d047a102c308815d0af229cc5a986fd1712237c3be88d1022216fc30a415d847a1844331800d0bd6057c0e8815c8cc7102c5d5823d0e4616c48f0840b0b7e08f4308800d0bfe198c3b78a7316a61bf45c4877d11be044446885c30c29198e333815c8c23102c3318baa8817423c11e872308160e8c5ee440b8ede18420e8c12511ea42843ec823908160742333c5eb21420eec3ec815f05aa08e47b892530c521c4c4ef46118b7e08f433185ff0e5e1d3c468888310de2074406800d14c618442bc8ae51e5218561ce8883103a16c40c6814f02ba185474d8bcf17924a5c5e64615964e2cdc94b8b348c230e742d88611125204440c6814f15ca3a6c0ae8bcf0c2a2f245e5853d1f9105761ce85b1031a0eec3ec815d0b8a2672331c23d0c8b1c8c35c8b30816f16d405b8b7f261d18565e7843d1795126e3b7849a8c232d2c5938b2f166e17ee90084af208516e63b78b648b471dbc5b44393822a1c04652874e86df039414e434782a60d1a11ec74b06de16241b7823d0d8233bc29182d7004e117c7e0823f069a0e6c00685ff0e462bfc3b787e50dfa1d3c468880d10de0e4c2afc929060a327c5ce439396d2410c5b9436f847a1b04677852305ae009c22f8fc1047e00342ff82f30ede0dbc415834d11be0b5c1cd88b108be1c8c36090010b4e184446a884d11a2207412582d7004e0e6c35382650bee475c86b84070c2a0f7c1d2917086df08f43608723040a152c80042f38d821c8c33e423d85e600342ff823d04a71dbc4158bab069e237c4688a8d101a0d3c3a59339189108f63b782f3047a00342ff82530abe0e4c2df836e8727309c5ca83931609157e5c98bf316020e4e1a79339209a237a1b7c36f17622e745798b19174e103c240843d247236ba1b7c34f11be234440687e51251094e5b48aef16ca2d8420785bf16ca2dcc1b7825285e7423c3b7823d001a17fc17985bf06350bce2bc876f047a17fc391868d26561cfc5e08bb50b8a0e4c179896700461b5c10f8015149d0c6e2bc86fd0b460c6c61b8c29185a2d9461a8b950a4a0d3c2f48b510abd168e5798b0b16122c4c5778b1505c214942f4834f2595157e46788de863715e437e831b080e17ec46f85a30c8a21ec44f85b916fa2dcc5b78b6116a617a429284450abd19162d185790dfa0f1c1fb8a748bf715e437e88d111062b941e383f7174e38045d243f7901a16b41a782e119e2230c2f48ae0878f220c5b98b6f07ee3efa18dc5790dfa0f1c44f88d111be168c18d85b9869e29d218dcb7d16e62dbc5b08b5304a617a4292844510b2191418d877e8b47) (ReplayFast.packedGroup 6 0x3a4c09f420d86ba08341d883f90b0d08467508a50841b0d7406787430762282c1e08a8f00e60d14163845d0906088c110865f0bf903de7f680f915f1033e248874701ee0834108868d1dce033c2e183c10b92400c24440cf819e033406580c113e60f04244449181ee083483580cf019a4012106c20d123e03de00680f683171c8c0c5447d90ae3b5c42b92871c3110b6360820525d50d6e822840884131b040f789fd04120b5c22f93290b12117c16b81ef02aa0d6c1f042f78d821c8c8004249888a37c2087c2f7021d077e3ef88311c560922093c12714a103de1a683b101ed049e552812f0daa02cc4218a3a81ef077c09380f70ddd077e3b881278922049c07b8c10824f03dc248912e81ef049c07b8ad4824f1dc42488ae901ef1dbc3b9849116f20d3407b83c1151e174c48b83e081ef083463b834d18be03dc625851f135210b45878c7b2096045481640f781ee1d0c85089a9085a077c09340f788fa0f041fb80f70ec206ac92a932c89af1a342f88337257d10b61e087430d1a10b2257c6091525077e29685a70d7217cc57d81df131221b2248cc950921062e2db818a89230f04505834d024e1b7c2488a41136912468ec834d0921126e45c84d488a3029c075440b80021f841378e4c876f054c2cd420d876e083449b820d192a033c0669005041a024c0158091069a0ed68ec83c121aa474c1a0849b0d6908361da834d041a102c0938c950b1110b624490950aea0b1a205c3c1085a174c205439f88a20e7a24ac39b0fb910b62c1820d87821254216857b0e7a3254392820c8937088c0a14495869a10b42bd91d90923282c1e086df01ee290422540f7951e0f0450580f70ba9123e0a9852e88ef15a4163442d876e4992205ca0b1482127a202c76107c50fde54785d4841b277c06b820c81ef03dc62143ed882a0fb205dc1dd01750fb622287311c050f5e7fb857709ad05060a08c8117b630921dbc3b7019a006c01686590c0a00340fc83d711ea00241f689770e86170c1e082c713bd0fb61eb83b70c0a196400d802d001a07e447a8009019a032c049802b01220d342bc81470e86282c1e082c723a646746f943d7a4ba0ede84783b5869a0ec623e875d075b170c1e08a8f0b8e290410680dc83ab12440ea43a18d260a2a1ccc25109f23a6a087c535021d02a6054861087131d2c34942ff81221ca216cc6bb0b6e0e5c6c9839880f7003417f807a85a7181403942bf81561aec67785b7073a41e2031c6bb13c2018a03dc15f00f5018e85080230d760e741ee8fd300c501ee03d83ad0b6e0afc39292bd05b1084e2db86c3252a0e744f592bd0e220b4c7e980ab22ae43c407f821307620f7a109cf7b0ed6084a169c3bb0712123c3b6406387760f1403180a50742196a031c5b7073a0b4c03142bf857e2d621d8c9eb0eda069c15d870f20aa168426a406f80de200a1ccc49513010b4e87880ff1ee216a482a42bf80f60eb42db82d301561b0c87885df034e0afc5aa839905e10b4e03d85bf0b8a171c16a80190cb61f6405282f0857f16dc05590f1034e1b0c47a82d30b42261400c82bf07d90eb6758876f15461bf43b8876f11be23441d6881d101a224c03d874b1dda293c16b83b118922eac2da89e105c21af463e85e70f5a273a1d8c39d0b6200643ec83a5150a431425790c287530ed4205905480f7003403d43a18d76127c80c407b82be01ea1b5c2d507c10c6e1c883a90b7a0edc1ee407b80f60bfe302863082531b6417f407b801a04a416c807b05d31c945ba42d99d621dbc16c855082531d2c094850505d204a60948391077643e420285c70b8a20b2094c74b02521414174812986d604a42f3831b0b86168c397876f16ae2f0c5b7431b8ede2d4a094c07b02521b0c18d872516190c6e094831b07421dbc627839316290e861bb874b0a0a0dae2e1876f0dfa09641b5839317961f943be436b960e2bdc584836b08590e6636185af12ee4004388870d07ad0dde1dd867486370fdc174412988ee0c6c1bb8c0100f616cc39286bb13ce126c0ee877102510dde174831b86ee0c6c30a437788ee2984392807b0b661aec4f385bf0af22d3c46f88d1103a220c3b783a116ae2d4c5b78b730a4a05441d8859306ee178c1cc4477880a11dc3a58505951a0e4c6244477880a0ba20fec3910b5e44a438587110d760eec4ae838717421db40d386ab0a1e0fb426781fd07bd10161fb831b0ede2cbc1c98aec87ef16fc3b788df16d22dcc468852110de1f942a043d784b648144149235076d01ee302800d00f50cd6019816a80f70cd403d87710a090cd631883d700f60cd41fb800903ae2ffc170876f12aa30da19ac3d700f60cd41fb800903ae1dbc58280fb0b7e0e941dd8c2d21722f2219ac3d700f60cd41fbc34f17fd0cd600481d717fe0b8419a876f186902ee05d8e1e87af16e403dc63102be01ea1e3c05d22c604aa12cc2e304b10eae72b928c80f701cc00481d7082220d403d43a18ede2bba1ccc47b04961ad21b8c4170a850c6e1d6855082531dbc5e886fd04ba1fa2004d08f001204fc3a183c11482170c1638a8f0b8e04a4392820d125e0372188caa1155a103c54942eb93b20baa11ec223036508361e08743058e282c1ae86df041a08f448842c786ba08442448b9f26d1002609f8a79001204fc3184009827e29e409f80090ede)) (q (ReplayFast.packedGroup 6 0x36fc788898d1c86031404d806702e605dc2c582571dc103b609b8f5b07d236fc200813b1eb202747af80e51eaa01340768f630de22a62076c06b013a3d7c26f84ad02e23c440728f55010a013404e8f5f054a066c9bc88650f2e1bdc0768f60861b0b4c20e413b88023c440728f5507d236fc042809d1ebe04dc7ad84df00d6032402a813b094a12a47ae83f51b1a0ce4218858b1dc2153c0cb8e430c7e0c343e18f630f52139c4dc413b880203947aa83e91b7e02747af81371eb6137c026856f1e6226cc3d0886b0cda142c7b186f702763d822b7c40101ca3d54026809d1ebe01cc310856f1ec113862aa819488030fa409b8f5b1e220e0e6df8d23013a3d7c26f804d07061f5443484011eb213842848447094a12a42a8cee11b2a3d72270c09d0bb23d7a033c0c5131a026c33080668803137c256921687d30fa420044338aaa15a41c68ea28803013454c43e981c23d5404e8f5f0de20d0e7b182f902e107a678880e11eaa037c691809d1ebe3d6c26f806b009a03240638041231601e4317878b0f2a42bc419886b03d21bc47b1876b0dca3d5c34a819b26ea0fa47a986ab1eb907a604e8f5f20f606542aa8f1101c23d5426f806b009a4a742868f5d0bae04f47708087032e4de40f0c1451eae05563b58f62826f03246538551026e36fc06f80e1048d04de65380c90aa23d848bd8f590ace013404e8f5f095a15cc7aa80e51e22348c21981551ec604dc3b392ce82ab13840aa41379eb202747af84ad012a3d8402680c5194e195c32e81e91eba134426e85090bae15ac8d886d90ed6162c2cf81cb06863b8461589bd172e078409b8ea283d3167441e840103d215aa2b9c09d1ebe329c06485511ec201342b7c6f7153115462b386532459139e25284ad0fe20fd47ac443390d20e0e02690af0c99019e72180e91eb9013604e8f5f009a019c7b0846d22f63d62033c04d00ce159c2a840679ec602747af84e1009a0324062917b1d06159c7ac8f5d08ae11bc04584a70066348c07280df0f463c447aa8dbf1d4603b4153806703324212026c09d1ebe2b4c7ad80e501be01ac26f846108ce3d546df8f111eb23d84042804d0f3204ec7b182a706f710ec3d2413b81ca3d54035809d1ebe137c78880df1b7e021402683830f2d013602a80ed094a12a47ae83f5009a10c42a78e4281db26cc11a8f30809b10cc02686211e61027607180e71b7e348c04e917281d305cc0bb8ee101fe0dea04ec09d1ec6039c78880e9027603b42b38551048d04ee0cd817081db3d6c3c887d70f161ed404e8f6301ce348c0328f1101c636fc0748f5509ce138c7ae856f0aaa15a4751819d02763b8407691a3133115be2ef813d22fe3b82273c78b010a0e0e9bc81718ed63d5a04ec0e71a46038c6df803b0bc605c44ad807902e23d6c27380e91eaa0a9c0738d2300ca038c6df80851e221e2c04e888f032e3b820b8c5e31eb203a47aa82a701ce348c03280e31b7e00ec78885671fee3d7427284ab213a3b848b9809d8f1a1e643c585e31eb203a47aa82a701ce348c03280e31b7e00ec0428f110ae64de44478f5703323a8c082809d09563d742d091e302e205cc2b783831ea5027604e809b04d605cc9388f528ae703a40718dbf1e2218243c687990192031406380c1194e139c2728f5b1eba0fec50486d10b421294287898d0ad648747ff8e430ae219543248c3d0ae518263c988071eaa0a9c86f8f308bc745ec7ad84e701d23d5415380e71a46038c6df803b010a4444788843b832e0664770936b1d4510ce219843b094a263472143db85c6077470f825106ca255444882c9069a206c73b83da88470cdc5908422862b0c54545429d8d821c8c0f785e31bfe0e6c16b829c8bc71a441cd8b810ef21622265c75313a50a763b284cb0539062e1d1818a891b4bdc4059039103647d424692028a6715e4561440b873a2e021dac2d700310d0625b85130afe10ba19cc5a126610c360bc804301e2021c03584e7054e1ea43d287c30f32055c04d858b094a1272151c4ed152d093e2a78f70847b0a8c137808500d6137c16785030619047611e824f023a3b22127c46308ce3afa11ecec51d8611b475e416f849e05ba10ec40b0671082600f8dc283d702248cb41558dd2142a0a3d06b041a051c015835d0411051e1fc86b90be641ac391802b0b7a08343a48b1b028e2c84299877b20d61ae41fc802b041a051c5908cb7043a0d741e0834120d615a4106414782aa1622015c3c10055050e1cd91fa80570d7406a933f0b860d7400685bd019e0834047802d0122006c01580930196369c83581f9028e33fc8e981eb0d6a00240a183b5047a265a2dec391087116ee1ce818a8b730d348d842018b6241e20e7ccdb218901b636085f316e2096c102820100da073a2d4c7370b3601ca2d1cbfb05a62fe43b787f317f9166e34891f68b2717c43468627027d087e389871b043e474a2bbc193031e03fc9a444d5811a024c26a406f877601bc33a415b87360d3416b815a8ac3158422b457594a20944543405980b225bc70482910bb9157e26891ed2246063405645518c9e49ba2a1c4dd094e43fa297c47f0391141652784f98ee62922248c8810b8e127a197c01d065d117615c8880876f32e423e846919810ec622e845b0192182a1a2c3b708b50b1e032806b1a89088e32f890c8443) (q (ReplayFast.packedGroup 6 0x10743ba873103b619cc172813480cb010472180ef01e23a8c7708975208213847ad4013a06e1e6c3d8804300ca004c08c406789be12b4230806681833a0c0608f5f018b12dc04c40c18182026c69140c19eb6155406085691d4503061c68f1081730104721817b1d46066440084a5131a459c3ce4075897601d46df879b0f3a1edc3eb80c101723b82060c0411c8605ec0cb81ae8173010472181a70b421efc2aa85691c463a8a04cc4e9000e145a03ac0411c86129425d8025931a36fa001c0411c86001c012863b1b7e06d4133800304061f42007c007001e03e400783f30bae3d7c0208e431a4600f422b80d909b602647b08473194601d204cc00f0c0e1a3c2c240759b4e001c28690ed0dd23d540e38f6280b3010472181ab034e3a8c7888ee102ea0dfa007cf590bae3d7c0078d230b0a252c1d8400f801e011e98590e50a8501060208099194e016403a80471eb2017c2a783f3025a44fc97981010b5e1afc1eb90830be227e2023c0990172016400388d91a46011c26e8e831eb901d604c80750173177c7af40758132001c02082550b5e407c02c84fd00ea15e42a7848a80eb0264003804104aa16bc80f80b9025d0166003809911b2348c2eb8f5b026e3d7c56984df008e3d642a78059094a1424062886880b3011c7ac80410132175c00391e925e636fc1fa864d1eba1e5425481a8808f010404c85d701824c2c87290fe808302642eb800702e6011c6df81831e223b840cb80591eb201047af81b10faa42bc98580e8808301647ac80471b7e3c440c18ee1032e061c04c81730bae001c65392511a4601040d887d5215e01e44ad84eb0a2e13242ee4059808e36fc78881831dc2065c0b98099000e01d408385d703621f54857805921ba3cc202cc4c7194e016203ac00700ea041e07c8d2280eb011c6df8f1103063b840cb80990bae05cc0d887d5215e061c0038ca700ea471c798911516d901d603a810a808f02640b985d7008e3d640838d231e2204dc7af810b007504de2ef8098821745ec5694107808e3d6404dc00701f1011e04c8007020e3a8c46c8047080e05cc2eb80071a4646847af8f1101360dfa083c0fd21a9026e3ea87d3215e1e64326809b12b61294936403b807619343c687910f321f5c04d9257088e12942a840ed800e05141528f630e9a3d5a062d1431a45030600384a5095a09546df40999e22003404c80c1025d026600388d91a4603147ac8173020e3d7c04c91a11b7d02660768173000e015c0c18ee1032e3fb404c4107800e3f92062c0c10b06001c07c81070a260312083c1070182348c0858f5f098a017c7e88f70821704dc7884107820e03041978589000e329c39d88d9187a185c30d8244820f03042c140df89a2448c3ef40c18182129406f40c181823d7c2a78f5901da14ec00388d91a460104985878d106e0b4c20f40ed800e11bc074c8d91a45037e06080c581a23d7a060c513094a14ec2a78f5924a2348c0038f1101823f744ad40c1808201e43c5878d0f6a20dc480841b1eb60f9400984eb08ae15542b688bf1d450276106814a80cf431c04d4065895a0eba026c00d025d003e7fb8f5c800f03b4026800f1e2201f40038f5901be348c02090b1000e3d6402680df1a464c243c887d701da003c788807d00ca0ecc2b5406580ca36fc78880671dc205d4721805701da04040038f5901be07a4026809d1a464c243c5883301d23d7c060858b087e3d741fd88b30255019e0038f59009a027406f8d2326121e2c41980e901da3d7c062810b02d626640334065800e3d64026809d01be348c984878b106603a478880ed1ebe03140bb80651dc23d74085816b0b1610fa06fc0e91e2203b406280df1b7e041c0bb817b1dc2390c92c80511291041e0038f59013a3d7c06f8dbf095a03947aa804d206e1e84435866d1ec61dac07283e081d3001c7ac804d013a3d7c0b980e901ca037c7aa8dbf095a40dc3d0886b0cda0d0a074c173000e3d64076800f1e2201f402680999a460104858400781da003c788807d013a3d7c0038d2301ca037c02a8f551b7e02148bd8f5b00d6137c074810702e2390c0c48043033a02643cb82f9111e05547ab41079e22001c691805501be36fc074804d145503a607680c502e605dc0bd8ee11c8644dc2a789c880fb066c0cc8f57029a3a8a032c17b01d1001e78881071d46066403a806501da02747af917b1eb6137c1c180e11eaa01f485787db1ea6074c09d808b010e3d74770810b000d04ee03a8f1122f63d6c1c180e11eaa01940838ea3033202747af84df00fa42bc0f080751e2245ec7ad838301c23d5404e8f5f09be01949bc878b0275080e7ae808b26f1041e076800f020e4da2033c58b00cd0676076871b0e2e1c740638ca704ce09ac0ce4067887e3d72007c203001e159c7ad400f801e3d6406f8dbf008e02747af84ad0aaa065441f88530f32019a101c555001e3d6404e8f5f1a46159c7ad80410405003e04e8f5f001e137c8bd8f5a833b0e147a9413b9a4601f6026807c801f1554076809d1ebe031409d85670ad23d6c751800f1a463b7c7fd819d248a3b82007cf5b009a03947aa8f110332003c0aac2a702a904ee7888f570aaa01340cd813b1a4603947aa82a50ace15a47ad800f1d4505c60068101049d04ee04e8f5f026f159c2198f5a81d303a4721406781be) (ReplayFast.packedGroup 6 0x2a1c3c786d5025e2b340a88c9a80cf013c0338add00ca2a945748a6505c20d34528821100d615e456185bf159a14941e68ae3214204a45438ae71d4a02ea035c04f15d22994021834d0daa0c1c40888970ff225cc5718a51214204a45438ae704e21bd405d4067809e01945528ae914ca0b842d780430e461afc14e89e71e42019c55a86d5025e01ac2e188ef1586075c3c3406b950e294449b8ae704c6094472986f30dce1bd47288e551c9a171c0864067866e1afc2d7888d16b6109c2f985bf00d101962dc8065009e0d341cd893703810196027834d00ca46c45284065809e16e45748043001a025c027834d094a077c2dc80590b5a299403381d70602084447780011536054c281806b080e15e45e0806515c501ae25287cd029e17e456685eb06a5019e006804f14ca0b84021809700b2019c04b804f1536140c0358add03c622da035c34d009e00345328a9b0a0601ac0888937012e114c03682c911ca1fec43084b5080e4e8c5998bc080db013c54d85030be2013c252834d07c610141f083910c4a0e945438407096a216440d85bf055e413c573406b812e0c1c40887f910be239425a82c9080e104456e84051975019e0218097009e2b8c00680590b5a15e4032cac300b22a6c1a2867b0491016636a8682809f0034067815e808f11b466e4043869a035447b88f50b8a06b448b4041810215da01ec885103e124a007c7230db2126439f800e807707bc03640378a223bca012ceb114c9004e3b98a5a801f1ae42d281671c820dd46cb85710a39001e01a802103f1000e788803b1eba022c0078f5b00d6138c01280071ebe004c569846108ce36fc21d8f591ec208ec11a8f551e62000c7ab85e1017e3d8a001c03b1eba022c001850711964de43ff4007800e345a012c0411c86001c023804f1a4600f403c878d0f3200dc27685df0a2a12942638024806f0104721804f1a4600f403c879510d61e2c3de87b5215e011c01d8f5d001e3d6c271806b01163d7c0098dbf00b600dc75180ef033204e44478059034e06b47708f57074e44b201bc047002636fc02d808d1ebe010c2d1800f1eb600ec7ae84e307d60104721804f1a4600f403c878b20f61124398879510d642bc035808b000e329c0d58059032e01f40cd8ee11eae0414918874d067a3d8c88c8637006e06e43ba80f301ea21fc2944059811a00ec7ae84e307d641ec224806b0116001c447829f01da03747aa84fb1ec607ac3658f5300ce142a009c0411c8605ec009404f800e03e4023c05909da00ec7ae800f1eb6138c1f58f59008e013c3e980411c8601ac045800708761e9414f8065011a03740d390ad1dc10196003804300b213b40208e431eb2012c01d8f5d001e3d6c27183eb008e013c3c680791a4601ac045843b0f4a0a7c03280b91b7d01960d589f280b300ec7ae800f1eb6138c1f58f59008e013c4338059089201ac0458f5f094e4a741bd862f0082390c025803b1eba0a7c3658f6309f61b9434a80730c0a31e2023cf5900763d740078f5b09c6010472185d70bbe3d7c25380470a12348c4338799131a019202cc03b1eba003c7ad83eb09c620fc84b8869009e175c2ef8f5f094e1422027c8370082390c025803b1eba001c0278f5f09da1454252830c809f20dc253830c8087003c7ad803b1eba010472185550ad24c740278ea2801f001c02080430ace45ec27b845707fa01649d1800e80b348bc4a585670b0d010e27b9160807700ec6df8f110082390c0bd801300ea026201dc03b1d063d6a01dcf11008612ec7af84a50082390c01d8f5900b23b84043819702ea026c05684f30126001c14f80dd035a3d5c15982ab054a3d8c7aa86ab04f60f3c12f40ad8082390c78880591dc205d40cb808709e6010c25d8f5f0982129401d8f590126001c4bd818d072e026c14f80dd035a3d5c15982ab1ec61aac7e7409b88c2137c03588650ee641d202cc04309861304653818509e6001c04981a701ba16844cc878f003a02b41e58164808713cc04c8f5f1e2200ec7ac80411c86010c2aa85670ad23d6c75184df08c24624027cffd1c45010e0218041194e016469185231c1a0e8c02785db037e2ecc2d09182809f01646918e0d04ce148c0b9804f01323d7c26f806b1e220104721813d1dc206fc04380f1032e16ac2ea84a1035a3d5c4db8f530d5649cc7b18f5505661bc4167405981323d7c26f803b1eb20f9c035809b1e220104721804b08f64c2c8c5878b20f61ef40ca873100b2175c09e8ee1010e03c40cb81750f5e055c89687751f7e149417185ed2061016604c8f5f00763d6498587910fae137c0358f1101260104721800700b2037414f80af1dc2168419c84a100660084201849f0212477405840af810e065c0ba9074813700ec7ac84610085019e252927280cb02046df40439fee3d6a01dc0411c8600ec6df80c5002605ec788403b80b6001c25f80af24fe0fd421888dd0ac9004e7af80411c86010c0328d2300263d74926925680270194691801301823fdc5698f111ebe004c2ec803a80cb026c009cf5f0082390c02180951eb240dc3cd90970f62004c2308f5b0ace01947fb811909a214ec00782a880273d7c7ac90370f361ec484b80411c86010c009853b0a7a019408b80671eb6159c007858280cf40dc3cd8839212e1e5c256808500d6019c1f381950656))))) (q (q (q (ReplayFast.packedGroup 6 0x17c01488df001a25f402f80530bfe262c0eb81ef010a25a2014c05f001a033c05480290152262a042c05f010a022413a91271bcd02e602f85bf01521dc44ff408b91a22074054808b00be281c05c899110c60c4a045c00d01da2344454886f101a1fd43e480f100be021c042897d13160d3c08089691252022c0888de71432075c102813f0442101c4eb843d241627c416c89428203017c1a78087010a379c49481d7022204fc0c58e931286482c4eb40f1828e2864045838f12d1022e02f808b010a022434f82750bd2075c2c9837881db264400688d1103a218c53140a98ede017a050c6c1143d020e2df918280bf017c49a857f121215f400680a111d60e740418c3e814302843e58871002604542a0851f121d028604380852416004a02fc05f123224d4006808712260284484857b121e04e42929025110a21f48258c9506f10286009808b010e47d44458825110e217c4d58721010a045443188fb11d6005c4818a151259017e0438085001a2464050898301522654431882110461fe442f87cf00be251c905817f0106276c08888e301da1c942d3900112d503b6203808b010a022445d8a0d1b5e109c4e5405f801a260c054899510c62084456885f0ff20214044805f141a22ec8fe896b143a084c4e591ff1441017e1ce800d0e46017a054c00d07220eec2a285c913ca02a44a38163130215742e7838b0eda1c0c35585368153260c04380850106386c4ed81151a22482a050c0a1001a1bea050c0a90142003407680830e6e03c4042808911f6218c41087f91176166c48e40f1801a021c04583911d22386c2cc8597025e242408a8e1681db1cdc076840d127103b6042808910c620843fc88bb0b3624fa054c00d01061c840e880a90ee6250a054c0a90b4e33ec47840a9810e0214076817f01521f2a076c1150ee6275a054c871101e021c042817f0f8e206c43180a912520c143838541130e04144ab40a9869a428447d40a18e4200341ce805f81063bc202ec01b0dfd015e06a85bf078a0ea2028c057030e014202bc72500a21af41cd9001011a05c416d80570142271a02bc7250cb2014402e805f0ba21af41cd8e1b13ba12743bb8459001a4004046817105b615ec2bc874100ae144c14c8b5f0a4601cc3cf83a080bf0034078405780be01441cd87250d7a4004046817113ba386c2e8805d0af615e43a086590a5612743bb84590ed61af43bb82db018e00344a980730f3e015c081818501c60e8202bc2db0d7a400413f805704624a1202fc05107361c9435e9001011a17442e988c507bd017602886bd13c20dda028c57b07360144120805f001207bc32c805d00a1017e32c805111ba017603d8579107501462e4805d00a20b5c39285b5257a0bdc3a0800d0cb214ac7c0801901521e7c6fe811f134a10ac460405d80a200341cd91b280af144c07540518af20e6c12085130cb214ac3a080ed0202007c006801d05fa1c941b6805107360904295805700b602842a9875f05ae19aa02bc52b05ae0a4c7078f1480a3343c3a0836d0042006c00f839b00be017402b8051085a0a4c30182db0b962ef2080c2d71f020402086c8e9066a0e2a080c659092a0b5c1cd82410e820034295872506da043422f81390f3e04040fb8299171608cc09041018e4a196400687410736090424a852b06da117c3cf85790272043416b82670ebe154c28981411b3604042b3862f077e09cc20c864b0542241c16590090ab1040609581010589066e03d883a832b0c0c531408d811a024416b8e0e830f1af4742418581020dbc7f641838606004a026c54f009905de0f18138811f369c0468091011e06cc47c894c82eb0f041ae909482e32ef436f89b482cf004c0e7813c82cb1314289415f851608e42ab415b8ce619dc54c41578396055646f88d1101a0c247584069891e01a20a6c2bb08b9052680b843d156d051670f800d03ba004a09ec13d028a2a1a09ec1491502325409e8a8314f604e433b8415253e226443a901714fa15f453f8773150904f609e8a81029305143f98a86828b1dbc542413d8e4a23f409e8a870ee229fc1d6807a827b2a142bf877314fd04ee64a857d245904e60398d2f0fe62a6a09bc2eb13f504d60068012800b00141be40a9874602a2096c7250cf904a62df89ae800b1b6c00241198d3a1e3a08bc71306590436118823682171a2c929410783de0a7409f410586be39fa07ac3c11d6d003e36c873f1826003a079c48102a2431440590390b21012e0ee85e705c6094485e89e317322044405804b0ff222b440d88bb0d361a7c8b8817909560acc272819f213503c6837863c81db0b5c7c040e99cfa11bc7394015802a08744fd86810fc9036603986930bf903161848307019e0b8453b40c193ee04fa012c0cf001a0b02009c01314ba1fcc01240139d62299452a8013192a297a009ca63002615f42bf8a5907da295a05fc5af090902e62de807a81631cdc1ab40af862a0af42228e9e815b158c573409b954a2cb451d409982a2123204bc25105ce1ccc2f486c9056a228414d407da676052203cc77300d901d6067815a80db010c2dc8067819e2b5c537800d14b50196067807b1179010e067834d009e010c8d88a768087010c032834d009e46c451d4065869a46c40068065009e2a94021834d00ce01ae1cd86c30b5e4af485088ed0b7e) (ReplayFast.packedGroup 6 0x2b74025800d002629441088098811716fc00685af0096022c52880a9091e004c51d803b15ce2b340a88e9b103e208c40787cf018a05fc0be8211012a0f42054ca3b00762b9c0068013156a16fc566815112f23a6a045c04b0b5e003436182e9025e16fc1cd836914762b340a89001193605b40d2808585ae0f7a037c521254e01bc500404b9476175c01d8ae7001a004c49881110daa01c456e8085027a012c1748a50810b00ec5738111001a1b540388add0bce15e456181390e4a16bc242821115d205dc3078891113a19045da8ae280af022c042811100ae02a405591a881530034045839b00ae1b0c04288ed0da9015e042808b00ae075c01d800d002602a4448889b1036205405c813d217a0d3499f8b23074a28ec36a90c3064e125a05cc0a911362054042808b03ae003400980b90daa04b41408289140629dc753834d077902e6054889120722a940428111011600ec57385b1235206fc8148291029e2b347429201156902160eb800d00260214054889b102a0312042c08b073600ec573805715ba075c006801304822ad40428a3b1a720bbc54d40858b5e0e6c04291568153015c56e803b15ce075c93080891549022e02b8add00762b9c0eb800d002629440458099818a204444b81770289022e006805714a22b742eb803b15ce004c49b8931011628ec36a85791586012c09e820d14ee0b8439a817725b225841a6852506362b32025c029009602ea045c0290bae0e7403cc049027a0f6c025c04b00df19c4036405783ae1c8c57480570222022c408880b101e1fe442f881b013204f41c8806300f22e04528862301520d1c03740a9954a2944088803b001a28ec04d86d511ca238c37c80ad09610266391800d01320e6c36088ed16da1b5204cc00d00260b8c1b4803b15ce29442ba82711d36413c13a82c9074a05e400c8a3a811700ec5738ae903ae175c006801303de2944045813d217a033c0368a770ce21a3404b8ae28117003400980570e46075c2eb80790c3e01b475385bd14ed01e600689e7166216b436a405783ae00340098057101e031202bc1ef00ad018e1cd87230d822bfc566888500762e0409680ad156a14842c64057910a1c8c0eb803b15ce00345288057027a0e445c08aa500c62cc42d8806f012a38dc83c814f02c615e45669297158501be3fb807904ed018e5528a510fee02a451d4057801a004c52888ab103e1fdc01d8ae715d2075c1b482e304e20ad4827825120660b2457183a504ea0064346809b175204bc37a8e5280770034009805715ba00ec09e80630172075c07686d50812202c81c90a515ae01bc045809901aa113c56640ed8172075c0068013007604f4171805715ba2ba449b80ed101e0314181811103ea0794356902f008618849d140ed80ae2b7435c8ae90172018c51d803b027a17cc442877315ae01bc2df857907922b34561847b062d03560318a3b007604f40a880b900ae2b7435c85f315d21dcc56b83c90b8611ec1dc8ac28173429456b806f14a2015c56e88ef0ce20814203806314762ba405c842702722a942818e0b10ba212c007857908ea2b8c2228ac28173429456b805715ba0814203806314760034009803b027a0b8c55a86d5017200f60a8918710e200f204cc06300ae2b74006809b12e20162045c06f00c6015c56e86b90e4600345c08765013625c42d6805880df018c51d803b027a015c56e86b90e460034009839b00ea109457f8ab501322b32031c05715ba018c574403b80ae2b74574803b00c71914817403b80ae2b74574800d00761c8c35c89e700c6026c4b880590b5a40ba031cae90722015c56e8b81205d015e574800d002624dc302805700c629dc037813d077619d4108808b0fee03540fe902e81ab0034302821114a228ec55280a991ca01e61648f8080df018c53b805714762ba403786d90e7e1db41d2877315ae16fc2e18acd0b1e2b0a037c60515d201bc349807880df018c53b8ae30e661814005800d00260b8402b8a3b15d224dc4b289bf14a2075c1cd86bd182a01bc561805102e22ad405380d5154901be006801305c201bc55a93390a3e0d22037c8ed205d018e574800d0026033c72585bd15c604f417189650cb2294202bc39d087200340378937015203b4031852702e2015c2c340ed815224dc35e80ed1c8209f2076c6bd1d0a2ad453b806f027a1814574800d15c6002c39980d5057e2a9206ac5e5001a004c17184171d661dcc2908ad7017316fc56640a994ee0034009806f027a0b8c5748937069a02a452886bd1d0a2ad415f8aa5082e02e457187fd0bca26fc4488b5103ae147c3328171158502e635e849906160d64332844a81530d3453b800d002601bc09e82e315d227d44b2881110162b8c42f881b0db21cfc3b683a5218645c40a7824b02663a244a88aa50eb238dc23d81e7012a4cc450a85bf15ad01be3028ae9001a004c49b83bb0b7a29dc170806f042202a41a689bf01f62b8a054c3bb01a9022e4078a271d4d01be1dd839d00de096c16880a30716069c24f408988222a6a043c04902790216120812f015641e202fc761099a38dc0c980ff049d00a601481d7010900a6054805f0052281c03d800d12fa033c043808913c616f44c840858152017c0148a0700f600344be80cf0172021c1ae8659135242844b4878f03ba3b62014c0a90116)) (q (ReplayFast.packedGroup 6 0x2c015839b07c60f7c1a683c1006100b636e802b0d7a0134016839b00aa014c03988c501ba0f8c22880a7046201ba039c08d09a90136015839b078a0212016c02b07360154277804d0b8e00b202ac2bb04150136277802b000a1b9432c804d1a32050a026c02b005a1964002874b0016143c04d80318012075c024402d80560e6c28c8325033500ae05a84830056282c54780cf000a01cc006865f005a002400383ab045a11640af402d94160aec015802d07821d0c00280530e96013400f8031006a0bd44ef807507ee18042c4404d941600ac0168005016e1d2c2de8bf5009a023c388871b151e008422c8a0b0576197c1e08743019e277c35d919d01221f7c02a80e5056210e2048c0d907b20efa047c3c1151e1d0c03a8916809b282c15d802b0cbe00b41e08a8f0e86001405b80530f1e2fd44ef86bb03fe048c2ad886d00ea0fdc9c1810f009a0efa03ac1ab039900b60158a0b07822a3c00280b700a6003401680910036024c065919303f20fdc004856900ea087c8ce8ab080eb033c1ae808e80570f043a1800500ea033400ec02b13bd001605c8005003a1d741d680050172170c2e280b7005e115c0ba401d8872001600280b90932014c05686d901760e441dd86890b8e007205dc05300f602b436c81cb000a02dc3c7867f0ede2c446378bd319124a3c5a240ad80f602e439f8053001a1db42e183a507761dbc5318259162231bc5e988a718c5001605c85c509321cfc05b80530736196406285c30b8e19a406a80bb01ba0f8c10c80090d860014056847081ab01ec94140c580f64a0c1cd80b90b8a02ec9504049801a237c468876f101a012205dc5c7118902e60cd80b700a60f04244900302e902de1c4873f016a0f04505865108ee33fa05ac07b14f102b624c85c70a1d02ae00681e7094502a61ce801907ba044c48b409b801a0192025c1d7009501260248a628097003402540538e96014a04cc22f07c1012e12e800d0096237a029c5bf13d101462de84d700a2014c468880d019e026409f81d7217a20ba04cc051019e014c468880d027e075c85e809910de1dbc5e58bcd23022a6204cc0510be2030402988d1101a075c06790bd0279014e02980cf11bd00760b58ee9003900a60148774812b1714265408b8eaa155a044d39d08fe0992035c7551f1d018e39b80630b362b1a001c0030eaa3db2031cacb00c62aa40358773158a15f464a8ab706962b22031cacb0afe018a035c06b1531012e3b888d1101a012a043c3910776451a03cc0cf069e2e9a03ac5c3041901ae3b7806a80df0684004406b8b523022031c773158901661cb8c3e80af372c18e826d1e7901460068eb08097004c5c28182809309640ca401d82da05ac00e810c8077499401d800d00ae012402585bf015a0144528809b00c61b54097812700b2031c06480b501c2128400f8e591c72097c1348e4e80c72ba4025804900a2026c01d85bf015a2b3455285791586149409c850309621e2442c4051807601242df80ad154a2b9c02882f315ba179c574813902ee104441389a10c1901462df8acd00922a940258a3b00762b9c0068013156a1b540358add00ea03cc09e8063101e0142035c5bf159a2ad4290804b001a1b540248aa51476175c01d8ae70026179c20b8371038a01bc43b8671027a20540368051871e4ce453b404b8b7e012c5748049154a015c01d8ae7159a02b40288ab500d601e45e08ae280f316c41ce899f115622bc43888890bf501ae5668051156a00ec02480ad15d216c41ce8aa515ce00342038139202a4b2496392b110b1014601d8049015a2ba42d8839d154a0034028840702724b2442c903900d6053c0c6811f049d0146025804900ae00ec573800d126e02dc0ae862b0c5201449d18111024a01e42ba80872452006447b83a5069a059a043c5b121e2069c1784079a14208e47c040518b620e7438a871d139a014400f82b704be0e1c2f740518a6216c41ce8549235206340b792291f01012e0248aa515ba02242df804b00762b9c56e85e70b620e740248aa5001a2b340568079031e025473584b30422216402890391f7e2b0a03cc03b009202b4566804b15ba2a94573814f00d62214443889510be22b44e78ee30a721ba4574406b807601245668aa515ce3f2429285328097012c0888add0b620124552803b15ce2ad420b806b012a43c40a785bf159a461c81d920080d7012c024800d19e610dc56e8aa5156a105c08881730bae00ec0358161258a4d240988dad198a00e40db406b954a00ec56680ad0d0a461a025c03b15ce2b742d8839d00922a948d4818d012a053c0258079156a16fc56680ad00d501e61ce85b1031a053c8d4809500922a940288089158616fc01d8ae7154a2b3405685250966263c7e4406b882e4854900404b873a16c40c6814f00762b9c56e8049154a00340098a510732021a024c02900ae175c01d8ae7001a004c498804b073a01ac528808b15ba01e4024408b8816012a024c00d002600ec02b804b00d629445738add04220124062813d0aea285a035c2d711b5012e2d780570bae00ec573800d002628ec025808b027a0e445c08add0132099c3618485048204bc16b8cef071e0a5464e809514ee092c17080a9060a0d3403540a99022204c45687cf25b605fc0c082a7032e1baa04cc03b15ce022c09e83911702) (q (ReplayFast.packedGroup 6 0x15671e8e490fce3972023c68f245900ee7a2826f1bd100be2df81a71c2204a45db816a804f009c0178231046a46c2017c5df0afa015491685c523d60284013857d00aa48b42e280570e6e01cc38d857f001a115c679802f23d604e40eb808b0d1e00ec49591b1008e086411587c50dc61b1c030828d0b8e03ac06e4061827215fc2df8005001a30fc4fd81370fca28dc34082ad18aa2a7202bc39501150156013857f0272015c03385af00aa10bc0304057804e16fc2be87370afe023409c805500ae018614587550929015e2178061065e16bc361849a80ab07bc013c2d70e6e009c14980550b8e025202ac57f0b7e009c04f80c70afa0a4c39b80650d7a3e04044404b9f16119c7c240278bb60bfc2df857d0afe020409c8079004e10bc2ef80550b8e029c05183a3245a015c34785c500960a3202ac0790afe15f404080270b7e177c2e28054804f16fc39b869107f2009c012824280ab00340978139010210bc053922d1fee022c347828300aa090c14293a70152011e05591e7008e338a055c0e919c902a64fd87e5026e28dc3408696814f1cdc011828b069a033c3478025047d022e39b800d245a0b34045409f8ebe18e204cca2f0a4a026204dc189021215fc1974099945228bc5198a3505c21cd475a4031806202aa012c031004902260188088812700c43cf4091806212e2047c03108510236018852e811700c42b040878062086a042c031225101ee0188b3080f300c495e4075806205a2039c031063101c60188d8a80df00c461e40698062414a033c03121e90196018900080c700c438f405780621d9200bc031002d015601889ec80a700c478a853e80a300c402f8b30809f19ec09c403b806202fa002c06300761dbc031800518e5013623481388097083c06e404988d604e2021c465027100f620a813880630014390803a805b1aec36e81d48057234c80b40258b820852011c08b051500768ec86511415003e002803a8013372c02b88411ba900160028107001e00ac0048a8f0782282c278856919fd002601585c3005a001400e805300121c8c012800f00460324055851b0b7600f2011c02d000a007401580250046014c00785bb001a072c0048723177a00c428d8252806313d4055402d80560094011802d06662ef2016c0250012003c002801d0b761d2c01680430b1100b600e8005001e014c2dd874b001a00b40188588805b00240078005004a17c42fb821501ce0b740e581d70c32091c1a68048805700940078005003a16ec029802b005a072c025800d006200f2016c005005601342f885f5004a008c007801d0d7e16ec0298b810b8e00b41e183d507a6143c5aa8ff50fbe47b430b84bc805b0014015804d0be2003c00e85af0bea014c00485bb0d7e277c7fa80c70bbe1f02015c00f0012001439183c100a200ac01689de809b007400285bb001e00940048b6300871c8c00680c100e2079461e8549188900f60e5800d04a500ae0078053005500c635f80c10b66088421380688057035c1fb4025801e001400e85bb00121c8c0298391077617ac08c876c801f00140a3800520d600742dd80090e46014c0078391077642840fe87790eda04644ae82fb1fe6108a007c00f000a009410284070be6030400e85bb001a014c758834f0ede00c403c8259173a2e2408a803c801f0034002801d0b76003c01285ff0be60304015876f14c60964002800d14c600742dd874f11a220343f2830480571cbc3958b9b138a0e4c5784025800a079400e81ff000a41ac0128b3316c6001400e802503fe41ac29a8b20804b007400285f300121c8c3a5800d0e3e0bf461e920d004a170c2c44025800a007400487230be6003438f82fd187a48345b1401d801200143918053001a04fc015801d004a1ae42f983c9107a079c0e4836116bd0096002802b0396007409f81d7009e012200ec005004a170c02883c100121c8c00e802d819a0eb2012c02500a6001409f802b08420024391800d0d7217cc1e48b5f028e079a012c02b000a04fc0eb874b005a00943b98066805b072c00688df0ee223440098ecf114900ae0028087027d00260218005005a04fc015872300a60e742d88b6d010e18b42e3800924521da400c4043800a00ac006804d000a00b409f81d700561d0c3a0871500a6003405885ad010e01545af85c7008618842a98111009e055a021c16d0296072c011813f03ae010c0aa811125822c8202ac005005a04fc02990330d72045a026c15308a602c2016c0050d7e1c4c3b4802d0c4a18ac11980988063298c1a78af2805b001421380b080571d049d64009831e25b40c94005800a00240cd4005800a0e7402988f5005600b42e288c51f0221541ef402d878a0ed2015c5c7001200140158053005a0eec1d482f101c6170c3b485270192383404f800d0e961614018872513c21a4c1138561118e1b12018c00d0b0a1c942b0879f077d00ae0028053005600b62e280a8805723d41e183bb05e202945b3400993520016029874b000a00ac1cd802d077619d40188741001209041038580801300b4029800500560e6c1dd867500621c5c1c3800904f20f7a018c633177500b60068065001a00ac018839b048200b4505807b000a1d2c005876f1622298c1c98c4c805b0014015839b00aa00b46f94031806200aa016c02b005a00c616b80050e96) (ReplayFast.packedGroup 6 0x404416e933b0a9200940a9845b0a9a15fc03180d100aa010c279802f004d010e16e8495122e196c0d3804280c71364268876109e6264a02fc025047d010e035804300ce3c02017c043005e3b0a02ac00f037a27bc6f5402f8a023daa013c4d119960ca46998d2104da290a00bc3ef07c100468d3800e800b003c1b3800f2362003c3aa85b5073a149c002808101ee08ec7f688d900221e048509152800b003c3aa85270afe3f94007802700d215fc02f87550d1e1d4429380050b6a0e74006805108b6021c047801707ba12541c089c0804f01a449e820c802b1dcc5688ab9006a149456785e5004d00160078755214216d41ce805f000a154c2f7818c800b003c34780cf0ea2152401287550a4e0e7476a8993000a42841ee83c5023e00bc2bf8fe5001a04f4034922d002616d403e859b0ce2017c1f1849513820b240388015009b019402a804b80c60c84037804b009a3af2037c00f037a010c7614063801e018c0de80431ed5018e025804d1ec90156035806300aa40d467c406580ca29c2035cd331a5233f48a48d0680cb29cc51f806d06c9017e00785b5073a45940078367001e017c8d840479a8a01247ce80471f35017e007868f00d21d443aa85b5073a153c8548547001a149c10680f900d6017c032406d947e0774538405f8326017c4ea406b801e01a42da839d0a9e42a4106861d0d1e1d443aa8547001a014c0f68291052e090499f809303220e04048406580ca2f82031ccf70642349202dc0cf069a0daa027c04f012d014603580628093016c02480511a8d016e02d8d4880d701ac6a1804d1f2901ae02a804b1a8901a62bd800e80cf3e6c7d18f6b0fc63dfa032c069047d018e7cb8d4700863e6a030c003001d01061f183e107220e9409e835b218500ae0158310807739a401d8e610c0e398c024805119b2416c733403b808200ec7338dd91cc5002e0078671190e3bec0308a05001501862bf800e80b701347cf405989da0fc202bc47902710156230813880a3119c09c404b88de04e2023c4730271010623681388077118c09c40378a0e04e201ac445027100ce34081388063162c0b6402f8b164152002c5cd000900b606d802c8057181417540278e62440a012c069042900662e480048023004400c40238a5a0012010c8e3000900561ce85b70109001e29290250e6240c2001c5bf0afe15f409c85df0042000c003813b051607cc3aa88f700c9001e00385c50b8e033c16a40078e6e47dc2be80210006177c09c80470045000e2e285c72332000c0a693828007000c00a82350eaa19c4040857f001a1a443478025001a009c00380210afa15fc2df91a9002604e40158001160627640ee8e34805704dc03340158006001c09c857d0afe009c348868f0029009647b812e802b292c5228a47149e29340e1802a8007000c8d882310102008400385df027215f42bf8027001a48bc74191770c5e042c112803500660ffc6798655005e1b8c0c4825f002a28941b1800116520152001d1b10462020401080070bbe04e42bf80270062000c01281c3006e3e447a88df50076034c11281bb1edd00ee01080070bbe04e42bf840f09562ab47dc81a3010500de003857f004e04e40e180210bbe2ca423184d3081e020c1028aac804b000c09c85df004202048d882310062001c2be80270b7e00147d88fa7165200945238445018600dc72d810b168500de5a081a3168d00963408a4e800715f42bf80270b7e001409c85df004202048d8823100622cac2eb806d004a001c001804b006e2ca437b84671bd212a47d2858d010622141028e5b112a2d143d98b48806f46c41188081027237b47a48fa92362476411283551ed204740cc823c800711b40e184611be23d3403584ad01a606ec1128002806300c401b846d08c237c47a6826f00d500de025803b08ce37b41378f48806300c401b84631f123d1c1378dea806f3e447a8826f1be900c66f78f8d04de3d2a012c0251e5613fc2318f24804b009479384671e45009623684611e590086003857f0fe610ba003c5c50bbe15fc0138945000e031c0a680250042046c07c80311fde1d8422140318042001c063857f0bbe25142df815907861242010c025000e05342bf85df0bb6171409c857d004e16fc39b800d00ae00847f484cf0fbe01447fb80a68043053406381390e6e1d8435d86330f1e00dc7fb84a3006200840678fed004500de006812f02721cdc06f84d10abe01440108457014d0096003814d0afe177c2ed85c5027215f401385bf0e6e0034012807b0ec21afc020803709a20144053922f175a022a028c08d129d00de0068761008204e47fb84c320f2029a012c00d0bb60142003c57f0bbe25142ed85c50b8e16fc39b800d01ba001c052802500be01644a08b5507ea00dc0c4809b247e17bc2f98062806f0d4412785f300dd009605284d110a200dc67986bb1fe9001e2bf85df128a171c2e280dd0bb615f401385bf0fe6469c3388755008e1a3c003823b080a0182003c00d025e04e4002873700ca101c197816b0026019c47380cf004a02641db805b01c210d4003823e80cf004c09c89fb144a0af43f280af2556224444c884f10ea11d40a486ed06622a9a032c00d025e1cdc011839f019e0d545298025042d0186040807f05da136202bc6bf0bb6177c09c80271242287c3ef86910675)))) (q (q (ReplayFast.packedGroup 5 0x2b6c56c804f090d008e1808f0d1b4a3c2c8b9878b1066016433040219296003a00bc00f000e002482d806908820b1c005854b0a9e151c002800d0afe14ec0b28a050a26496c7488341094a473c04e8013002e1d4402980210b2a38847478f191e1236a478d8bf101de45cc32383eb0f16076401440218042336466186d319e900865f880770f161e3441987990042398c0008e65227a19840188e12804344cc4c68d991bc2378c00fc0310cc1005e01d92671a923c7c75d8847051d0046007800700d236740248607008d00260048a4f0012003c2bf84f88013003c0038009084e00140068013192a005c00a875100222b6c51c90a1003e04f2008c00f00d215fc0028007001a004c21380150ea2005c303854b0a8e42840298011146628d45178a3103ba00d401b8f4a8023003c09e8007084e003400980690c0e153c2bf801f159e2aec56c8037006a004200fc2e3000e151c2a5842700a6153c203800503ba4aac19f824d1122053c0d3881b00ea0dcc01683a500b5005e00b8adb02b62b8200bc033095d00568d8800e801300240078007000a1cdc85081a70b361e0a008ce751bde05ec7954009801e003400380090fe60eaa004c00f001a004c0348007192a181c2a780050afe46c4007869101a211f45198a35145e077401a8f4a800f003c002800d0afe01a40088755002e4664040823b046a4a1400a876107360e4400f820d045246140038023004203dc10492511446406c26c850500120c8c00980d10fda01b40ee832116063712003c015003e0e44003401f8fe6003a00ac00f0022005c11d875507c5001e007800d002604f4171800500221d5400b823b0afe4a1404091990d1e1d443388069041a001c00a86c70eda1ee40d683f1092a101401880c909b223640688026802f003c2bf8069002e008400f925b00b1007e00780110d22005c010868f0ea21d543388005001a15fc03490a1002604f41718007002a1b1c3b681ad0062007c1f8400795b628e45608ae102a21794003401f801e00443aa90a1001a01a4347922d00a204f400980cf10121a4400b8671000a15fc06d80c925ae13cc24a802f01a216cc016855f0f82098400f840505860b24026402f801e0044006875500d21a3c91680510d22001424a84f325ae032406d90a1027a004c0678809002e008433880270b6600b42af87c104c2007c20282c3059201ac0258064804f02cc23e8a2d1466184c04c4017801e01a4008868f001a00140a9845b00ba08243aa857f0d22125410683c7002e00bc0138050805f088c0074027801e00340088755092a1d44850800504121a3c034805d041a1a441e3801720ee) (ReplayFast.packedGroup 4 0x1c030839d07ba05cc000801b00724abc348842f00120014839800b800210bc030851301a200ac6a98f25051e3afa002c00f0002001c348842f073a0f8c2938c9507ba0ae406780048013144c09a800101a200ac7cb8e7106023d1a003c527000201842c1800d073a16dc59c81f0800b48bc15180508003003c1b3800f000e151c0008005092a046c07083e10a96259c213863501020024008875100a600841e0805e8013003c0008005000e125408d80e10a96259c0638427010200842a380cf097a1d440128053047d000624a800f000e152c2a3857f0012281400080530ea20052000c00f001a008400b80070a9615fc004905b019e0594748813d00d2496c0a58513094a28141a080050026110400584fd0a9e008c0138bf100ee1e2c3c688330f3200041809133131a36dc6c8801f1b6900060078021002e001c2a7800909fa416c0058069088215fc00680cf140a0d0428984a524b6052c2a581651d2204f40098023004e0004323913d005202f4020402983ba391a013c00d00260b8c18780cf000e153c203853b00ae212440e802719be00046698ccd19c2011403684e3063e0dcc8b884132139009e1808ced0da632f2011c0231a160c046684023819e496c28984a5004600047128e1d1c4e45cc323806d07d6138c3c581dd1066)) (q (ReplayFast.packedGroup 3 0x21d482190a30d2200646314007801e125400180050002428439b8135019e09642cd8a4f15b62acc01e81dd08a900160028a3900071dcc0078135000600048508a7f05c6001455587370b36002424a8007007a2b3a003c13500022aac22a8acf026a07740034009801e000c5184007801e0004555813515d62cf408a8c95167600f43674005873a0f8c0028007050e00241ce800d00020802004c00f073a0f8c0028001045e4aba002c39d07c60b5c0078007073a0f8c00080051c1a039446c91db04764aba002c00f000a001c030851302e6003400092af0d2210bc004813101fa0344015800b1aa600fc7a34005801e) (q (ReplayFast.packedGroup 1 0x46c433890a1022a1c0400487050e0e0b7c17182590a82282c07a88730d8e07ec00e88a30c862f52004c00f026a001408a800323621134182803d1026) (ReplayFast.packedGroup 0 0x3c1b38003000e00140008ab2800b003c0018135000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31955 : (runProg 6 (evenMask 217) (s31955,get4 s31955 0) p31955).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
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
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h8 h12 h64 h76 h80 h84 h96 h100 h108 h111 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u47 := (R u111 Z2401 111)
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
  have good : Claims4 f s31955 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3546,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z940 u20 20),(R Z4664 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1703 65),(R Z5681 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2551 121),Z7042,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3733,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1109,(R (R Z4820 u12 12) u76 76),Z1109,Z1109⟩,⟨Z1879,(R Z5850 u120 120),Z1879,Z1879⟩,⟨Z2678,(R Z7173 u80 80),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4006 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1302,(R (R Z4999 u100 100) u120 120),Z1302,Z1302⟩,⟨Z2041,(R Z6764 u80 80),Z2041,Z2041⟩,⟨(R u57 Z2941 57),Z7378,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4305,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1485,Z5413,Z1485,Z1485⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6905,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3326,Z7695,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3594,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1002 84),(R Z4723 u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1743,(R (R Z5702 u100 100) u120 120),Z1743,Z1743⟩,⟨Z2602,(R Z7072 u80 80),Z2602,Z2602⟩⟩,⟨⟨Z285,Z3787,Z285,Z285⟩,⟨(R u7 Z1132 7),(R (R Z4853 u12 12) u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1921,Z6162,Z1921,Z1921⟩,⟨Z2748,Z7216,Z2748,Z2748⟩⟩,⟨⟨Z476,(R (R Z4030 u12 12) u76 76),Z476,Z476⟩,⟨Z1349,(R Z5251 u100 100),Z1349,Z1349⟩,⟨(R u57 Z2089 57),Z6801,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7454 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4484 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1545 126),Z5474,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u111 Z2336 111),Z6930,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3380,Z7774,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3645,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1018 84),(R (R (R Z4772 u12 12) u76 76) u100 100),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1770,Z5761,Z1770,Z1770⟩,⟨Z2634,Z7096,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z318 71),Z3833,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z4873 u12 12) u76 76) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1959,Z6720,Z1959,Z1959⟩,⟨(R u126 Z2816 126),Z7270,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z535,Z4108,Z535,Z535⟩,⟨Z1388,Z5298,Z1388,Z1388⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6839,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7520,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u1 Z825 1),Z4528,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u127 (R u96 Z1586 96) 127),(R Z5527 u100 100),(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,⟨(R u111 Z2432 111),Z6963,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3677,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1073,(R (R Z4795 u12 12) u76 76),Z1073,Z1073⟩,⟨Z1819,Z5803,Z1819,Z1819⟩,⟨Z2658,Z7129,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z3895 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1239 57),(R (R (R Z4895 u12 12) u76 76) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1987 7),Z6742,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 Z2868 127),Z7322,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z632,Z4227,Z632,Z632⟩,⟨(R u96 (R u84 Z1431 84) 96),(R (R Z5360 u100 100) u120 120),(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R u111 (R u108 Z2216 108) 111),Z6885,(R u111 (R u108 Z2216 108) 111),(R u111 (R u108 Z2216 108) 111)⟩,⟨(R u126 Z3208 126),Z7595,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z887 u20 20),(R Z4612 u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R Z5659 u100 100),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R u108 Z2491 108),Z6994,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3551,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z945 84),(R Z4684 u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1713,(R Z5685 u100 100),Z1713,Z1713⟩,⟨Z2570,Z7052,Z2570,Z2570⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3739,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1115,(R (R (R Z4838 u12 12) u76 76) u100 100),Z1115,Z1115⟩,⟨Z1895,(R Z5857 u120 120),Z1895,Z1895⟩,⟨(R Z2691 u20 20),Z7177,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4011 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5026 u120 120),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2052 u8 8),Z6777,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7401 u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z699 u80 80),Z4351,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R Z1496 u125 125),(R Z5428 u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6912,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3341,Z7707,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3608,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1006 84),(R (R Z4736 u12 12) u76 76),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1756,(R Z5722 u120 120),Z1756,Z1756⟩,⟨Z2610,(R Z7077 u80 80),Z2610,Z2610⟩⟩,⟨⟨Z290,Z3803,Z290,Z290⟩,⟨(R u7 Z1141 7),(R (R Z4860 u12 12) u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1928,Z6422,Z1928,Z1928⟩,⟨Z2758,Z7225,Z2758,Z2758⟩⟩,⟨⟨Z486,(R (R Z4036 u12 12) u76 76),Z486,Z486⟩,⟨Z1369,Z5266,Z1369,Z1369⟩,⟨(R u57 Z2099 57),Z6813,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3018,(R Z7468 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z748 71),(R Z4492 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1574 u32 32),Z5486,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u126 Z2382 126),(R Z6936 u80 80),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3386,Z7801,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3653,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1022 84),(R (R Z4777 u12 12) u76 76),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1788,(R Z5771 u120 120),Z1788,Z1788⟩,⟨Z2642,Z7105,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z322 71),Z3840,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,(R (R Z4878 u12 12) u76 76),Z1182,Z1182⟩,⟨Z1966,Z6725,Z1966,Z1966⟩,⟨Z2826,Z7285,Z2826,Z2826⟩⟩,⟨⟨(R Z543 u76 76),Z4116,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1392,(R Z5304 u120 120),Z1392,Z1392⟩,⟨(R u108 Z2166 108),Z6846,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u121 Z3060 121),Z7544,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4543 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u127 Z1592 127),(R Z5539 u120 120),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u127 (R u111 Z2439 111) 127),Z6970,(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩,Z3452⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3691,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,(R (R Z4802 u12 12) u76 76),Z1077,Z1077⟩,⟨Z1825,(R Z5814 u120 120),Z1825,Z1825⟩,⟨Z2662,Z7135,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z3974 u12 12) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1250 57),(R (R (R Z4901 u12 12) u76 76) u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u71 Z2007 71),Z6748,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2884,Z7333,Z2884,Z2884⟩⟩,⟨⟨Z646,(R Z4243 u120 120),Z646,Z646⟩,⟨Z1447,(R Z5379 u120 120),Z1447,Z1447⟩,⟨(R u111 (R u108 Z2222 108) 111),Z6889,(R u111 (R u108 Z2222 108) 111),(R u111 (R u108 Z2222 108) 111)⟩,⟨(R u127 (R u111 Z3256 111) 127),Z7610,(R u127 (R u111 Z3256 111) 127),(R u127 (R u111 Z3256 111) 127)⟩⟩,⟨⟨Z899,Z4626,Z899,Z899⟩,⟨(R u1 Z1666 1),(R Z5664 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),Z7009,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3568,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z952 84),Z4695,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1724,(R Z5691 u100 100),Z1724,Z1724⟩,⟨(R Z2584 u58 58),Z7057,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3775,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1121,(R (R (R Z4842 u12 12) u76 76) u100 100),Z1121,Z1121⟩,⟨Z1900,(R Z5869 u120 120),Z1900,Z1900⟩,⟨(R u84 Z2707 84),(R Z7195 u80 80),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z440,(R (R Z4018 u12 12) u76 76),Z440,Z440⟩,⟨Z1336,(R Z5044 u120 120),Z1336,Z1336⟩,⟨Z2071,(R Z6786 u80 80),Z2071,Z2071⟩,⟨(R u121 Z2953 121),(R Z7413 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z703,(R Z4411 u120 120),Z703,Z703⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5447 u100 100),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6918,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3355,Z7725,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1010 84),(R (R Z4744 u12 12) u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1760 u100 100),Z5736,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2619,Z7085,Z2619,Z2619⟩⟩,⟨⟨Z296,Z3809,Z296,Z296⟩,⟨(R u7 Z1148 7),(R (R Z4864 u12 12) u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6666,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2767 u125 125),Z7243,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4041 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1375,Z5275,Z1375,Z1375⟩,⟨(R u121 Z2119 121),Z6821,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3032 57),Z7491,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z780 u8 8) u12 12),(R (R Z4503 u100 100) u120 120),(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨(R (R Z1578 u32 32) u63 63),(R Z5503 u120 120),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R u126 Z2390 126),(R Z6941 u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3415,Z7810,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3661,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1032,(R (R Z4782 u12 12) u76 76),Z1032,Z1032⟩,⟨Z1803,Z5784,Z1803,Z1803⟩,⟨Z2646,Z7113,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z327 71),Z3859,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u32 32),(R (R Z4884 u12 12) u76 76),(R (R (R Z1207 u8 8) u20 20) u32 32),(R (R (R Z1207 u8 8) u20 20) u32 32)⟩,⟨Z1972,(R Z6733 u80 80),Z1972,Z1972⟩,⟨Z2848,(R Z7296 u80 80),Z2848,Z2848⟩⟩,⟨⟨Z609,(R Z4208 u100 100),Z609,Z609⟩,⟨(R (R (R Z1415 u12 12) u20 20) u32 32),Z5322,(R (R (R Z1415 u12 12) u20 20) u32 32),(R (R (R Z1415 u12 12) u20 20) u32 32)⟩,⟨Z2180,Z6857,Z2180,Z2180⟩,⟨(R u108 Z3105 108),Z7559,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u65 Z853 65),Z4564,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u127 Z1598 127),(R Z5569 u120 120),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u127 (R u111 Z2444 111) 127),Z6977,(R u127 (R u111 Z2444 111) 127),(R u127 (R u111 Z2444 111) 127)⟩,Z3469⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3710,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4807 u12 12) u76 76),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1834,(R Z5832 u120 120),Z1834,Z1834⟩,⟨Z2666,Z7147,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z3983 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),Z4961,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2016 71),Z6752,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2888,Z7342,Z2888,Z2888⟩⟩,⟨⟨Z651,Z4271,Z651,Z651⟩,⟨(R (R Z1469 u30 30) u61 61),Z5388,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u111 Z2226 111),Z6893,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7633,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u84 Z904 84),(R Z4639 u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1680,(R Z5668 u100 100),Z1680,Z1680⟩,⟨(R u121 Z2535 121),Z7020,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3586,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z998 84),(R Z4711 u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1732,(R Z5696 u100 100),Z1732,Z1732⟩,⟨Z2590,Z7063,Z2590,Z2590⟩⟩,⟨⟨(R Z268 u8 8),Z3782,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1126,(R (R (R (R Z4846 u12 12) u76 76) u100 100) u120 120),Z1126,Z1126⟩,⟨Z1909,Z6094,Z1909,Z1909⟩,⟨(R (R Z2740 u54 54) u61 61),Z7208,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4023 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1341,(R Z5219 u120 120),Z1341,Z1341⟩,⟨(R (R Z2081 u100 100) u120 120),Z6795,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u121 Z2961 121),(R Z7446 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4471 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 (R u96 Z1539 96) 126),Z5466,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R u111 Z2325 111),Z6922,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3373,Z7746,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z35,Z3635,Z35,Z35⟩,⟨(R u84 Z1014 84),(R (R (R Z4748 u12 12) u76 76) u120 120),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R Z1764 u100 100),(R Z5750 u120 120),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2629,Z7089,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z314 7),Z3825,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1163 71),(R (R Z4869 u12 12) u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1953,Z6715,Z1953,Z1953⟩,⟨(R u126 Z2803 126),Z7252,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z514 u12 12),Z4067,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1384,Z5290,Z1384,Z1384⟩,⟨Z2131,Z6829,Z2131,Z2131⟩,⟨(R u121 Z3046 121),Z7507,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z811,Z4515,Z811,Z811⟩,⟨(R u96 Z1582 96),(R Z5523 u100 100),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2396,Z6954,Z2396,Z2396⟩,⟨Z3427,Z7835,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3671,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1051,(R (R Z4790 u12 12) u76 76),Z1051,Z1051⟩,⟨(R Z1814 u100 100),Z5794,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2652,Z7122,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z331 71),Z3866,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1220 84),(R (R Z4889 u12 12) u76 76),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1976,Z6738,Z1976,Z1976⟩,⟨(R u127 Z2862 127),Z7310,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z625,Z4218,Z625,Z625⟩,⟨(R u96 Z1421 96),(R Z5352 u100 100),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2209,Z6867,Z2209,Z2209⟩,⟨(R u126 Z3204 126),Z7589,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z869,(R Z4580 u120 120),Z869,Z869⟩,⟨(R u96 Z1643 96),(R Z5655 u100 100),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u64 Z2474 64),Z6987,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3473⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3716,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1103,(R (R (R Z4814 u12 12) u76 76) u100 100),Z1103,Z1103⟩,⟨(R Z1844 u44 44),(R Z5844 u120 120),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2671,Z7157,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z3992 u12 12) u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1279 121),(R Z4991 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2022 71),Z6757,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u64 Z2898 64),Z7360,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z657,Z4295,Z657,Z657⟩,⟨(R Z1473 u61 61),Z5401,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u108 Z2269 108),Z6899,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3319,Z7660,Z3319,Z3319⟩⟩,⟨⟨Z915,Z4659,Z915,Z915⟩,⟨(R u65 Z1695 65),(R Z5674 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2544 121),Z7036,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3547,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z941 u20 20),Z4668,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u65 Z1704 65),(R Z5682 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2556,Z7046,Z2556,Z2556⟩⟩,⟨⟨Z194,Z3735,Z194,Z194⟩,⟨Z1110,(R (R Z4821 u12 12) u76 76),Z1110,Z1110⟩,⟨Z1883,Z5853,Z1883,Z1883⟩,⟨Z2680,Z7174,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4007 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5000 u100 100),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2042,Z6769,Z2042,Z2042⟩,⟨(R u57 Z2945 57),Z7381,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z683,Z4307,Z683,Z683⟩,⟨Z1487,(R Z5415 u120 120),Z1487,Z1487⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6906,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3331,Z7698,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3595,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1003 84),(R Z4724 u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1744,(R Z5703 u100 100),Z1744,Z1744⟩,⟨Z2605,(R Z7073 u80 80),Z2605,Z2605⟩⟩,⟨⟨Z287,Z3789,Z287,Z287⟩,⟨(R u7 Z1135 7),(R (R (R Z4856 u12 12) u76 76) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1923,Z6246,Z1923,Z1923⟩,⟨Z2749,Z7217,Z2749,Z2749⟩⟩,⟨⟨Z483,(R (R Z4032 u12 12) u76 76),Z483,Z483⟩,⟨Z1355,(R Z5252 u100 100),Z1355,Z1355⟩,⟨(R u57 Z2091 57),Z6808,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7461 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4487 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1546 126),Z5476,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2346 u125 125),Z6931,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3382,Z7777,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3647,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1019 84),(R (R Z4773 u12 12) u76 76),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1771,(R Z5765 u120 120),Z1771,Z1771⟩,⟨Z2635,Z7097,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z319 71),Z3835,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),(R (R Z4874 u12 12) u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1960,Z6721,Z1960,Z1960⟩,⟨(R u126 Z2818 126),Z7273,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z538,(R Z4111 u120 120),Z538,Z538⟩,⟨Z1389,Z5299,Z1389,Z1389⟩,⟨(R (R Z2161 u46 46) u58 58),Z6840,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7537,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u1 Z827 1),Z4531,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u127 (R u96 Z1588 96) 127),(R Z5528 u100 100),(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨(R u127 (R u111 Z2433 111) 127),Z6964,(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩,Z3446⟩⟩,⟨⟨⟨Z88,Z3679,Z88,Z88⟩,⟨Z1074,(R (R (R Z4796 u12 12) u76 76) u120 120),Z1074,Z1074⟩,⟨Z1821,(R Z5804 u120 120),Z1821,Z1821⟩,⟨Z2659,Z7130,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z364 71),Z3911,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1242 57),(R (R Z4896 u12 12) u76 76),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1990 7),Z6743,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 Z2869 127),Z7325,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z635,Z4231,Z635,Z635⟩,⟨(R u96 Z1433 96),(R Z5361 u100 100),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u108 Z2217 108),(R Z6886 u80 80),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u126 Z3209 126),Z7596,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u84 Z892 84),Z4614,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z5660 u100 100) u120 120),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z2507,Z6995,Z2507,Z2507⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3563,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z947 84),Z4686,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1714,(R Z5687 u100 100),Z1714,Z1714⟩,⟨Z2576,Z7054,Z2576,Z2576⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3741,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1116,(R (R (R Z4839 u12 12) u76 76) u100 100),Z1116,Z1116⟩,⟨Z1897,Z5858,Z1897,Z1897⟩,⟨Z2694,Z7178,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4012 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1322,(R Z5033 u120 120),Z1322,Z1322⟩,⟨(R Z2053 u8 8),(R Z6779 u80 80),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u121 Z2949 121),(R Z7404 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z700 u80 80),(R Z4359 u120 120),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R Z1497 u125 125),(R Z5443 u100 100),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2295,Z6915,Z2295,Z2295⟩,⟨Z3351,Z7710,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3609,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1007 84),(R (R (R Z4739 u12 12) u76 76) u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1757,Z5723,Z1757,Z1757⟩,⟨Z2611,(R Z7081 u80 80),Z2611,Z2611⟩⟩,⟨⟨Z293,Z3805,Z293,Z293⟩,⟨(R u7 Z1143 7),(R (R Z4861 u12 12) u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1931,Z6602,Z1931,Z1931⟩,⟨Z2761,Z7226,Z2761,Z2761⟩⟩,⟨⟨(R Z487 u76 76),(R (R (R Z4038 u12 12) u76 76) u120 120),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1370,Z5268,Z1370,Z1370⟩,⟨(R u121 Z2112 121),Z6816,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3020 57),(R Z7469 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z4495 u100 100),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R (R Z1575 u32 32) u63 63),(R Z5491 u120 120),(R (R Z1575 u32 32) u63 63),(R (R Z1575 u32 32) u63 63)⟩,⟨(R u126 Z2384 126),(R Z6937 u80 80),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3388,Z7803,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3654,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,(R (R Z4778 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1790,Z5772,Z1790,Z1790⟩,⟨Z2643,Z7106,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z324 71),Z3841,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u32 32),(R (R (R Z4880 u12 12) u76 76) u120 120),(R (R (R Z1203 u8 8) u20 20) u32 32),(R (R (R Z1203 u8 8) u20 20) u32 32)⟩,⟨Z1968,Z6726,Z1968,Z1968⟩,⟨Z2832,(R Z7293 u80 80),Z2832,Z2832⟩⟩,⟨⟨(R Z544 u76 76),Z4191,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1393,(R Z5307 u120 120),Z1393,Z1393⟩,⟨(R u108 Z2173 108),Z6849,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3071,Z7547,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z847 65),Z4547,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u127 Z1594 127),(R Z5548 u120 120),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u111 Z2440 111),Z6972,(R u111 Z2440 111),(R u111 Z2440 111)⟩,Z3454⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3696,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,(R (R Z4803 u12 12) u76 76),Z1079,Z1079⟩,⟨Z1828,(R Z5820 u120 120),Z1828,Z1828⟩,⟨Z2663,Z7140,Z2663,Z2663⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z3975 u12 12) u76 76),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u121 Z1265 121),Z4930,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2010 71),(R Z6749 u80 80),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2885,Z7334,Z2885,Z2885⟩⟩,⟨⟨Z647,Z4247,Z647,Z647⟩,⟨Z1459,Z5380,Z1459,Z1459⟩,⟨(R u108 Z2223 108),Z6890,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 (R u111 Z3257 111) 127),Z7613,(R u127 (R u111 Z3257 111) 127),(R u127 (R u111 Z3257 111) 127)⟩⟩,⟨⟨(R u84 Z901 84),Z4627,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u1 Z1672 1),(R Z5665 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2521 57),Z7011,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3569,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z958,(R Z4699 u120 120),Z958,Z958⟩,⟨Z1725,(R Z5693 u100 100),Z1725,Z1725⟩,⟨(R (R Z2585 u54 54) u58 58),Z7058,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3776,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1123,(R (R (R Z4843 u12 12) u76 76) u100 100),Z1123,Z1123⟩,⟨Z1903,Z6002,Z1903,Z1903⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z7200 u80 80),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨Z457,(R (R Z4019 u12 12) u76 76),Z457,Z457⟩,⟨Z1337,(R Z5048 u120 120),Z1337,Z1337⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z6788 u80 80),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u121 Z2955 121),(R Z7416 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z704 u80 80),(R Z4412 u120 120),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u126 Z1533 126),(R (R Z5451 u100 100) u120 120),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6919,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3357,Z7739,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1011 84),(R (R Z4745 u12 12) u76 76),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z1761 u100 100),Z5739,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2620,Z7086,Z2620,Z2620⟩⟩,⟨⟨Z297,Z3818,Z297,Z297⟩,⟨(R u7 Z1149 7),(R (R (R Z4865 u12 12) u76 76) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6682,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2769 u125 125),Z7246,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z491,(R (R Z4042 u12 12) u76 76),Z491,Z491⟩,⟨Z1376,Z5278,Z1376,Z1376⟩,⟨(R u121 Z2123 121),Z6824,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3033 57),Z7496,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z782 u8 8) u32 32),(R (R Z4504 u100 100) u120 120),(R (R Z782 u8 8) u32 32),(R (R Z782 u8 8) u32 32)⟩,⟨(R Z1579 u63 63),(R Z5506 u120 120),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 Z2391 126),Z6949,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3417,Z7817,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3663,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1044,(R (R Z4784 u12 12) u76 76),Z1044,Z1044⟩,⟨Z1805,(R Z5786 u120 120),Z1805,Z1805⟩,⟨Z2647,Z7116,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z328 71),Z3861,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u96 Z1210 96),(R (R Z4885 u12 12) u76 76),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z1973,Z6734,Z1973,Z1973⟩,⟨(R Z2849 u63 63),(R Z7297 u80 80),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z615,Z4211,Z615,Z615⟩,⟨(R (R Z1416 u20 20) u32 32),(R Z5324 u120 120),(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,⟨Z2187,Z6858,Z2187,Z2187⟩,⟨(R u108 Z3107 108),Z7568,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z854 65),Z4571,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u96 Z1633 96),(R Z5574 u120 120),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u127 (R u111 Z2446 111) 127),Z6980,(R u127 (R u111 Z2446 111) 127),(R u127 (R u111 Z2446 111) 127)⟩,Z3470⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3712,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4809 u12 12) u76 76),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1837,(R Z5835 u120 120),Z1837,Z1837⟩,⟨Z2667,Z7150,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z3984 u12 12) u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1274 121),(R Z4963 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u111 (R u71 Z2018 71) 111),Z6753,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u64 Z2895 64),Z7346,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨Z652,Z4275,Z652,Z652⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5394 u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u111 Z2232 111),Z6894,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7636,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u84 Z905 84),Z4644,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1689 65),(R (R Z5669 u100 100) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2538 121),Z7021,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z999 84),(R Z4712 u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1734,(R Z5698 u100 100),Z1734,Z1734⟩,⟨Z2596,Z7067,Z2596,Z2596⟩⟩,⟨⟨(R Z269 u8 8),Z3783,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1127,(R (R (R Z4847 u12 12) u76 76) u100 100),Z1127,Z1127⟩,⟨Z1914,Z6106,Z1914,Z1914⟩,⟨(R (R Z2741 u54 54) u61 61),Z7210,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4026 u12 12) u76 76),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1343,(R Z5247 u100 100),Z1343,Z1343⟩,⟨(R (R Z2082 u100 100) u120 120),Z6796,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u121 Z2962 121),(R Z7447 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4475 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5468,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2330,Z6925,Z2330,Z2330⟩,⟨Z3375,Z7749,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3641,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1015 84),(R (R Z4749 u12 12) u76 76),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1765,Z5754,Z1765,Z1765⟩,⟨Z2630,Z7090,Z2630,Z2630⟩⟩,⟨⟨(R u7 Z315 7),Z3827,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),(R (R Z4870 u12 12) u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1954,(R Z6716 u80 80),Z1954,Z1954⟩,⟨(R u126 Z2806 126),Z7255,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R Z515 u12 12),Z4078,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1385,Z5293,Z1385,Z1385⟩,⟨Z2136,Z6831,Z2136,Z2136⟩,⟨(R u121 Z3047 121),Z7510,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4520,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u127 (R u96 Z1583 96) 127),(R Z5524 u100 100),(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨(R u111 Z2428 111),Z6957,(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3672,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1058,(R (R Z4792 u12 12) u76 76),Z1058,Z1058⟩,⟨(R Z1815 u100 100),Z5798,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2655,Z7123,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z332 71),Z3868,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u96 Z1222 96),(R (R (R Z4891 u12 12) u76 76) u120 120),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z1977,Z6739,Z1977,Z1977⟩,⟨Z2863,Z7313,Z2863,Z2863⟩⟩,⟨⟨Z626,Z4220,Z626,Z626⟩,⟨(R u84 Z1422 84),(R Z5353 u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2210 u44 44) u47 47),Z6869,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u126 Z3205 126),Z7590,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z873,Z4583,Z873,Z873⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5656 u100 100),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u111 (R u108 Z2481 108) 111),Z6990,(R u111 (R u108 Z2481 108) 111),(R u111 (R u108 Z2481 108) 111)⟩,Z3489⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3718,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1105,(R (R Z4816 u12 12) u76 76),Z1105,Z1105⟩,⟨Z1871,Z5845,Z1871,Z1871⟩,⟨Z2672,Z7158,Z2672,Z2672⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z3995 u12 12) u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1280 121),(R Z4992 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 (R u71 Z2023 71) 111),Z6758,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R Z2901 u54 54),Z7370,(R Z2901 u54 54),(R Z2901 u54 54)⟩⟩,⟨⟨Z663,Z4299,Z663,Z663⟩,⟨Z1475,(R Z5405 u120 120),Z1475,Z1475⟩,⟨(R u108 Z2271 108),Z6900,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3321,Z7662,Z3321,Z3321⟩⟩,⟨⟨Z917,Z4660,Z917,Z917⟩,⟨(R u65 Z1698 65),(R (R Z5677 u100 100) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),Z7037,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3548,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z942 u20 20),Z4679,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1706,(R Z5683 u100 100),Z1706,Z1706⟩,⟨Z2560,Z7047,Z2560,Z2560⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3737,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1112,(R (R (R Z4823 u12 12) u76 76) u120 120),Z1112,Z1112⟩,⟨Z1893,(R Z5854 u120 120),Z1893,Z1893⟩,⟨Z2683,Z7175,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4008 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5009 u120 120),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2044,Z6772,Z2044,Z2044⟩,⟨(R u57 Z2946 57),Z7386,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z686,Z4308,Z686,Z686⟩,⟨Z1490,Z5424,Z1490,Z1490⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6909,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3335,Z7705,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3596,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1004 84),(R (R Z4734 u12 12) u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1746,(R (R Z5705 u100 100) u120 120),Z1746,Z1746⟩,⟨Z2607,(R Z7075 u80 80),Z2607,Z2607⟩⟩,⟨⟨Z288,Z3799,Z288,Z288⟩,⟨(R u7 Z1137 7),(R (R Z4857 u12 12) u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1924,(R Z6322 u80 80),Z1924,Z1924⟩,⟨Z2755,Z7220,Z2755,Z2755⟩⟩,⟨⟨Z484,(R (R Z4034 u12 12) u76 76),Z484,Z484⟩,⟨Z1358,Z5258,Z1358,Z1358⟩,⟨(R u57 Z2095 57),Z6810,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7463 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4488 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1553,(R Z5478 u120 120),Z1553,Z1553⟩,⟨(R u126 Z2377 126),(R Z6932 u80 80),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3384,Z7797,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3649,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1020 84),(R (R Z4774 u12 12) u76 76),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1773,Z5766,Z1773,Z1773⟩,⟨Z2637,Z7100,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z320 71),Z3837,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),(R (R Z4876 u12 12) u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1962,Z6723,Z1962,Z1962⟩,⟨(R Z2821 u120 120),Z7276,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4112 u120 120),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1390,(R Z5300 u120 120),Z1390,Z1390⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6841,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3058 121),Z7539,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4535,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u127 (R u96 Z1589 96) 127),(R (R Z5529 u100 100) u120 120),(R u127 (R u96 Z1589 96) 127),(R u127 (R u96 Z1589 96) 127)⟩,⟨(R u127 (R u111 Z2435 111) 127),Z6966,(R u127 (R u111 Z2435 111) 127),(R u127 (R u111 Z2435 111) 127)⟩,Z3447⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3689,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1075,(R (R Z4797 u12 12) u76 76),Z1075,Z1075⟩,⟨Z1822,(R Z5808 u120 120),Z1822,Z1822⟩,⟨Z2660,Z7131,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z366 71),Z3931,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1244 57),(R (R (R Z4898 u12 12) u76 76) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u7 Z1993 7),Z6746,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2874 u120 120),Z7326,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z637,Z4239,Z637,Z637⟩,⟨(R u84 Z1435 84),(R Z5370 u120 120),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 Z2219 108),Z6887,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7605,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u84 Z894 84),Z4615,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1659,(R Z5661 u100 100),Z1659,Z1659⟩,⟨(R u57 Z2509 57),Z6999,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3564,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z948 84),Z4687,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1720,(R Z5689 u100 100),Z1720,Z1720⟩,⟨(R (R Z2581 u54 54) u58 58),Z7055,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3756,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1118,(R (R (R Z4840 u12 12) u76 76) u100 100),Z1118,Z1118⟩,⟨Z1898,(R Z5860 u120 120),Z1898,Z1898⟩,⟨(R u84 Z2696 84),Z7181,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4014 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1326,(R Z5039 u120 120),Z1326,Z1326⟩,⟨(R Z2055 u8 8),(R Z6783 u80 80),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u121 Z2951 121),(R Z7405 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z701 u80 80),Z4399,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R Z1498 u125 125),(R Z5444 u100 100),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6916,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3352,Z7713,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3610,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1008 84),(R (R Z4740 u12 12) u76 76),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1758,(R Z5729 u120 120),Z1758,Z1758⟩,⟨Z2612,Z7083,Z2612,Z2612⟩⟩,⟨⟨Z294,Z3806,Z294,Z294⟩,⟨(R u7 Z1145 7),(R (R Z4862 u12 12) u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1937,Z6622,Z1937,Z1937⟩,⟨Z2764,Z7227,Z2764,Z2764⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4039 u12 12) u76 76) u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1372,Z5270,Z1372,Z1372⟩,⟨(R u121 Z2115 121),Z6818,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3021 57),(R Z7472 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R Z4499 u100 100),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R (R Z1576 u32 32) u63 63),Z5492,(R (R Z1576 u32 32) u63 63),(R (R Z1576 u32 32) u63 63)⟩,⟨(R u126 Z2386 126),(R Z6938 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3390,Z7806,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3656,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1025,(R (R Z4779 u12 12) u76 76),Z1025,Z1025⟩,⟨Z1791,(R Z5776 u120 120),Z1791,Z1791⟩,⟨Z2644,Z7107,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z325 71),Z3854,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1205 u8 8) u20 20),(R (R Z4881 u12 12) u76 76),(R (R Z1205 u8 8) u20 20),(R (R Z1205 u8 8) u20 20)⟩,⟨Z1969,Z6731,Z1969,Z1969⟩,⟨(R Z2846 u63 63),(R Z7294 u80 80),(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨Z545,Z4200,Z545,Z545⟩,⟨Z1394,(R Z5310 u120 120),Z1394,Z1394⟩,⟨(R u108 Z2175 108),Z6854,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u64 Z3076 64),Z7550,(R u64 Z3076 64),(R u64 Z3076 64)⟩⟩,⟨⟨(R u65 Z849 65),Z4548,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u127 Z1595 127),(R Z5556 u120 120),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u127 (R u111 Z2441 111) 127),Z6974,(R u127 (R u111 Z2441 111) 127),(R u127 (R u111 Z2441 111) 127)⟩,Z3455⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3707,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,(R (R Z4804 u12 12) u76 76),Z1082,Z1082⟩,⟨Z1830,Z5821,Z1830,Z1830⟩,⟨Z2664,Z7145,Z2664,Z2664⟩⟩,⟨⟨Z387,(R (R Z3976 u12 12) u76 76),Z387,Z387⟩,⟨(R u121 Z1268 121),(R Z4934 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u111 (R u71 Z2012 71) 111),Z6750,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u64 Z2886 64),Z7336,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z649,Z4248,Z649,Z649⟩,⟨Z1461,Z5383,Z1461,Z1461⟩,⟨(R u108 Z2224 108),Z6891,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7616,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u84 Z902 84),Z4631,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u1 Z1674 1),(R Z5666 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2522 57),Z7014,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3570,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z969,Z4703,Z969,Z969⟩,⟨Z1726,(R Z5694 u100 100),Z1726,Z1726⟩,⟨(R (R Z2586 u54 54) u58 58),Z7061,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z247,Z3778,Z247,Z247⟩,⟨Z1124,(R (R (R Z4844 u12 12) u76 76) u100 100),Z1124,Z1124⟩,⟨Z1905,Z6010,Z1905,Z1905⟩,⟨Z2719,Z7203,Z2719,Z2719⟩⟩,⟨⟨Z459,(R (R Z4020 u12 12) u76 76),Z459,Z459⟩,⟨Z1339,(R Z5051 u120 120),Z1339,Z1339⟩,⟨(R Z2078 u100 100),(R Z6791 u80 80),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z2956 121),(R Z7427 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z705,Z4415,Z705,Z705⟩,⟨(R u126 Z1535 126),(R Z5461 u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2321 u47 47) u61 61),Z6920,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3359,Z7741,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3627,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1012 84),(R (R Z4746 u12 12) u76 76),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1762 u100 100),(R Z5744 u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2623,Z7087,Z2623,Z2623⟩⟩,⟨⟨Z298,Z3823,Z298,Z298⟩,⟨(R u71 Z1158 71),(R (R Z4866 u12 12) u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6713,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2770 u125 125),Z7247,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4043 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1378,(R Z5282 u120 120),Z1378,Z1378⟩,⟨(R u121 Z2125 121),Z6827,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3034 57),Z7499,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u32 32),(R Z4507 u100 100),(R (R (R Z783 u8 8) u12 12) u32 32),(R (R (R Z783 u8 8) u12 12) u32 32)⟩,⟨(R u96 Z1580 96),(R Z5521 u100 100),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u126 Z2393 126),Z6952,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3422,Z7818,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3665,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1046,(R (R (R Z4787 u12 12) u76 76) u100 100),Z1046,Z1046⟩,⟨Z1808,Z5789,Z1808,Z1808⟩,⟨Z2649,Z7117,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z329 71),Z3862,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u96 (R u84 Z1213 84) 96),(R (R (R Z4886 u12 12) u76 76) u120 120),(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨Z1974,Z6735,Z1974,Z1974⟩,⟨(R Z2850 u63 63),(R Z7300 u80 80),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z620,Z4212,Z620,Z620⟩,⟨(R (R (R Z1419 u12 12) u20 20) u32 32),Z5325,(R (R (R Z1419 u12 12) u20 20) u32 32),(R (R (R Z1419 u12 12) u20 20) u32 32)⟩,⟨Z2189,Z6861,Z2189,Z2189⟩,⟨(R u108 Z3117 108),Z7578,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u65 Z856 65),Z4575,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u96 Z1634 96),(R Z5578 u120 120),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u111 Z2449 111),Z6982,(R u111 Z2449 111),(R u111 Z2449 111)⟩,Z3471⟩⟩,⟨⟨⟨Z141,Z3713,Z141,Z141⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z4810 u12 12) u76 76) u120 120),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1839 u44 44),(R Z5840 u120 120),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2668,Z7153,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z3988 u12 12) u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1276 121),Z4964,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2019 71),Z6754,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u64 Z2896 64),Z7355,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z653,Z4287,Z653,Z653⟩,⟨(R (R Z1471 u30 30) u61 61),Z5395,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u111 Z2233 111),Z6895,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3317,Z7641,Z3317,Z3317⟩⟩,⟨⟨(R u84 Z906 84),Z4651,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1692 65),(R Z5670 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),Z7029,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1000 84),Z4715,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1735,(R (R Z5699 u100 100) u120 120),Z1735,Z1735⟩,⟨Z2598,(R Z7068 u80 80),Z2598,Z2598⟩⟩,⟨⟨(R Z270 u8 8),Z3784,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1128,(R (R Z4849 u12 12) u76 76),Z1128,Z1128⟩,⟨Z1919,Z6126,Z1919,Z1919⟩,⟨(R (R Z2743 u54 54) u61 61),Z7213,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z472,(R (R Z4027 u12 12) u76 76),Z472,Z472⟩,⟨Z1346,(R Z5248 u100 100),Z1346,Z1346⟩,⟨Z2083,Z6798,Z2083,Z2083⟩,⟨(R u121 Z2963 121),(R Z7448 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4476 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z5470 u120 120),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R u111 Z2332 111),Z6926,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3376,Z7752,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3642,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1016 84),(R (R Z4768 u12 12) u76 76),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1767,(R Z5758 u120 120),Z1767,Z1767⟩,⟨Z2632,Z7093,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z316 7),Z3829,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),(R (R Z4871 u12 12) u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1955,Z6717,Z1955,Z1955⟩,⟨(R u126 Z2807 126),Z7265,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z518 u12 12),Z4096,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1386,(R Z5295 u120 120),Z1386,Z1386⟩,⟨Z2145,Z6832,Z2145,Z2145⟩,⟨(R u121 Z3048 121),Z7512,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z817 1),Z4524,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u96 Z1584 96),(R Z5525 u100 100),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u111 Z2429 111),Z6960,(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3674,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1070,(R (R Z4793 u12 12) u76 76),Z1070,Z1070⟩,⟨(R Z1816 u100 100),(R Z5799 u120 120),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2656,Z7126,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z333 71),Z3875,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u96 (R u84 Z1225 84) 96),(R (R Z4892 u12 12) u76 76),(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨(R u7 Z1981 7),Z6740,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 Z2865 127),Z7318,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z628,Z4223,Z628,Z628⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z5356 u100 100),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R (R Z2212 u44 44) u47 47),Z6876,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u126 Z3206 126),Z7591,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z882,Z4603,Z882,Z882⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),(R Z5657 u100 100),(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨(R u111 Z2482 111),Z6991,(R u111 Z2482 111),(R u111 Z2482 111)⟩,Z3491⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3719,(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1107,(R (R Z4817 u12 12) u76 76),Z1107,Z1107⟩,⟨Z1873,(R Z5847 u120 120),Z1873,Z1873⟩,⟨Z2674,Z7165,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z3996 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1282,(R Z4994 u100 100),Z1282,Z1282⟩,⟨Z2030,Z6759,Z2030,Z2030⟩,⟨(R u57 Z2939 57),Z7375,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4303 u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1481,(R Z5409 u120 120),Z1481,Z1481⟩,⟨(R u108 Z2274 108),Z6901,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3322,Z7665,Z3322,Z3322⟩⟩,⟨⟨Z928,(R Z4662 u120 120),Z928,Z928⟩,⟨(R u65 Z1700 65),(R Z5678 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),Z7040,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3550,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z943,(R Z4683 u120 120),Z943,Z943⟩,⟨Z1712,(R (R Z5684 u100 100) u120 120),Z1712,Z1712⟩,⟨Z2563,Z7048,Z2563,Z2563⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3738,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1114,(R (R Z4824 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1894,Z5855,Z1894,Z1894⟩,⟨(R Z2689 u20 20),Z7176,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4010 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5018 u120 120),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2047,Z6774,Z2047,Z2047⟩,⟨(R u57 Z2947 57),Z7390,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z695,Z4331,Z695,Z695⟩,⟨(R Z1495 u125 125),Z5425,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6910,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3337,Z7706,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3606,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1005 84),(R (R Z4735 u12 12) u76 76),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1755,(R Z5714 u120 120),Z1755,Z1755⟩,⟨Z2608,(R Z7076 u80 80),Z2608,Z2608⟩⟩,⟨⟨Z289,Z3801,Z289,Z289⟩,⟨(R u7 Z1139 7),(R (R Z4859 u12 12) u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1925,Z6410,Z1925,Z1925⟩,⟨Z2757,Z7222,Z2757,Z2757⟩⟩,⟨⟨Z485,(R (R Z4035 u12 12) u76 76),Z485,Z485⟩,⟨Z1361,(R Z5265 u120 120),Z1361,Z1361⟩,⟨(R u57 Z2097 57),Z6811,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7466 u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z4491 u100 100),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1564,(R Z5485 u120 120),Z1564,Z1564⟩,⟨(R u126 Z2380 126),(R Z6934 u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3385,Z7798,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3651,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1021 84),(R (R Z4775 u12 12) u76 76),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1787,Z5770,Z1787,Z1787⟩,⟨Z2640,Z7102,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z321 71),Z3839,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),(R (R Z4877 u12 12) u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1963,Z6724,Z1963,Z1963⟩,⟨Z2825,Z7277,Z2825,Z2825⟩⟩,⟨⟨(R Z541 u76 76),Z4115,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1391,Z5303,Z1391,Z1391⟩,⟨(R u108 Z2164 108),Z6843,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u121 Z3059 121),Z7541,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4539,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1591,(R Z5530 u100 100),Z1591,Z1591⟩,⟨(R u127 (R u111 Z2437 111) 127),Z6969,(R u127 (R u111 Z2437 111) 127),(R u127 (R u111 Z2437 111) 127)⟩,Z3451⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3690,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,(R (R (R Z4801 u12 12) u76 76) u100 100),Z1076,Z1076⟩,⟨Z1824,(R Z5811 u120 120),Z1824,Z1824⟩,⟨Z2661,Z7132,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z367 71),Z3939,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1248 57),(R (R Z4899 u12 12) u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1996 7),Z6747,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u64 Z2883 64),Z7332,(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨Z644,Z4240,Z644,Z644⟩,⟨(R u96 (R u84 Z1438 84) 96),Z5375,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R u111 (R u108 Z2220 108) 111),Z6888,(R u111 (R u108 Z2220 108) 111),(R u111 (R u108 Z2220 108) 111)⟩,⟨(R u127 (R u111 Z3254 111) 127),Z7607,(R u127 (R u111 Z3254 111) 127),(R u127 (R u111 Z3254 111) 127)⟩⟩,⟨⟨Z897,Z4624,Z897,Z897⟩,⟨(R u1 Z1663 1),(R Z5663 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2512 57),Z7002,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3566,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z950 84),Z4688,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1723,(R (R Z5690 u100 100) u120 120),Z1723,Z1723⟩,⟨(R (R Z2582 u54 54) u58 58),Z7056,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3763,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1119,(R (R (R Z4841 u12 12) u76 76) u100 100),Z1119,Z1119⟩,⟨Z1899,(R Z5866 u120 120),Z1899,Z1899⟩,⟨(R u84 Z2701 84),(R Z7192 u80 80),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z436,(R (R Z4015 u12 12) u76 76),Z436,Z436⟩,⟨Z1328,Z5040,Z1328,Z1328⟩,⟨Z2058,(R Z6785 u80 80),Z2058,Z2058⟩,⟨(R u121 Z2952 121),(R Z7409 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z702 u80 80),Z4403,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1499 u125 125),(R Z5446 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R Z6917 u80 80),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3353,Z7716,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3611,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1009 84),(R (R Z4742 u12 12) u76 76),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1759 u100 100),(R Z5735 u120 120),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2613,Z7084,Z2613,Z2613⟩⟩,⟨⟨Z295,Z3808,Z295,Z295⟩,⟨(R u7 Z1146 7),(R (R Z4863 u12 12) u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6634,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2766 u125 125),Z7241,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R Z489 u76 76),(R (R (R Z4040 u12 12) u76 76) u120 120),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1373,(R Z5274 u120 120),Z1373,Z1373⟩,⟨(R u121 Z2117 121),Z6819,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3022 57),(R Z7481 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u32 32),(R (R Z4502 u100 100) u120 120),(R (R (R Z779 u8 8) u12 12) u32 32),(R (R (R Z779 u8 8) u12 12) u32 32)⟩,⟨(R (R Z1577 u32 32) u63 63),(R Z5500 u120 120),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R u126 Z2388 126),(R Z6939 u80 80),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3413,Z7807,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3658,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1028,(R (R (R Z4781 u12 12) u76 76) u120 120),Z1028,Z1028⟩,⟨Z1802,(R Z5783 u120 120),Z1802,Z1802⟩,⟨Z2645,Z7112,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z326 71),Z3858,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1206 u8 8) u32 32),(R (R Z4883 u12 12) u76 76),(R (R Z1206 u8 8) u32 32),(R (R Z1206 u8 8) u32 32)⟩,⟨Z1971,Z6732,Z1971,Z1971⟩,⟨(R Z2847 u63 63),(R Z7295 u80 80),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z599,(R Z4207 u100 100),Z599,Z599⟩,⟨Z1398,Z5318,Z1398,Z1398⟩,⟨(R u108 Z2177 108),Z6856,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R Z3095 u44 44) u58 58),Z7555,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R u65 Z851 65),Z4556,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u127 Z1597 127),(R Z5563 u120 120),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 (R u111 Z2443 111) 127),Z6975,(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩,Z3456⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3708,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,(R (R Z4806 u12 12) u76 76),Z1088,Z1088⟩,⟨Z1831,(R Z5825 u120 120),Z1831,Z1831⟩,⟨Z2665,Z7146,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z3982 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1270 121),(R Z4949 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2013 71),Z6751,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u64 Z2887 64),Z7341,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z650,(R Z4267 u100 100),Z650,Z650⟩,⟨Z1464,(R Z5387 u120 120),Z1464,Z1464⟩,⟨(R u108 Z2225 108),Z6892,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7625,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u84 Z903 84),Z4636,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u1 Z1675 1),(R Z5667 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2524 57),Z7017,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3585,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z997 84),Z4704,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1729,(R (R Z5695 u100 100) u120 120),Z1729,Z1729⟩,⟨Z2589,Z7062,Z2589,Z2589⟩⟩,⟨⟨Z267,Z3780,Z267,Z267⟩,⟨Z1125,(R (R (R Z4845 u12 12) u76 76) u100 100),Z1125,Z1125⟩,⟨Z1908,Z6030,Z1908,Z1908⟩,⟨Z2735,Z7204,Z2735,Z2735⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4022 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1340,(R Z5205 u120 120),Z1340,Z1340⟩,⟨(R (R Z2079 u100 100) u120 120),Z6794,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u121 Z2957 121),(R Z7437 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4416,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1536 126),Z5462,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u111 Z2323 111),Z6921,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3372,Z7743,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1013 84),(R (R Z4747 u12 12) u76 76),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1763,(R Z5747 u120 120),Z1763,Z1763⟩,⟨Z2625,Z7088,Z2625,Z2625⟩⟩,⟨⟨(R u7 Z309 7),Z3824,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1161 71),(R (R Z4868 u12 12) u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1951,Z6714,Z1951,Z1951⟩,⟨(R Z2771 u125 125),Z7250,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z509,(R (R Z4044 u12 12) u76 76),Z509,Z509⟩,⟨Z1379,(R Z5289 u120 120),Z1379,Z1379⟩,⟨(R u121 Z2128 121),Z6828,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7502,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R (R (R Z784 u8 8) u12 12) u32 32),(R Z4508 u100 100),(R (R (R Z784 u8 8) u12 12) u32 32),(R (R (R Z784 u8 8) u12 12) u32 32)⟩,⟨(R u96 Z1581 96),(R Z5522 u100 100),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u126 Z2394 126),Z6953,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3425,Z7825,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3670,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1049,(R (R Z4789 u12 12) u76 76),Z1049,Z1049⟩,⟨(R Z1813 u100 100),(R Z5793 u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2651,Z7121,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z330 71),Z3864,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u96 (R u84 Z1219 84) 96),(R (R Z4887 u12 12) u76 76),(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z1975,Z6737,Z1975,Z1975⟩,⟨(R Z2851 u63 63),(R Z7302 u80 80),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z621,Z4215,Z621,Z621⟩,⟨(R (R (R Z1420 u12 12) u20 20) u32 32),(R Z5337 u120 120),(R (R (R Z1420 u12 12) u20 20) u32 32),(R (R (R Z1420 u12 12) u20 20) u32 32)⟩,⟨Z2204,Z6864,Z2204,Z2204⟩,⟨(R Z3119 u128 128),Z7588,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z864,(R Z4579 u120 120),Z864,Z864⟩,⟨(R u96 Z1637 96),(R Z5653 u100 100),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2454,Z6985,Z2454,Z2454⟩,Z3472⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3715,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4811 u12 12) u76 76),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1843 u44 44),Z5841,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2669,Z7156,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z3990 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),(R Z4976 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z6756,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨Z2897,Z7356,Z2897,Z2897⟩⟩,⟨⟨Z654,Z4291,Z654,Z654⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5400 u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u111 Z2234 111),Z6896,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3318,Z7650,Z3318,Z3318⟩⟩,⟨⟨Z910,Z4655,Z910,Z910⟩,⟨(R u65 Z1694 65),(R Z5672 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),Z7030,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3593,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1001 84),Z4716,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1738,(R Z5700 u100 100),Z1738,Z1738⟩,⟨Z2599,(R Z7070 u80 80),Z2599,Z2599⟩⟩,⟨⟨Z284,Z3786,Z284,Z284⟩,⟨Z1129,(R (R Z4852 u12 12) u76 76),Z1129,Z1129⟩,⟨Z1920,Z6138,Z1920,Z1920⟩,⟨(R (R Z2744 u54 54) u61 61),Z7214,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z473,(R (R Z4028 u12 12) u76 76),Z473,Z473⟩,⟨Z1347,(R Z5250 u100 100),Z1347,Z1347⟩,⟨(R u57 Z2086 57),Z6799,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7451 u80 80),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4480 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1544 126),Z5471,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u111 Z2334 111),Z6927,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3378,Z7761,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3644,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1017 84),(R (R Z4769 u12 12) u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1768,Z5759,Z1768,Z1768⟩,⟨Z2633,Z7094,Z2633,Z2633⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),Z3830,(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R u71 Z1169 71),(R (R Z4872 u12 12) u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1957,Z6719,Z1957,Z1957⟩,⟨(R u126 Z2815 126),Z7267,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z519,Z4099,Z519,Z519⟩,⟨Z1387,Z5296,Z1387,Z1387⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6834,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7517,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u1 Z823 1),Z4527,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u96 Z1585 96),(R Z5526 u100 100),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u127 (R u111 Z2430 111) 127),Z6961,(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3675,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1072,(R (R Z4794 u12 12) u76 76),Z1072,Z1072⟩,⟨Z1817,Z5800,Z1817,Z1817⟩,⟨Z2657,Z7127,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z361 71),Z3881,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1235,(R (R Z4894 u12 12) u76 76),Z1235,Z1235⟩,⟨(R u7 Z1984 7),Z6741,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 Z2866 127),Z7320,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z631,Z4224,Z631,Z631⟩,⟨(R u96 Z1427 96),(R Z5357 u100 100),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2213 u44 44),Z6884,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u126 Z3207 126),Z7592,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z885 u20 20),(R Z4610 u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),(R Z5658 u100 100),(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨(R u111 (R u108 Z2485 108) 111),Z6993,(R u111 (R u108 Z2485 108) 111),(R u111 (R u108 Z2485 108) 111)⟩,Z3498⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3722,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1108,(R (R Z4819 u12 12) u76 76),Z1108,Z1108⟩,⟨Z1876,Z5848,Z1876,Z1876⟩,⟨Z2677,Z7166,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4002 u12 12) u76 76) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1288,(R Z4996 u100 100),Z1288,Z1288⟩,⟨Z2038,Z6762,Z2038,Z2038⟩,⟨(R u57 Z2940 57),Z7377,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4304 u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1484,(R Z5412 u120 120),Z1484,Z1484⟩,⟨(R u108 Z2280 108),Z6903,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3323,Z7668,Z3323,Z3323⟩⟩,⟨⟨(R Z938 u20 20),(R Z4663 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1701 65),(R Z5680 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2550 121),Z7041,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3545⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31955 ok31955)
