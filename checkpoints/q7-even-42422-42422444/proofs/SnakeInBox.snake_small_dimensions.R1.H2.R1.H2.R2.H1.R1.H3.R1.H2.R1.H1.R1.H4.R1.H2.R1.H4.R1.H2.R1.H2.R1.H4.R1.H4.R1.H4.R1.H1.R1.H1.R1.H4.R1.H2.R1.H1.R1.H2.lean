import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s25745 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1117009264881107028) (lf 155653) (lf 155653)) (node (lf 10846928735012479320070) (lf 15704948842) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1712209) (lf 1071957875511640072) (lf 1712209) (lf 1712209)) (lf 16174948529)) (node (node (lf 1206973497100812292) (lf 9150539907251877609496) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 4228243499) (lf 1116994974384062518) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769429) (lf 828759099197227040) (lf 66526963769429) (lf 66526963769429)) (lf 2040049)) (node (node (lf 30238650343447) (lf 1026938373254447190) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639157) (lf 125358016593996) (lf 12416639157) (lf 12416639157)) (node (lf 15101321433) (lf 972891881070067792) (lf 15101321433) (lf 15101321433)) (lf 3195211)) (node (node (lf 2080595991) (lf 963886880033259604) (lf 2080595991) (lf 2080595991)) (node (lf 954875284410613892) (lf 8634112170965712289876) (lf 954875284410613892) (lf 954875284410613892)) (lf 66528037642341) (lf 963853892201398296))) (node (node (node (lf 1335435) (lf 1053968765970890854) (lf 1335435) (lf 1335435)) (node (lf 15637880999) (lf 1035944474608189524) (lf 15637880999) (lf 15637880999)) (node (lf 5704933395) (lf 999900281742016524) (lf 5704933395) (lf 5704933395)) (lf 8523817079)) (node (node (lf 81605370723245044590002182) (lf 116559776546900) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7583703087) (lf 8634031089679745056822) (lf 7583703087) (lf 7583703087)) (node (lf 1117015867454554264) (lf 8781587015776552484896) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3227913)) (node (node (lf 1253401) (lf 100067639132214) (lf 1253401) (lf 1253401)) (node (lf 104466155389082) (lf 125358687682646) (lf 104466155389082) (lf 104466155389082)) (node (lf 15369789603) (lf 7969930297422576746566) (lf 15369789603) (lf 15369789603)) (lf 3473755)) (node (node (lf 6509830169) (lf 1008926174841929818) (lf 6509830169) (lf 6509830169)) (node (lf 99739700883462732043010058) (lf 9372026971011221946454) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 129207851638955) (lf 12483657867))) (node (node (node (lf 9463472261) (lf 963864888458526744) (lf 9463472261) (lf 9463472261)) (node (lf 1044936280432214152) (lf 1080983769416859738) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1531272257522516036) (lf 114361557975060) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 16577781975)) (node (node (lf 1140957193) (lf 125356406440036) (lf 1140957193) (lf 1140957193)) (node (lf 12148170915) (lf 15033909344) (lf 12148170915) (lf 12148170915)) (node (lf 53332690034775) (lf 972878685722574886) (lf 53332690034775) (lf 53332690034775)) (lf 3227927)) (node (node (lf 972865490711134344) (lf 963870387358842934) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 516145) (lf 136354475212896) (lf 516145) (lf 516145)) (lf 128108474179749) (lf 3441003)) (node (node (lf 11476967587) (lf 1144039661221429348) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921869) (lf 9372026976508780085344) (lf 44535388921869) (lf 44535388921869)) (lf 132507192090799) (lf 116560312827911))) (node (node (node (lf 9739988966106397196292) (lf 1053944577587494936) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8633913991695749628042) (lf 1117019163505655910) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 119311441649815) (lf 999900282413105174) (lf 119311441649815) (lf 119311441649815)) (lf 1720444884563640414)) (node (node (lf 14027071633) (lf 13691486284) (lf 14027071633) (lf 14027071633)) (node (lf 11437512784544503578662) (lf 1080981570796257366) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 140202699579599) (lf 8781505959779352690736) (lf 140202699579599) (lf 140202699579599)) (lf 3309863)) (node (node (lf 6862900449933387776138) (lf 136351925502072) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15235375299) (lf 8634031101774372962380) (lf 15235375299) (lf 15235375299)) (lf 131407143526599) (lf 3473785)) (node (node (lf 125905692565667) (lf 112162669756492) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449747535) (lf 828744803935240200) (lf 7449747535) (lf 7449747535)) (lf 9372022478413690945710) (lf 14228185172)))) (node (node (node (node (lf 548899) (lf 1026940570868416602) (lf 548899) (lf 548899)) (node (lf 12282290339) (lf 954875283268862028) (lf 12282290339) (lf 12282290339)) (node (lf 132506252353741) (lf 7969885227341442498568) (lf 132506252353741) (lf 132506252353741)) (lf 811091)) (node (node (lf 95117487743109) (lf 8265123213309972791320) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879702699) (lf 119858981978166) (lf 11879702699) (lf 11879702699)) (node (lf 123709622509781) (lf 936849888300892192) (lf 123709622509781) (lf 123709622509781)) (lf 3162371)) (node (node (lf 100615582834835) (lf 1026943870812586080) (lf 100615582834835) (lf 100615582834835)) (node (lf 16711622839) (lf 136353133035596) (lf 16711622839) (lf 16711622839)) (node (lf 15101272273) (lf 999917876880851032) (lf 15101272273) (lf 15101272273)) (lf 3244369)) (node (node (lf 10805829787) (lf 1053958872580833364) (lf 10805829787) (lf 10805829787)) (node (lf 1630279) (lf 9371999948313946046548) (lf 1630279) (lf 1630279)) (lf 16175145191) (lf 12483526795))) (node (node (node (lf 1597603) (lf 1144046256076603504) (lf 1597603) (lf 1597603)) (node (lf 12416491657) (lf 1144030865665278036) (lf 12416491657) (lf 12416491657)) (node (lf 14698586323) (lf 101165136265236) (lf 14698586323) (lf 14698586323)) (lf 8523800679)) (node (node (lf 1433745) (lf 128654404452458) (lf 1433745) (lf 1433745)) (node (lf 132503030849709) (lf 9150566945342316298294) (lf 132503030849709) (lf 132503030849709)) (node (lf 1558297154224275482) (lf 7969759141945038684196) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3244301)) (node (node (lf 18143619768329) (lf 117659825176662) (lf 18143619768329) (lf 18143619768329)) (node (lf 8523341879) (lf 136353804124246) (lf 8523341879) (lf 8523341879)) (node (lf 15772442819) (lf 8781650089261079969866) (lf 15772442819) (lf 15772442819)) (lf 3408225)) (node (node (lf 88521223381137) (lf 1080983768879988826) (lf 88521223381137) (lf 88521223381137)) (node (lf 129206375243971) (lf 8855446081551400173658) (lf 129206375243971) (lf 129206375243971)) (lf 129207784521898) (lf 117659288002646))) (node (node (node (lf 13221601413) (lf 1035922482496585752) (lf 13221601413) (lf 13221601413)) (node (lf 96218878664867) (lf 1035951071677956192) (lf 96218878664867) (lf 96218878664867)) (node (lf 118761551708356) (lf 972881979022753812) (lf 118761551708356) (lf 118761551708356)) (lf 2039929)) (node (node (lf 2214731785) (lf 136351522717816) (lf 2214731785) (lf 2214731785)) (node (lf 12282388627) (lf 16107651184) (lf 12282388627) (lf 12282388627)) (node (lf 69825498701911) (lf 7969876236634862157862) (lf 69825498701911) (lf 69825498701911)) (lf 3162395)) (node (node (lf 972878685320454280) (lf 1053942379906416694) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1597507) (lf 136354743648356) (lf 1597507) (lf 1597507)) (lf 125909249589412) (lf 3375473)) (node (node (lf 12013887651) (lf 1144042959756312682) (lf 12013887651) (lf 12013887651)) (node (lf 1495237412451287052) (lf 9371999957110039068772) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 140203773485287) (lf 126455917625355))) (node (node (node (lf 10268778629) (lf 117657945423896) (lf 10268778629) (lf 10268778629)) (node (lf 97318390243469) (lf 1144042960293183594) (lf 97318390243469) (lf 97318390243469)) (node (lf 8191327264458147414166) (lf 7969885235038023893014) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17114783983)) (node (node (lf 1543675923) (lf 15302099044) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 1080989267377651812) (lf 105015777091751) (lf 105015777091751)) (node (lf 9371954918371161129118) (lf 972881985465417790) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3178801)) (node (node (lf 8043618172539877081226) (lf 14362706006) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 55531042021443) (lf 9371981929517390020684) (lf 55531042021443) (lf 55531042021443)) (lf 131407143297191) (lf 3219847)) (node (node (lf 15369347237) (lf 125356809289828) (lf 15369347237) (lf 15369347237)) (node (lf 7449731143) (lf 828750301493461000) (lf 7449731143) (lf 7449731143)) (lf 62129856716849) (lf 15301927012)))) (node (node (node (node (lf 1204357) (lf 1053962168632688730) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 1026932877306921036) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1008921229322190992) (lf 828750301761896460) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2023651)) (node (node (lf 112711552868493) (lf 8634103130781108699160) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745452199) (lf 128655075131446) (lf 11745452199) (lf 11745452199)) (node (lf 136903762043033) (lf 1071957877122252832) (lf 136903762043033) (lf 136903762043033)) (lf 3260675)) (node (node (lf 100615985488019) (lf 1117015863360159840) (lf 100615985488019) (lf 100615985488019)) (node (lf 136901614280857) (lf 125358553464916) (lf 136901614280857) (lf 136901614280857)) (node (lf 1013431976446263456) (lf 1071978769453793374) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3473749)) (node (node (lf 10671579287) (lf 981902378054402134) (lf 10671579287) (lf 10671579287)) (node (lf 127008023044291) (lf 8855419057754612645974) (lf 127008023044291) (lf 127008023044291)) (lf 1117024664621465828) (lf 123155772399712))) (node (node (node (lf 1409359877) (lf 1026906487148806168) (lf 1409359877) (lf 1409359877)) (node (lf 15637881009) (lf 1035945574119817302) (lf 15637881009) (lf 15637881009)) (node (lf 14430134467) (lf 738678302235164692) (lf 14430134467) (lf 14430134467)) (lf 7986667575)) (node (node (lf 1695883) (lf 100067639001142) (lf 1695883) (lf 1695883)) (node (lf 132503030833297) (lf 8634103147273783115830) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610245066907) (lf 1044936279626416164) (lf 122610245066907) (lf 122610245066907)) (lf 3211535)) (node (node (lf 10330573015638421454868) (lf 126455918198886) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 140200551866527) (lf 128657491050586) (lf 140200551866527) (lf 140200551866527)) (node (lf 55531981545509) (lf 8781695132953935151192) (lf 55531981545509) (lf 55531981545509)) (lf 3375461)) (node (node (lf 1008894837821505688) (lf 1035951071141085280) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 129207314768067) (lf 8634112174264247173210) (lf 129207314768067) (lf 129207314768067)) (lf 62129856929871) (lf 126455380754443))) (node (node (node (lf 188423) (lf 1144008873553674264) (lf 188423) (lf 188423)) (node (lf 129204227498147) (lf 1144037462735044704) (lf 129204227498147) (lf 129204227498147)) (node (lf 1761367) (lf 7674566193072293806102) (lf 1761367) (lf 1761367)) (lf 206716307046488)) (node (node (lf 9731940489) (lf 1053942378832674870) (lf 9731940489) (lf 9731940489)) (node (lf 101716973740197) (lf 1035940076964331596) (lf 101716973740197) (lf 101716973740197)) (node (lf 123710025162959) (lf 8560262118987189125158) (lf 123710025162959) (lf 123710025162959)) (lf 3293467)) (node (node (lf 87421711769747) (lf 116560716202068) (lf 87421711769747) (lf 87421711769747)) (node (lf 13356277955) (lf 136354877866086) (lf 13356277955) (lf 13356277955)) (lf 57731273252903) (lf 3359091)) (node (node (lf 160531180961796) (lf 954863188640956470) (lf 160531180961796) (lf 160531180961796)) (node (lf 114912724033677) (lf 9150666053121420951658) (lf 114912724033677) (lf 114912724033677)) (lf 140203773485231) (lf 963870384875814966))) (node (node (node (lf 221195) (lf 128653061865496) (lf 221195) (lf 221195)) (node (lf 95119165653132) (lf 918836590779400246) (lf 95119165653132) (lf 95119165653132)) (node (lf 9076798001593970114710) (lf 8560054946807259938842) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17114587327)) (node (node (lf 14161207443) (lf 16644276344) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 1144042960695836778) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690018385) (lf 972885284000301124) (lf 53332690018385) (lf 53332690018385)) (lf 3350935)) (node (node (lf 87971467575436) (lf 15436447846) (lf 87971467575436) (lf 87971467575436)) (node (lf 117111747289283) (lf 8412679184486756958292) (lf 117111747289283) (lf 117111747289283)) (lf 8781695141208057757862) (lf 3408255)) (node (node (lf 99517413499013) (lf 139650460450942) (lf 99517413499013) (lf 99517413499013)) (node (lf 16040730831) (lf 7969732104954111623176) (lf 16040730831) (lf 16040730831)) (lf 1657386792259289136) (lf 16107233392)))) (node (node (node (node (lf 1204359) (lf 1035951068926492768) (lf 1204359) (lf 1204359)) (node (lf 15637733541) (lf 963886880570130516) (lf 15637733541) (lf 15637733541)) (node (lf 1728595) (lf 828759097855049740) (lf 1728595) (lf 1728595)) (lf 1859763)) (node (node (lf 112711552966797) (lf 100067102130230) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452263) (lf 8043699250522946633782) (lf 16040452263) (lf 16040452263)) (node (lf 1008925627905638552) (lf 7969885240535582031904) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3514795)) (node (node (lf 7895918115861830975622) (lf 1080990364876013670) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015911211163) (lf 136353669906516) (lf 105015911211163) (lf 105015911211163)) (node (lf 7181492323) (lf 8781623061066245931070) (lf 7181492323) (lf 7181492323)) (lf 3490135)) (node (node (lf 14966579351) (lf 1053959972092461142) (lf 14966579351) (lf 14966579351)) (node (lf 1035945575395639430) (lf 8855446079352376918102) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1630363545428901930) (lf 12081004551))) (node (node (node (lf 2483134469) (lf 1144000077460652056) (lf 2483134469) (lf 2483134469)) (node (lf 1044936280432230564) (lf 1008926175378800730) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 8043744303020015894674) (lf 972865486348091412) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16712130743)) (node (node (lf 1433759) (lf 116560313417812) (lf 1433759) (lf 1433759)) (node (lf 3691405347) (lf 13691732044) (lf 3691405347) (lf 3691405347)) (node (lf 122060489244826) (lf 7969885242734605287460) (lf 122060489244826) (lf 122060489244826)) (lf 3195157)) (node (node (lf 119309428007063) (lf 139650057732222) (lf 119309428007063) (lf 119309428007063)) (node (lf 1144019321196298414) (lf 125359358771296) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 1603336999258325028) (lf 3506533)) (node (node (lf 2617548835) (lf 1035953270164340836) (lf 2617548835) (lf 2617548835)) (node (lf 8634058123378647646346) (lf 9372063002007264231514) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 61030076833839) (lf 136350985707640))) (node (node (node (lf 1237127) (lf 9150404799263056248856) (lf 1237127) (lf 1237127)) (node (lf 129205167022243) (lf 1117018063994028132) (lf 129205167022243) (lf 129205167022243)) (node (lf 103367511432038939215052822) (lf 7969741119849947774998) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 16711884985)) (node (node (lf 10805715081) (lf 117660227698774) (lf 10805715081) (lf 10805715081)) (node (lf 12148162724) (lf 1053958873520357460) (lf 12148162724) (lf 12148162724)) (node (lf 140202699612375) (lf 936849889374634032) (lf 140202699612375) (lf 140202699612375)) (lf 3309861)) (node (node (lf 120407060603027) (lf 125356809224292) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624729795) (lf 139653681234026) (lf 13624729795) (lf 13624729795)) (lf 128108608643271) (lf 3375481)) (node (node (lf 11611185315) (lf 1026920782679015478) (lf 11611185315) (lf 11611185315)) (node (lf 112713499443340) (lf 101164196724744) (lf 112713499443340) (lf 112713499443340)) (lf 9372026984762366017710) (lf 126456320278539))) (node (node (node (lf 1269899) (lf 9150503878454858579992) (lf 1269899) (lf 1269899)) (node (lf 3288719399) (lf 1026922981836488758) (lf 3288719399) (lf 3288719399)) (node (lf 48934106603545) (lf 828752502127362080) (lf 48934106603545) (lf 48934106603545)) (lf 1148553160883421374)) (node (node (lf 1243006692703223812) (lf 1008922875233304660) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 9076653869361651925142) (lf 116561923440716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585320401457315920) (lf 999907981276201030) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3162439)) (node (node (lf 2214846491) (lf 17047060606) (lf 2214846491) (lf 2214846491)) (node (lf 117111747289221) (lf 8634058127770183745620) (lf 117111747289221) (lf 117111747289221)) (lf 1908841) (lf 3539327)) (node (node (lf 8412526040113556504708) (lf 14631207002) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14966972615) (lf 891813890416492552) (lf 14966972615) (lf 14966972615)) (lf 16175194289) (lf 17046757502))))) (node (node (node (node (node (lf 286725) (lf 1026938371845161046) (lf 286725) (lf 286725)) (node (lf 10847144907794593103878) (lf 16107602032) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 62128917192781) (lf 7969849198544423469064) (lf 62128917192781) (lf 62128917192781)) (lf 1085498367650955440)) (node (node (lf 9887797105876965343236) (lf 8043744270026546003992) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7449468971) (lf 112162400469046) (lf 7449468971) (lf 7449468971)) (node (lf 53332287332377) (lf 7674638256163890004000) (lf 53332287332377) (lf 53332287332377)) (lf 2040033)) (node (node (lf 47832447000599) (lf 1035945572509204566) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107974297) (lf 126457528238156) (lf 101717107974297) (lf 101717107974297)) (node (lf 123710025179297) (lf 999913478834339920) (lf 123710025179297) (lf 123710025179297)) (lf 3391821)) (node (node (lf 4228112411) (lf 981901278542774356) (lf 4228112411) (lf 4228112411)) (node (lf 1026932878448541828) (lf 8855473099850629562452) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 132506789404901) (lf 12080873479))) (node (node (node (lf 1597579) (lf 1080990363735162982) (lf 1597579) (lf 1597579)) (node (lf 15637733513) (lf 1053958873117704276) (lf 15637733513) (lf 15637733513)) (node (lf 6107619411) (lf 1044936278015803404) (lf 6107619411) (lf 6107619411)) (lf 8121147495)) (node (node (lf 1187979) (lf 117659288174678) (lf 1187979) (lf 1187979)) (node (lf 7583703057) (lf 8265105215404137693238) (lf 7583703057) (lf 7583703057)) (node (lf 1794139) (lf 8560262115688654241824) (lf 1794139) (lf 1794139)) (lf 3260681)) (node (node (lf 18143619768341) (lf 1474732) (lf 18143619768341) (lf 18143619768341)) (node (lf 102816283967642) (lf 126458199326806) (lf 102816283967642) (lf 102816283967642)) (node (lf 15772475619) (lf 8191327255104513048646) (lf 15772475619) (lf 15772475619)) (lf 3490139)) (node (node (lf 6509830161) (lf 1026940573351444570) (lf 6509830161) (lf 6509830161)) (node (lf 120410416455883) (lf 9372062999808240975958) (lf 120410416455883) (lf 120410416455883)) (lf 130857656139978) (lf 1409159))) (node (node (node (lf 11074084997) (lf 981879286968041496) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 1117012566435889242) (lf 1400875) (lf 1400875)) (node (lf 1531272257522515988) (lf 118759604551700) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 16577781943)) (node (node (lf 2214731789) (lf 126455918067814) (lf 2214731789) (lf 2214731789)) (node (lf 12148170899) (lf 15302344804) (lf 12148170899) (lf 12148170899)) (node (lf 53332690034767) (lf 999900283486847014) (lf 53332690034767) (lf 53332690034767)) (lf 3277079)) (node (node (lf 972878685320454294) (lf 981884785868357686) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4228259873) (lf 139653010145376) (lf 4228259873) (lf 4228259873)) (lf 127558718603460) (lf 3457387)) (node (node (lf 12013838499) (lf 1080990365949755494) (lf 12013838499) (lf 12013838499)) (node (lf 42336231399437) (lf 9372063005305799114848) (lf 42336231399437) (lf 42336231399437)) (lf 140203907735783) (lf 116560313245780))) (node (node (node (lf 1188959098322862084) (lf 1116994972370796568) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 97318390292645) (lf 1144040761269928038) (lf 97318390292645) (lf 97318390292645)) (node (lf 118211661586583) (lf 1044936278686892054) (lf 118211661586583) (lf 118211661586583)) (lf 1720444884563640382)) (node (node (lf 14027202705) (lf 14228357204) (lf 14027202705) (lf 14027202705)) (node (lf 11437512784544503578646) (lf 1080983769819512922) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 140202699579551) (lf 7969885249331675054128) (lf 140202699579551) (lf 140202699579551)) (lf 3326247)) (node (node (lf 8043492070650799079562) (lf 139650460385406) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8338874188302428700867) (lf 8634103159368411021388) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 131407143526567) (lf 3506553)) (node (node (lf 125906229436579) (lf 116560716267604) (lf 125906229436579) (lf 125906229436579)) (node (lf 5302214727) (lf 7674521149379438624776) (lf 5302214727) (lf 5302214727)) (lf 1974385) (lf 14362402902)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026940571136852058) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12282355879) (lf 963882482523619404) (lf 12282355879) (lf 12282355879)) (node (lf 123709085556881) (lf 8191327221019652587528) (lf 123709085556881) (lf 123709085556881)) (lf 811059)) (node (node (lf 112709673787525) (lf 9150566928849641881624) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879702695) (lf 123157516910646) (lf 11879702695) (lf 11879702695)) (node (lf 136903762043093) (lf 972878685319921696) (lf 136903762043093) (lf 136903762043093)) (lf 3187075)) (node (node (lf 118207768879251) (lf 1035951070067343456) (lf 118207768879251) (lf 118207768879251)) (node (lf 136901614297241) (lf 139651667968076) (lf 136901614297241) (lf 136901614297241)) (node (lf 123709622460577) (lf 1044953873154637912) (lf 123709622460577) (lf 123709622460577)) (lf 3375445)) (node (node (lf 10805829783) (lf 1080980470345105492) (lf 10805829783) (lf 10805829783)) (node (lf 56630687948871) (lf 9372026969911710318676) (lf 56630687948871) (lf 56630687948871)) (lf 16712016103) (lf 1278087))) (node (node (node (lf 7158066364012550996100) (lf 98966516727832) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637880997) (lf 981902378591273046) (lf 15637880997) (lf 15637880997)) (node (lf 14295916739) (lf 936831191234035732) (lf 14295916739) (lf 14295916739)) (lf 8523800663)) (node (node (lf 1695889) (lf 131952939335792) (lf 1695889) (lf 1695889)) (node (lf 16174686383) (lf 9371927874227233570870) (lf 16174686383) (lf 16174686383)) (node (lf 1558297154224209946) (lf 7969786163542802956324) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3260685)) (node (node (lf 48929945346057) (lf 119858848432218) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015911309487) (lf 139652339056726) (lf 105015911309487) (lf 105015911309487)) (node (lf 15772442787) (lf 8560262142076933308496) (lf 15772442787) (lf 15772442787)) (lf 3440993)) (node (node (lf 123705863938201) (lf 1117012565899018330) (lf 123705863938201) (lf 123705863938201)) (node (lf 129207314784459) (lf 9150593986731289870426) (lf 129207314784459) (lf 129207314784459)) (lf 1957999) (lf 119858311290970))) (node (node (node (lf 13221798021) (lf 1053936881006100504) (lf 13221798021) (lf 13221798021)) (node (lf 102816082665643) (lf 1053965470187470944) (lf 102816082665643) (lf 102816082665643)) (node (lf 14497259730) (lf 999913472794427412) (lf 14497259730) (lf 14497259730)) (lf 1693419988264484952)) (node (node (lf 3288473609) (lf 139650057601150) (lf 3288473609) (lf 3288473609)) (node (lf 12550824099) (lf 16644522104) (lf 12550824099) (lf 12550824099)) (node (lf 69825364451415) (lf 7969885243834116915238) (lf 69825364451415) (lf 69825364451415)) (lf 3195163)) (node (node (lf 1269787) (lf 1116992774689718326) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 139653278580836) (lf 4765294659) (lf 4765294659)) (lf 127558718357668) (lf 3408241)) (node (node (lf 15235113123) (lf 1144046258291196016) (lf 15235113123) (lf 15235113123)) (node (lf 114912724082885) (lf 9150639029324633423974) (lf 114912724082885) (lf 114912724082885)) (lf 131407411994831) (lf 12214919222))) (node (node (node (lf 10268844169) (lf 123155503644696) (lf 10268844169) (lf 10268844169)) (node (lf 792728653582860428) (lf 1144046258828066928) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9076798002144061571222) (lf 7969930271034297679894) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17114783935)) (node (node (lf 1812111379) (lf 15436316774) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091735) (lf 1053968769125007462) (lf 105015777091735) (lf 105015777091735)) (node (lf 9371954918370892693662) (lf 999903583229689918) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3211569)) (node (node (lf 88521223397517) (lf 14631141466) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042086981) (lf 8855491109851092566092) (lf 55531042086981) (lf 55531042086981)) (lf 135805189808295) (lf 3416479)) (node (node (lf 12148056197) (lf 126456320917606) (lf 12148056197) (lf 12148056197)) (node (lf 14027448523) (lf 7674566185375712411656) (lf 14027448523) (lf 14027448523)) (lf 62129454063665) (lf 15301959780)))) (node (node (node (node (lf 1335429) (lf 1080983766396960858) (lf 1335429) (lf 1335429)) (node (lf 11879637157) (lf 1080976072835465292) (lf 11879637157) (lf 11879637157)) (node (lf 1080978823360118928) (lf 7969732107153134878732) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 2023635)) (node (node (lf 95118293049477) (lf 9150638986443679940632) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226795) (lf 131953610063926) (lf 12819226795) (lf 12819226795)) (node (lf 123709622493337) (lf 7674728328156437577760) (lf 123709622493337) (lf 123709622493337)) (lf 3293443)) (node (node (lf 118209782145171) (lf 1144037461124431968) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711622809) (lf 126458065109076) (lf 16711622809) (lf 16711622809)) (node (lf 1859683) (lf 7969885257028256448574) (lf 1859683) (lf 1859683)) (lf 3490133)) (node (node (lf 12819095707) (lf 1008923975818674262) (lf 12819095707) (lf 12819095707)) (node (lf 127008023109831) (lf 9150566962934502342742) (lf 127008023109831) (lf 127008023109831)) (lf 1925227) (lf 123155772432480))) (node (node (node (lf 2483101701) (lf 1035913686403563544) (lf 2483101701) (lf 2483101701)) (node (lf 15637815433) (lf 1080981570393604182) (lf 15637815433) (lf 15637815433)) (node (lf 14430134419) (lf 747685501624123412) (lf 14430134419) (lf 14430134419)) (lf 17114800375)) (node (node (lf 1302663) (lf 12483723420) (lf 1302663) (lf 1302663)) (node (lf 16174686353) (lf 8634112154473037873206) (lf 16174686353) (lf 16174686353)) (node (lf 122610245001371) (lf 7969849213937586257956) (lf 122610245001371) (lf 122610245001371)) (lf 3244303)) (node (node (lf 10330573015638421454856) (lf 128654941454442) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 140200551833775) (lf 131956025983066) (lf 140200551833775) (lf 140200551833775)) (lf 57731139018789) (lf 3391845)) (node (node (lf 1008894837821505680) (lf 1053965469650600032) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8043708269824413548682) (lf 9371981937213971415130) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 69826572574823) (lf 128654404313194))) (node (node (node (lf 319495) (lf 102266662223896) (lf 319495) (lf 319495)) (node (lf 129205167038635) (lf 1035953270701211748) (lf 129205167038635) (lf 129205167038635)) (node (lf 48934106488855) (lf 7969714098252183502870) (lf 48934106488855) (lf 48934106488855)) (lf 16712130793)) (node (node (lf 10805715085) (lf 1080963976596946998) (lf 10805715085) (lf 10805715085)) (node (lf 101167217918116) (lf 1053954475473846348) (lf 101167217918116) (lf 101167217918116)) (node (lf 140202833862871) (lf 8781623047872106397734) (lf 140202833862871) (lf 140202833862871)) (lf 3178789)) (node (node (lf 102815008792731) (lf 117660227829846) (lf 102815008792731) (lf 102815008792731)) (node (lf 13624713411) (lf 139653412798566) (lf 13624713411) (lf 13624713411)) (lf 61029808136231) (lf 3391859)) (node (node (lf 160535408844834) (lf 963870387895713846) (lf 160535408844834) (lf 160535408844834)) (node (lf 114362968260804) (lf 9372063010803357253738) (lf 114362968260804) (lf 114362968260804)) (lf 140203773452495) (lf 981884783385329718))) (node (node (node (lf 352267) (lf 131951596797976) (lf 352267) (lf 352267)) (node (lf 96768634421388) (lf 954865387798429750) (lf 96768634421388) (lf 96768634421388)) (node (lf 1777753) (lf 936849887898239002) (lf 1777753) (lf 1777753)) (lf 140204310388959)) (node (node (lf 12013756563) (lf 17046929534) (lf 12013756563) (lf 12013756563)) (node (lf 135801968320663) (lf 1117024661466447984) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332690018337) (lf 999906881764573252) (lf 53332690018337) (lf 53332690018337)) (lf 3522881)) (node (node (lf 10537353356) (lf 15704883306) (lf 10537353356) (lf 10537353356)) (node (lf 125907840311491) (lf 8486466160781729382484) (lf 125907840311491) (lf 125907840311491)) (lf 9076843046387410583718) (lf 3441023)) (node (node (lf 125906229502117) (lf 13691682892) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893198023) (lf 828753600028393480) (lf 13893198023) (lf 13893198023)) (lf 16175194345) (lf 16107266160)))) (node (node (node (node (lf 1335431) (lf 1080987065200279648) (lf 1335431) (lf 1335431)) (node (lf 12416589991) (lf 981901279079645268) (lf 12416589991) (lf 12416589991)) (node (lf 5839167571) (lf 891813890684928012) (lf 5839167571) (lf 5839167571)) (lf 1728691)) (node (node (lf 6346382602072256233604) (lf 12483657884) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040583343) (lf 8486421108292781178934) (lf 16040583343) (lf 16040583343)) (node (lf 9150593986187843240088) (lf 7674755349754201849888) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3383707)) (node (node (lf 7896026202252887867526) (lf 1144040759659315302) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 102816351084699) (lf 139652204838996) (lf 102816351084699) (lf 102816351084699)) (node (lf 15504023779) (lf 7969930296323065118788) (lf 15504023779) (lf 15504023779)) (lf 3359067)) (node (node (lf 14966841503) (lf 1080981569856733270) (lf 14966841503) (lf 14966841503)) (node (lf 1035945575865442438) (lf 9150593984532266614870) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1630361895557480490) (lf 12081004679))) (node (node (node (lf 2483200005) (lf 98967590469656) (lf 2483200005) (lf 2483200005)) (node (lf 1044931881714614408) (lf 1026940573888315482) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1744981) (lf 999887084514967572) (lf 1744981) (lf 1744981)) (lf 17114783975)) (node (node (lf 1695903) (lf 117659825045590) (lf 1695903) (lf 1695903)) (node (lf 3691405331) (lf 14228602964) (lf 3691405331) (lf 3691405331)) (node (lf 122060489179290) (lf 8560262117887677497380) (lf 122060489179290) (lf 122060489179290)) (lf 3227925)) (node (node (lf 119307817394313) (lf 102266796605494) (lf 119307817394313) (lf 119307817394313)) (node (lf 1144019321196298398) (lf 126458870415456) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 1603338648727093284) (lf 3457383)) (node (node (lf 2885984291) (lf 1053967668673855588) (lf 2885984291) (lf 2885984291)) (node (lf 8634058124478159274122) (lf 8634103170363527299168) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 69826438291503) (lf 139649520590974))) (node (node (node (lf 1368199) (lf 12483493912) (lf 1368199) (lf 1368199)) (node (lf 6862972516324592599178) (lf 1144039661758300260) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 119311441748119) (lf 7969786155846221561878) (lf 119311441748119) (lf 119311441748119)) (lf 1121531562716496056)) (node (node (lf 11879456905) (lf 128655343976554) (lf 11879456905) (lf 11879456905)) (node (lf 12349513892) (lf 1080980471284629588) (lf 12349513892) (lf 12349513892)) (node (lf 122610245099679) (lf 972878686393663536) (lf 122610245099679) (lf 122610245099679)) (lf 3162407)) (node (node (lf 120409073885339) (lf 126456320852070) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161600707) (lf 136355548954736) (lf 14161600707) (lf 14161600707)) (lf 128108608643239) (lf 3408249)) (node (node (lf 12148056227) (lf 1035927981933772854) (lf 12148056227) (lf 12148056227)) (node (lf 114362968211596) (lf 936823494652624904) (lf 114362968211596) (lf 114362968211596)) (lf 8855513644349823500462) (lf 136351925231736))) (node (node (node (lf 1400971) (lf 8486457120597125791768) (lf 1400971) (lf 1400971)) (node (lf 4228259887) (lf 1035930181091246134) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769431) (lf 7969732118148251156512) (lf 66526963769431) (lf 66526963769431)) (lf 2089209)) (node (node (lf 10182981044251920580612) (lf 1080980469271363668) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076626847213796245654) (lf 117661435084876) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1585320401457315872) (lf 1044943977549987910) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3211591)) (node (node (lf 2214846487) (lf 1026932876770050124) (lf 2214846487) (lf 2214846487)) (node (lf 125907840311429) (lf 8412724220483030745172) (lf 125907840311429) (lf 125907840311429)) (lf 62129454243941) (lf 98966248153112)) (node (node (lf 1368103) (lf 15033860192) (lf 1368103) (lf 1368103)) (node (lf 16040714439) (lf 936849886690279432) (lf 16040714439) (lf 16040714439)) (lf 132507191877809) (lf 1026932874555457612))))) (node (node (node (node (node (lf 548869) (lf 1117010364392734806) (lf 548869) (lf 548869)) (node (lf 10847144912192639614982) (lf 16644472952) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12396716465226540220432) (lf 8781505937789120135176) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 974947)) (node (node (lf 9887797105876965343236) (lf 8265105198911463276568) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4228243495) (lf 116560447045686) (lf 4228243495) (lf 4228243495)) (node (lf 66526426865689) (lf 7969786161343779700768) (lf 66526426865689) (lf 66526426865689)) (lf 1974497)) (node (node (lf 84022336846697872777953286) (lf 1080981568782991446) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136901614297269) (lf 128656551526476) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101321425) (lf 1044949475108126800) (lf 15101321425) (lf 15101321425)) (lf 3457357)) (node (node (lf 4228112407) (lf 1008922876307046484) (lf 4228112407) (lf 4228112407)) (node (lf 1026937276495052932) (lf 9371981933915436531796) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 136904835916005) (lf 12080873607))) (node (node (node (lf 1335443) (lf 1144040758518464614) (lf 1335443) (lf 1335443)) (node (lf 12416589989) (lf 1080980470881976404) (lf 12416589989) (lf 12416589989)) (node (lf 6107586579) (lf 1071957875780075532) (lf 6107586579) (lf 6107586579)) (lf 8121147479)) (node (node (lf 1187975) (lf 125355869569124) (lf 1187975) (lf 1187975)) (node (lf 1369155862660497424) (lf 8486466144289054965814) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 52232909905995) (lf 8781623044573571514400) (lf 52232909905995) (lf 52232909905995)) (lf 3293449)) (node (node (lf 13745439023113) (lf 112162267037772) (lf 13745439023113) (lf 13745439023113)) (node (lf 855786745484361882) (lf 128657222615126) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15504007363) (lf 8560262136579375169606) (lf 15504007363) (lf 15504007363)) (lf 3318163)) (node (node (lf 88521357631641) (lf 1035947772606201946) (lf 88521357631641) (lf 88521357631641)) (node (lf 129206509478091) (lf 8412724223781565628506) (lf 129206509478091) (lf 129206509478091)) (lf 130857656139946) (lf 1409163))) (node (node (node (lf 13221568645) (lf 1008900884732313624) (lf 13221568645) (lf 13221568645)) (node (lf 1342097980609806346) (lf 1144034164200161370) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1531272257522401300) (lf 122058139484180) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 16577650871)) (node (node (lf 3288473613) (lf 128654941323370) (lf 3288473613) (lf 3288473613)) (node (lf 12550856883) (lf 15436562534) (lf 12550856883) (lf 12550856883)) (node (lf 69825498701915) (lf 7969849215037097885734) (lf 69825498701915) (lf 69825498701915)) (lf 3293463)) (node (node (lf 972878684850667656) (lf 1008906383632629814) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 401441) (lf 126459138850916) (lf 401441) (lf 401441)) (lf 127558718603428) (lf 3506539)) (node (node (lf 15235063971) (lf 1117019162968784998) (lf 15235063971) (lf 15235063971)) (node (lf 44535388872717) (lf 8634112179761805312100) (lf 44535388872717) (lf 44535388872717)) (lf 132507192058063) (lf 119858848129114))) (node (node (node (lf 1188963496369373188) (lf 112160387203096) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 97318390292621) (lf 1080992565509881962) (lf 97318390292621) (lf 97318390292621)) (node (lf 122609976533143) (lf 7969849206241004863510) (lf 122609976533143) (lf 122609976533143)) (lf 1720444884563509310)) (node (node (lf 7674638256168252833928) (lf 14362574934) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11437512780695877238806) (lf 1053965470590124128) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9371954918371161194702) (lf 8781623053369664536624) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3244331)) (node (node (lf 8043618172539944263818) (lf 13691617356) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1613893) (lf 8634112166567665778764) (lf 1613893) (lf 1613893)) (lf 127008828350631) (lf 3539321)) (node (node (lf 12148121765) (lf 117660227895382) (lf 12148121765) (lf 12148121765)) (node (lf 7449731147) (lf 7969669054559328321544) (lf 7449731147) (lf 7449731147)) (lf 62129856913489) (lf 14630838362)))) (node (node (node (node (lf 1106053) (lf 1035947770123173978) (lf 1106053) (lf 1106053)) (node (lf 15503646887) (lf 981896881033134156) (lf 15503646887) (lf 15503646887)) (node (lf 132505178579089) (lf 8560262102494514708488) (lf 132505178579089) (lf 132505178579089)) (lf 679987)) (node (node (lf 95118293082253) (lf 9371927857734559154200) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819243183) (lf 125356540198966) (lf 12819243183) (lf 12819243183)) (node (lf 119311441764505) (lf 999900283084193824) (lf 119311441764505) (lf 119311441764505)) (lf 3195139)) (node (node (lf 100615985504407) (lf 1053965468576858208) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416622745) (lf 117661971955796) (lf 12416622745) (lf 12416622745)) (node (lf 15101272225) (lf 1071975470918910040) (lf 15101272225) (lf 15101272225)) (lf 3391829)) (node (node (lf 12819112095) (lf 1117009267364134996) (lf 12819112095) (lf 12819112095)) (node (lf 12027664488512300269574) (lf 8412697199984778100822) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16175145189) (lf 1278091))) (node (node (node (lf 1089541) (lf 102265051611160) (lf 1089541) (lf 1089541)) (node (lf 15637717129) (lf 1008923976355545174) (lf 15637717129) (lf 15637717129)) (node (lf 14295916691) (lf 972859988789870612) (lf 14295916691) (lf 14295916691)) (lf 8523800631)) (node (node (lf 1302667) (lf 136350985846904) (lf 1302667) (lf 1302667)) (node (lf 11879686289) (lf 8634085132875273601078) (lf 11879686289) (lf 11879686289)) (node (lf 1558295504352788506) (lf 972878685588357156) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3293453)) (node (node (lf 18143619751945) (lf 123157383315552) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015911309471) (lf 123159932829786) (lf 105015911309471) (lf 105015911309471)) (node (lf 8634112179769926238370) (lf 8781695128555888640080) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3490145)) (node (node (lf 123705863938193) (lf 1144034163663290458) (lf 123705863938193) (lf 123705863938193)) (node (lf 129206509461699) (lf 8855464095949909688410) (lf 129206509461699) (lf 129206509461699)) (lf 62129856929895) (lf 123156846174304))) (node (node (node (lf 882795696314450053) (lf 1080958478770372632) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 129204361732267) (lf 1080987067951743072) (lf 129204361732267) (lf 129204361732267)) (node (lf 14295908548) (lf 1044953867785797652) (lf 14295908548) (lf 14295908548)) (lf 206716307161192)) (node (node (lf 5435957257) (lf 12215091254) (lf 5435957257) (lf 5435957257)) (node (lf 12550824083) (lf 17047175294) (lf 12550824083) (lf 12550824083)) (node (lf 123710025195735) (lf 7969930279830390702118) (lf 123710025195735) (lf 123710025195735)) (lf 3244315)) (node (node (lf 1270031589404983306) (lf 1523884) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 5033730115) (lf 128658296356966) (lf 5033730115) (lf 5033730115)) (lf 1892455) (lf 3457393)) (node (node (lf 8338730055520019054755) (lf 1144050656337707128) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724082829) (lf 9150666050922397696102) (lf 114912724082829) (lf 114912724082829)) (lf 131407411994799) (lf 918834384642424839))) (node (node (node (lf 684626317392527492) (lf 125354526933016) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 96768634470564) (lf 1144050656874578040) (lf 96768634470564) (lf 96768634470564)) (node (lf 9076770979996205891734) (lf 8560262110191096102934) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17114718431)) (node (node (lf 10403111059) (lf 15704752234) (lf 10403111059) (lf 10403111059)) (node (lf 135802505339063) (lf 1080990366889279590) (lf 135802505339063) (lf 135802505339063)) (node (lf 9371950412022486253726) (lf 1044939579503476798) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3244337)) (node (node (lf 87971467575436) (lf 15033794656) (lf 87971467575436) (lf 87971467575436)) (node (lf 55531042021381) (lf 9371999943915899535436) (lf 55531042021381) (lf 55531042021381)) (lf 9076870068535266394310) (lf 3359103)) (node (node (lf 15369412773) (lf 128655344173162) (lf 15369412773) (lf 15369412773)) (node (lf 14027448519) (lf 7969714090555602108424) (lf 14027448519) (lf 14027448519)) (lf 1657386792662138960) (lf 15436144742)))) (node (node (node (node (lf 1597573) (lf 1080983766665396314) (lf 1597573) (lf 1597573)) (node (lf 12416508069) (lf 1117004869854494796) (lf 12416508069) (lf 12416508069)) (node (lf 1080987069898670224) (lf 828753600296828940) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 2023603)) (node (node (lf 112710479093893) (lf 9150666008041444212760) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040452267) (lf 136351656640566) (lf 16040452267) (lf 16040452267)) (node (lf 136903762026649) (lf 7969876233336327274528) (lf 136903762026649) (lf 136903762026649)) (lf 3318163)) (node (node (lf 118209782210711) (lf 1080989265364385892) (lf 118209782210711) (lf 118209782210711)) (node (lf 1116994424628740248) (lf 128657088397396) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 6913040483) (lf 7969903271426765963326) (lf 6913040483) (lf 6913040483)) (lf 3359063)) (node (node (lf 14966579355) (lf 1026938374328189014) (lf 14966579355) (lf 14966579355)) (node (lf 963883583311200390) (lf 8412724221582542372950) (lf 963883583311200390) (lf 963883583311200390)) (lf 1630363545429098570) (lf 128653330571370))) (node (node (node (lf 4630585349) (lf 1053928084913078296) (lf 4630585349) (lf 4630585349)) (node (lf 15637880969) (lf 1117010367412633686) (lf 15637880969) (lf 15637880969)) (node (lf 14698569923) (lf 101165807435796) (lf 14698569923) (lf 14698569923)) (lf 16712130791)) (node (node (lf 1433735) (lf 1474716) (lf 1433735) (lf 1433735)) (node (lf 1080961229026328720) (lf 9371981917422762115126) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 120410684874907) (lf 8560145024297365651492) (lf 120410684874907) (lf 120410684874907)) (lf 3293455)) (node (node (lf 88520954929289) (lf 131953476337776) (lf 88520954929289) (lf 88520954929289)) (node (lf 140200551833759) (lf 136354072559706) (lf 140200551833759) (lf 140200551833759)) (lf 1603338648727339076) (lf 3424613)) (node (node (lf 1008894837821472912) (lf 1080987067414872160) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8634004080183119200394) (lf 9371999951612480929882) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 69826438324327) (lf 131952939196528))) (node (node (node (lf 581639) (lf 12080840728) (lf 581639) (lf 581639)) (node (lf 102816082649251) (lf 1053967669210726500) (lf 102816082649251) (lf 102816082649251)) (node (lf 52232641372183) (lf 8560009908611962896406) (lf 52232641372183) (lf 52232641372183)) (lf 16712016089)) (node (node (lf 11879456909) (lf 1523868) (lf 11879456909) (lf 11879456909)) (node (lf 12349513906) (lf 1080976073238118476) (lf 12349513906) (lf 12349513906)) (node (lf 123710025162911) (lf 936849888971980842) (lf 123710025162911) (lf 123710025162911)) (lf 3195173)) (node (node (lf 120407194837147) (lf 119859251085402) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161584323) (lf 131957099724906) (lf 14161584323) (lf 14161584323)) (lf 108203214782563847118798918) (lf 3424627)) (node (node (lf 1315106069256880132) (lf 981884786405228598) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 936861435992506508) (lf 9372063014101892137072) (lf 936861435992506508) (lf 936861435992506508)) (lf 140203773452463) (lf 1523847))) (node (node (node (lf 614411) (lf 136349643374616) (lf 614411) (lf 614411)) (node (lf 1433647) (lf 963872587053187126) (lf 1433647) (lf 1433647)) (node (lf 53332287348821) (lf 972878684917268506) (lf 53332287348821) (lf 53332287348821)) (lf 140204310257855)) (node (node (lf 14161240211) (lf 963882480913006668) (lf 14161240211) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 1144046259230720112) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332689952801) (lf 936857586492899398) (lf 53332689952801) (lf 53332689952801)) (lf 3547567)) (node (node (lf 10738704524) (lf 16107536496) (lf 10738704524) (lf 10738704524)) (node (lf 125908377182403) (lf 8855401042256591503444) (lf 125908377182403) (lf 125908377182403)) (lf 9076870068535266164902) (lf 3473791)) (node (node (lf 125905692565637) (lf 14228553812) (lf 125905692565637) (lf 125905692565637)) (node (lf 14966972619) (lf 7969741112153366380552) (lf 14966972619) (lf 14966972619)) (lf 132507192074417) (lf 16644104312)))) (node (node (node (node (lf 1597575) (lf 1053967666459263076) (lf 1597575) (lf 1597575)) (node (lf 11879637129) (lf 1008922876843917396) (lf 11879637129) (lf 11879637129)) (node (lf 6107603027) (lf 936849886958714892) (lf 6107603027) (lf 6107603027)) (lf 135255098540210)) (node (node (lf 7526974222789667537028) (lf 1409180) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8781505959783715651750) (lf 8633995060882726027318) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1117012018962530456) (lf 7969903254934091546656) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3178761)) (node (node (lf 7896026205551489900678) (lf 1117024659453182064) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 104466155454634) (lf 119861129461846) (lf 104466155454634) (lf 104466155454634)) (node (lf 15772459235) (lf 8191291225207982391364) (lf 15772459235) (lf 15772459235)) (lf 3391835)) (node (node (lf 1318945) (lf 1117010366875762774) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 9371972927815693402198) (lf 1663051) (lf 1663051)) (lf 131407411962059) (lf 12081004555))) (node (node (node (lf 4630683653) (lf 11543969816) (lf 4630683653) (lf 4630683653)) (node (lf 1044936279761125512) (lf 1035947773143072858) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 46734814781461) (lf 1044923081459761172) (lf 46734814781461) (lf 46734814781461)) (lf 17114783959)) (node (node (lf 1695919) (lf 119858848301146) (lf 1695919) (lf 1695919)) (node (lf 12282405043) (lf 14362820694) (lf 12282405043) (lf 12282405043)) (node (lf 120410617757850) (lf 7969759143044550311974) (lf 120410617757850) (lf 120410617757850)) (lf 3277077)) (node (node (lf 119309428072601) (lf 12215222326) (lf 119309428072601) (lf 119309428072601)) (node (lf 1144019321196232862) (lf 128657893703776) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 128108474425541) (lf 3359083)) (node (node (lf 2886000675) (lf 1080989266438127716) (lf 2886000675) (lf 2886000675)) (node (lf 1679437) (lf 9371972933313251541088) (lf 1679437) (lf 1679437)) (lf 132507192090855) (lf 1474695))) (node (node (node (lf 1630343) (lf 954865385785163800) (lf 1630343) (lf 1630343)) (node (lf 8633859947400709554314) (lf 1053968768722354278) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 122610110881991) (lf 936849887629803542) (lf 122610110881991) (lf 122610110881991)) (lf 2089087)) (node (node (lf 14026940553) (lf 131953878859888) (lf 14026940553) (lf 14026940553)) (node (lf 1499191) (lf 1144030866067931220) (lf 1499191) (lf 1499191)) (node (lf 140202699612367) (lf 1044936280431722544) (lf 140202699612367) (lf 140202699612367)) (lf 3211559)) (node (node (lf 120409073901723) (lf 128655344107626) (lf 120409073901723) (lf 120409073901723)) (node (lf 15235342531) (lf 139654083887216) (lf 15235342531) (lf 15235342531)) (lf 131407277777095) (lf 3424633)) (node (node (lf 15369281699) (lf 1053942380443287606) (lf 15369281699) (lf 15369281699)) (node (lf 5436465223) (lf 972852292208459784) (lf 5436465223) (lf 5436465223)) (lf 9372026984762365821102) (lf 139650460115070))) (node (node (node (lf 1663115) (lf 8634031073187070640152) (lf 1663115) (lf 1663115)) (node (lf 7449485359) (lf 1053944579600760886) (lf 7449485359) (lf 7449485359)) (node (lf 53332287348761) (lf 7969741125347505913888) (lf 53332287348761) (lf 53332287348761)) (lf 2089201)) (node (node (lf 1243039678253408260) (lf 1144030864054665300) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 9076653869361651826838) (lf 119860458373196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585320401457250336) (lf 936859785516154954) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3293511)) (node (node (lf 4228128799) (lf 1117004869317623884) (lf 4228128799) (lf 4228128799)) (node (lf 125908377182341) (lf 8634085149367948017748) (lf 125908377182341) (lf 125908377182341)) (lf 66527500755045) (lf 10201653272)) (node (node (lf 56628540137507) (lf 15302295652) (lf 56628540137507) (lf 56628540137507)) (node (lf 16040845519) (lf 972878683709308936) (lf 16040845519) (lf 16040845519)) (lf 16175145169) (lf 1035940073810214988))))) (node (node (node (node (node (lf 286739) (lf 1144031962157006934) (lf 286739) (lf 286739)) (node (lf 11745419427) (lf 17047126142) (lf 11745419427) (lf 11745419427)) (node (lf 132505178595533) (lf 7969876220142187741192) (lf 132505178595533) (lf 132505178595533)) (lf 974931)) (node (node (lf 1207006482449645572) (lf 9371909843336049639448) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 7449468967) (lf 117659958689846) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769369) (lf 8781442900588476366880) (lf 66526963769369) (lf 66526963769369)) (lf 139654621692128)) (node (node (lf 84023517438318590189256710) (lf 1144031963566293078) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416639129) (lf 131955086458956) (lf 12416639129) (lf 12416639129)) (node (lf 15101321377) (lf 1071971072872398928) (lf 15101321377) (lf 15101321377)) (lf 3178833)) (node (node (lf 6375596055) (lf 1026937274816561236) (lf 6375596055) (lf 6375596055)) (node (lf 1026937276964839556) (lf 8855491114249139077204) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 15638257893) (lf 12080873611))) (node (node (node (lf 1597587) (lf 1080992562758418538) (lf 1597587) (lf 1597587)) (node (lf 11879620745) (lf 1117009267901005908) (lf 11879620745) (lf 11879620745)) (node (lf 14430150867) (lf 8560262104693537964044) (lf 14430150867) (lf 14430150867)) (lf 8121147447)) (node (node (lf 1302673) (lf 126455381196902) (lf 1302673) (lf 1302673)) (node (lf 11879702701) (lf 8265123229802647207990) (lf 11879702701) (lf 11879702701)) (node (lf 1558297154224275530) (lf 7969741127546529169444) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3326217)) (node (node (lf 48929945346069) (lf 116560313548884) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564735) (lf 131955757547606) (lf 1564735) (lf 1564735)) (node (lf 15504007331) (lf 8560262138778398425162) (lf 15504007331) (lf 15504007331)) (lf 3375457)) (node (node (lf 123705863954589) (lf 1053962171115716698) (lf 123705863954589) (lf 123705863954589)) (node (lf 120410282221763) (lf 8486511200076538052698) (lf 120410282221763) (lf 120410282221763)) (lf 130857655943338) (lf 116559775956999))) (node (node (node (lf 11074117765) (lf 1026915283241828376) (lf 11074117765) (lf 11074117765)) (node (lf 10994736874783047434250) (lf 1026943872423198816) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 119311307530437) (lf 127555697704980) (lf 119311307530437) (lf 119311307530437)) (lf 9372063017957162926262)) (node (node (lf 5435957261) (lf 131953476206704) (lf 5435957261) (lf 5435957261)) (node (lf 12282388643) (lf 15704997994) (lf 12282388643) (lf 12282388643)) (node (lf 53332690034719) (lf 8781505954281794551846) (lf 53332690034719) (lf 53332690034719)) (lf 3490073)) (node (node (lf 7969822190145161576584) (lf 1026920782142144566) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 175926021586976) (lf 131956697071716) (lf 175926021586976) (lf 175926021586976)) (lf 1044961022799544484) (lf 3285391)) (node (node (lf 11476983971) (lf 1117021361992040554) (lf 11476983971) (lf 11476983971)) (node (lf 1495239061920104516) (lf 8855491123045232099428) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 132507192058031) (lf 125356406268004))) (node (node (node (lf 9731907717) (lf 116558433779736) (lf 9731907717) (lf 9731907717)) (node (lf 95119232770189) (lf 1117021362528911466) (lf 95119232770189) (lf 95119232770189)) (node (lf 9076798002144061571270) (lf 7969876227838769135638) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1720444884026638398)) (node (node (lf 1204243) (lf 15033663584) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 1053967669613379684) (lf 101717107957911) (lf 101717107957911)) (node (lf 9371954918371161194654) (lf 936853188446388286) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3309867)) (node (node (lf 8043618171440365453450) (lf 14228488276) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 55530505150531) (lf 8855473095452583051340) (lf 55530505150531) (lf 55530505150531)) (lf 135805726941383) (lf 3187075)) (node (node (lf 11611185285) (lf 123157786034272) (lf 11611185285) (lf 11611185285)) (node (lf 6375989319) (lf 8559964864919107715080) (lf 6375989319) (lf 6375989319)) (lf 62129856913457) (lf 15033491552)))) (node (node (node (node (lf 1138821) (lf 1035947770391609434) (lf 1138821) (lf 1138821)) (node (lf 127005875298467) (lf 1008918478797406284) (lf 127005875298467) (lf 127005875298467)) (node (lf 1080987069898670284) (lf 8781623031379431981064) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 1666396739890462770)) (node (node (lf 112710479126669) (lf 9371954879332323426328) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040468655) (lf 126456051843126) (lf 16040468655) (lf 16040468655)) (node (lf 123709622509721) (lf 1044936279357980704) (lf 123709622509721) (lf 123709622509721)) (lf 3227907)) (node (node (lf 118209782161559) (lf 1080987066341130336) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711622837) (lf 123159530176596) (lf 16711622837) (lf 16711622837)) (node (lf 15101206689) (lf 1044957171689521246) (lf 15101206689) (lf 15101206689)) (lf 3424597)) (node (node (lf 14966595743) (lf 1144030865128407124) (lf 14966595743) (lf 14966595743)) (node (lf 12027736546106338197510) (lf 8486484176279750525014) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16712016101) (lf 119857237549146))) (node (node (node (lf 872488965) (lf 10470227992) (lf 872488965) (lf 872488965)) (node (lf 12416589961) (lf 1026938374865059926) (lf 12416589961) (lf 12416589961)) (node (lf 14698602707) (lf 1044917583901540372) (lf 14698602707) (lf 14698602707)) (lf 7986798679)) (node (node (lf 1433739) (lf 139649520730238) (lf 1433739) (lf 1433739)) (node (lf 16174686381) (lf 9150593966940080570422) (lf 16174686381) (lf 16174686381)) (node (lf 122610245066955) (lf 999900283352629284) (lf 122610245066955) (lf 122610245066955)) (lf 3162383)) (node (node (lf 48929945329673) (lf 125356406571108) (lf 48929945329673) (lf 48929945329673)) (node (lf 140200551866551) (lf 126458467762266) (lf 140200551866551) (lf 140200551866551)) (node (lf 1876069) (lf 8560289168072744091736) (lf 1876069) (lf 1876069)) (lf 3514795)) (node (node (lf 725166411895472272) (lf 1026943871886327904) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 129207314800843) (lf 9371972930014716657754) (lf 129207314800843) (lf 129207314800843)) (lf 69826572574827) (lf 125355869397092))) (node (node (node (lf 73735) (lf 1116987275789402136) (lf 73735) (lf 73735)) (node (lf 102815948431523) (lf 1117015864970772576) (lf 102815948431523) (lf 102815948431523)) (node (lf 14497259716) (lf 828750302432985110) (lf 14497259716) (lf 14497259716)) (lf 206716307161176)) (node (node (lf 5436219409) (lf 1035927980323160118) (lf 5436219409) (lf 5436219409)) (node (lf 6863008549520194945170) (lf 981896881435787340) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123710025195679) (lf 8191327237512327004198) (lf 123710025195679) (lf 123710025195679)) (lf 3277083)) (node (node (lf 10404368998033136959498) (lf 112162669690956) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 5033746499) (lf 131956831289446) (lf 5033746499) (lf 5033746499)) (lf 65427989127207) (lf 3482023)) (node (node (lf 1351717) (lf 12215287862) (lf 1351717) (lf 1351717)) (node (lf 112713566560397) (lf 9372063008604333998182) (lf 112713566560397) (lf 112713566560397)) (lf 140203773485263) (lf 918834384642424843))) (node (node (node (lf 106507) (lf 126454038577176) (lf 106507) (lf 106507)) (node (lf 96768634470540) (lf 12483739702) (lf 96768634470540) (lf 96768634470540)) (node (lf 9076798002144061472918) (lf 8781623039076013375510) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 17114718399)) (node (node (lf 12013723795) (lf 16107405424) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669463) (lf 1080992565912535146) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843297) (lf 936856486981271620) (lf 1843297) (lf 1843297)) (lf 3359031)) (node (node (lf 10738704538) (lf 15302230116) (lf 10738704538) (lf 10738704538)) (node (lf 11953940561512599404548) (lf 9372026965513663807564) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 9076870068535266394278) (lf 3383707)) (node (node (lf 15369281669) (lf 131953879056496) (lf 15369281669) (lf 15369281669)) (node (lf 14966989007) (lf 8560009900915381501960) (lf 14966989007) (lf 14966989007)) (lf 1657386792662138928) (lf 15704580202)))) (node (node (node (node (lf 1138823) (lf 1026943869671735392) (lf 1138823) (lf 1138823)) (node (lf 11208532105) (lf 1144026467618766924) (lf 11208532105) (lf 11208532105)) (node (lf 1080987069898653840) (lf 7969759128750899150860) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 1859795)) (node (node (lf 112711552835717) (lf 12081004700) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819226791) (lf 139650191573046) (lf 12819226791) (lf 12819226791)) (node (lf 1117015867454570708) (lf 8191237162221244547104) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3482023)) (node (node (lf 6715326495144419672198) (lf 1144039660147687524) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015911276699) (lf 131955623329876) (lf 105015911276699) (lf 105015911276699)) (node (lf 7181475939) (lf 8560262132181328658494) (lf 7181475939) (lf 7181475939)) (lf 3424599)) (node (node (lf 12819095703) (lf 1035945573582946390) (lf 12819095703) (lf 12819095703)) (node (lf 1035941177349128326) (lf 8486511197877514797142) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1630363545429098538) (lf 131951865454704))) (node (node (node (lf 1409392645) (lf 1116978479696379928) (lf 1409392645) (lf 1409392645)) (node (lf 828759099600830600) (lf 1144031965176905814) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14698569875) (lf 936836688792256532) (lf 14698569875) (lf 14698569875)) (lf 16712130775)) (node (node (lf 1695879) (lf 112162266906700) (lf 1695879) (lf 1695879)) (node (lf 1466419) (lf 8855491097756464660534) (lf 1466419) (lf 1466419)) (node (lf 122060489244874) (lf 8781505953182282924068) (lf 122060489244874) (lf 122060489244874)) (lf 3178773)) (node (node (lf 119307817394327) (lf 136351522848888) (lf 119307817394327) (lf 119307817394327)) (node (lf 860289795624386718) (lf 139652607492186) (lf 860289795624386718) (lf 860289795624386718)) (lf 1603338648727339044) (lf 3457381)) (node (node (lf 1008894837687255184) (lf 1117015864433901664) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 8634058124478226456714) (lf 9372026973210245202010) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 61030076833871) (lf 136350985674872))) (node (node (node (lf 1122439) (lf 100065759117336) (lf 1122439) (lf 1122439)) (node (lf 129205167055019) (lf 1080989266974998628) (lf 129205167055019) (lf 129205167055019)) (node (lf 103367511432038939215151126) (lf 7969732112650693017622) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16712016057)) (node (node (lf 14026940557) (lf 116560716070996) (lf 14026940557) (lf 14026940557)) (node (lf 101167217918116) (lf 963886880972783700) (lf 101167217918116) (lf 101167217918116)) (node (lf 122610245099727) (lf 1044936280029069354) (lf 122610245099727) (lf 122610245099727)) (lf 3227941)) (node (node (lf 102814874558611) (lf 123157785968736) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235326147) (lf 136355146301546) (lf 15235326147) (lf 15235326147)) (lf 108203214782563847118798886) (lf 3252619)) (node (node (lf 160535408844804) (lf 1008906384169500726) (lf 160535408844804) (lf 160535408844804)) (node (lf 114362968260748) (lf 720650709317615624) (lf 114362968260748) (lf 114362968260748)) (lf 9372026984762366017742) (lf 1523851))) (node (node (node (lf 1155211) (lf 139648178307096) (lf 1155211) (lf 1155211)) (node (lf 3288719403) (lf 1008908583326974006) (lf 3288719403) (lf 3288719403)) (node (lf 66526426882133) (lf 7969849208440028119066) (lf 66526426882133) (lf 66526426882133)) (lf 140203773386943)) (node (node (lf 945853788618670227) (lf 963886878959517780) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 9076653869361651925158) (lf 1144050657277231224) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287299617) (lf 972886383511928902) (lf 53332287299617) (lf 53332287299617)) (lf 3195205)) (node (node (lf 1302559) (lf 16644407416) (lf 1302559) (lf 1302559)) (node (lf 125908377247941) (lf 9150548947436481200212) (lf 125908377247941) (lf 125908377247941)) (lf 9076870067985174806694) (lf 3506559)) (node (node (lf 125906229436549) (lf 14362771542) (lf 125906229436549) (lf 125906229436549)) (node (lf 16040714443) (lf 7969759126551875895304) (lf 16040714443) (lf 16040714443)) (lf 16175194321) (lf 16644137080)))) (node (node (node (node (lf 1204363) (lf 1144039659006836836) (lf 1204363) (lf 1204363)) (node (lf 15637815463) (lf 1026937275353432148) (lf 15637815463) (lf 15637815463)) (node (lf 5704933443) (lf 972878683977744396) (lf 5704933443) (lf 5704933443)) (lf 2023543)) (node (node (lf 7527046280383705464964) (lf 112161730035788) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450033) (lf 8265096208204882935862) (lf 1450033) (lf 1450033)) (node (lf 1117015867454570648) (lf 8560226086891635212320) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3211529)) (node (node (lf 7896026205551422750854) (lf 1144046257217454192) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 104466155454618) (lf 123159664394326) (lf 104466155454618) (lf 104466155454618)) (node (lf 15369789635) (lf 8191327254005001420868) (lf 15369789635) (lf 15369789635)) (lf 3440987)) (node (node (lf 2214846489) (lf 1144031964640034902) (lf 2214846489) (lf 2214846489)) (node (lf 58829979623499) (lf 9371981935014948159574) (lf 58829979623499) (lf 58829979623499)) (lf 131407411765419) (lf 12081004683))) (node (node (node (lf 4630814725) (lf 954857689203769368) (lf 4630814725) (lf 4630814725)) (node (lf 1044936280432230536) (lf 1053962171652587610) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 48933972254741) (lf 972867685371379732) (lf 48933972254741) (lf 48933972254741)) (lf 17114783927)) (node (node (lf 7600842271574581133446) (lf 123157383184480) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550840499) (lf 14631256154) (lf 12550840499) (lf 12550840499)) (node (lf 1826911) (lf 936849888703545382) (lf 1826911) (lf 1826911)) (lf 3162391)) (node (node (lf 828750302635278472) (lf 954863188104085558) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1144019320927797406) (lf 131956428636256) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 125909316706469) (lf 3391851)) (node (node (lf 11208532131) (lf 1117018063457157220) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921925) (lf 9371981940512506298464) (lf 44535388921925) (lf 44535388921925)) (lf 132507192090831) (lf 1474699))) (node (node (node (lf 9739988966106397196292) (lf 963872585039921176) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8633913990596238000266) (lf 1080990366486626406) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 122610110881943) (lf 972878684648833046) (lf 122610110881943) (lf 122610110881943)) (lf 69826438225983)) (node (node (lf 11879587985) (lf 139650460254334) (lf 11879587985) (lf 11879587985)) (node (lf 34638307581975) (lf 1035945574522470486) (lf 34638307581975) (lf 34638307581975)) (node (lf 140202699612319) (lf 7969849220534656024624) (lf 140202699612319) (lf 140202699612319)) (lf 3260711)) (node (node (lf 120409073868947) (lf 131953878990960) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161633475) (lf 139654620758136) (lf 14161633475) (lf 14161633475)) (lf 135805324288199) (lf 3449251)) (node (node (lf 99517413499043) (lf 1523892) (lf 99517413499043) (lf 99517413499043)) (node (lf 6376005711) (lf 1044909887320129544) (lf 6376005711) (lf 6376005711)) (lf 9372026984762097385646) (lf 13691347020))) (node (node (node (lf 1155085) (lf 8855392002071987912728) (lf 1155085) (lf 1155085)) (node (lf 3154468903) (lf 1080966177365033014) (lf 3154468903) (lf 3154468903)) (node (lf 66526426882073) (lf 828755800662294560) (lf 66526426882073) (lf 66526426882073)) (lf 2089185)) (node (node (lf 1237015) (lf 1008923974744932438) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 123158993305676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585320401054597152) (lf 972888582535184458) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3342663)) (node (node (lf 6375612447) (lf 1144026467081896012) (lf 6375612447) (lf 6375612447)) (node (lf 1026937276964839618) (lf 9150593983432754987092) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 66528037642343) (lf 954846692946640920)) (node (node (lf 56628540203047) (lf 15436513382) (lf 56628540203047) (lf 56628540203047)) (node (lf 8781650092566125297862) (lf 999900281473581064) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16175145137) (lf 1080976070084001868))))))
set_option maxRecDepth 524288 in
private def p25745 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19dc6f84df58a7e18726f9c029070537c614d85de9bdf1af40054753805e1d4a6f6c1c503f1139e1fd84e69bd7010c0364ddf86960e3a6ecc5151a9d375614d866f06791c1e35787069b83009407782d503f136c61a883828edf035c1e8809e8ea7091c3a980608ed700e40dd80810d2a091a3b4c35706aa18723b3c29b0cde0cfa3afc6d70dc91d5e39684f88ea3038420842fd85fa04623a7cdb10d4a018a17ec64505ed0bd617a861505f91d0e6e0838e8ab301742ac468b80aa1a2a234c46908d501be0378dd48e7b05ec6ef473580ba3762358c17b0d610216037808480c7013c0314065809e0192030c04f00c10536038814c8403014c100408780de021a123c073048d053e038814e871f01541c7408180de02021c6c055071908160298204820b014408243a180ea0e82041c06f01051cbe20183c68e2f1d7c38b47038ebe1cd237ac76b0e051a3e3ab868e8daf1d5c36b46bb8eae1aea357c7670d5d1a263b386888de71bd4379472d8e5e1cb2391c72f0e451c4e39787128e771d3c3a147378e9e1cea382c74f0e091c963a787368c1f1dbc30746f78ede1cf236cc7250db11b563b486f68d231da436a460f8ea2183a005c69100151a3e347800a8d131a24005470180a61c026bdc07b1af50ece03e83b2813f01dc04f43b580fa0ed21dcc07d0771084602d821084c301ec130425b80f6096a12ec07b04b9354603d8d5084bf01ec12f439780ba0e5a08bc059022d047602c811c823f016408f409d80ee027204dc0770135046e02c811a8233016408c4d3b80f234ea0b1c07902c5058603c816082cf01e40b3439980ba0e621cdc05d07350e5602e83949ad30d646b44de9808a04ea69ac05b1a69379e294802a826b01640c58135022d36b602080571b59379607084149bc713a42758de1885e12f202fc18500bd1b8626489908d931d9c364469380161a4c3704ddf81d2048c0824ddd804e00441c24ddb821203da06ec04501b9080e029820280db015c0364dd981c60fb405f4747855602fa35ec7470d79375e281846c9b731b7c34e474d860e0bda380c27f0e991bee37d87690e011b0603d8289017d0ede03e83b6820f0ac405f40a181421b0408343bb80fa0eea145c05b051602fa37fc6ff0775021601780848ea71a8437247078e0e101237fc01d017d1abe35780a08d8b1dac3a9860e8d6304a4064827900bf013c02f87250dc2080400380031b71017e02786a50d8a017a346c00b01421ac434646e78e4a1b9a37cc07b0df11bc637886fe9bab013c060808100c2374e35086a89ba3108c26084a88d5b0a3419e424580e6091234ac6e70e4a1ab2134c07701aa09a434a46938e4a1a4a6d1c41d090a368a34cc6990e25373e20b84fa9b9b18843264dcb8ee21c763b5871c8ebb1d7c3ae46b58d6a028238cc7190e5e1dda386c76b0e19372631584c90cc9371e2be8d4e8edb1dbc3b68d9a8d731ae43b4869e9b8b0fc405f4dc380b2065c17581168d431d5c350450b81c2142c0da4dbd86a60f6a374c6e905491b6e69f87308d2b011c04d468b8db61b8434586950d3a1bf46de46b38d6602826decdbd00c5370637087250df9017e02f8001020936fe1f580be8d831b043ab86b29b7b00141c746bf8ece1afa367c7470d9d36d66da86da9b771d9c36d46cb8ed21b2a37cc1c104c11b7e3b386f88d631da4358416580f20592361c6c30e8e1b7a6dcc10500be36de35f8db58ece1a726d9c7690d71359e03e8d669b631a543704daf8ee21cfe3b5873e82d301e40b4474d837a08020b4c0ed02d11ba605086e90ece1aba34bc6970e9936b6068806c9b5718843318da99a82192a6d3c40107a5369603c81689a8b11ac23683f909cd0cee3108d4486730cec05c83389b47110c6d0c7130c9e1a6634c87628d371a6c3b64d9f821e0bea6cec08f07b5366e31086648d371a6c3ac864e9b330af416a4d9783360cf405e84ea9b2b18843274d93884e122c2254d918c5a1992377c76f0ddd0c4615f831105a9363e0d4816e9b1b06740b74d8b884e12342254d89861a361e15f82d48e1f1d7c38746c78d321b1a6c2c70b0e371dbc38d4d838e361dbc3ac47558c1e1c7c3af87548e2b1dbc38a4d81863e0c84165825c9aff187401280270a5935f604781ad02e135ee148825c9af30eac1e94d7789f2105e3ae875f0e55103e20780ab082d35d6316832905c135ce20d84409ae3004401383809adf0c7c191807b03820a4c12e4d5b86b2356a2afc07d07e60d641dd4559872e15642af861c9adb0afc1694d6b816202dc01541c58386071430e44698c8211a402e83f3072d35a602e83f30729359e1fa83ba9acb0ff405f4d638c22185c23544fd8c6a196a0dbc4c509f904ee06c8057027601b20d8c1b7014e06c26b0c3ef0829357e06f82b48c6718cc31d85909abb0a3c2ef4d5b80fa0fcc1d9446f88de184c2344d5987de105405384e89aaf01f41a98d5689cf01741a8839689cb139c05d84e481bb015c06e806c9aaf0f2c1f583b29aab07dc0f1802a9aa7189c243864e9aa3071c12d4d4f8c9a14dc6a6c75b0e671dac3994d4b8c36184c183820d05f535261cf84ac9a8f18842b985770af216ac6a2c64d1a87198c6a0c7591a7f1dbc3b64d3d8c4a11fc3274d3b81ea058a69cc6270c9d34de215842d005534d60e38291042134ce2608423094d) (q (ReplayFast.packedGroup 6 0x1df4194849109d633aa0cec19d027d1b56189877a86df0dbc36a869e9eeb145429a4f739ee63dd405980a500b2015c3be81b51ed6314c5f6812518713dce7ba83131ee634227bacf7500b2015c18981449eeb3dd431b8f789efb017402b8c0f0aa630227bac77d1ef23ddc7ba4c4f816e02cc02e805909d6313c2744f7b80b6016402b8bf518b204a463e4f798efa1f8c23e87e69eef017402c842708d93dd63f084830fcd38862b98e210ae93dce05b80b300ba016433d84eb09d218dc627c42f08d930d60918be097c72f8c094812d18512f8e61a8125189d2f6e5f1812317b531865ff8c61024a311275bceb70e4d3dc619487f88eaf19943ab87769edf02d4059805b00b20bd431c82fb058a0cf23bdc30f0ef53db60ad816e9ed71f9c0d0877c985704a40968c2a9ed3017402d85c30ae91ae635c80609d333a641694f6780ba016c7b2c51b0ae53d8e2cf85a10ad91a2e34582029ec3185c30d81cc9ebf09847aec2c5063d3d6e0dc8f59850e080a768cd6b072d1b461fd83968d9f02ec055813703691aae2e585230ad905361e7800786a60eca000c6ab029a00040038ed08d571b4436786e70d56091400180809da309dc7684f5788623d561b0861c9ea70e8c713459d87ee16741b083b49ea31d6c39985349e9f188c3254f4d884e3d2e322861c9e9310ac1c14f478a2e14d27a1c10f0c8a3d0a7a2c3031b313d0e21784b71d4611c27a0c18d1d9d3aee2628ebb0c12181c2ca8daf0cc13aee2628ebb1e5d3cfe310864a9e7b182421e85389e770eac1ec4e9b8a8a150c0258e9a9e73147412685a49e6f19142334f35874a0f5a799c5af0a2e0e1c2ca4f3185860b62797c4c5094d3cb62d685190b293cae04c826e9e53124c74a4e0580fa01ec7024f2780ee01ec0f982709e4b079416d47018e02018a791c07d00ee0f5a790c07d00f212ea346c34f0d193c7e69f86629e3b1c4c2204f1b8b56198a78cc07700f609ba78bc1e904d5102603e807708120f5a78ac5170a6d3c4e1cf85949e230e7c2534f0f883a110a786c07d00f23c2e21484bc9e1301dc03d82709e0f07941384f05837a1a22781c7130ec634e2780c41507ad3bfe26284a89ba701f403c8de0810b00bc0308dd301093bf603b8079035605c277dc07700f205c23c4c7891b6f01dc03c817282db01dc03c813702d904166db81049df3012404f4d45821e109c6a28448839307240e5861c9a3f18740e58322992f1c7439484fa8d6b01cc13b86b4992b06e40e844f589ea13c427b8c9689eb347c27a8c949def0354132809e9deb18a43314ef3831e02fa778c28904c63bbe0e0825a9ddb16045a74eeb8afe15f45a3476d8eda1d62692cd3119a2154c6924ee98a2e353a773c41d09513b962c0853b1dc735343264ed380b23b4a770c42f1cc93b7e2448e789dbb145c29c4edb9d9e02fc03c83229db338fc2cb4ed78bde3b5634b87609da701742374ed181021a541224ecf80f60a4c05f4ecd81960182765c0f31b49028602880a09d93012c0154ec78a4a190c30e4ec5812209ba761c4611d830644076811e9d470fcc7514ebf83260c6414983369d7b165c193824306393aee39187770e421cec2d785950c0a198275cc09902e93ade69f86609d6b145429b4eb389f61cb43bb4eb1861e0b52757c1e505a53ab618682d49d5710bc25c4ea98b5e198a753c293067d3a962458e949d470d641cb4ea18af20e1e29a87030e810dfe1bf8015070d3a7e06b809e9d3b01241e78e9b86a60e0274cc6190a913a5e26284fa9d2b10a42254e93857e0c8a748c70d0e6614d430484409d1f10a42264e8d83e60b62745c2bf05b1395e04c8e569d130264743c15b02e53a161bb844c9d07043c740c64508e139fe32282f89cfb1cec2cd4e7b8c2e15142a1804b06aa0e0273cc427089539de1bb85489ceb191408782f89ce70afc738c253064539be2d785989cdb14742d14e6b875612da734c72909f1399e322810f091a11aa732c15b0971398e290802a9cc3131425547d98c4236823e4c29306791ec63ec87c9057e0b643d881e50f91397e0f282d89cbb068427f4e5b8a42147c0154e59890211041b28e5782ea0f6c0ce840109fd395621484b6820f0aa40834e53835a069c05f4e5183da0b4a727c2530b49393628e85449c97094c18e4e498e0a1c82723c2bf0639391614a8e4383820972720c07500e638d271fc75d0e8138f633a831e9c77374471cc71f1c6f1d743274e358a2e166a256c41d095938ce31e867887cb01d41f286ae9c6301dc06980be9c5f0d441ca4e2d809202726dec3b71b7a0eea715c38f1b72018a714c5230b45389e26b8e25885e12da711c19101da0582258c4b11a75388629185dc88b7116c25b4753819609fc0de87529c3f10bc26684b69c3b045c08f845f0291386e0b0816501ea12da2fdc5fb0829379e2958de68acf15842b3861c9b6b14b430e435d86ba0d6c30e47019b6a080a361c2df01d21c0436181049c331da41c04e1787da0e5a70ac2bd05a5384e0cc81169c23030401780609c1f02f42084e0d83060532705c33d1acb0cfc16283228ebf066c6b242478376091c3af81d49c13036c0364e078bbe1774702c5230b51380e1a5838c9c0316fc05f4dff8ed20e126f8c3fd1be1359614d8d649bfb14742d44dfb810203e46fcc6bb0d5137de29185729be3) (ReplayFast.packedGroup 6 0x1d02812ca3b1d76296a390c7211e5d408e3ad8650a043120469c501f9eae0eea80ec32702960c7a808c5850a36404280dc58f09693e2e2c28f8aa0331cfc80bc74b0bd929765258a6514d2288c51f8a5d098a3cbc6e590158c5216cc3305013944a3aec50e50118c6a15b2807c329139d2d3e2d785b5169d3fb62418fec94bf16bc2da8a5ea00311ec5864f2f883a3cba529ca3b14b6296452984c509024002806c02b059a402e219861ca01334fc6e44d85947e292c5338a69083a12047978d8508812e5e2658b96a00f3f9c4658a05146318843258dab0eb616d438e8a311a6628f2800c5b51b5139f621981131d01360e2fe83da89e313c420e8d391b063cba390c5171cfa1c82006d001001940162408444a00302640b98e8907460e9c0ac8155013240048028272a00301f48005005a0060ab43605003803602d413050018382079c7f9441789fe105c32842b18eda193a006c00d05613ffe0e0854885630ac44594faf9f5e2d527f9c261016a00aa7f2c5870a8913ce2d78daa856312e430d831f064e093c21b86171d560e9c121839d05623f942798683118a232c4638e6f0b5e1cec3ba86630c4218ac51a44f3874e3f94193839d118a232c45f84f311761cec7f8c7751b913f9603e839d0cfe19ec19788b9118a1e140158d1d117e3fa446088c91162145c7f28d38856312e430d831f064e093c12584371d560e8c1d3807d0d0a19f434082b111721e1405f832d119622fc46488bb11623fa46e48feb9a8234e268ec37b081707d42a4400d801a102c4594c3b8eba3732205c24f02be0e8c1d3807d0f0a30ec015840b01223472158c0a501220ac40154fe38b663bd2649c189017d1e4614f827289eb0dec1ed42b1881a0ac41ed804b04e5003600684f513cd194e2c6854489eb093c0af800d09ea0e8c1d3807d19261e443294c93849e057c00684f507460e9c03e83db0f2230ec649802a801b13d40064fb383d21522006c00d11651be671f8f4e896b07a42a5400d849e057c00683a3074e01f437c8415014a12d26fac8f11897160447746f9874601f420687851875194e61d84b59fd600aa006c8b9001a3fcc03e8ff11c460f6c25a83a7189637d43088fe30df2184432986870c7a125c0f482730a8a08cc118813f1f66215237cc6f91ffe3bc42ff85449fff09cc2a086028df317e414a86f904e5194e30886531ffb07a42a24ffb8eb6192a7fcc6090b3537d60e48261016a0a24015827301e637d2625cff307090036127815f07b60e9c03e800d06f61e14015400d87b60e8c1d3807d070a00340258c4b18753fde23a89f6905706844154ff5838e0a441304ff38026004413080b902c13fc605480a704c200940b04fef890211d45944fed88ea21a27d9c4831f653fae07181e704e534761ed8c938096312e156827289eb0e9c04b84f49877092c0ae80be89ef297c2da8a6a89eb3fac0af88b289e7231c73788ca89e311cc27984f109ee13d421f8c3a89e7312c68e84f319253fae03e87850056093c4594fe9890211d451a4fe7890228127f2ce3f0b35312e21f8c4b09e630da7f1c1890365000613d80009c3b066470e4f518afa3d426a2c48d1a891b0e0c286c29d7716bc75d4c9580663252776c57d1dd93f8614082449f4b06547d24fdf8af63ad27ecc3291b211cf6028873c896306542584d51852235427e8cfd11fb2027a7eec04703f13f6e1db83b508520d4c226422f845e08d43014fd98026005412e80bd076900262a980089faf056c25d4fd582b63f4e25c861b06453f4605480ab04ba00a41da4fcf87fa0a5405f4fcd8c2a0c727e5c75d0c993f260ad8faa9f8f0b1417b4fc58b0219427e1ce3f0c9d3f0630c85729f7f17c476a86509f7b032c0044fbb8c360bea7dcc2bf063d1a2e1fb82950b3e176a004c0090d153ede1fe819b0cee13a27dac36b1db93ece5f18bfc8c5f18bc312862b179d1c0e38f87230e061ddc29b86050cc93ec67d78b530b5a2d627d7c5b30b5e2d327d6c6430a3615b2131c32304c635ba5a8c57b0b022d42775cb491dd62d12037c02f00dd227e44f88a506d622827d5c42909713ea630e87691f4f149c0154da98c4236a4330455d8aba1b426bdc1c71af53e961fa84b309d13b3629483a90b4517660188ecc8baf175c05e85d89f47094c1364fa18d221b727cfc04901352dfe23c847d08fe2dfa7cec04500d93d4631185151ea219327acc5531eb13e6e0b5809c9f2b1074220469b8d361982373c2311f291ad612286e70d693e6639684fe9f2f020435486d719293e56112854481f700dc06180fa9f27150c7c8c61708993e3e213844c9f1b017402d86410ae51ac616f86b09f17146c2a14f898ec21942100c1b904013e1e02e80590c2e18442384f858b660ca477a4f838c2a11c27c0c6250c9d35163228d449eff1db46e646eb854a1a443754f5d864e056c7ae4f798c1e1d627bbc51b0a89201630b861108d9200640288010aeb19047bb45718aea18442b84f739ea21942742c4271d093dc631086609edf0eac2d14f6981320f6a6fcc63b1ed10e861a783a099d718f47bb47278e5a13ea07dc0831bf203ea36acf7308e61b540908ceb0f961f9c7b584fb0e4e34fc33d8e2b8ff23dc46c84ceb861219ec7b740098012000c715477b8cee0bfa36acf73016e02d405986d50cf63dbc19f87f90f96))) (q (q (ReplayFast.packedGroup 6 0x3b12743c4f11d0e3f5444b4f5586be3d52828c5830f0a15c41098602a09f11dc2408b94a09b14642da85949fa31b5c0e84e8789e23f447438896a097011c04e4fcd853e09b23aacf370eaa119c19f8fcc94bb0abc52e50498a6a353479f504386c2163474d504186c20d4c2c685428f0b146c2c1854489e313c43c288b4a00f10dc0af84b89e7b3cf42204f8387d60ed2762c57d0c9939661b58d729acb0d641f983b494a7186c18f478582b612e47e9843706be093c1da8d6b012605ca278c00d1faa0aa62788785055202ec1dd836111fd0aa6006878509e240d452986f700fa0aa41958ec507ee16347d642a98cfa0cfc1548a5d83d209b2529c4f1001a1e1437b807d063a0c8430c82cb059a297401588ff86a63eca458c1631ac913c634284f111711d563aa8193032e3e0c1914755863a0c8430a819108e11c0e23b88fe89e31e1438180bb07760d4c33e8681001a0e743aa818d065a40d445f88cb119222f427888b08eab19f405d83bb06a61a041ce831d06420adc1628e59206a231445f8a530a2e232445e88cb0c4210743aa8f2e94a728ec52c8a5b09e22762381c681001a1e142af839d200e0c8419183270c2a186416290350ece19f419f82a9052e09b43018577039e15e445c8a01117e294c45e88cb1e5e131438150078d0200343c2855f02c6009c16683bb063a02f433e8327067e39f445c802707760fdc203839d117e231415786030af21624803503f863a064c0b1503d855e09ba81ac3cd0c0209ba3c2c07d001a0e9c1d18fd302ba057c3c2810704da09bc04b81d900553b160838ec5017d40ae31e861ca04f0fac20a4ff98c8215da0e0c1c1116a1bdc7fc824f0132409403e901aa04b01f41a99048a03734dc22650138b02280a808cd3708953fe600a8379012e3fce1dd83eb07b53f2e2bc8fad855e180a7afc01506f2025c1dd840707b539a605d833e9cb306240d981630156009c1dd4b8d89922e3252ec011002a058c05d83ba838301f421483a7074612e452e90031cb202640ac81550f8607047f94e618c4238da72cc4290972297445941c18382092413980bf01be3ae252ec3a700fa056c3c2815f049e10a401587c386f21132006c00d116a02643e18a5d1b0a36940b94d85804a009c1308a5f817a0eea52ec0b9017640d252ac193067928f638e8e68944f10744eac0990f8b120482286508f8722d400685988e8b06ac75c46f7803a413a345c2af04e51666127824b0abe090c1ce868b1b061bdc813859914021d143e18a251452289c73785af0c421d0439d875d0eea1c3c4e8864d0af215fc7d68a208f870e747308a031cde281a3a2ca431482291473785af0c421d0439d875d0eea1c3c4ea864d0af215fc7d68a3c8b33360c813855f073a4044341901314ba1d1473085990b36297c28c8a628e8b02643e2904b20351bde127868b0132090c33d90410dee1f0c8258f6907d60eec1b08fb28def0e7404c8a010cfe40ec37b855f083a39842cd85130c0a14648158a610e8a292237bca1b148628e44ea84811a721d6c822873f1ff11a2e1258243073a36143458a011cb21bdc7af873f1cc21d2c50f8a251452289c2c08a549ebf166c28b8a5b1cde295a37bca3b1486290452285811cde295437b87489cb3409c2af839d0d06404c72c8e610b36145c523902514ad398604c839d20a1396651d8a41148a16bc737873b0e7e1dd43a5870f13aa29542bc857b20ad29562d78f330bda0d944ebc4011ed11c3e31683290cc51a2e6c28243073a19ec52a868b20763d7c33f870f143e28945138e6113a11c3e04c8fcb083a1c3c4ec904d148d1d1624090450c9d1c3e28b859b0e821d143ae870f0e5a396452689d70b02189c3264fcb8132416c52c4f5f9476290c52089d51cc3145c2c086271f96166a345c09907ee1a2c1dd863b06be0d840b9831b0c3929960d280be94ab361433d809914aa28fc5118a6514ce10742c08e6120762774313864d208a40f2730ca3f14ca02641ce85ab07ee0eec1a98f69080217b4829874a9b0b093c125855f04860e74340867d1b0a415481f8a1f143628a451385170b361d1439d87230eea39843428a1c9cc313147308d9b1fb2052c1938f5f13a140fe342868101320e7482c841d0e42410c81f8a4720b7145c2cd90518e8a1c8c828504394b6294428b859b0e821d1438790428e4329645368721149d4166340839d1476290c51c8a450a2e12042cd87410eba3cfc69c85790afa275482bca3d041a15c282ac3f707760d4c2fb8f689b0b28fc6c28a22a0a71c74828c4ad029605ca6c1c0991b060dcc825904f816e0eea6c1c0991ed2360c1f5854306c20eea826c481208a34e281dc32f2075412e03e837306f64126015904782ae05ca822c75b0ec61c34821c72d1cb1410633e867f01320fdc334868b0776146c1af83530c3a3da418d841501c205c281fc41d1e5e1c7c38e870f0e52396272bc3651ed136161ce86810d0a299c5348a4b1b0a120479783650e3a1ca472b503d8cfe292a81dc63f0cf140e631d8576a06f072c0e08544a06b098401483baa027286c8098a229f87188c7e18f2ca06718842408e399c723cba80ac57f202a30ee61d87729e9f15fc7a7503189022cfa817c5b30afe36aa816c19101da058a815c63b0b0e15b2814c5810bdd409e1fb85dca027404c5144fcb9f96) (ReplayFast.packedGroup 6 0x19443ad870d088227d2848c481090a21aa76cced90c9913d604a84f4a11f16d42cb508d89062d02845c5af067542263118a629fcf27ec7f389f4a10f02540b94daf815a36ba842c3ef07460f4a841c3f509d53c0603b807d014602c4780500187760f5a7f7c079002e418a5bfd0831fde400458c4b7785960c7212ac01b039a095405f4881a1063fbc82f888116fe2dda841cb0f21062d02835d06b20b5420e23b8b1e9b3b01e40108d56850b03846ce405f98be33045fe8cdb188633a414282df024a032c02f50818c42189c3118ab4a0ff046417a507d8a4207742a4507b890e215283cc40313e5363e6c78ef902e541de23d89f6947b37442608a3ca0eb248c839c2bf20e307b416c506f8a3216b42cb49d38c4e18944e9506d945629142608a36945713242628a2aa0d702d412e5069946637245355067a0920c7c832c18d02dd34a626285b5073e34a2831c31f064201ec165506180f201ec190505f890e11ec434505d884e40aa77dc0a3015a06d477d505b859600ac82cc1571aad41565c6815720a9415e435847f163d41565c6904302a60462829c9ab1ba22672165c2cb059a00aa828c521039941260b7817301a606d27f9cff307b12a8e31286271545410e162832f0c7e3a8417f50418b5e3dc281ac2cb0a421872812c39f1d7540862608a3d1a6540762018b549deb14642da8ebd1de93ffe75d839f12c93e4e2bc8f929ebf3b5c6e64dc78ae615bc1fd83949b5f02e40cd8d808def18e4162831d063e35ec0a981570ded2ec624a844e9737124427ec58b09f92e36162832f063d2aa6162832f063929b620e87c494bf18ec7d44a4f86a60ee21dbc7170e3d00360068daf076d070608b8470801b06fc0068933038223140df8dc71265290e7a88bb0837f1a040df4755898a2e3237bc2ff1f8e0c2c08c4387865237220dfc6851b5e0edc33e83871b5e290c527800d0dee157c1ce8a6d098a297c7af81c1206a232404c8f2b1ed209c42fc85ff204a06fc3aa857114c1297e1c3893694972aa41948bb8946313147ec49318c86149c30e48b1899613145cd46f98c82127a1c3cdaf070e0ede1dc835306be113400643878cfa36bc52f802500520eec05e80bb070e093c6e388b0870f36bc52f802907760fdc05d80bd0596004c00686850dee157c03e839d076e24e437c8365070e292c49846f9859624e401483bb07ee02ec05e855f0df211343098617146224c2750cd7b06390ede49c83b7125d292e80e8517048635ec71a8ea10ae10e1e28b904d0afa0e1a518c577146235ec51f46f9873a1be4239844e9463185c3099020876f00a41dd840705960e741bb8a4b076e148418e8543064e15e4742844f14b211cc5188a4894bf003403e8daf0dee297c7af8d3703823ffc2264a5f801a36bc37b807d112e297c81e8d370dee1f0c22683cf204940f604a903386f20f6a6abc323063e0a4c12e4a5f87d6355c1dd835f08990ede8208a5f076d4076293901d063a184c19f9021841e15da80ec02505963ea418e8643067d2e562658b949fff0f3c81e4ff18c320c727f4c36514293f2e6a6864a9f6b14840ee85448b07146c2c185429e5f190430e4f1d86ca1132771c2c506560c72743c6431f5138e6239844a9b5f00347e488b49b0710a4534c04b0899299e80e8d9a94b316d48268daf1de9294616286390c390ede1db825c9497157c28d858320a2150c1fb8373077528fe19f831c864b0b141924a159dc63d1a37cd04d0afa1be2006c00d13e91d568268daf0551003633e800c8e733d1c382cf1d0e71028622a80a0801b1a0400644f186d62c12006c68500190ede2908ffe801b13c4006839d14d228fc533903314950036340868509e20edc006855f20820eec1fb83b9080e414449c839d0e091c860a5824306451c16495892d1e5e1314819872314c21ddc154c5b50c521982006c3b709e2003482183b8801b0aa42788d83001a02640f082708b330dac74843b7876e13c41ce8939125624b48198936876f16642788a510abe0e741db83b9017a0fac1fb835f1c72296450a8a43149e10743908705048611cc3aa8fe89c7327ec31084811d0e145c71c8a0d06d63f2c8244e878902188471c8a3a94a30aa40068dc68b3313c41ce88cb14b629145368a51083a12043828a170b32371e1578f2a8e0b0dac22087110e4a1c1439d8fb5079238d40e7807f048609c2511c2b7064522c60b188b106412866264866089e319f4278479b8a2a188c6e344f19d0e13c43cd8a19204222e250cc685073a1e6c51188b91452287c50e815b1dc23f5425c8a190486186c71a831f0e760c9c7f84e638a9615141bd8e628f3713c4743879b112e40861d1815b1faa12e430b861b1ade0c7c2a48293079e09740b8874700363d02804c2c51db7190c17d4d7d885e3cda3cdc6850f3528d605c81ae8f371e6c2788a350d02271a51ac79b09e20e746be889702b63b847ea86810972090c30d8e35063e1cec1938775149e28d46e48a6c9afb1a0452c47c79e8205ba3cdc4f112663a1c1d184f1073a1e6c3428939112e2484810892d1dc20ca43ac900912511e6e3e382c50f3624e444b815b1dc23f5418f892904860a4c193832d1c6a3b6c39d8d7d0eea372449647c7858a23043e3815b1faa0c7c149832d1db61d1e047817285670acc3a35021924240844964ec58c46)) (q (ReplayFast.packedGroup 6 0xdb6080898485771c5c080c1cb212e04044d489cb057618f4240892b126610741b68921171a2aa40a582430dd21d6c32885810cfa24d21b6c5170c4e34e43ad86c5056e0c7c18e814b04861ba215dc327065e0ae6240892b12661e743cc8921083a145c3138d390eb61d8c3b2870d0d8a1cb43798f9508860ae415d836b06d20db4347800b0e121af407c81a1068e13ec27f84c70986033c20282a10d65272e08089a713531e9c4d4867d12e926a62c089730902262e74581cf0e8121663928f888f4f006c4bb463183d60b62080c9270e8e072c31e801b0c6204023a0c8590ca1040615f90970c7a04047dc8e470296090c4c48983127e3ab441f81a11aa6121c3ad87630e7e1ba43968e35094a13ea374c71d0e7e12a436a84bf0b5619e2080c2bf212e0c9c4c189890f4e24fc28b86271d5a20fc0d08d53090e1d043ac87630eca1bbc39686f309fe13ec1a384c3019e1ba430682e305c20404252859b037a1ad2374c6270a2e1e9c0d08d53090e1d043ad87630eca1b1439686f3057213fc27d8347098e130c06786b50daa17a433e898a8d6b09dc35a427d819e17a413e86e88e8f006c4c64631865e10e61808438839718c40e5892c84ab3de469c41cb8c6209544d48747039612044958925924224a469c84c10eb61d8c38e872d1ba2363427d41cb890224cc0ad8b8d13a6145c49089291a72106c3ad87590c1e1c3415b844103960dac49249a98c62269e00d89368e8f0cbc31f9055060e10e212ac631124d072e0ad90df1b3a35bc191831f1aae35ec19881cb0e8e09524cfc64b10b3353478a46318cfa0afc75682bf0c62216482a8aa3136626d428b899d8b020c2c6a7499b8b02192c4a1c75b12831ccc1858f1490b318c438bc01b136d18c615f8ead133e432400d90551336052c31888591296250c71d89408c6318c424089691c7625aa318c9ab109e10742419053133a1c7c318810309821c5c22b43b78c620eda4cfc2bf1d5a4154864801b131a20fc49f84871aa61d8c39690d71305266e15f906690b3120424188588ebb056c7dc82bf0f8e19d473247418e821d746a9898c876f040c1db484386d62c1a3a4c36b15fd0ede1db84a8878f39241e347239e3e1d2221cc2c51d423f1a00dc01b087224b2390c02520b11bfe0a58d808ccf01f437f465b82b60e9c68f4637829605ba212c42505761b1223aceb30cc90c4623a8e588617073c16c401ba0ea006c21c892e803718dc00d86811269006e33d801b0d020c2c31b89cb1352131415f83111b26213432d898a8c6f248c4cf830b00360afc1888d9312d613144b386371096196e0d0848309f61ca438e88428c6f0c2c4cf8d9300360c444b584c512ce0afc31b85170b5e3af4391865b0bde0d0433387710e3a1cfc77f87210b2d1c8e2398723107a052c0d08c971dcd210e85c90668cb715e4187865a8e4736746c046f78626196a21cc2bf1d610c2e185814b0d02006c3918311108624d4188843912561bdc49448439b5e1c8e185814b0d02006c4cf84390e46266c4d4884d1ba2068423e8c968e4710e442189690def18ac6e887230eee3f646e48661064e16bc37b8948908710e44218991134e068423e862b0b5e3adc27d49ad898a13245c84305860a0b524cfc67b12f11b864cf89ad10a211f46e884c10342325a185c30b210e0c4486e430b8cf6006c843830b21d110e626286e086170c44340906d14460b1431c830b0dee10e41938bb1092a24cc1b2865b0af23d1c3988d3f20d216bc3334a23862241b434089330a2e24ac4908935125218b47ec85af08461dc439f86c514461b52874d0871b5f0c446d750e7857e24ba871c4c50992220a843d067057e248a6d7c67b127136060b79049017206346c046d58a2e165a00dc67b02b6006c36a8ee1085e135c86584bc8dab056c872861b1aae004c84e401b82b6006c31b8dd31dc210bc25f84bd0daa0e9c3e38d1fa10e0b2a3e3cd1f1aad006e0ad867b20ea438c30d8429086a355c0098385003636bc84284ea8037056c33d90e30c36355c3a3831f0646006c25d83a30f8d43960ad8e65097a36bc84150e382b612f473283a31b5e13aa870c0d902e9437e26e83a309750ede1db8456a1bb41d44974f0b82b63c2a86dc41b0e7143660ad9066a1af20fc4c081a1098213ea21ccd5706460094014843903914356235846d07f213a2869cb0d08fa219a868c15b218d433e58f847910d5433605584eaa1970ed400a909ca193056c15f90c69cbb100c72e4d439a86193a71dc6251c75431e6b782d8a18b10c48154da7873a369a861c643041a0c047e350c186020b5285fc1ed0a8d42f6218861ca17716bc7af50b982963bfa6cdc4c50c42120471b871f0ee63bfc6cd814b064e3ee280ed01d160941ae15f8d9d005641ac05a833f1c8d42de0fb82d8a16b4274859c04902e542c62d7870ea15f0c2432d4ea786463a9c18f50ad827a05ba75ec74b0e921cfc69f86610cce181475e50ab8b5e18b433050a9867e3602853c3f5076942962178dc69b1b052c6c64def85760ae46f780f8a087043c82150a3860e367a850c1bb0d1e1b94122509f8a36151a511c243144536863138da11f2935de6bb864ea13b05bc0b980d3013d352620e8d48a137004c0148380a133011411d4eff883a3bfa84bc4d91dc142561b98548a11b423443a50939fce) (ReplayFast.packedGroup 6 0x24d40e58983127121367a2884d10a2260e2d785811ebe25f61a0833a9297249c7a28882928b2c6443a84791651249600d868504aa10e40e5892512f225cc31087d3125b11cc7f4844e924b10e40e58925126624e449a8921065216048454925857e3ab421c82551107259c242883c90b32c5424288709083216423b8485108121664c0847f107d204e4b3847712d12046320856e901b3b040a048099c86391a401c46d1c26119a12ac25512451f4e2c089748b37090c2cd47af82b612f2198c331126d166e1ce859a8f53164411d47818152029c19f476586a20e62390c5170b29097611f8deb0471095615f82d5060209540e5872100360afc16c8d6f02a614343b28175008e076c04f80a9067e09747234721857e0b646b7815305aa1c843d44765857e0b646b7815305aa1c846ce86310eca00743c0476583b61cc438b44c3a102192a255c41d08362e4212ac765057e24cc2558765058a0afc15b84390986145c4958921083a189c12a44c389861d923d3c10318bd12ae25587658eca1e76342801a8ecb248c21c81cb0ec91e6638b82d28ecb25d44b9899b0c4225e23aec5af1dae3cfa384c3651ea1131e1b58b088987186c00d815b1cca141c0b744ab857e249a252c4cd1dc110e61988976876f1ccc80b436d883618dc1db43318d06006a15dc0ab09d90ae61988153063d09f61b58afc839719fc00dc1cb06da072c83a90e7039641d449782d506020ae416c827d084e11346ce8d8b1b02054c73c847305aa12ac390801b0f4e072c83a87810ed2187c3278759134634fc4a38a31138109f60e59075125e09f415cc01b0f4e072c83a82b9125e268c4c38d9b13810ae683a81cb21a224ba13ec4ab0f4e072c83a82d91ade052c15d410188f62dc200dc01b20ea072c873401b839641d449787211b3a09f408087a70396006c83a82d505b235bc0a582b908721d1c401894488730b5416c880912890aee4d1874713290ae66c587e90f5d09f608084290eba43740e5c27d03960afc496427d839609f415f893284fb20343e981cb05760ae416282bf087209f4495893912420ca426282b084fb10ec2288517058a0afc15b892b0f3a1e6449087091a72189c0d0875b0ec61d9439f86c50e5a1bcc27d84ff097e131c26184a50b2a16ac719832704fa0d1a21ccd8b20f50ae608081cb101a0aec3e982c5057e24e415c892685770aec21c480d83960afc16287d3101a24ac494847b124920360e584390c36056c8728e6509ba203425e42bb9b163bec15d480d889a05cc1e78fda8fa7072c15f89a68f8f190430e87b78a4a3e9a255cfc909561364214815b09561f1c32286748f53112c21587808ee7056c18f41cb839625b238dc4cb0e351cc669b871986e2113222bc71908ad1c6e3ad87590e3a34fc53384a88e1324a44938d8b1075072e0e589228563188415842b985720ca449046ff90b214da374cdc91cc21dca370c47b0902260233ac15b0cea3b82255c15b095519d626d8ea689570c7c2148fc921ca19d43e341cb8956072c37487090dfd12ae25582d91ade054c0a581cf05aa1c84370865d0c421c6c26287310f03076c0f5830120d51cc6215844d08960d94239864f0eb61ccc38e85390c1212a238dcead09561b84310865d05b235bc0ad8153039e0b54390801b0e36193c3ad873303b607ac180906b0856113422583650ed23b7424f864114851b8675682d505b235bc0a584ab0e62056c3908d9d00360c04370474788f638ea370c6e10fde25144e446e1839e1b842138e79089a11cc1b28edd0e4a1d84327862712791b860f581db0e8e1b8471d87a90f5d1d1e239847b090e112c3c08d368e633ab425582d91ade056c16a871b06020b646b7815b05aa1c846ce801b03b607ac11587310c4e1d1c5da88110f5d1d1e327875b0e660b646b7815b02a6073c3908d9d133e3b742be858106ca11342158d3720d6204c6fc880c8e3711cc73c871a8e631f4c4a28aaa8e3711ec243888289571edc32e801b05b235bc0a9814b039e0b543908747098a076c0f5830120d610ac226836506e225f44e38edd073e1cc438d84aa928b0c343d747b785b20b543908d9d00360c344e687b70f5f07ac0ed87171a6e113422587690c7a127a3a3c01b05b235bc0ad89aa8e2f076c0f5802a8e1343446cd896a8dff43440e586e921821bfc2438ead107d1bfe4c184c5127e3fac7ec46e9820225e214bc33f05360a5c2b846b3a0ca3a9a0e5c01b039624da21cc15b0202186c16290e51cca12f46e984d709b642a405a865b2195101632290a28397006c4db8747057e367400d810103963d144e6884f0906068420289ab098a13ec394871d0dfe3bfa202cf45057e367415dc15b1b01072e15f87470202006c86489cd1356252c19481cb098a3bfc6e58d908203040415d836da0ea26ba15dc36d020241d44c3892f20ea101415f8481128e34e43ad871d2192268c15d89950c7a0b5416c8d6f02963b9c25f86b3097e1ebc21c46b39c8e391433c4439861a0afc3908d9d1b86076c0f5905b08620d742384405865e18fc21c436d820241d400d89be85770afc6e881cb8296431a080c101125a0db415d81010396425c31e89b3134210742028945065e410c5c68aa9108a052c121867d090a1ba44da875b1f89101615d81011366145c15f84050cfa26d2202c6271339)))) (q (q (ReplayFast.packedGroup 6 0x422615b860e9d6b1ccc39f8eb5210f1b540e79075848609b2836c05d00b6016432181470c320bfa835cf910a9141a62fc827285571624155505f81320f627cbc0c11f2d1d0e2a987431eb1416e0708dc4a0b3073c29d4fef8926112a7a5cc4317fa049462f476d8eda3cfa6c8c4c51b21382e05480ab0bb9357605c80bb0bb900662c68019003b07b46a940198032007404c81e90d150076342801c989f01dc03e83d89877044c2368e4308d52aae08982fa8fb30be410a82fe8be701e403e80ad1bc63c822dfc10905f50aae15585c70c05042e64b8d5c803b277c00c858d1f6a006c28e854306ee0dec1b9810b003a0eac0ad8fd70f5e37843098437092e313a00ec01b0032163428e854306e60dec00e87bd021616347da82cb0056055c833401d8032163428e854306f60dcc085837706ca3ed400e8b7f0b7e1fd43fc87d91e9516fe1b9837b20160b2c0158157064605cc0b7808f079e3d042df8e6c803b042c3de801c821701e403d80ad015e382c7f7401d859600ac0ab8433021500662c68fb5003a07a41578a5d0f0a152c2a2827300f61864308851f0a3a012404686851c3230ec00c806b0be62aaa82bc643041a371a068c0d1013d3bde28f83750a85000606280009d37152c2a2851f070139ee0368dad21c1372e10d82fe9b93186430882f8953f08240e646cb8d961a7a544c75102e9272e0da81748bff066c19e42f3933604fa0b8c4b7097a389c0ca80be803b00744ef41478c8615ca00ec58d0d0a006c28e85430a8a07bc0ee801d06ea36dc3de806b8596372a00ec58d0d0a006c28e854503de150c6b88e7b1d360e046e48e6d0b5216ac00e809f1dee029c06980d10f5e01ac2508171058a23fc440811920ae2f7443b406b8d0a006c28e858d1d3639b42df854503de007404f80a71cf6150c2d48ef70f5e13a406880d307020d440358307058a272c11f814705e63862035c685003614742c68e9b1cf6150c3d78fe71272006c73685ab06ca25dc6ca869b0eb61d643868d3f0e1e2a7c2628a88803b1a1400d851d0b1a3a6c2d48e6d052a16fc2d585430a8a07bc1c0801d0046372473d85ff0f5e17dc0358175213a054c18d81b501b205c447f8a0720af220449b8b930d3505c669a8315047d01ae4ce817102a602fc03580e49a870df46a15055885210b46d25053831a064c0b84dcb9a6e372c01550438a4207842a25037a06e098280bc1891b492eae0ac817297230b246d248b191622e445d5500b8056055c831410b821603da61ac2c5146123fe32290bc8c5f18bc47f4a39943a3e5451c4be983ee36ba5f1cbe317d230d45ec4ff786ea10ac2264fed8b7a16927f5c64120153fa66a88ee69fa706347e2cd7b03693e9e03c807b064517862f0860298a701f46294fa5835205d27c4c4e91f4a3de60cd831e9dbb325c76e4f4b8fc23e543f24f1f8c264292773c571102235a2496c15912593b762178f4a9d7b272c79b45ff8a3a17fc2fc8e9b1cd93ade0c881189d67064407681169d63064c6d24c5386a600aa61ccac109022aea616c3b90a3e0d4c2a44bdd954e30e45ee812918592a9e5538be5025a314a553c123024a2fb254fca9f1f2a2a9a750c29304c13a0e1af83b29cc30bec17b8197023117d628e85f48577029c15d413985ee04e417f4e49a10612f2721c3f9072d38ee0a8816f031603da709c3a707a50bf617e82f4989f313c0154c3b9ad600ac20880b51875383e6748d090cbe34321dac43702b20ed485384bc876b12dc25c83b502b235aa6e8c1550971372e808815701ee05bc09b90669b9316f47364dc3950a2a2c2408a949b5f353416a4d9d8c86325c30e4d8d86a235326c0d05f20ad03c617d80f10c3935ee05480a706793576322900a9aaf151430c82d29aa7151430c82d89a9b0b04161802a9a870dd45514c97858e325a698c4b71b491dbe024876e9a5f042c09f45e1815202ac2f045f58bea169268fcd311a2e197c6974c97859200aa61dc5e10c052ed68488867090e2c3a5d8c6211a852e4e83689fa8d37188434d46778cee4122555d0371556180a5c8c4c917252dc608b846e95fb423458c4aab9c1e0982551cf3105b20b040154a8182d603b409f45f3852a09842f9903694cf191421982c90c3929967fb89f4948705d40b981a51b4927264e48b1a946319146cf4a2381320f5a4e9c10f05e927365fe806f183d272e2508e83092d27262408b42938f06ac288488999d2336c1a18c8a910b438c44484cb110922367f690d2910f22342608886936b0ca454049b382aa12f24d5c1151d01268631c89a0935302ac05d81b4934f112c09e817493430b2417b499d835229924cdc18d067919de0c7816e8beb14747fe851d0b520fdc0f4826d0bea19da4c1ce53017e252e0468174925b10dc25c492589aa045423848ff8c462e7a428c64d1b9a422233bc54504da161c6ae43318a3a094c2d2833102b63f4c190829b0cee066c70543318662094c04c884d83d209c23e9cc3b1ee110e61948daa8663094c28e85a90b4a0fdc47f83b28397006c3428925039610e43e98331126609545ac8621058a11cc16c844f039e0d947728b548fa7095421c81cb06621f4c4bc862112590cc6198892510970b14860443984aa249421c8989109a12144258f451265213600d8683138d10e64928255039610e44a58485109a) (q (ReplayFast.packedGroup 6 0x13ae0cd84ea909f094c2d4484d805614ac12c8845875616a2414c1f105b11cc6398802a904f186430882f6904b07a47f243cd879a3a7c00a8f8290473bac7768b5116b520860248c52903f175c2ef83f70b511d3e01a80628d4b06e4019806303aa1b643524205840a00cc3a7481d87ba377a40dc51d0a9115761a8855c8d47038c35148198b3e43ea339c6730c39205e18f82608ad715942b5861c902b0ef46ad46a3851e3712032c6a300c9203e0e4826086b70d6c226411f832e047a066c7691d91018e06680629017154410147ff87ea443a086c10d05f10a1e14380088ffb375c23847fb976a2bf23fbc2af224d1fce4da8af68fd7211442747db822a19142354085818202121cac39504e11eee0c980f6870b0d4c1c247b98b7a432a18ec32303260c723d6c4e9016202fa3d2c0f302c11e861948a6e8f3f109c7974017802e1e7c74987a1002f1eb400b87f70f491ece15e8e508f57003c01081f9072a3c6200bc0170fe616043f54797880613fa221c41b08ee110a3c3c3011b3117ce03b807b1e0d12460f6878487ab0ddc6274395801e00841ca4017802e1eca1cac2af03f102c605885f2804702bc056807b00f244fc3cb4017802e003c0118021003e3b446db80b10046005c1ca86350af20f5424886f687ab02c40118017072a364c0588023002e0e543dc87870d02003c051806d016201f403b802300f215e420a87bf1aae0c3c1c2867b04820f540f28e051bc21eaa3c3c00f0af2028c0368787015e028c1878681226e079415a47b98d061eca3dac6150c3215b23d9c7bf1d261f6a3d6c2af1e311e5e19f83208f2b18e4857468d87c61a3200bc7b9002e02c4056807d00f21e5c34086830cf6378c896879500f201f425d8f010f571ecc3da87bb0f5a3ffc3d54797802e1e5c3dcc0170ffa1fec15787b88ff702bc051807700f61fea3fec0af014601dc03d86810ff7213415a47f780ee01ec42647978f721e5603b807b1e2d005e3fd80168f2702bc0568336802f005c3fb478f8c2a3f0200bc6810cf6003c03c80af015a0cfc00b802320c602c4341807d1bc612ec780807b1c0e169c03b81730fba1f7c3ca87930f2e40943c747fba2821fdc3408639016202bc056807d00f601e42bc86831c0e378c2d384bb22763c043fe880b0ff615ec3ff480b80fa202c414881b104e34a440a480b8af6207c40b881d204a202a3fec82310322084412880f204a1ff289dc20d22754506192867b0fb50c9603d8079065e0c9289fc2c51f4d44f603e807b0b5144ee05880af1c4144e6213848908d944de05780a300ee01ec1208271056944d6321820d0ae6186417b4e9380f601e47494df38c76148c6f94e179d46385c1eb51339b5a09ca898c3771f2239da801c27104e6400c3605033812209c4139824f01c640cc0154fcb9f963d1a799c3db07ae0d941ce8f3296ef44bc1278b76a25f00ac0af9062a25b01ec03e8dfc88170df4205512b84a63e8c04ec27101aa0272894c52103c239da893c1e504d944961b58f4681b303646f551238aee1642102c1b9040944861e680d707d6104a6dccdb900c9447e1e88e2ca23b037c1394143828208d40a1505b860e416a88dc48510e61604436488f9622160458b488781aa05d2442c885110e223a88cc64305fd445e29185a49db314642d6857f1db1445629185c90b493f361218fcca22702341395111853e1cea887c35f095e0eea886ce911ff5442e12783229be717242b64013802637ca884c1f31eed441e1bb84488217042c015510587563f5a7bcc1951ef1440e31d85c90add3a1e64b8e86a20310bc74150ff884e43f6322810f08d93dc62628f7088af18ac22b866481a3124c227404180820342733c4271ccd36862408da09e23108c788505b821e05127f6c5231fd9385636e869103a131c61808e14878716f4714436f80f60a5482d407380e601c4638400987d200221a6c035069a0f0c1b780c100c543ee14a82609bef163472645dd8bba37dc2ef4ed59daa17c287cc29b0bb943de0e4825aa1eb064c18c8e1aa1e70fd400350f18c4e189454350ef814e02ec20950ed8022009c1c14833921606844194eb7a092062c0b740ed81da3ada875c0d9036943a608e811b014e004403649139226068441c50e786a6429a7f2c51b1fc90b96028805305c943966d68236a1c70eac25e50e1832e04726ecc6231bb11a6634c8f80a1bf434c64b8a30a1bb012c0fc4d57861e07b46ab50d7861a3942374c47b0dd1434e29283910ae526de30b84b9097a0d848534845a1a62114240883e909f26344db8483109d434e243848513090c1615e8304a1a316bc50a8721077e17b2865c5230add1dd639b8774a19314747f250c7876212da843c1cf1a9d1b6e7f186db1fbd1cee28b87250e76421c29b5019a0321652860c04b18a542f626c8e249f7b09e47de50b984ae092c00d4dbf831201e40708dbe8d9700c407580c9029e1b2c030429180f60a4405f438d87c60d3c1c650a98a3a169216fccc105be33a2852c4bf09f54236193906c9c7b148c7274a5382b6294a383d08d05fd0f8630a861302b638f473241a387c2068c38341ff83fe155a851c3290fa11d0e1f481b90e85424624f844aa11b0c9c158508b8c7a017402c842f09b211c276aced50c992fbe092812317dd2fe630c861105f52fce5f9855317f1) (ReplayFast.packedGroup 6 0x33d2028c031019204b4030403585aa0b0c16d81c31b32361c6208051191201945fd8031019204b4030869f1b6603e407480eb18ba31cc02c8eb302d23b0470e814908a2340c7128ec3218233d467783e7006901966dd82db03d6079416a82c31b0e015c10b822d044e458465f8d0519b201dc02082790e2e097c66a81bd101633d451a835907a501466dd82db03d6079416a82c31b32361c620804f00ae04d410b822d044e458462e8cbf1a0a336403b804102d6014407482790e2e097c639834919aa01c40de8689101600f46dc404f98822fec018804f18ba2e9c07480f90d7a0192027cc4100620b5416182db038636646c380590f12013c7598ec102d6048409b8451183a3404708869d0d3e1b7c6d980fd19de43040258a35071a33f2027c2d505863664620804f024233da027cd870f1201646208c7301d601c4018804f05aa0b0c16d81c301f21adc35c80c10196307466c804704263bc40158cbf19aa0d2478246b9988200c463980eb0d7203e21c6c38d19e9458616a82c3183a31046cc82db22c2317409a8174a2c3089c66c91610242048c06c8c88a2c303a4701c0c5006e37ea6dcccf5146a33ba67bc12d022e062c6444bcf81c610525e5c4511b022d0423e8874800b34346568d0119ee001466046fb97962f3a01ace03006a36e21d0c3a10df60e328afc61b085610b438b82d8a2bb3604594515b8c2a18642b74f9f87ae3e7c1e94ff381323fca88fc2510399441e1d58e289cef441c30b8e76a2070b246ed46658c521314332502d90aa27ec24189f482cf059c0b2902d01ea009c05d839708e143fe0ca8164a1a7043c1838e7e8f431e8456643f187e2105280fc3db07d6407a809c3f707653e6e4128a6289ab13543ed4f89849a169a7acc11301ed32867218804990f17347144c8383b2079c0154c55815e0cf261ec0f70f6d17ae8098a048bcf30f45f78c548bcb179464185e7194117962f585e5190d243628e858f1ff913e627c890c853320bc0d088e6842334d41088299215112d62c684b49e3b185430d880e9d0f3c747e543c78982100c1e34bb980921132365c8b1177104260848e8682f305e43654a198c5628621dac0250769251630b89448003060c00043a187c60e822fdc0e30bf50f761ee8e0297370c4c5cd4f1f861a3c926e0c5232205266e24690fe8c5f0a344cd44798c82434a148c05b05210646324862e82d306440b440d781ae447a1b6c47906d92cb61fa8f8882e310bc0b840f1859203c232dc07d0cb50ed600883b4928b10d478f4675a12e19d2498c0111b8118be310862e924b1914492486990d2251240ec2c7126106fe2c981be86b70d441ad46e3963a2cdc2648b2c8dbb034c716434f81a63e6a002c34f000a307a1a7c1b91c2a3d62002c1b91eb21b8c3788553103a33c436e8691069e33fc886852f0e8600140ea434f869e1d0a886c04906a60f3c1c14fff8966359a7ddc6131f75369e30886191ffd0c2e185853a89f3068441a44a786d61204886441789f2369c2534345868a105a8acc4ff068a17c28abc29f080217c23abc4c90ead04c6081813098d7040c6354dcf9b9e3e027e8c5ab0fa5083e10781cc9daf06ac0b74bd5841608342ed4bd39dae1932254c41d0c6e12a25e8cfd10d512f360c981648f4f11fc3d34bcb97962f342da8bd0979716bc2d98bca979f2f3c5ea85ad17a517ee1f885fa9c2b06e401c8e14a0971904236417fa0960eac0b2417d82fe05f43b65155875616a42d386170cda12da8a9c171075e02fc8a8c4db1ba1453e2e48e28a29b056c84e43b78b5e0edc7a350cf8b52168c14a85de8e471c8c2f6486990d211fc2428b0c90d3219c23b8868911b22348678b0e9e5f146c797514b81be06d23bac5b31fc61dd42ab514984b207328a3c4d9085e39aa78dc5130c0a3c6c2d25145890e36528a1c8270add45066f385a8a27f117c076513b8b022d7a421c843162d36363fa833b0ff11b2e09686ca98530fd46144a3580ba3632299c0a914690f161e28533160144de4fe910f93e60dac4fa50fb8b5e1b5221fc1a1158103f621f80fc8d1b011c0b9407580ea1a32865c0a3015a06ca1f6c4d10a220fb423750b7861a112c30d842b085a1e62857c30f1d5d420e72d81f30a9141660f98aa29fff0d741cc4d9f922606c464540438c8208346cf89d3021e30d430d861908d611b46bd83f903360e4405f8d9d051a01a40218236829b16a413883f702992f0e4588bc2899f133c6e8425f8052096c12f82951d993f062328e249f070c3416d4f4b84a609c278bc4030bd90d861b083b88d17079c3454f11884e10ac82b4f0787863fb46ad8f629de716f471e4e018b823802776c36b0a690c0e30d90b6828b0af418182d68263194409886c70ec5010e02181449dd707946384c2986a60eea5f0c1f11d152f6611d81cf0dfd138e27189aa975301f41fa8ef2974f3174620812517f52e862608ba0971f2e3c2648ba697232ea44d68bb6825f06546d2412b858a2e42093cf4b024e30a40978be0824f04ac0938bd89da3184c30d82f89d9303b424f863905f13946291851d0b210f1e1cf83c71e21377e0718d609baf19f400c4dc5884e441a6abc2c31d191c6e16289b48847108c38d470180661c02694c3b10b452d461b2839d20bd2bf630a8613089a0b641b29058936b39943d78f792105))) (q (q (ReplayFast.packedGroup 6 0x1fe46fc863b0fe23d9c2b987e90a2640a42c0829f17b102ce00484510c921b0c24f80b30cfe02962bc8649001211cc02d80590ff2363421c80a481671abc2a685890fe20d2c3f484510c920024361849f093a15e42398f810eb234fc3ad873300ba016c33f87f90b5e02cc3f7865f0a46351c3218afd062902ce02d80591efe3f64052c3270faa1f2c162911880131b0c35780b7014a154424185750af21fc43be87ed04560d240598401082a08143f186251a7a11fc76a876105420a8c34b85ed001214141f1420586923b4c1c784d30ff1002602e805900ae0024604845517c9002602e805b00b200246658c691972040c102400980b60164004845518b10f8e02e805b00ae302c66780091a450d262c587f481671abc2a88575069608c436180b7016a02cc052805d00b219241a487ed0fc6412c769838f085e1fe431784d30cce0f8c3be438f80ba01647698805097e16521a5c5870fd90d261a485750d5e08c43f7822b0d9a1e8a1a4c5750af21abc312864d0eb61ccc11885510d86017402d80570efa1fa423f8f15142a1a3c2d8834906960e3c3a186f117ea3334353874e8d1f15d42bc86af0c9a1d6c39f82310fd21e8c11590750da915d624185510d86017402d805900ae15d42b885ab0d1e18bc31d8f670ae62014354877d0fe21f8c3f787e908fe18942c0899f18da33446068bd30206032c10246a98aea120c347867b0fe91a3e35487f5016a017402d8571016e177432086130d1e1f8c361847f08ee112c3bf468f88fa1fe22bac5510fd9120e2a88575090637e43f645758b121fb2241c6810ff2154436187f50efa1fb423e848508fe1f842ba87e288fb016c02e85710b56020c5d8908d0f950f8e05986c3014a06d43f3855103420f8c243848308fa20021f1c05d00ae3dec5f68c99193a32141f18fbc8aa3154435785e98fea0c3c3de45518bd215443f887e90dbe1a3c0f487a28d1f15fc02d80571c9a08ec34787ee8dbf1abc118822b0c4615fc32687a30eb61cfc136824320de1fbc366cfa30fa91a3e14f86c88aa317a4361868f0aa21df2347c58d0fd1154634286c30166029402e805b0fce3dac0da848718fa32642a88ca28bd31a3c3de85e90fe21abc1808ec50eb234fc3e5870f0cfa1fe22f4c6af1d8a1b7c3ac8d3f0e120c042d586230f96113c3f084850bd21b3408181250fc6368c76987e5097e422c71546df8d861df2347cec50eb61ccc29786490a9a016c02b85e31fbe073c347829f0f511b3602d80571efa2fd22f4c05d00b601642f48c588d1f178c76287610d2e15f429786490a9a1b0c81485ab0b661df42c8868f0ff2121423f87e119d61f8a364c6230b5a2f4a361c6af061a1ef235ec09904e51aee2408f032009140e2818f6c85bf0b7c62f46b9857e1dca35bc44d0c360b52357c7bd0d5e35b43ea46af8f7a07943d146a9816e02d402e805b0c6a3882347c05d00b63492344c5ad0bd918be02e805b0a46172481c45e98aa631a22cac05d00b63e347fc85791fa1137628a857b0a69070e0ad84af1ce2070c3d744af8c360c5c12c83228643094c73883210c320b140cd87671c9d11b626e8faa88a7186c22544378432448a14ac5a30b520a5487b43f79572100c56443e98c36113204dc5ad013617b21f3c2c921a50f96370899308ee26121dfcff504d9031e03c8c92818b031460e80cf1831031606280c719b1013e027897687430fcc8808d68871b12bc1fa8e82869334842f48ce2821723fc0854317886e10d4015427b8c2e30f2134c6231db1084e42783f71c9d070e1d882ca837b19fc24f414f8a5609442d2413584a609ba091c43701ed03f603d8fce81b3064c18b87a481a7029c05d841481872e545de40c1898a1304595409b877e1652041cd391a821c3a038cf4f1c7e41ba032c00d1ca901866508d62809f12044b6403d885e11aa01bc8230b22342a01acd690aed002e19c82cb1d4d000662080351b0e013c7118c7300b2366416d82d50f120b0c0008cd904d23bc41098c1d19aa32fc01b81bd00a6002c1a48716801703ac038868f00161b3435e8e0d01f2339c0908197022d000616d81e51b320b54161804f0002339c0cb811702420b6c62080351b0e388c63980eb007a380c60e400185aa0b0c16d8d99188200d46c3804f1c4631cc075807104f6060c792803d183a00dc062800119aa35447778cbf01720a5402981171a0e048407c86b70d761b2435783e50d52053c1f48cfd0106128c40a8cf4809f013c16d81e50079013e16d8c41009e31746c3806119b23bc41098cd5197e019404d86c319cd026e0c6828d0c5e0cdc15e863f05f501961138ba680c3307402780c5188200dc62e80e901021aa435d80f9024203645d3403d806a011c01e809a809f310462e8c89006a0b6c0278c1d008e00f40f2809a809f048c0748037018637ea01ec0d31912035466c80a70152361c6cc8343066e339a01ac2d505860b6c6cc8c4103d600d435b8061009e04d410b822d22c2317403b80e900ca33bc01e80f902420362032cd05197e317430a861b1bd228d46808cf508da1e3c22985511645018601a869d05b6079416a82c30c3636646c38c41191201445fd8057042e458465f807700821c5c12f816f19aa018462e81230d86339c7588339074e19c425b4061877a05a476084a3074e114467e8fc10742) (ReplayFast.packedGroup 6 0x25d220bc5810cbe425c31e84170396026420e89fb14da27e220ec2bf17c237fc82f8f571fe5105e2c09097082e27ec4fc8a271245105e0048581212e0afc34c896d12d6107420b893d15522e3412c81570f8a0254229810a882f002484b896b083a0afc15c85810c4e368469c8e370f8a0d943ad871f0e56023c3998e8b082e073c25f8fdf12e217248a791151c660e947674505857e2f8404c86991bfe407c1ec427d8cfe070c382850504fa1fec5028f1f009d09f613e84a1140a3c7c4bb45058cbe141424090310e923f9c3fd8f451b863a2c31381cf1dc9141632f90970a0a2c1c4218b3f1666368436f8a931046280c19790c28a0b1604347850513e6262c58245058d1e27cc3ef8965057e2f841298e711c8e055c282471388a6393a382c65f13fa0d2e02b896e862313046e741c3838623940e188f10cbe070c1a583110cfe2dfc31288b5057e227430388ef0dc31604325875b128223b2303c2bf04a639c47239155063a34ec335866f0c3a38f416c85131046421a1a5c1c311d10c4633f81c3092e2dfc13e88e90efa23920e1c67f16fe197c3c481c31e020c445948b27163e16044b489f7057e1a6459287050c0e10743258fcb133e2c741b281cf0dc23da46ef86bc8623106c33f81c30cbe3c043c48b7f06222d6c5a08a05057e1b540e58b570132411c382800917c2026415f882303ca18ec3db827106961872382c9410e721ca43a583651ed210048ac46d592ee1a6604c8be104a6411c723850588a619bc72743118836189428282bf0622072c04c8699167e411436a46998b02192c3ad904512822cf2282ca030b02192c491870513f50c4620d8311167e25d404c8253208a2aa469c8a9286230afc3bf871f0c4a1604325875b0e663a4416c8365039e3f7c37f8513062225b44b885c91c523dbc1ce8d3312d50c4604c8f6904262f3c09a41c38f12125c5bf827d0ebe197c34c82bf038614145838b3f06221c4c3b186d59d5a34f443945058c4a1604347864b12862c1213ec40f06fe2d6c58485050daa2d020e1c65f03862c1c4ba8b3f0dbe10e441141c38012189474982bf0b021a3c3258aff12ca1d6c5f08e711d22070c0a5874704f91e2632f8b7f16422ce45a487891602106c4b78099208a3e023c4cb4713fa0afc756877f10da1cac72e477f8c4a11dc71b477d88ee18944708c4b0d911d7e593868f15f51a664f98a050d3239623a7c56108e11d0e0e78f148e4f386c25d47098012026475c8f6920be36fc0b9470581324112378c243053e3caa370c0990eb641143998e91083218241b284b70a6e3da41d181cf179e09ca302c6050c4e3bb4541468f8b021a3a32fc67b0cfa197a36fc36b094e181430387050a691b562018d1a8d9316647fd465f93be2b0c5648acb0d5e2aec32f86c914de19fc61c88d515823d1442d843f0ca21d6c3b18e910e5a2534366c36513ae13fa364cabb0c4e19343ad867f158230e474888d506ca25347b48401068a3efa32fcabb1572197c775894c8cbf2b2c357867f0cbd1b0e61c8aca8d5f2b0c2c08ac88d53026413846a78d2e44442f746959526160454a40e39ed2417c35e80e3204d1a3e2cc90228ccf37cc6ad914e8cbf2b0c5658a6f1582189c253447d86e20de423e408b8012438c0af8e6b07560c648a085a70ebe103404583d68c5f094c7f8884e8bd30df422645dd94a61eba2d8c30d1ad915d62ba831921c516561fe8de28aeb0eac42285a70a4637c22a8ce6b220a185c2a845038a063a522a8c3ab108a43d425d45059632131c5a444fb80120c5c863802a89073a2c15f815b220a1a34738909c88fb00241c190e302be213222ac61d08a700246f344398b9238f21f4cbe106910f8e0048798871f023409a435f979645721a5c24f01320d2c1aa835f07b10d2e004900b063205ca1a4c0091faa399412783168543405c0ba420586320592040c0390376020434a8fe0826300941279016816f11fc09840b583e609ca059c1cf1bb101761f482d880b7114c16c40598afe1b2202bc1e51d1500263c586af0f7a0c3c02b87ed00121b0c059805b00ba0164052405d8d861a14250405b80121abc02b87ed0f7a02cc18787f508e60c043e58d390eb234fc36187f11f0a1fe405a80590cfe128202cc05d00b244e402d40b58d5e0c043e5830f0fea11cc69c87591a7e1fc47c287f90d8606f2059c6af061e1fd423983010f9634e43ad87330c2a02cc3f882d9039e07b47ef87e881671fd42398d390eb61ccc36180a50c7a00643f4857d0d0a2bf425040a58d0a127a02dc7f508e6188c32787630e5a1b0c02e80590fce127c7b58427214a11c202bc6af0bd2153400484730d5e02cc2bc8231069619443b080a50c5e015c2d587ef0fd21cec3d1405780ae02cc3f180a5001211cc2bc86510ec61cb4361805d00b63fe433f8f870fce12fc7b584fa814b015c05987e30b121fc402e805b0ff202942d585af1ff2148c3f740a5814a02ce02b800908e6017402d85710b5602cc6fc80b51f1a3e1c25f869b0ff102d602d805d0ae216ac4038bb1064e41b485140b388e602d431d8f6701661fa205ac05b00ba15c42d580b7016a177432186410fa2020c40340b388e61b0c23e87e30fe21fe47c685811f0e194425f84d30ec61f9c7b5872680af0024239805d00b6015c7c087610d2e02cc2b885ab08fa)) (q (ReplayFast.packedGroup 6 0x2346d6823b1a6a15a4319836d0a22104c1f585cb1c510db625f836c8c671c1431983f28ad321a42b443f38b961aac1f98e288be3000434381e51e4a08c435e85f10c67185416c456990ce21cc2b4886c8be339442c885f303ca12741188221224e09cc126808d006a172c3c58705082614440ca816e8ad321d4347886486db2aec55e836d157d00d601a8e288533124c410404f88fe2af2000c67d000222d40278d890ad102ce1b28ee4809f19ec000867f009e23a40d888ef1bea0a640598c8b194616441158221046208d42a68c7b18fa32145f6827903720a8c3804417884e1f1a059c8f1105e121c473404f809e00042b484171169013e2b48001009e02cc45a404f800223c423985f11bea19443b1872d0eb61ccc477878d0ad2013c33f88e7093e0a643cb842711c222d444e84ff057e20a4200902b0a261bfc29a81cf06ca3cc41e987c708a60e744758fc311d917c600088e88ad3000446a453b8f8600aa236c44d00ba10b421581f103be00aa21bc2a7055a02fa1efc63b0b9219e20d7c0ab017606ba1e3ce95089610b4150c2a102e5038e74a844b089e10b4215838307be012415040018cf60f1c49180011b12038a1e3c0e300020f1c13e8a02878f013c00080e30cfe362c1e380991d1205cc0a58437140a27ec4fb874713f110de04c817302ae36dc5f08e8b03be1cc21e3c04f0002038c33f8db71b1611b421b84730896113c309861b085a10ac1b28013070603345f080491e960b445848b41166a2ca41e38b56886f013c33f8d8b086e2c245a08b351652100c8108a3d073e052c5ab8e73140910de33f84370b0219443b086971b1214ea236c15b1f923c2c23683211fb514ee4fd9079068a17c221bc27d13f9038e07189750002038c33f804f086e013c4b789770b02248c328875b0e660afc57e82d9039e1bfc29d851306ca18742278427093d157642a847f13ed156602d844f0896012c7a440e38002038c02b8a028873455c7b4443788e639e41af40e3800210dc33f8057140a21542f589fb090e0684328875b0ec61ccc396879713e602640718a011e9610e40e78984886f015c4fe40018cf636dc00089de87bf42cc1c14001800219fc02788e5089625340f28f1f05b219dc24f819509b23b2a19bc35b0f1d0b4683b89fa8527113400987f5221a05d413ad11d0369000600089de830f3e7411b411f847a08e40228e0880031e1c000407381da3ada000c04f11ca013c33f8001023e113475682c10586061c7c181eb0fea1cc40398e55014e027c5214187809e19fc0008f1f023f2394225844d093e18f471980cf08e20d6c2ae86d10ace15a451a804900960114859817504760fec06f85d5018d033e7598eb680031e1c00080a18d5e2b2a000c04f0cfe10dc4a18337015202f413a8293051a10542ac866b0002186c216842b20aa0b64346802b03be2532000cd8b0242250c2268e2f00023ab416082c300e6012402589a705b501ce39887d51b1e39546d240019e5609b413780930706443401387691caa047c1688eb10002318c6878cdd188e33ec03983df019e061c07480a08ab3013c4a18337017a02a433f9049036a41547598175089611348868473093e395431e84711d620d6c1cb8f31190e073c5618acb0e822b1a21bc9430c6623943c3844d066e375405480bd0ab2362c7568f831c5e186421b4559889a112c24f9049036a3acc0ba847100920d6c51a8558930b28143cd89fe9307185c788494383264192257c01b1139002600484ae91ff002480d40fd801203f2063c009018d0c5e004831684f7002413d410b8012042a472c00922bd21360048c8282130024084400b8012002a421c00922a50ace00482b29043002485b481580124162405c0092105201e0048ba88f6f00243db47c780121f1a021c0090085201600490de9003002470047f980122082066c00901991fd600490c08d470024351473180121cc23f8c00916ed1fbe0048d9c8fdb002489747e98012396a3d6c0090f591f9e00490328fcb0024806436f80120dba3f1c0091b5d1f86004900a8fbf00244ce4171801205c2035c00900d51f560048c528fa3002476e47cb80122fa23e2c00920211ef60048d4c8f5300246a147a380122a8a3ccc009192d1e2e00489828cb7002432d471780121c5a165c00905951e2600490628efb002452f475f8012398a3a5c0091f511ce60048f408d830024360472b80123b3a083c009020d1ca60048e308e0b002472946e18012355205fc009017d00ae004802a8dab002469b465f839e16c2059c27d1139013e33e804f0cfe238c33d865f162202cc4fa8d890cbd02ce58b8b190b022c3c3fd8867034219443ad87630e661cb43cb8af912ce02640718b1508723d2c0598b1281c73d1c78a8365039e038a20bc4171139013e33d804e8d33056c5c646078a524312282c36b10c9105e15f90ae838703b417c404f809e23c402788ef009e227445a81c31dd623320e1c04f0cfe239c24086270cbe22d415f81c3113a105c30386e0882f013c47441c3809e19fc47481c311e109f615f830d1d5d070e47788e709021a3c470404f8e0a19fc13e8f010386013c32f90970c7a281436a8728809f19fc32f827d1e02070c20b90970c7a3f9c282804e882f1c1433f827d1e02070c20b86988e5310740e546998cbe425c31e8a030a0a) (ReplayFast.packedGroup 6 0xf8a0a2c5d30cfa1a140a243898d0a174a0a2c20d0c8615e40a284ad07120f8e15e830107c50e266c0857913ee0e244fd44ad8f0e281a0a2c20d060e051450389f713f615e425643899b2a1d6438a8d3f0c421ba450c84c9064e16ac8ad83890ae111661ce8e5487130e2488c80ff08b113fe214853087c70f8c17b82fb1af6065c356825c828b0c1c10686430b7e005c2bc814480870c1c0214145857a05143db84fe8ba7174c32487870bd517562668d7c8b7f0b242df45d38f0e27f22e6c1590245172e2ea85d3017d12b632186e9095a16ac19391428a63360c6f643e39ada07ac77582c5002e15e4321820d05f624c41f187b706ba051a27fc14706ba415a279c0f11cc105160f5814489e31e6408544ad899211ec34d446d8f321872234c9cf0eb234fc2098fd913f213144fd44318e2e107621887c686db13147e4896a8697024c1c142e39cae3a4212bc25711d237d421f846904ae0b8c4778329067616ac2d985af113a23ac71e88ec85c7095c00088f284af095c1a582e308d20db421f44138eb234fc0ad8fd9097e399430d86b30ee50db62f58a031b9a1d6469f870f0b560ca43138f851d52248c4ff8e3d1401095e1a5843f0002008c15f825702b611b427f4257887e0afc1a582e30002008c234825705b20db4411858111ca07945998329089611cc12a82b10a46132c3cf8b2686db10fc17182bf04ae0b640e78d870696000401184690c4e0db42798b3286db37343ac8d3f1fb20ca46c884cb06da2cfc76f8b2686db37343ac86ef1a7e1d6c39981cf0c4e3e147728afd1a9e0d94289860b089a35d41158427085607ec6e38b2284af10fc15f834b05c611a412b8579104616047568b330826365404184231b0e3a2c2d58b27042a0794320856f0a46095212bc43f06960b8c2348dcd0eb234fc3ad87330002008c38785ab04ae3a2c0e78f1516aa25d4185c2bf17c20db212bc7591a7e1c3c2d583290c4e3e147548257165e2cc471e896a84af189c19487591a7e3aa47c2870f0b563f643ad871d0e6600040118d9109960afc20e896712da25c44b9852306160dac4b28e290b4a0e741d28257095a1c1431b441d857e2f841b68b15169a0c2c59284f10c8210721b6ce7102ae1c4a1a5c9fd069610fa171c4690c4e000421f8b4b16ba0b8c1b68a0716ba008c15f82d9039e13ce772836511ca11321b6ca0716360db43b0875b004613ca27fc6b907d219d475385310336120c12a44f3857e1ccc4bc8be109e6026427f85ab0a06411c3898b588a070afc4a044ff8d2e40a4353829f026a2d62279cb0b06d60c2a236c4291f920afc281867513690fa60ad82bf0d720fa40cd8ea688d310fc0008a9715262a3434a8621127a11a44be8bd288d316ac2d985af151e38f4548443f878e2b2a027c04f10b500f6266803c878f028446a42e18dc613142658b1e852736dc47240e39b6e038a050c0a100021e8417085cb0fae1a1456086e9157a109c6c5885b087e121c8a282b10ec625344ef84bf098a1cb472f8abf09fe11b416182c11c4a374420087d5207a0a4a170c0a100021e842e586850d862b0415886e9097e131455e8abf085e3aac71282e1129a3c7c4ef42e189423acc237846907223a8a15bc21d04d902860508aca81c7239422540a18142277a059c0e301320f1a050c2b714de172c561862700022b2405080b308e63cfc2e6875b157e1ccc2148afd089a0d947ba8535158a144c30587a1085211341b28f3f0eb21bbc3ad86f50c4e36ac3b684f305c216ac25f8ab903f639542bb839d1ad21cbc76f8ac08167016c22781cf0165173600087a11e7e1d6469f876d1b22132c5608edf1579172e0008acc856f0adc4ef453196fe3b5c43442b791aa2b2c05082b700022b0c55d853108e6121423b8c3910b62af40d584cd1c3e05d489085108a6329bc3138acd15923cfc364875b15723a441b2853089e713cc6d5902f158e16ac8838ac48a632b343d0894d09e6026479d8ac6887b2a142428856856f235405082b68827446c44742e380022d2c89d8b5c856f0adc4a68f1f05c50db63268dcd0c4e2a5a171cabb10b6121456542b7929a00043d0833905c6079465a8ac315762b2c328836d0eb61ccc74882d90a6210f415b82c30d8a0a8404c860485c700043d0833905c6104c25442e385c612a6792894c86db19443ad870d1e1e2afa171c591061a08c4110822b09420db400087a1129a2b0c35e8acb0ca21d6c3ac871d0dde172c313864105b236dc30d82b70c320b0c17182a101fe024c3d1839108e2351c3fe84bf163612a459b45cb950a2a4c3478a8286db0db446a45698b96173405f436d8ad20c3400087a106720db42f88ead05863e0c1868001035605bc0b48da5027e357410b822d22b6208c676456980021e8419c8869093a33a420980a11a2d0db61b68001061a15a42f8cb7f092e0ce43d08ce88ad33ab41618f8303d63c7c1868efd0356290c3f1816f02d23b2c09f80b90176010477783a91c0e3b321b6c36d1299104e2c88231044208d4115854d19be33146018cb304f206e4065870086db00043438869093a3c942f885f30c660ab4153821b0d563ae4537849d0ad20db428890ef0d46104c1f5817504ca169a355c0010e0a1aac41185230b963b9c71446ab86721e8468b4633893a29bc2f885f303ca1af48938273049a))))) (q (q (q (ReplayFast.packedGroup 6 0x52e12a82bf130e25ec4ca877f0e3e3a2c0f58d6f229a052c3744465929226644dd89891a72161c28d875b217e1c34232477d802e22a4470852f1146227c86d88a087c70afc321820d06020f8c7e34297857e3a4c2b9888f11ca0b640f681eb1ade361c2268157045608541c1877d06b60a5c722857091c341cc452488f8ae6227242fc473111e038c42ec85d08ee121442f485d90ba11fc56b488f905a11fc46c486f8c4a189c53a46318c9202822b9c0570c610d8e1b186130ae5190618e8a3e8723190430c83910f79021e1398271054e098201cc3bd0132309c01c8bd1010d18c677588250afd025604a804c8aef18c46ff4391872215da3a1c7431f05157e2af8c2908e1215e0f582da90970afc6ff81eb1d1520a64de805715d10a76125829c9047006c56148218b5e020a3ebca012162298a0fbc05d089a07dc3eb48118b6a020a27bc4f7140112ae25584408ecf064c3b341539f72391c0a990b9017d1a2e049868a82bb057440884bb0c363de2408c15d09790efe1df823a900b3de47534101a09e04022f0c6230bc11ff65c784c5172d1f8e3ce894c8fb70afc77a474785b607ac3f141c18b8610bc49681c08e272534367c255125d150e7c182d908d3186c1618802803b006c4a640178c9215e400b8469003a208c3558017003a150c4b846ab9ffa1a3e30c8e8c803b1a14355801708d21a3c03286490af2006c00e80a08d8b19243ce8dd701411aae2348017113a1a3e032857904731fdc0f282af1a6a09cc11d8239061a36b22f0c6250c4e2a922e2c1570fc205cc191816f01ee023428686cf0e7112d615784b503d209cc33e85e088d3005c3628017116a19244ff857d1bae27f200bc0650c9215e4347801722121d1a00bc68f00ca192400b8685104a095a00bc5c50d1e22d44ef86ab0002019400b871303b2079c36a89cf0c4e11a2389c5c50d1e22d44ef86ab00ca192412b82af0002005c2bc826d04e6093c04987130daa362c87884699c72193c2348a068d57005c2bc90430d563bdc03547c780022d2c59c838716411a3e2e280650c921a3c12b892303da1f1a3ebc1e30da91f1e00b85790f52427a3c2cff700b6112c21686e088b3410473784bf08b11a3e3e3878503da192434787c78d0a019432484af078d1ece0f68f828f1f0e0c22646af975e13045ce44db884e12dc25e84ad09b61e922e2c5c5104a248c2e281ed0d5d1e360f68f768f170ca47544773897e10044e3476d9f2a290214bce471ade064c14b46a78c921a3e33e86a68b8b000434785c500ca1d7e324874780ae0f1a38ac2730e2736b418a82408d1f281c34780650c92095c3428fe68d1f01943248257078e3654342846988d222d22e2c5c511060194324868f1586095c3ce88a48dd335244d1468f80ca19241e38255113917164918d8900ca15fe32483c683df17141c9857080cb019434d81ee8a8715fc4ba41ef83de1a3c33e86c4821b0cd408641ef80ca146c347863f03de08342bc86e90a851c1e8548dfd0b9e0eca374c51b1eca0d446e341ef8dd207bc032869b0d891c0e12082e904751c0621986948dd319f434741ef83de0192362ca030afe27fa35cc42d03b91a3e032869b0d1e1ae436180648d1f019434d868f14051b0e41289228d7315fc03289ff060207b46b68ac488f3387c6b285d483df15e428d820d08f2299c35c41dd83de077401546b9802e15e47f28fb503de00aa359c6d51fdd1abe28d85790a890fc670583f08d570df47c946a78032225a274c19b09d1178606b8e2d01aa1782351c70311f11a3e032868f0d370c043d9468f8c921a3c03246958c8a30ea347c019116918ce853800c8c172ff4621812d191518161b985428be3152c1b9875e8bd711d41ed45d3891a37122e3c51f00c111d62068407017d115e05580bb036501962e986850ba619f403285c7109627f20cec2af1f4503fe264841b08ae11d407f819c8b8f01944f48eeb12b10196032857d16762d4c2e3886f090e06846ca8ac511d61d8c162872d1d2e436459745c780ca15f459d85c7058a17ac23d848116462c4c3228e6713360d7472145eb8b8e0b1418380650afa2cec6ca85eb16461ba419388eb0ee6108c59745eb9cea0c9c15884bf098a3d0c59745c780ca15f456240c381862e922e1c42f22a10f8e1f182fa8acf029c8664565809205d2256c4290c3911961b28d72826f04f409b82fa820304045bd4463849e09b2196c32b065a02fa1f1c2bd05d60b521c4c44b0daa0de422742f38c2e112a0e1c2c503860c7a0a2c6170aca11c2032c5d3028a0bcc2bc820d0c861ee432483e30b8e21541c489fb08ca16ac2e18a0717621a6c4ef8327097e0b1488c806508c6159a232c5d3028a0f8c1c489fb05e621542e385790c8608343dc915b0ae212b42328065834219f45038d950ec6277c39680651d2e27e2256c20d0af215c48ad85d3028a0f8c2e38643095a1196232867d140d12b62e9814505e60e2432484a107c608342bc85710726204430b885513f606842e380170cfa1f6c25682b31b2a180c3b184011f31171e2e9814507c60bcc1c485c687c70bcc33e83e28b8f41ec4fd45bf8c4213146bb4465897e119438344638c2e118c0a345678ace3af2298c04b21310bce1068643002e15e40878307080a20144e9900922b601a42e185c705e50f8e10686430af2) (q (ReplayFast.packedGroup 6 0x5c2f0864b0eb6040c36181e5002e067c35486bd01de317c1188c6c833f005c7458ae70b322b4a08eca0100a7014c08e819f03da09140cf8017023a052c2f0864b0eb61cfc0298239016f2a3c5498059016e41ba11cc58d0471067e00b811d02961784325875b00a61a8c152819f11990a961578255951e00045468eb50b6a2a5a08ec0530552192418a811d127a192424e80171a16161c2c681e9002e19443b087370bc21324547411d80a6047445a819f8afe04ce12a8a8c823b005c15480530d46192424e83151a16162415785e10f96073c4cf89d880a7005c0cf8385029604744b8883d12d2014c4ba411d854a0e140f6811d0d1e151208ec2a90266067c1c2814b054a0e2c2cb81ed0c92127411a8231044209b408e82430bfa241413489028bfb040c745882c871734e43ad870d0e7e0e2a2cbc1ed05b50e2e0f68d5305b608c46ab80b504da024c121878d06ca35cc22086091d16165c56f85ad15c100e665d86bd0072086c0dc8cd0870b248c1548649093a005c18a8d0b054a161c0cf8d3903d21d8439b862710610a96351819f833e22740cf86c484071d6469f875b0e7e00042bf88f30fb623aa0cfc19f03ca052c11c858d1d1615fa0cfc2a90c92127400b83151a16163445a87130552192424e8017062a342c2c6868b033e17f47b483851445067e3248315093a0dfc89b8cf082670aa4324849d002e0e2c0a586a1033e04cc08186eb0f4e08ac11a82310442259c08ed1270486080c077c11b023a3b0487080ef004a02e440b420398ae316c62c8be5037209e464a80cb0da61b5c6dd86ed040609a415246a185521a8435a88a08a6714cc39446b58d420aa43ce89508d430e2c0a582a90472163469c87591a7e1a145868b0f070e155e0008b1a87170aa44fa42a38c92095421f42459d1624ea0ffc99f0a2e3f2c0fec1cf06ca166a0e8c1d10db21bf20cfcb7516e609a402c80b7130104ce43d887f04d2016441f80b784860a7c8934053820634e43b186c70ec21a5c39b86270a3207fc1c582690b5a016434485570546014c0fe86b5048a067c37280b702661a840188062908307b42c68d528f4f31b408e90e903163134606812d19451bae37590e90f4d1bae3d3811d0316182a2dcc365052516de00d895c85270a4c226438b8a3216dc1c5855483ff14642dc81fe8d873a2c46d44af8daa093c7b042a9895e1b0c2f080170c961d6469f87610e6e19243758a87151e2a4415487f7062a24f432481e91bae13261358a9285532a4400086a3152e1a1415484c9151520e60f4906a8dd712bc37589230c920a4c3fb844b014a1a8a3fbc1ed0e3d1bae25786c30bc2005c32586490fee20e437583150d0a127c06788550f4e27da41cc7610e6e178400b86490d4607a438f8315106327fc1358a028fef19243fb86eb14011fde35181e90e3e2802378c2690de201623e5c26d04e634d487246eb85261a1484845e39d162b4a257c4af113913e634286a2895f192427c83150bc606c424f84af1915178e34287ca89f31f2c15786c30bc2005c325875b0e7e19240f287f7048634d41398dad09f21a140d8849f0bc6233c375867d10611bae63d8c8518fa2fb413c8c951f4208022f1c7cb03ca0abc32486850d861fdc69a84f90486178400b864b0dd6178a418c519211e244a375c51904e636b4324849f1e62046c00b864b0eb61cfc2cb85b50cfa1baa415cbdd10591bae0d889131072241c55380b68bc719f43ac8d3f1216246c1c3890289f309cc6d685e30d0a06c424f84f918f6321463e8bed04f2325406586ea9053068448747cb8c921f2c18a86a30d86178446288c703d2005c32587610e6e23ac135c51904d216b402c82430aae0a7c13581fb21c91f2e351805d83d201741ba837d0f9520561b2805c9017007444b45c78a36171a185ce9306150516308814486933c841a446df89021b7a38fc71f03ef36dc0fb47859b6e1e12102c19304090ed601383b48fe300045a546058a3e18123f3c42b0e3105360a685a480eb028c3f3402f805e3e5a02ac05500e91fb621788428f973c9c40a47a9a0c21fb23c6cf2710151dfe83087f08d9f1f2c16d46c38d8619242188315002e16240528d0a878f192436783c68d8710c436186a28b371aa42cd905e8d47192412b463184aa25722b9c83103422422257c82b117d11ee463882111951196351848108f623da218c64908623c7c232889b0f663d1405044659b1210c62b98431003a223a218c573029610c476f8882886315cc00b843112ba11940e781ed0e822b0a232c5730862226c2328fe515851196638852f0c6110c62b9814b1d260afc2328e8b03d635bc0ab843088cb15cc45480171d16073c0f687411149052e00b857308ca15cc0a584ae87c7145c1f146cd802e2b9456c88610dbe3a440d086cd15a5052e00b8573029611964ae878710be226c437864b0eb61c342328ac30b0e146c0f690bf06ca1c7c4a88d7312a51c7e6db87a888cb21bc7e58365133e073c02e85170c961d643ad895112a60f8e20d90891281052e2b9814b08e62104071889c82970f8c2b9868502961ba438f81cb08ca20a44a388210cfe27020a5c14b057e3a4c2b9871f11ca0b6438c8d6f0efb055c38b471f8ae622a434288ab07c6226414bc8210cfe22ba0a5c57307c60a5c3be825508ca052c374c5870f19) (ReplayFast.packedGroup 6 0x121c4b68edf003a06ec23f889d003a11cc0718928837706ec0e8882e837706ec00e848503a2238a0ddc01d037611cc0ea81f300b5075627c801d090e239c0e8c627002e192432687591a7e07540e882451bae19fc439878b10ed074600e847303a206ea0eac627002e19343ac8d3f0c92007423981bb01c612140ea82450cfe375c58b878b163509160dd84f903ab007423981d181c62ed20ddc855003a06ec24289f4837700740dd8edf0ab906ee24389fa833f0dcc709414b8942200a099c6b71b6e0dd4367411d9ace0032077c1571286002a05bcf690faa288a029c67d0d0a296c1c38a4680731d6469f8a2d13ca28dc7ec84131455007600e803911a2007401c80b700a610c455980ef03da3a2c53e40ef8c462adc00b86510ec21a5c3ad873315623f7c26e81cf06ca0a4c55086c9153a252421c86bc816f007401c8649016e067c4a440b7803a00e45588949003a00e446882af003a00e400b8053086207943428ab30d7a2ab43118a9d094e3d442dc8aa080a700744ee8039803a00e402988988073007408e80390862079402988cf11a601c47e6805880a7007401c8053016e07b412240b7803a014c099893a80a703bc01c80530862007400b867f09861d6c39f80b681df1a14029c01d0206052c077801d007210c402980170c920aa402b8a7914e629dc53d8a7f0dbe1bc4538414b803a040c08ec01d007210c400b8239055e19f426182550eb503be01c87f70d46007400b8039086203bc081c01b127503be14983650fee015c33e8a7921023f2a01cc01d1242005c00e80390c920c5407781e9104a1f2c14f8a9300b22a3a077c017003a1a8c01cc649033e276428b86490dfe073c0a580ee803b007401c88a9003a00e408e81e50d8500e600e81d10072040c21881bb03da3a2c4ae41bb802e189c32587591a7e16dc318867f0549040e1348039803a074400b86270c961d6469f80530c92047421881e500720a8c1c28e8b15d63e145784039823a079421881bb003a074400b86270c961d6469f875b007219fc08182a50d92075435e829f070a3b5420082e2870b3a2c57742a5978e2f147c28bc883ab2dac5b28f8516d9040e5c38103170100e60f280170c4e192c3b1872d0eb6192415281d503ca1af46b68231094200e2152c0170c4e192c3b1872d054a0e144488bc7177639745b14385802e189c36485e2854b21f45c38b611cba2df20ddc01d023a10c43fb81ba84d70d9413541d1803a0744454801d03a21a142db4269803a24ca0e8c11d03ca074400e86c283a30abc78c80170c4e007432587630e5a19240cf811d0862079435e81bb0cfa1a140e88e8b15ce1b2456941d58d9a2b9a0e8c87d15b22df45c483e903423a5c5bc41bb8526015c1b28ae71ea22baa08eca01003b047400e81bb03da0744745889a83a3074408e81bb00a6075400e826903da10c433f82a510423a2c46f42698c921aac0f684a104d209ae347854884d317cc7928e8d0462185423480b50407012451a41d5823a01740dd41d18376210408e41bb803a225c00b86270c961d8439b801d023a19240f4882501de0c54475826b118d007608e8053002e06ec0ea8431040600740f684311d16074200ec01700a604740dd81d50862080c33f801c8407189c325875b0e7e1c3432482a3055207b46a9820310420b6c1189127048641bc5a942039aae07b46a987f7070a0b6c11880b501261e341b28e9d1f2a387c7458ae283ab06ec0ea820304d10e165c58811170509a649a88211271080e13481d58c920c5400b86270376192c3ac8d3f0ec21cdc08e805303d220940ea8627002e080c27b870f14d5080e13587d683ab192418a81e9104a1f2c14f86270c961d8434b87370a5e19fc10184a11a1632b4119821f17fa330401981b903aa1b4c6dd8627140609ac7ad85ee840719fc77d863d0c920c5441281e90c961d8439b820313de09ac4f542a98d0e0a8e2f981ed1aa61fdc31e867f09420a8c1188e990d9e0b4c1a884688547355c3fb81ed016a1af4049878d07020d442a142698cfe202a101c427107240d41be837500d506ee324811d0fc6067e2c681e9104a354c077411d823a080c45280170c4e067c32587610d2e1cdc3ad87330406047402984510a2e3d1c78a8017112e22ac21881bb114d080e08e82030e2610c40008268833f067c08e8017112e10c444b86270002192c3ac8d3f0eb61cfc44d88a70fb622ba0cfc11d033e10c433e820304d326e440889c08407047415141d192b620444b1419f8e26047608e8431033e1fc44088b44833f34e4029819f002e0aa421882030c4e3f2c4cf86c90a2e34e43ad873f0ec211440ff800103a20abc39d8b0b0b6a2c0a0e8c1d116d220845b341d19a721d8434b87370c4e20445b781bb807e16b413486890aaa06ec0e883dc855322d431386c91a721d6c39f81ff13e503be18a80ee833f067c1548431162620442ab42a9833e1d7c44e801700a6189c3af864b0eb61ccc1498edf06ca006c7a38ac2854b247c4088918833f04743898896823b005c4fe86270c961d6c3998649062a3c540e7819f1e2a073c08e419f8d46052e15785890e29047635180ef855e1f2a029c05315220474077805303da3a2c56341039f0a2e22077c05301de22a431889ba81df014c592805310e20aa4029811d02962c54324849d03ca))) (q (q (ReplayFast.packedGroup 6 0x209427b41d194d629141cf8f2d1f3504fe4f890b113dd00fe00e8f1f002e00e400e8d8b03a2005c00e803900fe362c099867f007e189c32687591a7e04fc0eaca172162284a09fc6270c9a1d6469f875b0e66449409f90b114ad00fe01f8a0883a322e445b86270c9a1d6c3999125118104f603d8077027904fe313864d0eb61ccc8928a5a827b0e5413741338d0a01fa080c67f119502ce3ac8d3f0ec21a5c2d790ab01431dcc2f6407f803a028403f8133112d01fe050807f0072007400d8d8b157612044ab40a1803a3c7c03f801d0072362c04dc6491fcd00fe313864d0eb61cfc3e08a1f13c6145c50a8d4f007e0d9c050809b1435028684b8413145101fe03f80a1101604cc00e40a180fe007405087b303a90286405807f854601fc45a409b873e10940f1407f803a3c7c313801700fe026c5078a1320f202ca04dc07f0c4e005c4fd8385140501fe03f801d0072362c1c3407f803a00e46c5801700fe026c31386c913f9026e0ff8a1080ff362c4fa405b9e12041c88980be8073007401c87b300fe016c27c8473002e192404d8b7f06ee113a04dc09b07ca189c04d81010a2e353c0e78a1506ca19343ad873f0b36119204dc4730c4e0b8a02dc07f01420074239805b0136227202dc0a100fe0f9402d807f08e600e400e87850279016e050807f08e600e431380170c9a1d6c00e805b03a2026c450873304d1026e0d58175013605ba02dc3e508e6189c00b813f04d6016a134c47704d223d2135c1cf1dd109a68928900827f189c00b864d0eb234fc3e3407f80fe04fc134826b052e22aa135c283055200e203fc13f00fe00e400e826b05050aa6154801c850700e409f826900fe005c33f86850506189c32687590eb60c0c1f189151042245a181c9051042241a141c8fb104223f209fc039003a1ecc1348039003a06ac09f8eb9002e01fc6c486270c9a1d643ad895315760f8c561413f807209a400e81ab02de3b040ba80a100820c3409f426980fe00e400b801d05060c0c134889b003a00e403f828306060f1e0f685b084d3189c13441f783e607da181c303002e2294313864d0eb21d6c45083e311450c0e00b827d1586189c32687590eb6235c1f188d8850700e400e87b305050b0630c82c3058215241b9837b00550a0e00e803900fe3c7c00d8627002e19343ac875b1576208c1f1895284d7189c00b82698c9a1d6c386827d03e6235c46c81f784d635ca0eac01703aa208a0f1ce410e4238d414190a081df1f84077802a80ff00e400e807f1e3e078c249844f06ee005c3138365142a09a445241e3802e124c2278fef085a10ac7948a4f03a20c0c227805b03c61b842a08d6b00f602b40578e930f2619fc3428e070fba13b468f41d18926156204dc041101901fe00e8039013601fc09ec05d0267362444d407f80ba189c00b864d0eb61bd46db813303ee1e1438f801b215a04f41b2837506ee1b840ac817500fe253c1e4839f12a9026e04d8039003a362478f889a8143007478f8038813700743138039002e074478f88228073026c01c801d05a202840e6c9f508ee27da050c1431169026e45a803901360d1433f8a031042281a04dc8b5013602840e68039002e202c1e383d58de220944ff43c7949a28cc512841b13a9026e40580a1039a00e400b88250c4e0f1c326875b0e1a0f546b989f31406026c28c83dc813719343b086970eb61cfc04d83dd870a29221eaca2d14160e1451943c7943a28241c28a24871720942c684b4870f07a42c6868b1d35073601c801d039a050c1c3867f08f50e1e34281cd807202840e6837707aa113489887e70d7107363138017039a231c45f88b7070b100c05941cd8c4e3fdc00b880b06d236dc41c837d00d60b2c29081e1049e410c136821f03990da64f789e707ee02ca050c017014200e41a2c6491bad00e600e801700720d141b48a2f08ee287a1b4c6270c9a1d6c39f87330242145c50a8d4f1c820d9401f81cf13ea11dc7768a0b06d2166c49443458072005c00e8345118204841c24345868a27f20ffc627002e19343ad873f078e3f2c0ff9136870b189c326875b0e7e145c7e5899f1c8200fc1b4c6270c9a1d6c386875911721e0c45d841b06d2110c6f7860e868b00e431380170c9a1d6c4cf81cf1f960d9439f85170e26166c89b42e38c9a1d6469f844f06ca28543e3403980721a8a059c3451da900e63428039002e0286313864d0eb234fc45f88bb070e014e33e88ca80731a1400b880b0d160abc6db80b308e61a146db80390c4e19343ac8d3f0142073c4cf80528143189c32687591a7e09b402986271f9602841b281c711fd02ce345844b016610b414c86d4807319f431380390c99028632480a10c4e19343ac8d3f00a612bc74342a9a1ae07b430c8652854b3fdc1be87bc85473c7c00e41d18a2e28540e886fe853300a4157884d08c509a677e829882873bf40d58fef092605d40b7844f1d820df41bb81410daa01040a1904284ab1ecc40542458f6600720eac6270c961d6c399874283a3073c40a41bb80321a1a00ec1bb003a21640dd81d5003a11cc0e8883483ab07540dd88ec83ab06ec00e8485162a00740dd847303a3038c50041bb83a206ec46641d1803a06ec21e801d08e606ec07189ce837706ec0e88883003907460dd889d03a206ec00e847301c620ea0e8c1bb003a) (ReplayFast.packedGroup 6 0x180c29483c907d6168a031c0030d0a0afc74983dd061a3b3474580478efa419a019c057008e000c019879c808f015c01983dd061e0074456403387ba000c2c485bd0786148c77382151d15000e1ee830f008e0074001843915e5000e1ee830f008e10e420984390672032c0f683dd061e011c00e87f303be1bec2eb8cb70a5e354c00185790462088411a86d30d2233846638c051b761a7c13c8201006618b4031872283bf1ba4065404787ba0c3c21c804715e6011c21c8af507ba032c0f68e4d0af2011c21c83d50462109419d85ab1cda23743fb8e9d04e6257a023c3dd061e10e402380cb07ca0f540f68e4d046a0884118830d03be01744b041df8fe60ce428e83f703be258405a8d570d7a3a7404983811cda433c1aa80bb07fa045c25b8da51d1a1854238849d10d2015602a8cc5037232ca0efc961016a3a7473683cd026638b2023c43901960f941ea851d07ee0f740f68e4d046215e418690810c9a1d6c38681df087a1fdc4b180b51aae1af474e8093070239b48678add06aa02ec1fe8117008e3a3430a8471165510f60658439087a0f7406583e503da393421c8231225a0f5444d80b51d3a012473683cd1c5a0dcc3d141df87ba032c1f2908103da39342bc864d0eb234fc21c83d50462077c3fb8443016a3a7473685ab0f420cea221c95b0f423f8a0efc1df087b017444d41df8a3a226c05a81331d3a077c7164439a0e6032a212c32914fd107615f815b100a120a20dc9871346366c4d7409f9d1607ac0ed82bf1d261c5c3f081570f023a9c04f905285c319343ad88ab114a0b84453431f9d663a9c0cb831e8827007457b43f79d46139c2d142578ede143c0ba40cb87ba0c3c06581e507ed032e06583dd061e25da065c3dd061e095a02acc03198a337c6598c4918ca345463b8d13019600cc13c80e9030201521fbce8b087d07fe6f48174825304a40ff8bde87d3219c282886c87cb07b486443d9a04e0f620a0c1e505860a840a0909d013e029c6d243e392be160456143dd9b0e12a20ebc15b086a0ec425e41d3817a39a2001c1d30006075a1eac1ed10350f3e30a829484bf1d1c294825f05c50f3605480ab0bbd0d8e2928362851f0a3c15a43c99d3e2a221e3cb5316be15f43f843af8cc6198452584c50e1e2aba04ec09d04d90ea640d87d505290e562f2891c870f18d437c40db81b609ca0a0c2bf0f7a097c0a043858b123fb429183c30b7a3fa21b3c0b9014e0ad20a0c61905c61ef2061c0c302810c0e12d81e28547139415142e3875216a2170c7331fbd0aee72484b885470a8c68442a9875e389a061c0c3055215ec3aa86ae85531ff45d984c1173d030e154857b01850aa63fe8bbe854722c45e186cb09822e8a13ece0504f90a5e780845285070f3c13785a11b0904a62f3812d025230ba13ec5231fd610740154007800e433a135c5230f3d09a61c983fe84ab103c43a8b29152a31ac122cb5b1612100c5a041ff97de2f9a0a1c87310ca100c435403786be00da09fc143027d07f6351887483ef2d4c59184cb165d07ce09986dd0169078e40f85a483bf02ac86741d58b4a169c03e8452837f02a440740c185c21b8c0608b4282873ec40df41418282050a0e8ca8f0af62a320dfcb4f16b9050e5cc8bc109962e420a0c9ad17422e4209fcfaf16b1040e3f487991e9904061be8e8e81673be474f82bb0a2102860008a0680ff16bc0509040808f11dc0fb401d808e091400e40399b16050a00ec4f9008e00e400e8f1f02062262023c039139d01065398a7714f21b7c53840398082091402380391152010401c801d00fe3624573407f8c4e005c326875b0082007403f8733008e00e40e584311f061a1457581cf1fbe2bba03fc047007222a402380390b6d014e0ad89b6808f007478f80418072280201fd13106ee44a40fa88fe8073007402987b3007e19fc01c80410c4e005c080403f803a014c12a8039807e014c09988b500a600fc099803f003a00e402985d3008201fc02389de80ff005c3a289f507aa29345138a4080a71a8c020c04100a6226c1a2807e80a700fc03f80410c92375c09988b2808301fc00e8041078e1a9a020c649003a00e401f807f1bae005c13e80b30d0a22fc2408041117a36841b2858311d6204402940b384fa174c45c407f803a01fc2bf80170f3a225c4528627027d01fe0a08017003a00e401f807f0c4e19343ad88b301662b0a0a0c01d04fa005c00e8039007e22d403fc62700fe050478f89e882831a146c58099008e05047d290471d262f840ba8e8b03be02dc203860102a61ce47954141943e291c5138a3a827f19343ad87330cbe3c52099c1f305b204cc30c9094826707cc79382d90f46186468e40b38a06235203fc64d0eb61cfc3998517142a07f478a4047885e1ebc32d8674808310bc33e88cb008236a425f81bf096d01062da882511d500fe01c801d00fe00fc059889d091e06ac33f817502de01040a0813302d23a2c023809f01521e044044133891e387c26683cd138d02ce01f80b3112d040632687591a7e24e485889348167007401c807f007e04cc33f848f0c4e005c49c89350166193201fc01d007e1ecc31380170c9a1d6469f807f026604fc46390b1020104fe01c807f026600fc33f8627002e19343ac8d3f027e12940ea8627002e19343ac8d3f0eb61cfc0e8870f2162)) (q (ReplayFast.packedGroup 6 0x1a13ec51107fe1c1213dc2510be9097e2d58e6c84b705d40d5868684ab21cc2428b16848f001c87980bb16e108e658d848510ed08d62bc8e4d002d086e6d29048842b09440a641fd8ed2054a0f6c33505fd07ae063826d01aa09c20f2c88b073e21e20edcea30da2169a0eac6170c7a1d3c33c4153838a36d2067c68d2139031e2e885cf017d01be27d866d00f500d6606806f184d00ce30c827a805b0eac87184bb0c2e19b47b740038f0e000c33d802d000618ec06382bf1d26361c74581db03ca00cc11582151ade00d40ab8717019a0d747aa8362818f031c18783dc80af0124043402d805a0c14016867b000500b63c380030cfa00b2017c42f205500b60638057018e00d40f6802d005e072c4df40cb8b5a224a023c0991e9500be063802f000619fc01a82bf1d5a033c0f680cb1d1607ac7498d8720ce08a40ab84530e2e0b8c7668047063219a40a9884b050a07540fe40cb857e032c16c4035818e015c01a41ed818e3a4c01781ed05820b62088c1110f761f62086c63f0219080e294801a805f00bc1ee41f38536023a0efc4b903320aea0a5c303017a001a08dc6170a521e3a02ec70706a637f2017c3010006017401781e51aa60002017c301000600bc0f68000816b30ac5ed405d8602000c33e805c8113004c3b4852c80bb08ac118830100060c34187808905b2017433f80b5005a0c04187830d000608ac04482d90586017433f811a816b0b0c30c86150c3616440a58f27016a080c2a4405d861e01742c841d589421fec5ee411b89421fec08d825481c7184433485a2818f00b45654089845600be745802e806b00b4456402f861e2584016c02d1e4a00b4775801d000600bc2e485f303ca022476680351b82086c13980970f4500d6044802d1dd60074001802f0b92053c291863b0be607941188221006a09cc04b839104f902260168eeb003a000c017914f0b92445c31d85f303ca038c6e08df307e6199c1ac8089043609ca044c5c9222e0b643d1861b01120a4426f80c681c7453c291863b0b92088401a90391ab60e8426c80c787be3afc25c405589be3742023c3ad0b9e168a017c02d03ca3a2c324802f1dd610fa017c02d026600b40f28eeb003a39342bc851d07aa0fdc1b28df70be6000c3248f251e3e01747468231044208d484d8d710c36185405a91270ff2093473685cf005e19fc04687fb029602fc32885e102361d6c3b0870d0d2e26cc324805d09421fec00e8e6d0b5609347458e4d0af2011c5e985ed00aa2f740a14055818e1ce41a08054808f12ac56d402f803a01746b880b51d1a185430d851d07ee19240f98e2d014e045c0ea805d1d16192424e8869105500b6023802d07ca10c2016c0470d36011c00e912d07aa00b41b9837b0f7a41c2016c04703da3a2c023801d0a3a0f541fb912d00061924071830d005a00bc84d8d7103be18f42d285a30cfe096c0a580bd2201077e6b8909b0c7a17442e7825b1bfa44040eac67f029500be152905c805b038c1868047003a0f54001864911361fdc6b8849d10d2046c1ea81ed0fee35c484d867f1c9a08d41108231061a147429782d90c36185414a83a91d3a00b401785a504b602a405c89ca805f0b6430a861b052a164c40c866f005e07541238c3f17e232ac62b8c13194e04943a941d5850209fc662402f997a305c5fb802f195105066528cd3181e31bc67286b11a31038e02381ed003a0f5489680e3054a0b4a071c04703da0b5c00e804703da0f5484d8d710a3a186c30a88570751011e0718046811f29542ff84b880f7075403d84531a5200aa023c08f008e038e15e81df05a9011e001867f03be00743248047047205040718db704bd050600e8649008e077c149823905b636dc16a885702810a4e2148f0d003a192402381df0e8e0b5429483b1079d08e600e8649008e226a0efc301000619f418086a281c70f8c4ab8ac315761b7c55c4047800619f4023408f8cfa000a023cd8700063a2c0e78033008e26f43cd89c2808f023c74580cb000600cc0f581db039e0afc75690d91d261fac023879b0b0221244d889a50dfe06842898311132e18f430387e4808f0afc75690d91d163a4c00189a3135e211c0d08311132a181c02340cb83d6076c15f8ead1d26000c071806b0c0e127a04fc3e102b6002430e408f9b0e000c45288ab0b0222643138e8b039e0b84019c22b042a3702001c3dd061e000c019808f03da37dc00e8961011e000c2488238811f0f74019830f087d018e0d089108067015c0018841000622743ce889d00660f7415f8e9300060c3c20e868500c60b6414980e3039e076c0f580ef06ca0d5c3b4835308e6187c2d185ab011e26fc04f8771075e2d7a04fc7330a7214544e2408f8c9e1d6469f808f0f362d4c3878a8e811f193c3ac8d3f0fe2268c7b889ae80c7000c34283dd061a0c3c3fd80cb07ba0c3c44e8063083a000c3428033061a0afc18f84a106fe027c2d585c1131a190469a89bf098e319c664808f1d1608a4603812510e9023e22289c50e221c2c28a87251a7e14d41e3854f075d018e04780628197227400186850066107474581cf01961e6c4b840cb88361fc2047c2bf00061704320859f07ba0c3c1868685094200cc18f8e930bee0f4c1eb857709ce023c32388011ef211ba04fc89d00061a141ee80631d1607ac1158225013e) (ReplayFast.packedGroup 6 0x66437382ed044204fc0a041558582008c04f81ab04aa05542a4425580060b0400c80ef0072064411a864d0eb61c3438e809f000e0b14011814b03560d941618307048e06662eb813f192206645ac8b1b05262cda0ccc33b06863d7a0a5c15b136e0c8c2a4824f033242cc18b409f929a08d400c80391026001c00182c504f500e604f80070c8a0064160894d029615242a586170c32148428f80871b6e024c01581130d2a140473e8397017a02ec01c833d04da087c17f414b829619146b882a101260e041aa8351124a36940b7850d0a0e119a0a5c3b51ba611e470f850d05ae152429087e90126021a04fc0070c8a03bc00c82c1046a0b14011814b04fe11cc09f825b0a92185c28f809f0d2a095411c87e901261e447af425b81de006416082350c923864049827304b60a7c42c8255217608e213fc2c1094a00640a58c2d0046001c32280590a9205542a4851f0c2e152c297850d0d2a1fa40498273046208cc5fe8c1f19fe0d3467842618a920b040118154837708c40dd415582de05d40ab80930fd1016607782350ca21d6c38680190582001c16285d700060d9470c8093216609c4139817506320a7c286850704c201640aa42619a3e08c4707414b800e0b1400c8003046a052c13d8883013e09842a3427b9272194412bc7591a7e1d6c39f89331dea27fa0a5c0ef00320b042528007058a19142eb8003046a0d9470c8a4f009205d40d588830296106430e853d04ae143428385c71a4e309c6858d2b05d60f0468f897e829719443ad870d04fd03be1a282c0803319fc1608007000600644ef803da25a206c1ba837d0f32147419882cb01dd006632482c1003200f440d800705aa0b840a5827b08e6147400c881b07ee35c443482db0a0e0a520a5c4730a3a21741fb909b0baa052a170c2d5058200f4198888285ab0b5400442958a3a44b42ea8f370542186c14a42d79d3a05d216ac6490582006411a881b000e000c19882d70ca21d6c386836505a90b5e19882c50ca21d6c38683650a3a191430e841904ff1104493403d8cfe1924160851d0032001c40d81ab007a0b5c13f82df8006073216bc2c11036192428e8019000e06ac01e827f000608d416b42db9ae214740ba816f01263a741c08e6d219e0d5405d83fd1a610b5e1b289df0ca21d6c386833105ab24e4493893513fe3e546b9902f1eba264213fc1ab225a0df479484930d6609ec0598174807b1914087848f007a09fa169c63f060e1d34337800483d712340f542cf8412447a165c20922910b0600188b4854b147426c842f07ee3af214ac5490092042a148cdf1071a168a130c307186a123c111905a80b3280402c90bb14c5097e7fa8f1d04c2009417e4259884e0dd434a821586fa083e1ba8102840f1d9452783fe83d7109c733899b1c860dd422441d788520a4425641c180220a820ddc5490a96087c4134199897a439c25c414d858e083a080c20920a1027e087848f0b8d01760cc8faa800f001c00e405580062482003c00313be001c0a6800306622482003c007003900e6130909b20f900be16587c50daa1714015400780ba05340038627000608d4324912d10361474198802f1bae015410a803908e60da202ac05d029a00bc32480070852206c6eb851d225a3934343858700aa0fdc0e0809f03d642a204fc42906ea1474205912d049a094401c802b093e24b40ac80c70352201c25e402f90360d940a680070c4e000c11a8649005e375c080864c805f01740038649029a375c198851d103644b472680030d0e209484d8d71042201bc1678093216600bc13882731d823afc24b8b7f04620b7a02ec01d000e0534896881b0376027c02e81d706fa0dd44a6825900d5075e40d809f046a189c32480071bee19341b2800302033f9c08b409f8376206c28e912d029a075c0808375013e25320e0c4d90c7a362c0e0409f8596027a0ebc1bb103644b40a6909b1ae225340ad90b300dd06ee003814d030f19240dd41178eb61c3451c824704be0a52077c37d06ea00ac0ab90b4800f001c00e403988161f12003c007029a0cc4004c00313bd001e00e867f029a147440d8009054a000c32480ef1fca081c003814b017a02ac84d82b500720c540c340ef829a1924152851d103600240eb8473000603bc7f28d71000e02ac77c81cd103614747f283f704b6045a004c0090039075e00e82c1029a19fc1528331046a189c32587591a7e000c4f78fe503ad0b06160801c858729045098a2505262802160c67f029a0a94160894d01df206c1be8375225a0b2c077851d22923f9410342c18012206c1b282350c4e192c3ad870d000624ac7ca89268013053440d912d001225320ebc9f11f0a27aa004c15b03ae19fc85987890012133c00542a5868a05320aacbb71f2a2e2a063c16f02ea252c0ac81550126031c0a7806e852b1db451242938c6e352212fc7610d2e1d6c37a825e848f28247ca8a0c840f147469a8211040e078a08bc51d000e02ec08b824708de0ff473642918f4a0aea0a6c01d1fca37dc148889d0a3a0a4c0a683ab1ede213c86783fd01761c9a0a6c01d0a3a206c0a6889c8527007428e881b05220dcc44e8d1d225a03cc0a6c8d504a60532079c3ab1ede2114128802b062e12f473580f30ce50a4600e881b113a2354140d12b00923d2a12fc72f1e2e0e7412f427f87da)))) (q (q (q (ReplayFast.packedGroup 6 0x340a101c20d0b222944104889704060922167c2c91afd0b2e52a8ec8800f001c143c3770a9509668988006809b013447f42019c2a0802093c4e517263422064cbff191a330c6888cf901920a1a082c61304b103a662f8bfd05ba049c62185d901d2041208cc93102310b0e46388cb0b66230a15dc4e50bae04fc0608d1085731f24356826e851f1a1c1478496856f410c01581f50be109ee322827a851f18fc29e828e854b18a43ba427f84aa09fa0e6c2c903990a7629e8f9083bb18e42c28f8b1eee146c1068f6501e20d440ee42998c72122c0c3825b052b437422642938c72122c27f818703f23f740e0429186e60dec3cc428f86fa111c1ba846c85030edc5a8901884fb0f642074035858a392c11a8e71065609f401a82ad071d09fe31c820d09fa162c17a89a1104e44d42b784611aba046213ec52902ae114c42680931e9509ee1648aaa84eb04540c78ed11d010986859844c84bf268483f425781da0aea0efc20d04ae03b40ef825b8c72096630b861b09e5081e039825680bb03b402e820684af08340f9d0091db60bd47dd81f322b50436214821b1cd6438c30c856701da358417c810d1b2d095631c84fd0b160834291856f09e6186c0a383fb1c5e113424c42498f8601aa123c2c51c9507de321820d03ed01862948060847b0f341474235858a0cbc7254021804200aa10dce6b1ede21148718567032a03f2107c49509f9081e21482ba81171f0c045409586f202520fbc5890f7107b611e824104160ad46af888683b318041eb41cd88663d620dec09711fd03364268337019906ee04981c080870834322848f021e274c61a8d4b08d613542698c5500850666207852f06fe0fa40a18d1a832308cc11686bc830f009416382091cc105360a581870582007404c82af026a14bc2bf414b8006248a09dc1d903ce23fa016c02d029501a6034813a8297053430b814a827704ec75c41878a5e1a8a016c15b005905561b58f3d200901c64968070829b0eac3d7414b87563dbc882815b02ba165209cc01321da1fe209bc3ab016210bc7a98de11cd6065409b83d701221eb44008f88826f17dc7c48474822f094c320410d885211f46bc4101816201ba07fc5ab1c7901be1d5884f0c5e185c03740ef80022c2a06fc00313fd00860108298818f009c38040b98a4e0532059c0250b89027e31580fe8117000c6f640719e4213ea037c08b0aea154202cc62b0ead013e34c871a807b094c89582810022005474780390c3240fc7384039909e084c1d9403584a6393c18e856903c500be7f2800680331914089843321a9001e00c82c1000e00e431f803d01de103c02780351b6e41ac1be837500b21e64017806f08e609643e28d81004a04041048307054209243a6810d011a02fc338866f040d01be3248003000e0b0401c803d01de0064207804f006a36dc835837d06ea00bc3cc863f00b208d403884470c3a148429e87e9010e38ec046806f037a36b40da81130252214a037c4471c76376c037830715023fd415b407186fa36dc1ba8799081e18fc12c87c50eca009410482d300e607b410d406f8c7e362c09c8137066619c4337894b040e02fa017caa9049e00ba01ac6490032000c7f382c1009e00e40038003006a277c2a4851f20fa152c19783250fc2024c0dd8272806b0b0402780390032001c00182350c92277c31f82c5065e0ae470c8093008a09cc0ba80df036a0484183874d1cea087c24b803480b30dd41be8f0d0f320ed43f484ac809f00f400c8003101500f600380390c7e44b440d851d007a013c1be83750f32187416786d4809f0b0401e80190072206c324867d06ca000c11a909b1ae2013c3fd8651022e206c896806f018e024c859818904e9013e40d8d71213600f43248007058200e433e851d07ee0064183804f00e211cc02c8b7e80e3206c33e8365000608d408b865080b3043c87e846f05223b42027c3070242206c89682a500de125c5bf8093008a273201ec2c1003200e44a68007103619241b2851d0c7e000c11a82c5007a187420c9092807300640c382c0803319fc00382c1003203bc01c80590006027c05980b920d6052c0aa89f1000627bc0278235032219343ac8d3f000627b4820875d053e09b4121807103ed05560778235000e006401c82c100b2027c05980b920d6052c0c8864d0eb234fc3ad873f0eca0df41ba87990bae000c1da8429099e1fa4015820920a2090c12487c904be1b9c139808d1d2a02fc284850107fe0e740aa89ed08b2281a0aac1910c9a1d6c39f8af514024134576414b86ea0df421384890d2a083a05cc02100ee021a059c2c5004641ac1be8375005e14841278a9e813f25340038019016608d4001809e81673b7c01c40598bae06ac6c58f291fde124c7fb842d089e0e641dc837d02ea01dc05986b302de016410484ae813f064432682c504ae24e201cc0030072277a02ccda5017243bc0ca827c807300e400181cd013e00641608007058a008c0a58c2d007203bc2eb864902aa127402c85491b4e06640d381ad0a1e141c1ff82468333027c13080598c9208d400180ef02aa00e424e809f00320b0400382c50046052c61685d700b21d9430885450332069c0d6850f0a0e081c123c27d065a10dc105829c833319240c88365093a05bc4a580ed1f3a19343ad870d0e3a0b0c12386110bae) (ReplayFast.packedGroup 6 0x32608b8e4b05360c2a062d00f140d030e30b861901ed02ee4ff857b13f9029e0018a02814b000c4fb40a38626083a04acdb72195023e0fa81e1005501ce30886191b963722033c52f00ba005c032857f1de6052a02ec05d003a190c03340578096015a033c067089a162402e89830039019e02e801d041a162403380730ade162402e801d041a01cc0a3852f1b6217e4298408b8b1208340a38351056614c43f740738c2e11341b282f308e6144c7b9406780ba007429780670c2e1134297805d003a019c30b87c30a4a0834039844b060e2fe40b6810880e71924297805d003a019c0398db70c2e1f0c29285270c3208342c4800305e61edc04580991fba023c11d408b8116023e052820d0b1207bc0e681510565022e33e87c3041a162400186850476092424f81f90222044c15c911880e7185c3e18e7a80cf162410680670ade0de41b890571306362c3f780030146102479187ab00da17ec11d40678b12260c3e18c4f0e321fba02ec1f70a4644f42de83c30b1201741c282af0c060fac03386bd079604ea033c68508221d444a5405d8006148c2c4867d00ba0f0c2de852f0c921a140a680671b1635a42b687b50c2611344da813921e6269c0608d0e80cf0f0c7f683151a160e1c24f8f071ec61174770405d8b1211cc291913d0b7a0f0c7f6805d08963a543098f0680bb0e240e38ee680a31a046eb404d9ce218644274045849a09c201bc9a91bc900c600080450c92127c6c08065006e3304028810500ba3604324849f024e013c026803080bb01140328d810c92127c01b8cc100a206c401840519a160b746d68233045a307c66d8cad04f20802026c04d1fa60bd2026c18b04ad00c66218c8b05ba2ff4305803100a21a7434f86bf1b661cf462f80ed18ea03ac07c40458002011402684fd06be0a8c464805d0b12081a02ec4fd0d0d01360228037140a1a0412d8795009a36b4119822d010209cc44b404d88962234093804d00e6046402782f519b60a34047404d911a2ff46218127094606c416188c11916182c68681790332175c63a821b01da2fe2022c037093e1264340804504aa09fc2c581df0b1618e40c3825b089a047c14c80cd004e0b248768edb022203b4026823f04ba36b406e80ab2001013613186ac808b00dc24f825b008a013424c8dad03fe1132026c045006e225c6d6849f04b618e424c844d009a089c6f580a704be0ae4162813503f9013624f849904b6113432a811e808b00dc24f8499008a18e40c3825b089a01cc17a8bf905f6250c52880f12092365c356812b1caa1fd411b4045806e127c12d8499008a18e402e82f517f20bec06c8a511b2e12e2022c04d036200dc24f825b011618e40c386810932139403387e70f8600ac3cc89a1059e0bec07681971ce20cf414d8044809b00dc24f825b01161a0431c8499009a017427f8bf9046e29441b381d68117369c1cd8a51017a02ec19e825e809b13940d8849f0c7200dc12d86810932019c0458237047a011606080c8806f08340228649006e19f40228649093e36040328d0b0446087c0698649093e36040328d0b043e088c0d88d9f191605f466d80e905e22222022c0450cfa011402682af012a1a0424f835f055e336c08c88c8809b01143408936808b083401b80450cf6030c067804d116a083401b8795093201cc0628429009e277a067c04d041a00dc111821f116a033c24c888d01a7046466d40cf80e6031432a8e94818b1394169814280cf06c4272814301822ffc622812d19190136106803704160824026879500ce22d2061c21d012b085c8994067813212640ba81730e121f9c033818902560de403582ca80cf00dc31c810d08520b3c29d404d843e086435e81b10af208340fd804d093222346cf8c8b19b615cc46188c70a2a0d0c152404d8432088c1048067037a0132033c20d006e08241bc86d50caa112a022c20d006e08240618067012a1e5406284991b5a085c20780451d1e13940608d0f195e308467983c51a05011602290ed070601b43ea83570156159c8678e550575031610680370f2a126444b8795041a082c10481ed00e60a4c14a80cf1da205dc00d4095812a030e106867b006d019e04a80d31b5a019c040c17502e60624875406781a636b410680370f2a1264104808111fe0f6c033827c8103083401b879509321f9c0d880d31b5a085c10e843b0c720ef4105820903f6011406e844700da00ac3cc83d7018a029c2b380e7059e18741d585930a26168404081c3064e03ec0618573122620a4419857b0549030e64780c3191903ee44280fa810306c419e82030ae620cc040857b11dd02066588c2319ae020467640d3841a00dc3ca849901a618e43ca820d041607b4149808b058a006c83381c302ef185c18c81e2812b088c10f80950932223466d8897023301cc0938c5f01d206040bb817b030a31d46458ce902b63f1201bc49f006d034e3f381b1041209dc7ee90dd07b6034c08c8be3105d09de3ca8639041a0ef421d820b0412090415a80d50ace01341bc84470056039c167810d01822ffc6228c8d025a03ea101cc8118f231fc60882770ed503ee6228c2101f6323204ac2190446082410186d5112e0254214814309ca03040398c60840708342c88639044625341018897009e070c272814305e20b4e0608c60828713942078143110a)) (q (ReplayFast.packedGroup 6 0x36b406d806c804b006430c82c705920b1401288d5084e11340b987d504ce16a2025c2c511a9009600c82c9058e109c03c802b004a06544d583510899009600c82c705920b1400181611b4a01c4752807b097e13642d58025004f0194565402595961f4c4f840198c8a109c7a6826b0a5614a476f8027004a3e9c11a8253048e076c534802b0226006473e4025804e39e424580251dbe3d34294851d0a5609ac0018645084e113402580cf00c200f405881cd005604f414b403d884e113476f80991df63ae43988e3b0a16452c14183d6804f39e424580251dbe3d34294851d04d619142138f09004e11540e68f8f070600f403080b11d721af471d914a80c3451c09b8686807b08d40ce8686804f3d34213844d1e1201247a5804504e2168416080d302e20702012cf4d021e12340304019884e00647d38e7104a603640ad815f02023a3c22a804b007900660cd833d0f920ae46bd86ad015e02f414d826d09d2169c426812302b205fa008c1cd032a134426b84e102ca0fbc1fc83fd07ea02ac1648011003e009422b8019133635c46ee80c31d16009c1f38405040a08741368896804f0c1c69740198032044c008806d004e19645f1801a804f00640e68165094203440138f9f21d9009e21982c91e5e009c12c8e8b119103a6157868681a33eb43434027804e004400f80250a7e13c2031c063106d030e148853f0215023e78e826e80ff15ec053402f81d619fc07482df003a3d140758473014a248c01788cb03563bf47f780d10856023c75c8565070500be16f847300fe07a4017407f81d20b7c00e8f4501d611cc0768fef0d0a3ca406883650c36280400b86250c9a030c03f89e908462eb2076c01d01d23d1445a408f885a10ac047802e81d7000c168407f9b9a1d843ac86971a7e01fa074c01b08fe0292073c4291d1e443425e40e5800627ea071c00314410086010816b035d0386032864c805f39dc017402183120082002c0050c6503760c6827480c3148c03040b3803e02ca067c51d023502c687f8166812f000c4fe407d8a323c4a037d0b10e1e03fc500403186120772010c16b0a650016002811c8037000c42a400d83ca224a002c003000a1a1400d8896801703b489f845a800b000c002800b0cfa1a14058806f02ba003401081010d02026404886850cfa1eb4771801d11910086157800d07fa002c7139085080e02f4002867d0d0a02c403780970132057404881b30d02180c1368021067e1dfc1b8822b16fe125c44440218d0219f434280b1001601bc04b802101320034002840707fa180c13690850a82000c048822d1c4e057c0ae81b3109a08ac1b88497029200c2002c00b0cfa1a14058806f012e00840af8099001a12c40ae809103660404340824f0496021418d826504ce03f40158475017e067c7098e2707f20dc43b480030c0600142c48646800b125c5bf86031d8e0014110822f05de050446188c50b6a232a002c031000a088c0a44021897a186c885831680170abc00583a700fa2134139826d012e093c015400b9d120eac00687ff074e0e8c259807d004a004416687a91ef20c8c39581070496024420682730bd619f4342800b004213ac3e886450226039429f81530452085c8044021859a3de433e8011004a1ea40058685220606c2006cf21001a401c79084b7086a01bc04b802080df05741eb81d9019e11d2006c06f0006003202fc5af00bd00fe00a803e8187005c50a40b780062872056c0ad032a030c015408586323a82040c52f0001017e28b80991e661004140405182b6094c06e403f83d200ba016c20d1ea6117c2308e6b0ae243e489a401b805a006a01bcc31186e30cc3528bd6802b3ae4042805101d202640b9818902660054896803f010a014428e8d1d066200dc34380f305423b2c0b4802501ea1874815863f0c7619ac33480e304223ce41d287df0102452c24d8881062a017a042c015225a026433f850f0bea3cd41268704806f243400ac015034a06a401b84f503d202640b983d70d521af436083a30262021c0ab80b6806f038401b809903d2163c784904301ce0ada01bc0e1002a06ac04c8dd71e02021401b817303d2064482182b702ae021a042c015035606a404c81731e0202640f483070d521af413e8ebf051208c41bd903720861f8201bc0150356375c78080e10352048404c808501d600dc35e9131043e09f41488a31051e2dfc4e64085802a06ac6eb8f010132410c15b817302ae07a40434037803a00540d58dd71e0203840d2812101320ef407586a90d7a0a2439a821f104a03341b7803718020214612403797e6021401b40eb813215040478bab1fe503861b9851f1f6500de60d85531829005601b80e10052009c00a850f016d038601b850f03d20384012809901cf411c04340e181320f5c01b84f51e4603841d1808f1ad61aa4098817281c306b40d38dbd0a0e24b41a4808f200500de02880991e0226a407080e70cf603a41dd803f006e1fec25080eb17560ada075cf690132150435e82a70462087c41285db1c2e0012074c0990052009c00a8373016e0a1413e40e780a21a1c02889a901c2163c30280e881c3288c07080e681d3014478080eb135203a41dd40eb8b1e0ada074c0991755039e20a8a2281bb0c847ea40d99f6e2cb42d340d3811a44744a540cf849609ba066c00314c1) (ReplayFast.packedGroup 6 0x434402e80a68033000c500400f801e27ea009c0970006248c00188b5007e0042003c0970d0a001a008c0031409001603280e100221944002802f0c4a000c494823513c90046001800500ca37340708625146d00160088003000a248a008c0650ca20044001809a802319fc00980650ca237340088239060e010a009c06500062142008c0650ca237344e4400fa0f2280a006c1d309d5002e34189fa800f14bc32482c1003a0534005800712da002c02a82c10a5e003400086a312f2019c19489710afa3dfa006c4bf058214bc040857f06da25e2003cdb7000e11348768013087e003488687f51e950036129862f009a1d9c2d340078c2e10b4214842b000e00e40dd802a8017053400580b70e9200742978f5112da1a8c59d8ef30afd002e00e852f001600341b58f5100021a8c2bf800312463bcc007400d801612040a6801d058214bc00086a301de15fc4b28a8306523bcc02882b1001a0302005c14d0022007429780010d4615fc4b3800b1de62c4a008c0031411002e00e82c11ea20dac008898f15ba002c5144011816e3b143ac8d3f0afa053400e82c10a5e004449f89d100160102008c3291b22000c4938a1b00a2278a007c01d0582003c5c28bbf156a36845d9800300a227c2007c0e5001e000c4ed400f8f62420407184810d763654041875b0eb21ccc38686ef02aa110401d860d0842107c6ba82e51eb606e4349400d829a007416084811b2a1d6c3ac87630e3a34fc396800d15361f343e7800f153213147b88eff0b7e3a5c33290150b76060c0d1400f80a229c2006c4811b2a1d6469f82c1029a007419480831fb236442d584bf029e00342e182a900a201c456889e1012640bc0f8804500b62b52006ca0d159e002e15f80c8800f00a42958251003100160068005000e002c0078645084e07f4226400d800a079c0058f4d0c8a001421381c51d8e0044010820d02260bfc13d800d003e001c6c9800f1dbe113401980250326009c0af80370d0e42f4886822504dd00de33e82b9067a0f441554027832609ec089801f0c8a157c0b28aa91dc61a1c23a83d701220cb411581ee801b044c00f800d0016109c3e280b30b9a00f2010c0110016105c7918f190c023b7c7804011884e002c76380070f1d00360058d451336109c2b58404800b3e3c78480210016003c3228427000a09b4139804903921d2c1068024800b109c2258f09000a008413280b9000e443402480d5004e002c76f8d930c8a109c7a68ec70e960e0c08981cd07a2026401b8011001a02b422e828b0ae100360058f4d0c8a39540a2800d179a0bfa008c01104d100de32285610ac611c43bd80e8800b109c2258f09004e008400582d91dbe364c007864504e20a247a68ec7101e00dc0028687171a0cbc7ff81d52076044c08a859d00ea172a01bc6450512203c40e8037041a0036322857108c2003201bc5610ac641a4012868709c6172c5c690bd01a6058a013c0210016109c76380071e12009c138826d006e0b041a5844c806f002c7a6855b0c8a109c7c787c30e9608c413d40279e1200840058f4d0ab6109c40e800f004a105c0138037010a098416040378c8a08c417b4027884e2ee413940258c8a044c0e6808505fd008676f80071b26002c0078645084e00843f38f4d0a5a0724136800101d10086003800b001e19142138f4d01121132006c39305fe0ab4196400783d23c240038113042a3e3a003c00b1e9a00840f48f09000e14842138f2f0a5e364c00785c709123a1412c883906fa14f410a8061039a0094174808503261c0c04e8a5d229605640ab840f048a0d8400680b510c5003601b8c5117d6326c092800c804b191400584271e5e3d34290802103d2171c41c8f09042a07341be80610a7a096474284890a3e364c007807305fe09cc1df834f00d6035c1c580631c5a09140558c9f17aa0e52010c10f091a171a003c4270bd2002c2138f2f1e9a147c0f48f090206031c24481131cfe09ec0f580611b26003c010821f055e001c1438687019a0914207866f174e341c0658894804307a414e824080173e3c15e82c900ae01dc10a80790d020abc01282c700560d444cd8dad0faa0d9401082c50c32003c32284270096136c2e18e9501ce389c0468473001602fc045820b00da009c11d8579159619443ad873300f63d444f4407b812e3d1c57540278d0208ac4298027025101b65f1885a8097009416382c900ae01dc01583510042109c036816f009501e616282bd11663b7c01282c70592015c03b802b06a2266c162842700f2170c4d5812f0ced01e601282c705923b7c3ea82c500f236946c990bd0d0d01e6010816e80af39e416382c5004205d4239848b001e021c0e781e9058a2b2c16282bd00ca23043a089ec804b0b1c162800f00ad008600782c5058e008402b8f8e80433b7c01080950f3100866c581b100420b1400784270fce0d6c03c80dd069e06d48a580a9011d008616482c7058a003c21380950056362c01281b1010e00841ad8078804b0b9c162800f0c8a109c6c581b10fce0d6c2388079044a063c1a7826f037e06d200cc5a5202616a2007c02500320b14160800f012607046c180d3008a1fb2012cedf00320b241638619084e0094784802b1f1e1f541a885a91336093416080d302e201b403cc67713564122036c2c9058a04bc4d58da480c3))) (q (q (ReplayFast.packedGroup 4 0x44009c0151401004600180050d06003a006c0110016003400a8018801b00143418017000e002c2a68011027e0034009800b0e1e1dc439f8003140227cc03e89f8801b0044207800b003a003480e8b3c803b0014003800b0a9a004409f85d71a0e195c00e8d2c801b005c003801306522964001839d13be17747eb87af085e003200ec14b0022002c03f80970d563ff402989de802f001c005854d002204fc2eb80a702960014548801515061a0c545840f0806341c32b8d2d03a21aac4e74015814e004c0a58015012e01fc02f400b8016004e0038003140d002e0a580070006002c19389df048e0312005c003000a052c486854d0022029c05d8097001613bc2d986290e461b6c00788b5039e011c4ef400b800a000c00540118d020012003c67b000b004400380050eb234fc3ad87330296000c009865d0582005c00889df0046094c1988097000e091c00e83271e963c6c0e780650a6d001e16080170296000c4ef83310022001c351401d811a024c12382c5065a39c4109815708a5005e0018013002e22d2009c0130a5e000c05040178022004c00e80050eb61cfc39980170032145c7a38f1506ca073c004801f0b36072a00fc01100060024009801d000a1d6469f875b0e7e00641628ef513fe1ccc00b8f470c421d8434b89f3221e) (ReplayFast.packedGroup 3 0x2600580df001a000c00287bf0061001e003800d000a0c2400680050d02000c00589ff116a08342c584fd128a07cc0048a51009e00b40a5805100a50036001800d000e281a006c0e5001a004400980050006248c4ef88b5104a1a0404b801b03420ca4053806f0ee21de43bb873f0de61cb41a3829f002a27cc0078797036e11cc8168e9513f1005604c8f2b026a090c87d8a00802700441948005001a18d4001858b1736028c18986f7124622d405289f514ca1a0402c809f00d2003a008c003139d003606f800b85820014340800500161a0c001800d0026103a006c0070a9a002c00680030bae04fc00283091a0e)) (q (ReplayFast.packedGroup 1 0x1efc4ef88b5000e1a0401a4007800622d40028681001a000c500800713f213140a580090002001405385af204a3aec4f9839d144635641f883091a21) (ReplayFast.packedGroup 0 0x14341800313f6000c0048001140e052c0068003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25745 : (runProg 6 (evenMask 217) (s25745,get4 s25745 0) p25745).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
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
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h64 h74 h84 h96 h100 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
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
  have u20 := (R u84 Z970 84)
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
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have good : Claims4 f s25745 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4582,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z938 u20 20),(R (R (R Z5359 u26 26) u36 36) u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2030,(R Z6847 u28 28),Z2030,Z2030⟩,(R u128 Z2924 128)⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z4866,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u7 Z1143 7),(R Z5429 u29 29),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2254,(R Z7434 u28 28),Z2254,Z2254⟩,(R u128 (R u126 Z3301 126) 128)⟩,⟨⟨Z499,(R Z5023 u14 14),Z499,Z499⟩,⟨(R u84 Z1422 84),(R (R Z5657 u36 36) u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u128 Z2486 128),(R Z7759 u28 28),(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3663⟩,⟨⟨(R u7 Z716 7),(R Z5268 u22 22),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1760 u100 100),Z5779,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2677,Z4014⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4696,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1005 84),(R Z5377 u26 26),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u57 Z2093 57),(R Z6998 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z317 7),(R (R Z4927 u14 14) u22 22),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u32 Z1191 32),Z5469,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2294 u100 100),Z7482,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3353⟩,⟨⟨Z546,(R (R Z5193 u22 22) u26 26),Z546,Z546⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5674 u36 36) u100 100),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u121 Z2542 121),Z7823,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3738⟩,⟨⟨(R u32 Z777 32),(R Z5285 u22 22),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1893,Z5815,Z1893,Z1893⟩,Z2764,(R (R Z4200 u22 22) u29 29)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4775 u22 22),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1022 84),(R Z5394 u26 26),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z7132 u28 28) u74 74),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z335 7),(R (R Z4946 u14 14) u26 26),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1270 121),(R (R (R Z5525 u29 29) u36 36) u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2402,(R Z7593 u28 28),Z2402,Z2402⟩,Z3425⟩,⟨⟨(R Z594 u74 74),(R Z5213 u22 22),(R Z594 u74 74),(R Z594 u74 74)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R (R Z5691 u36 36) u100 100),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,Z2602,Z3805⟩,⟨⟨(R u65 Z843 65),(R Z5302 u22 22),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1928,Z5851,Z1928,Z1928⟩,Z2855,(R Z4273 u26 26)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4822 u29 29),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1075,(R Z5410 u26 26),Z1075,Z1075⟩,⟨Z2224,(R Z7254 u28 28),Z2224,Z2224⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4991 u14 14) u36 36) u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1363 u28 28),(R Z5556 u29 29),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2444,Z7704,Z2444,Z2444⟩,Z3505⟩,⟨⟨Z646,(R (R Z5233 u22 22) u29 29),Z646,Z646⟩,⟨(R u65 Z1704 65),Z5713,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2651,Z3862⟩,⟨⟨Z897,(R (R Z5329 u26 26) u29 29),Z897,Z897⟩,⟨(R u7 Z1987 7),(R Z6754 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2877,(R (R Z4474 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4626,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z945 84),(R Z5363 u26 26),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2070,Z6865,Z2070,Z2070⟩,(R u57 Z2945 57)⟩,⟨⟨Z285,Z4876,Z285,Z285⟩,⟨(R u71 Z1158 71),(R (R Z5446 u36 36) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2269,(R Z7448 u28 28),Z2269,Z2269⟩,Z3317⟩,⟨⟨Z522,(R Z5036 u14 14),Z522,Z522⟩,⟨(R u84 Z1429 84),(R (R Z5661 u36 36) u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u128 Z2497 128),(R Z7763 u28 28),(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3691⟩,⟨⟨(R u71 Z733 71),(R Z5273 u22 22),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1765,Z5785,Z1765,Z1765⟩,(R u84 Z2699 84),(R (R Z4068 u14 14) u29 29)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4728,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1010 84),(R Z5381 u26 26),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u121 Z2115 121),(R (R Z7043 u28 28) u74 74),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z321 71),(R (R Z4933 u14 14) u22 22),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1212,Z5486,Z1212,Z1212⟩,⟨(R (R Z2318 u46 46) u61 61),Z7508,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3375⟩,⟨⟨Z551,(R (R Z5199 u22 22) u26 26),Z551,Z551⟩,⟨(R u32 Z1560 32),(R (R Z5678 u36 36) u100 100),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u121 Z2550 121),Z7841,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3759⟩,⟨⟨Z795,(R Z5289 u22 22),Z795,Z795⟩,⟨Z1903,Z5820,Z1903,Z1903⟩,(R (R Z2770 u118 118) u125 125),(R Z4218 u22 22)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4779 u22 22),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1050,(R Z5398 u26 26),Z1050,Z1050⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z7141 u74 74),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3071⟩,⟨⟨(R u7 Z339 7),(R (R Z4950 u14 14) u26 26),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1277 121),(R (R (R Z5529 u29 29) u36 36) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2407,Z7608,Z2407,Z2407⟩,Z3441⟩,⟨⟨(R Z598 u74 74),(R Z5218 u22 22),(R Z598 u74 74),(R Z598 u74 74)⟩,⟨Z1659,(R (R Z5696 u36 36) u100 100),Z1659,Z1659⟩,(R (R Z2611 u118 118) u122 122),Z3826⟩,⟨⟨(R u65 Z854 65),(R Z5309 u22 22),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5859,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2862,(R Z4295 u26 26)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4840 u36 36) u100 100),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1114,(R Z5414 u26 26),Z1114,Z1114⟩,⟨Z2237,Z7274,Z2237,Z2237⟩,(R u128 Z3242 128)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4996 u14 14) u36 36) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1372,(R Z5574 u29 29),Z1372,Z1372⟩,⟨Z2451,(R Z7737 u28 28),Z2451,Z2451⟩,Z3545⟩,⟨⟨Z651,(R (R (R Z5249 u22 22) u36 36) u100 100),Z651,Z651⟩,⟨Z1720,Z5746,Z1720,Z1720⟩,Z2658,Z3868⟩,⟨⟨(R u84 Z903 84),(R (R Z5334 u26 26) u29 29),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u7 Z1996 7),(R Z6783 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2888,(R (R Z4490 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4634,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,(R Z5367 u26 26),Z969,Z969⟩,⟨(R Z2078 u100 100),(R Z6936 u28 28),(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u121 Z2955 121)⟩,⟨⟨Z289,Z4890,Z289,Z289⟩,⟨(R u71 Z1167 71),(R (R Z5450 u36 36) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2278,(R Z7452 u28 28),Z2278,Z2278⟩,Z3323⟩,⟨⟨Z531,(R Z5040 u14 14),Z531,Z531⟩,⟨Z1436,(R (R Z5666 u36 36) u100 100),Z1436,Z1436⟩,⟨(R Z2502 u110 110),(R Z7767 u28 28),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3712⟩,⟨⟨(R u71 Z742 71),(R Z5277 u22 22),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1805,Z5793,Z1805,Z1805⟩,(R Z2713 u100 100),(R Z4094 u14 14)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4745 u14 14),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1014 84),(R Z5385 u26 26),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u121 Z2123 121),(R Z7068 u74 74),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z326 71),(R (R Z4937 u14 14) u26 26),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1224,Z5495,Z1224,Z1224⟩,⟨Z2334,(R Z7529 u28 28),Z2334,Z2334⟩,Z3384⟩,⟨⟨(R Z569 u28 28),(R (R Z5203 u22 22) u26 26),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1595,(R (R Z5683 u36 36) u100 100),Z1595,Z1595⟩,⟨Z2570,Z7851,Z2570,Z2570⟩,Z3775⟩,⟨⟨(R Z807 u96 96),(R Z5293 u22 22),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1914,Z5828,Z1914,Z1914⟩,Z2828,(R Z4235 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4783 u22 22),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1056,(R Z5402 u26 26),Z1056,Z1056⟩,⟨Z2189,Z7197,Z2189,Z2189⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z361 71),(R Z4962 u14 14),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1316,(R Z5537 u29 29),Z1316,Z1316⟩,⟨Z2432,Z7628,Z2432,Z2432⟩,Z3447⟩,⟨⟨Z626,(R (R Z5225 u22 22) u29 29),Z626,Z626⟩,⟨(R u65 Z1689 65),(R (R Z5700 u36 36) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2623,Z3833⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z5317 u26 26),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z1963,Z5869,Z1963,Z1963⟩,Z2866,Z4334⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4845 u36 36) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5420 u29 29),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2241,Z7341,Z2241,Z2241⟩,(R u128 Z3247 128)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5000 u14 14) u36 36) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,(R Z5583 u29 29),Z1384,Z1384⟩,⟨Z2459,(R Z7744 u28 28),Z2459,Z2459⟩,Z3613⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R (R Z5253 u22 22) u36 36) u100 100),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1743,Z5755,Z1743,Z1743⟩,Z2662,Z3882⟩,⟨⟨Z907,(R (R Z5339 u26 26) u29 29),Z907,Z907⟩,⟨(R u71 Z2013 71),Z6802,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R Z2904 u54 54) u64 64),(R (R Z4502 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4656,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1000 84),(R Z5373 u26 26),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2083,(R Z6982 u28 28),Z2083,Z2083⟩,(R u121 Z2962 121)⟩,⟨⟨Z293,(R (R Z4922 u14 14) u22 22),Z293,Z293⟩,⟨(R u71 Z1174 71),Z5456,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2290 u100 100),Z7470,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3337⟩,⟨⟨Z541,(R Z5048 u14 14),Z541,Z541⟩,⟨Z1487,(R (R Z5670 u36 36) u100 100),Z1487,Z1487⟩,⟨(R u57 Z2518 57),Z7793,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3722⟩,⟨⟨(R u71 Z749 71),(R Z5281 u22 22),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1815 u100 100),Z5799,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R (R Z2743 u54 54) u61 61),(R (R Z4189 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4750 u14 14),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1018 84),(R Z5390 u26 26),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2131,(R Z7078 u74 74),Z2131,Z2131⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z330 71),(R (R Z4942 u14 14) u26 26),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1250 57),(R (R (R Z5521 u29 29) u36 36) u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7548,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3413⟩,⟨⟨Z582,(R (R Z5207 u22 22) u26 26),Z582,Z582⟩,⟨(R Z1601 u96 96),(R (R Z5687 u36 36) u100 100),(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R (R Z2585 u54 54) u58 58),Z3782⟩,⟨⟨(R u1 Z814 1),(R Z5298 u22 22),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1922,Z5837,Z1922,Z1922⟩,Z2838,(R Z4248 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4811,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1067,(R Z5406 u26 26),Z1067,Z1067⟩,⟨Z2214,Z7223,Z2214,Z2214⟩,(R u128 Z3116 128)⟩,⟨⟨(R u71 Z365 71),(R (R Z4970 u14 14) u29 29),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1339 u74 74) u94 94) u122 122),(R Z5547 u29 29),(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R (R Z1339 u74 74) u94 94) u122 122)⟩,⟨Z2439,(R Z7692 u28 28),Z2439,Z2439⟩,Z3495⟩,⟨⟨Z632,(R (R Z5229 u22 22) u29 29),Z632,Z632⟩,⟨(R u65 Z1698 65),(R (R Z5704 u36 36) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2642,Z3858⟩,⟨⟨(R u84 Z891 84),(R Z5321 u26 26),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z6738 u28 28) u74 74),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z2873,(R Z4403 u29 29)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4857,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5425 u29 29),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2246,(R Z7401 u28 28),Z2246,Z2246⟩,(R Z3263 u125 125)⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z5014 u14 14),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨Z1390,(R (R Z5653 u36 36) u100 100),Z1390,Z1390⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7751 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3642⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5257 u22 22) u36 36) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1756,Z5764,Z1756,Z1756⟩,Z2666,Z3886⟩,⟨⟨Z915,(R (R (R Z5355 u26 26) u36 36) u100 100),Z915,Z915⟩,⟨(R u71 Z2021 71),(R Z6841 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u128 Z2913 128),(R (R Z4510 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4598,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z940 u20 20),(R (R (R Z5360 u26 26) u36 36) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2044,Z6852,Z2044,Z2044⟩,(R Z2927 u118 118)⟩,⟨⟨(R Z269 u14 14),Z4868,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u7 Z1145 7),(R (R Z5443 u36 36) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2255,Z7439,Z2255,Z2255⟩,(R u128 (R u126 Z3302 126) 128)⟩,⟨⟨Z503,(R Z5024 u14 14),Z503,Z503⟩,⟨Z1423,(R (R Z5658 u36 36) u100 100),Z1423,Z1423⟩,⟨Z2487,(R Z7760 u28 28),Z2487,Z2487⟩,Z3672⟩,⟨⟨(R u7 Z719 7),(R Z5269 u22 22),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1761 u100 100),Z5780,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2693,(R (R Z4057 u14 14) u26 26)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4700,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1006 84),(R Z5378 u26 26),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u57 Z2095 57),(R Z6999 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z318 71),(R (R Z4928 u14 14) u22 22),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u32 Z1202 32),Z5474,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2295,Z7484,Z2295,Z2295⟩,Z3355⟩,⟨⟨Z547,(R (R (R (R Z5196 u22 22) u26 26) u36 36) u100 100),Z547,Z547⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5675 u36 36) u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 Z2544 121),Z7827,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3739⟩,⟨⟨(R u32 Z778 32),(R Z5286 u22 22),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1899,Z5816,Z1899,Z1899⟩,(R (R Z2766 u118 118) u125 125),(R (R (R Z4206 u22 22) u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4776 u22 22),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1023,(R Z5395 u26 26),Z1023,Z1023⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z7133 u28 28) u74 74),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z336 7),(R (R Z4947 u14 14) u26 26),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1271 121),(R (R (R Z5526 u29 29) u36 36) u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2403,(R Z7594 u28 28),Z2403,Z2403⟩,Z3427⟩,⟨⟨(R Z595 u74 74),(R Z5214 u22 22),(R Z595 u74 74),(R Z595 u74 74)⟩,⟨(R u32 Z1614 32),(R (R Z5692 u36 36) u100 100),(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R (R Z2607 u118 118) u122 122),Z3806⟩,⟨⟨(R u65 Z845 65),(R Z5304 u22 22),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1931,Z5852,Z1931,Z1931⟩,Z2856,(R Z4274 u26 26)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4824 u29 29),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1103,(R Z5411 u26 26),Z1103,Z1103⟩,⟨Z2230,(R Z7255 u28 28),Z2230,Z2230⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4992 u14 14) u36 36) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1364 u28 28),(R Z5563 u29 29),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2446,Z7714,Z2446,Z2446⟩,Z3506⟩,⟨⟨Z647,(R (R Z5234 u22 22) u29 29),Z647,Z647⟩,⟨Z1706,Z5739,Z1706,Z1706⟩,Z2652,Z3863⟩,⟨⟨Z899,(R (R Z5330 u26 26) u29 29),Z899,Z899⟩,⟨(R u7 Z1990 7),Z6759,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2878,(R (R Z4478 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4628,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z948 84),(R Z5364 u26 26),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2071,Z6878,Z2071,Z2071⟩,(R u57 Z2946 57)⟩,⟨⟨Z286,Z4881,Z286,Z286⟩,⟨(R u71 Z1161 71),(R (R Z5447 u36 36) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2271,(R Z7449 u28 28),Z2271,Z2271⟩,Z3318⟩,⟨⟨Z523,(R Z5037 u14 14),Z523,Z523⟩,⟨Z1430,(R (R Z5662 u36 36) u100 100),Z1430,Z1430⟩,⟨Z2498,(R Z7764 u28 28),Z2498,Z2498⟩,Z3707⟩,⟨⟨(R u71 Z736 71),(R Z5274 u22 22),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1782,Z5787,Z1782,Z1782⟩,(R u84 Z2701 84),(R (R (R Z4074 u14 14) u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4735 u14 14) u26 26),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1011 84),(R Z5382 u26 26),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u121 Z2117 121),(R Z7048 u74 74),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z322 71),(R (R Z4934 u14 14) u22 22),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1215 84),Z5487,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7518,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3376⟩,⟨⟨Z555,(R (R Z5200 u22 22) u26 26),Z555,Z555⟩,⟨Z1590,(R (R Z5679 u36 36) u100 100),Z1590,Z1590⟩,⟨(R u121 Z2551 121),Z7844,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3760⟩,⟨⟨Z797,(R Z5290 u22 22),Z797,Z797⟩,⟨Z1905,Z5821,Z1905,Z1905⟩,Z2825,(R Z4224 u22 22)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4780 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1051,(R Z5399 u26 26),Z1051,Z1051⟩,⟨(R (R (R Z2185 u74 74) u110 110) u122 122),(R Z7164 u74 74),(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R (R Z2185 u74 74) u110 110) u122 122)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u7 Z340 7),(R (R Z4951 u14 14) u26 26),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1279 121),(R (R (R Z5530 u29 29) u36 36) u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2413,Z7614,Z2413,Z2413⟩,Z3443⟩,⟨⟨Z599,(R Z5220 u22 22),Z599,Z599⟩,⟨(R u1 Z1663 1),(R (R Z5697 u36 36) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2612 u118 118) u122 122),Z3827⟩,⟨⟨(R u65 Z856 65),(R Z5311 u22 22),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1951,Z5864,Z1951,Z1951⟩,Z2863,(R (R Z4322 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4842 u36 36) u100 100),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1123 u94 94),(R Z5416 u26 26),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2238,Z7283,Z2238,Z2238⟩,(R u128 Z3244 128)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4997 u14 14) u36 36) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1373,(R Z5577 u29 29),Z1373,Z1373⟩,⟨Z2452,(R Z7738 u28 28),Z2452,Z2452⟩,Z3546⟩,⟨⟨Z680,(R (R (R Z5250 u22 22) u36 36) u100 100),Z680,Z680⟩,⟨Z1729,Z5747,Z1729,Z1729⟩,Z2659,Z3875⟩,⟨⟨(R u84 Z904 84),(R (R Z5335 u26 26) u29 29),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u71 Z2007 71),Z6788,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2897,(R (R Z4492 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4638,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z997 84),(R Z5370 u26 26),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z2079 u100 100),Z6955,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u121 Z2956 121)⟩,⟨⟨Z290,Z4899,Z290,Z290⟩,⟨(R u71 Z1169 71),(R (R Z5451 u36 36) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2281,Z7463,Z2281,Z2281⟩,Z3325⟩,⟨⟨Z535,(R Z5041 u14 14),Z535,Z535⟩,⟨(R u84 Z1440 84),(R (R Z5667 u36 36) u100 100),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2507,Z7778,Z2507,Z2507⟩,Z3713⟩,⟨⟨(R u71 Z745 71),(R Z5278 u22 22),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1808,Z5794,Z1808,Z1808⟩,Z2719,(R Z4096 u14 14)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4746 u14 14),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1015 84),(R Z5387 u26 26),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u121 Z2125 121),(R Z7069 u74 74),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4938 u14 14) u26 26) u29 29),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1227 84),Z5499,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2336,Z7535,Z2336,Z2336⟩,Z3385⟩,⟨⟨(R Z571 u28 28),(R (R Z5204 u22 22) u26 26),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1597,(R (R Z5684 u36 36) u100 100),Z1597,Z1597⟩,Z2576,Z3776⟩,⟨⟨(R Z808 u96 96),(R Z5294 u22 22),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1919,Z5831,Z1919,Z1919⟩,Z2830,(R Z4240 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4785 u26 26) u29 29),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1058,(R Z5403 u26 26),Z1058,Z1058⟩,⟨Z2198,Z7198,Z2198,Z2198⟩,(R u128 Z3102 128)⟩,⟨⟨(R u71 Z362 71),(R Z4963 u14 14),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5538 u29 29),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2433,Z7629,Z2433,Z2433⟩,Z3488⟩,⟨⟨Z628,(R (R Z5226 u22 22) u29 29),Z628,Z628⟩,⟨(R u65 Z1692 65),(R (R Z5701 u36 36) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2632,Z3835⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z5318 u26 26),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5871,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z2868,Z4338⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4846 u36 36) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5421 u29 29),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2242,(R Z7357 u28 28),Z2242,Z2242⟩,Z3254⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5001 u14 14) u36 36) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1387,(R Z5584 u29 29),Z1387,Z1387⟩,⟨Z2461,(R Z7745 u28 28),Z2461,Z2461⟩,Z3619⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z5254 u22 22) u36 36) u100 100),(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨Z1744,Z5756,Z1744,Z1744⟩,Z2663,Z3883⟩,⟨⟨Z908,(R (R (R Z5352 u26 26) u36 36) u100 100),Z908,Z908⟩,⟨(R u71 Z2016 71),(R Z6808 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u128 Z2909 128),(R (R Z4504 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4664,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1001 84),(R Z5374 u26 26),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u57 Z2086 57),(R Z6994 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2963 121)⟩,⟨⟨Z294,(R (R (R Z4923 u14 14) u22 22) u29 29),Z294,Z294⟩,⟨(R u71 Z1175 71),Z5459,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2291,Z7474,Z2291,Z2291⟩,Z3341⟩,⟨⟨Z543,(R Z5050 u14 14),Z543,Z543⟩,⟨Z1490,(R (R Z5671 u36 36) u100 100),Z1490,Z1490⟩,⟨(R u121 Z2535 121),Z7808,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3733⟩,⟨⟨(R u71 Z751 71),(R Z5282 u22 22),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1816 u100 100),Z5800,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4190 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4768 u22 22) u26 26),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1019 84),(R Z5391 u26 26),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2136,(R Z7079 u74 74),Z2136,Z2136⟩,(R u121 Z3055 121)⟩,⟨⟨(R u71 Z331 71),(R (R Z4943 u14 14) u26 26),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1251 57),(R (R (R Z5522 u29 29) u36 36) u100 100),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7562,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3415⟩,⟨⟨Z590,(R (R Z5208 u22 22) u29 29),Z590,Z590⟩,⟨(R Z1602 u96 96),(R (R Z5688 u36 36) u100 100),(R Z1602 u96 96),(R Z1602 u96 96)⟩,(R (R Z2586 u54 54) u58 58),Z3789⟩,⟨⟨(R u1 Z817 1),(R Z5299 u22 22),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1923,Z5839,Z1923,Z1923⟩,Z2843,(R Z4252 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4814 u29 29) u36 36) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1070,(R Z5407 u26 26),Z1070,Z1070⟩,⟨Z2219,Z7244,Z2219,Z2219⟩,(R Z3121 u122 122)⟩,⟨⟨(R u71 Z366 71),(R (R Z4975 u14 14) u29 29),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1340 u74 74) u94 94) u122 122),(R Z5548 u29 29),(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R (R Z1340 u74 74) u94 94) u122 122)⟩,⟨Z2440,(R Z7693 u28 28),Z2440,Z2440⟩,Z3498⟩,⟨⟨Z635,(R (R Z5230 u22 22) u29 29),Z635,Z635⟩,⟨(R u65 Z1700 65),(R (R Z5705 u36 36) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2643,Z3859⟩,⟨⟨(R u84 Z892 84),(R Z5322 u26 26),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z6743 u74 74),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z2874,(R Z4416 u29 29)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4863,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5426 u29 29),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2248,Z7407,Z2248,Z2248⟩,(R u128 (R u126 Z3291 126) 128)⟩,⟨⟨(R Z462 u14 14),(R Z5018 u14 14),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1391,(R (R Z5654 u36 36) u100 100),Z1391,Z1391⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7752 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3644⟩,⟨⟨(R u7 Z710 7),(R Z5262 u22 22),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1757,Z5768,Z1757,Z1757⟩,Z2667,(R Z3986 u26 26)⟩,⟨⟨Z917,(R (R (R Z5356 u26 26) u36 36) u100 100),Z917,Z917⟩,⟨(R u71 Z2022 71),(R Z6843 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2914,Z4532⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4614,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z941 u20 20),(R (R (R Z5361 u26 26) u36 36) u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2053 u36 36),Z6855,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u57 Z2939 57)⟩,⟨⟨(R Z270 u22 22),Z4869,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u7 Z1146 7),(R (R Z5444 u36 36) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2258,Z7440,Z2258,Z2258⟩,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨Z514,(R Z5026 u14 14),Z514,Z514⟩,⟨Z1424,(R (R Z5659 u36 36) u100 100),Z1424,Z1424⟩,⟨(R u128 Z2488 128),(R Z7761 u28 28),(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3675⟩,⟨⟨(R u7 Z722 7),(R Z5270 u22 22),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1762 u100 100),Z5782,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2694,(R (R Z4058 u14 14) u26 26)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4708,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1007 84),(R Z5379 u26 26),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u57 Z2102 57),(R Z7000 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z319 71),(R (R Z4931 u14 14) u22 22),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1205 u20 20) u22 22),Z5476,(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2306,Z7485,Z2306,Z2306⟩,Z3357⟩,⟨⟨Z548,(R (R Z5197 u22 22) u26 26),Z548,Z548⟩,⟨(R Z1499 u125 125),(R (R Z5676 u36 36) u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2547 121),Z7828,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3756⟩,⟨⟨Z785,(R Z5287 u22 22),Z785,Z785⟩,⟨Z1900,Z5817,Z1900,Z1900⟩,(R (R Z2767 u118 118) u125 125),(R (R (R Z4208 u22 22) u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4777 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1044 u22 22) u29 29),(R Z5396 u26 26),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z7134 u28 28) u74 74),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z337 7),(R (R Z4948 u14 14) u26 26),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1274 121),(R (R (R Z5527 u29 29) u36 36) u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2404,Z7601,Z2404,Z2404⟩,Z3428⟩,⟨⟨(R Z596 u74 74),(R Z5215 u22 22),(R Z596 u74 74),(R Z596 u74 74)⟩,⟨(R u32 (R u30 Z1620 30) 32),(R (R Z5693 u36 36) u100 100),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,(R (R Z2608 u118 118) u122 122),Z3808⟩,⟨⟨(R u65 Z847 65),(R Z5305 u22 22),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1937,Z5853,Z1937,Z1937⟩,Z2857,(R Z4282 u26 26)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4838 u36 36) u100 100),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1105,(R Z5412 u26 26),Z1105,Z1105⟩,⟨Z2233,Z7261,Z2233,Z2233⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z386,(R (R (R Z4993 u14 14) u36 36) u100 100),Z386,Z386⟩,⟨(R Z1365 u28 28),(R Z5568 u29 29),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2448,Z7729,Z2448,Z2448⟩,Z3521⟩,⟨⟨Z649,(R (R (R Z5247 u22 22) u36 36) u100 100),Z649,Z649⟩,⟨Z1712,Z5743,Z1712,Z1712⟩,Z2655,Z3864⟩,⟨⟨(R u84 Z901 84),(R (R Z5331 u26 26) u29 29),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u7 Z1993 7),Z6760,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2884,(R (R Z4482 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4630,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z952 84),(R Z5365 u26 26),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2072,Z6879,Z2072,Z2072⟩,(R u57 Z2947 57)⟩,⟨⟨Z287,Z4882,Z287,Z287⟩,⟨(R u71 Z1163 71),(R (R Z5448 u36 36) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2272,(R Z7450 u28 28),Z2272,Z2272⟩,Z3319⟩,⟨⟨Z525,(R Z5038 u14 14),Z525,Z525⟩,⟨(R u84 Z1434 84),(R (R Z5663 u36 36) u100 100),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u128 Z2499 128),(R Z7765 u28 28),(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3708⟩,⟨⟨(R u71 Z739 71),(R Z5275 u22 22),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1787 u36 36),Z5790,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u84 Z2705 84),(R (R (R Z4076 u14 14) u36 36) u100 100)⟩⟩,⟨⟨⟨Z35,(R (R Z4737 u14 14) u29 29),Z35,Z35⟩,⟨(R u84 Z1012 84),(R Z5383 u26 26),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u121 Z2119 121),(R Z7049 u74 74),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z324 71),(R (R Z4935 u14 14) u22 22),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1220 84),Z5490,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7527 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3378⟩,⟨⟨Z557,(R (R Z5201 u22 22) u26 26),Z557,Z557⟩,⟨Z1591,(R (R Z5680 u36 36) u100 100),Z1591,Z1591⟩,⟨Z2556,Z7848,Z2556,Z2556⟩,Z3762⟩,⟨⟨Z799,(R Z5291 u22 22),Z799,Z799⟩,⟨Z1909,Z5825,Z1909,Z1909⟩,Z2826,(R Z4228 u22 22)⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4781 u22 22),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1053,(R Z5400 u26 26),Z1053,Z1053⟩,⟨(R (R (R Z2187 u74 74) u110 110) u122 122),(R Z7168 u74 74),(R (R (R Z2187 u74 74) u110 110) u122 122),(R (R (R Z2187 u74 74) u110 110) u122 122)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4954 u14 14) u36 36) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1280 121),(R (R (R Z5531 u29 29) u36 36) u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2428,Z7623,Z2428,Z2428⟩,Z3445⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R (R (R Z5223 u22 22) u29 29) u36 36) u100 100),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u1 Z1666 1),(R (R Z5698 u36 36) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2613,Z3829⟩,⟨⟨Z859,(R Z5312 u22 22),Z859,Z859⟩,⟨Z1954,Z5866,Z1954,Z1954⟩,Z2864,Z4325⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4843 u36 36) u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5417 u26 26),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2239,Z7288,Z2239,Z2239⟩,(R u128 Z3245 128)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4998 u14 14) u36 36) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1374,(R Z5578 u29 29),Z1374,Z1374⟩,⟨Z2453,(R Z7739 u28 28),Z2453,Z2453⟩,Z3547⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R (R (R Z5251 u22 22) u36 36) u100 100),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1732,Z5749,Z1732,Z1732⟩,Z2660,Z3880⟩,⟨⟨(R u84 Z905 84),(R (R Z5336 u26 26) u29 29),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u71 Z2010 71),Z6789,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R Z2899 u54 54) u64 64),(R (R Z4494 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4640,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z998 84),(R Z5371 u26 26),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z2081 u100 100),(R Z6961 u28 28),(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u121 Z2957 121)⟩,⟨⟨Z291,Z4901,Z291,Z291⟩,⟨(R u71 Z1171 71),(R (R Z5452 u36 36) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2284,Z7464,Z2284,Z2284⟩,Z3326⟩,⟨⟨Z538,(R Z5044 u14 14),Z538,Z538⟩,⟨(R Z1443 u96 96),(R (R Z5668 u36 36) u100 100),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u57 Z2509 57),Z7783,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3716⟩,⟨⟨(R u71 Z746 71),(R Z5279 u22 22),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1813 u100 100),Z5796,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R (R Z2740 u54 54) u61 61),(R Z4108 u14 14)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4747 u14 14),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1016 84),(R Z5388 u26 26),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u121 Z2126 121),(R (R Z7072 u28 28) u74 74),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z328 71),(R (R (R (R Z4940 u14 14) u26 26) u36 36) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1232 u96 96),Z5502,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2339,Z7537,Z2339,Z2339⟩,Z3388⟩,⟨⟨Z577,(R (R Z5205 u22 22) u26 26),Z577,Z577⟩,⟨Z1598,(R (R Z5685 u36 36) u100 100),Z1598,Z1598⟩,(R (R Z2581 u54 54) u58 58),Z3778⟩,⟨⟨(R Z809 u96 96),(R Z5295 u22 22),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1920,Z5834,Z1920,Z1920⟩,Z2836,(R Z4244 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4787 u26 26) u36 36) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1060,(R Z5404 u26 26),Z1060,Z1060⟩,⟨Z2207,Z7200,Z2207,Z2207⟩,(R u128 Z3114 128)⟩,⟨⟨(R u71 Z363 71),(R (R (R (R Z4967 u14 14) u29 29) u36 36) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),(R Z5539 u29 29),(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩,⟨Z2434,(R Z7647 u28 28),Z2434,Z2434⟩,Z3489⟩,⟨⟨Z629,(R (R Z5227 u22 22) u29 29),Z629,Z629⟩,⟨(R u65 Z1694 65),(R (R Z5702 u36 36) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2634,Z3837⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z5319 u26 26),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z1973 u118 118),Z5872,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2869,(R (R (R Z4374 u29 29) u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4847 u36 36) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,(R Z5422 u29 29),Z1129,Z1129⟩,⟨Z2243,(R Z7358 u28 28),Z2243,Z2243⟩,Z3256⟩,⟨⟨(R u65 Z431 65),(R Z5003 u14 14),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1388,(R Z5585 u29 29),Z1388,Z1388⟩,⟨Z2463,(R Z7749 u28 28),Z2463,Z2463⟩,Z3620⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z5255 u22 22) u36 36) u100 100),(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨Z1746,Z5758,Z1746,Z1746⟩,Z2664,Z3884⟩,⟨⟨Z909,(R (R (R Z5353 u26 26) u36 36) u100 100),Z909,Z909⟩,⟨(R u71 Z2018 71),Z6814,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2911,(R (R Z4506 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4680,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1002 84),(R Z5375 u26 26),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u57 Z2089 57),(R Z6996 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z295,(R (R (R (R Z4925 u14 14) u22 22) u36 36) u100 100),Z295,Z295⟩,⟨Z1177,Z5460,Z1177,Z1177⟩,⟨(R Z2292 u100 100),Z7475,(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3351⟩,⟨⟨Z544,(R Z5054 u14 14),Z544,Z544⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5672 u36 36) u100 100),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u121 Z2538 121),Z7809,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3735⟩,⟨⟨Z758,(R Z5283 u22 22),Z758,Z758⟩,⟨Z1871,Z5806,Z1871,Z1871⟩,Z2757,(R (R Z4191 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4772 u22 22) u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1020 84),(R Z5392 u26 26),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z2145,(R Z7080 u74 74),Z2145,Z2145⟩,(R u121 Z3056 121)⟩,⟨⟨(R u71 Z332 71),(R (R Z4944 u14 14) u26 26),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1265 121),(R (R (R Z5523 u29 29) u36 36) u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7574,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3417⟩,⟨⟨Z591,(R (R (R Z5210 u22 22) u36 36) u100 100),Z591,Z591⟩,⟨(R Z1603 u96 96),(R (R Z5689 u36 36) u100 100),(R Z1603 u96 96),(R Z1603 u96 96)⟩,Z2589,Z3801⟩,⟨⟨(R u1 Z823 1),(R Z5300 u22 22),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1924,Z5842,Z1924,Z1924⟩,Z2852,(R (R (R Z4266 u26 26) u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4816 u29 29),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1072,(R Z5408 u26 26),Z1072,Z1072⟩,⟨Z2220,(R Z7252 u28 28),Z2220,Z2220⟩,Z3211⟩,⟨⟨(R u71 Z367 71),(R (R Z4976 u14 14) u29 29),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1341,(R Z5550 u29 29),Z1341,Z1341⟩,⟨Z2441,(R Z7695 u28 28),Z2441,Z2441⟩,Z3500⟩,⟨⟨Z641,(R (R Z5231 u22 22) u29 29),Z641,Z641⟩,⟨(R u65 Z1701 65),(R (R Z5706 u36 36) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2645,Z3860⟩,⟨⟨(R u84 Z894 84),(R Z5323 u26 26),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u7 Z1984 7),(R Z6744 u74 74),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2875,(R Z4420 u29 29)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4864,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5427 u29 29),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2249,Z7419,Z2249,Z2249⟩,(R u128 (R u126 Z3292 126) 128)⟩,⟨⟨(R (R Z466 u14 14) u26 26),(R Z5020 u14 14),(R (R Z466 u14 14) u26 26),(R (R Z466 u14 14) u26 26)⟩,⟨Z1392,(R (R Z5655 u36 36) u100 100),Z1392,Z1392⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7754 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3649⟩,⟨⟨(R u7 Z713 7),(R Z5266 u22 22),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1758,Z5770,Z1758,Z1758⟩,Z2668,(R (R Z4002 u36 36) u100 100)⟩,⟨⟨Z932,(R (R (R Z5357 u26 26) u36 36) u100 100),Z932,Z932⟩,⟨(R u71 Z2023 71),(R Z6844 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u128 Z2921 128),Z4536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4618,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z944 84),(R (R (R Z5362 u26 26) u36 36) u100 100),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z2059,Z6859,Z2059,Z2059⟩,(R u57 Z2940 57)⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z4875,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u7 Z1148 7),(R (R Z5445 u36 36) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2261,Z7443,Z2261,Z2261⟩,(R u128 (R Z3315 u96 96) 128)⟩,⟨⟨Z515,(R Z5028 u14 14),Z515,Z515⟩,⟨(R u84 Z1428 84),(R (R Z5660 u36 36) u100 100),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u128 Z2490 128),(R Z7762 u28 28),(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3689⟩,⟨⟨(R u7 Z723 7),(R Z5271 u22 22),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1764 u100 100),Z5783,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u84 Z2696 84),(R (R Z4060 u14 14) u26 26)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4712,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1008 84),(R Z5380 u26 26),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u121 Z2112 121),Z7032,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z320 71),(R (R Z4932 u14 14) u22 22),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1209 84),Z5481,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7497,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3359⟩,⟨⟨Z550,(R (R Z5198 u22 22) u26 26),Z550,Z550⟩,⟨Z1553,(R (R Z5677 u36 36) u100 100),Z1553,Z1553⟩,⟨(R u121 Z2548 121),Z7838,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3758⟩,⟨⟨Z788,(R Z5288 u22 22),Z788,Z788⟩,⟨Z1902,Z5818,Z1902,Z1902⟩,(R (R Z2769 u118 118) u125 125),(R Z4213 u22 22)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4778 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1046 u22 22),(R Z5397 u26 26),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2164,(R (R Z7135 u28 28) u74 74),Z2164,Z2164⟩,Z3069⟩,⟨⟨(R u7 Z338 7),(R (R Z4949 u14 14) u26 26),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1276 121),(R (R (R Z5528 u29 29) u36 36) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2405,Z7604,Z2405,Z2405⟩,Z3437⟩,⟨⟨Z597,(R Z5216 u22 22),Z597,Z597⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R Z5695 u36 36) u100 100),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,(R Z2610 u122 122),Z3823⟩,⟨⟨(R u65 Z849 65),(R Z5308 u22 22),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5857,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2858,(R Z4290 u26 26)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4839 u36 36) u100 100),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1108,(R Z5413 u26 26),Z1108,Z1108⟩,⟨Z2236,Z7268,Z2236,Z2236⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z387,(R (R (R Z4995 u14 14) u36 36) u100 100),Z387,Z387⟩,⟨Z1370,(R Z5573 u29 29),Z1370,Z1370⟩,⟨Z2450,(R Z7736 u28 28),Z2450,Z2450⟩,Z3524⟩,⟨⟨Z650,(R (R (R Z5248 u22 22) u36 36) u100 100),Z650,Z650⟩,⟨Z1718,Z5744,Z1718,Z1718⟩,Z2656,Z3866⟩,⟨⟨(R u84 Z902 84),(R (R Z5333 u26 26) u29 29),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u7 Z1995 7),Z6762,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2885,(R (R Z4486 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4632,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z958,(R Z5366 u26 26),Z958,Z958⟩,⟨(R Z2077 u100 100),Z6880,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z288,Z4888,Z288,Z288⟩,⟨(R u71 Z1165 71),(R (R Z5449 u36 36) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2275,(R Z7451 u28 28),Z2275,Z2275⟩,Z3321⟩,⟨⟨Z529,(R Z5039 u14 14),Z529,Z529⟩,⟨(R u84 Z1435 84),(R (R Z5665 u36 36) u100 100),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u128 Z2500 128),(R Z7766 u28 28),(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3710⟩,⟨⟨(R u71 Z740 71),(R Z5276 u22 22),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1788 u36 36),Z5791,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u84 Z2707 84),(R Z4092 u14 14)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4739 u14 14) u36 36) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1013 84),(R Z5384 u26 26),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u121 Z2121 121),(R Z7051 u74 74),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z325 71),(R (R Z4936 u14 14) u22 22),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1221 84),Z5492,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2332,(R Z7528 u28 28),Z2332,Z2332⟩,Z3382⟩,⟨⟨Z561,(R (R Z5202 u22 22) u26 26),Z561,Z561⟩,⟨Z1592,(R (R Z5682 u36 36) u100 100),Z1592,Z1592⟩,⟨Z2560,Z7849,Z2560,Z2560⟩,Z3763⟩,⟨⟨(R Z805 u96 96),(R Z5292 u22 22),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1911,Z5827,Z1911,Z1911⟩,Z2827,(R Z4230 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4782 u22 22),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1054,(R Z5401 u26 26),Z1054,Z1054⟩,⟨(R (R (R Z2188 u74 74) u110 110) u122 122),(R Z7192 u28 28),(R (R (R Z2188 u74 74) u110 110) u122 122),(R (R (R Z2188 u74 74) u110 110) u122 122)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z344 7),(R Z4961 u14 14),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1282,(R Z5534 u29 29),Z1282,Z1282⟩,⟨Z2431,Z7627,Z2431,Z2431⟩,Z3446⟩,⟨⟨(R Z625 u29 29),(R (R Z5224 u22 22) u29 29),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u1 Z1672 1),(R (R Z5699 u36 36) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2622,Z3830⟩,⟨⟨Z864,(R (R (R Z5315 u26 26) u36 36) u100 100),Z864,Z864⟩,⟨Z1957,Z5868,Z1957,Z1957⟩,Z2865,Z4327⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4844 u36 36) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R (R Z5419 u29 29) u36 36) u100 100),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2240,Z7289,Z2240,Z2240⟩,(R u128 Z3246 128)⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4999 u14 14) u36 36) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1377,(R Z5581 u29 29),Z1377,Z1377⟩,⟨Z2454,(R Z7743 u28 28),Z2454,Z2454⟩,Z3572⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z5252 u22 22) u36 36) u100 100),(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨(R Z1735 u36 36),Z5751,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2661,Z3881⟩,⟨⟨(R u84 Z906 84),(R (R Z5337 u26 26) u29 29),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u71 Z2012 71),Z6791,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z2900 u54 54) u64 64),(R (R Z4498 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4652,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z999 84),(R Z5372 u26 26),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z2082 u100 100),Z6978,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u121 Z2961 121)⟩,⟨⟨Z292,(R (R (R Z4921 u14 14) u22 22) u26 26),Z292,Z292⟩,⟨(R u71 Z1172 71),(R (R Z5453 u36 36) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2289 u100 100),Z7465,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3335⟩,⟨⟨Z540,(R Z5046 u14 14),Z540,Z540⟩,⟨Z1485,(R (R Z5669 u36 36) u100 100),Z1485,Z1485⟩,⟨(R u57 Z2512 57),Z7792,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3719⟩,⟨⟨(R u71 Z748 71),(R Z5280 u22 22),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1814 u100 100),Z5797,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R Z2741 u54 54) u61 61),(R Z4112 u14 14)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4749 u14 14),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1017 84),(R Z5389 u26 26),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u121 Z2128 121),(R Z7077 u74 74),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z329 71),(R (R Z4941 u14 14) u26 26),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1235,Z5503,Z1235,Z1235⟩,⟨(R (R Z2342 u110 110) u125 125),Z7538,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3412⟩,⟨⟨Z579,(R (R Z5206 u22 22) u26 26),Z579,Z579⟩,⟨(R Z1600 u96 96),(R (R Z5686 u36 36) u100 100),(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R (R Z2582 u54 54) u58 58),Z3780⟩,⟨⟨(R Z810 u96 96),(R Z5296 u22 22),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1921,Z5836,Z1921,Z1921⟩,Z2837,(R Z4246 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4801 u36 36) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1064,(R Z5405 u26 26),Z1064,Z1064⟩,⟨Z2212,Z7211,Z2212,Z2212⟩,(R u128 Z3115 128)⟩,⟨⟨(R u71 Z364 71),(R (R Z4969 u14 14) u29 29),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1338 u74 74) u122 122),(R Z5542 u29 29),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨Z2438,(R Z7650 u28 28),Z2438,Z2438⟩,Z3491⟩,⟨⟨Z631,(R (R Z5228 u22 22) u29 29),Z631,Z631⟩,⟨(R u65 Z1695 65),(R (R Z5703 u36 36) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2635,Z3854⟩,⟨⟨(R (R (R Z890 u20 20) u22 22) u26 26),(R Z5320 u26 26),(R (R (R Z890 u20 20) u22 22) u26 26),(R (R (R Z890 u20 20) u22 22) u26 26)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z6733 u74 74),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z2872,(R (R (R Z4376 u29 29) u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4848 u36 36) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5424 u29 29),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2245,Z7366,Z2245,Z2245⟩,Z3257⟩,⟨⟨(R Z436 u74 74),(R Z5012 u14 14),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1389,(R Z5586 u29 29),Z1389,Z1389⟩,⟨Z2472,(R Z7750 u28 28),Z2472,Z2472⟩,Z3633⟩,⟨⟨Z705,(R (R (R Z5256 u22 22) u36 36) u100 100),Z705,Z705⟩,⟨Z1755,Z5759,Z1755,Z1755⟩,Z2665,Z3885⟩,⟨⟨Z910,(R (R (R Z5354 u26 26) u36 36) u100 100),Z910,Z910⟩,⟨(R u71 Z2019 71),Z6825,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u128 Z2912 128),(R (R Z4508 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4692,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1003 84),(R Z5376 u26 26),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u57 Z2091 57),(R Z6997 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3018⟩,⟨⟨Z296,(R (R Z4926 u14 14) u22 22),Z296,Z296⟩,⟨Z1182,Z5466,Z1182,Z1182⟩,⟨(R Z2293 u100 100),Z7481,(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3352⟩,⟨⟨Z545,(R Z5055 u14 14),Z545,Z545⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5673 u36 36) u100 100),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 Z2541 121),Z7812,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3737⟩,⟨⟨(R u32 Z764 32),(R Z5284 u22 22),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1879,Z5810,Z1879,Z1879⟩,Z2761,(R (R Z4192 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4774 u22 22),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1021 84),(R Z5393 u26 26),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z2151,(R Z7091 u74 74),Z2151,Z2151⟩,(R u121 Z3057 121)⟩,⟨⟨(R u71 Z333 71),(R (R Z4945 u14 14) u26 26),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1268 121),(R (R (R Z5524 u29 29) u36 36) u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2401,(R Z7592 u28 28),Z2401,Z2401⟩,Z3422⟩,⟨⟨(R Z593 u74 74),(R Z5212 u22 22),(R Z593 u74 74),(R Z593 u74 74)⟩,⟨(R Z1604 u96 96),(R (R Z5690 u36 36) u100 100),(R Z1604 u96 96),(R Z1604 u96 96)⟩,Z2596,Z3803⟩,⟨⟨(R u65 Z840 65),(R Z5301 u22 22),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1925,Z5846,Z1925,Z1925⟩,Z2854,(R (R (R Z4268 u26 26) u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4817 u29 29),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1074,(R Z5409 u26 26),Z1074,Z1074⟩,⟨Z2222,(R Z7253 u28 28),Z2222,Z2222⟩,Z3231⟩,⟨⟨(R u71 Z368 71),(R (R Z4978 u14 14) u29 29),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1358,(R Z5554 u29 29),Z1358,Z1358⟩,⟨Z2443,Z7701,Z2443,Z2443⟩,Z3503⟩,⟨⟨Z644,(R (R Z5232 u22 22) u29 29),Z644,Z644⟩,⟨(R u65 Z1703 65),(R (R Z5707 u36 36) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2647,Z3861⟩,⟨⟨Z895,(R (R (R (R Z5328 u26 26) u29 29) u36 36) u100 100),Z895,Z895⟩,⟨(R u7 Z1986 7),(R Z6746 u74 74),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2876,(R (R Z4472 u36 36) u100 100)⟩⟩,⟨⟨⟨Z247,Z4865,Z247,Z247⟩,⟨(R u7 Z1141 7),(R Z5428 u29 29),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2252,(R Z7424 u28 28),Z2252,Z2252⟩,(R u128 (R u126 Z3293 126) 128)⟩,⟨⟨Z493,(R Z5022 u14 14),Z493,Z493⟩,⟨Z1393,(R (R Z5656 u36 36) u100 100),Z1393,Z1393⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7755 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3651⟩,⟨⟨(R u7 Z714 7),(R Z5267 u22 22),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1759 u100 100),Z5772,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2671,Z4010⟩,⟨⟨Z935,(R (R (R Z5358 u26 26) u36 36) u100 100),Z935,Z935⟩,⟨Z2024,(R Z6845 u28 28),Z2024,Z2024⟩,(R u128 Z2922 128),Z4544⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25745 ok25745)
