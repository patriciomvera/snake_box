import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s42610 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359083) (lf 7305658340891777351716) (lf 90117)) (node (lf 1026919682161262724) (lf 1035937872303685660) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5033730115) (lf 100064014467126) (lf 5033730115) (lf 5033730115)) (node (lf 16040911015) (lf 7969759128750899150860) (lf 16040911015) (lf 16040911015))) (node (node (lf 80999653353768227677749252) (lf 9328869416) (lf 8191237165519779430438) (lf 80999653353768227677749252)) (node (lf 95119165653132) (lf 900822184887795752) (lf 95119165653132) (lf 95119165653132)) (node (lf 12101460473106039095364) (lf 9150485886046581620800) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 811059) (lf 6493992585651732906004) (lf 811059) (lf 811059))) (node (node (lf 1946329107) (lf 102263037575179) (lf 7969930289725995352120) (lf 1946329107)) (node (lf 101716973625493) (lf 6863008545114027376684) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728595) (lf 128649974677580) (lf 1728595) (lf 1728595)) (node (lf 3162383) (lf 8191075027137100775446) (lf 3162383) (lf 3162383))) (node (node (lf 2214846487) (lf 128652189614186) (lf 2214846487) (lf 2214846487)) (node (lf 136352328261814) (lf 900818886621462580) (lf 136352328261814) (lf 136352328261814)) (node (lf 1558295504352788506) (lf 6124985642184786214924) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211583) (lf 7453223280784909303834) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1204359) (lf 3506547) (lf 7010591500505180471332) (lf 1204359)) (node (lf 1035927981061849222) (lf 1117010363385823260) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 55530505183301) (lf 1035927978309894198) (lf 55530505183301) (lf 55530505183301)) (node (lf 16711999689) (lf 7969849200743446724620) (lf 16711999689) (lf 16711999689))) (node (node (lf 1187979) (lf 1035922481624170540) (lf 7453367404769078444074) (lf 1187979)) (node (lf 16040468655) (lf 109956800512040) (lf 16040468655) (lf 16040468655)) (node (lf 99740291179273090748661770) (lf 1026926274868363328) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8523800663) (lf 8191102047635353419796) (lf 8523800663) (lf 8523800663))) (node (node (lf 10256777044239291965458) (lf 963880280748900424) (lf 7969930293024530235454) (lf 10256777044239291965458)) (node (lf 101717107957911) (lf 8412616112101741101100) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106488855) (lf 128651317035084) (lf 48934106488855) (lf 48934106488855)) (node (lf 3375389) (lf 7674593214670058078230) (lf 3375389) (lf 3375389))) (node (node (lf 12819095703) (lf 819749693805658140) (lf 12819095703) (lf 12819095703)) (node (lf 104466155389082) (lf 1026919677798547508) (lf 104466155389082) (lf 104466155389082)) (node (lf 1826977) (lf 6493929530858903093260) (lf 1826977) (lf 1826977)) (node (lf 3293511) (lf 8191183115727181119514) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483134469) (lf 94567328481308) (lf 7969885242734605287460) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 864785690750451752) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 47834058006599) (lf 8486403096093294919738) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407411962027) (lf 7231799298206673846292) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 139277) (lf 1035926879402246196) (lf 7969876242132420296752) (lf 139277)) (node (lf 11879702701) (lf 128649974677544) (lf 11879702701) (lf 11879702701)) (node (lf 5436465223) (lf 109957203198024) (lf 5436465223) (lf 5436465223)) (node (lf 16712130745) (lf 7453340371076686266388) (lf 16712130745) (lf 16712130745))) (node (node (lf 729111) (lf 117656804573268) (lf 8191327255104513048646) (lf 729111)) (node (lf 9076653869361651925142) (lf 94566456442924) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 1117021358502264916) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162411) (lf 8781478923887937257494) (lf 3162411) (lf 3162411))) (node (node (lf 11208532131) (lf 1053941275965161500) (lf 11208532131) (lf 11208532131)) (node (lf 106115691405495) (lf 8634103146174271488052) (lf 106115691405495) (lf 106115691405495)) (node (lf 15772459235) (lf 7969687071156861091852) (lf 15772459235) (lf 15772459235)) (node (lf 3375445) (lf 6494001599448057430048) (lf 3375445) (lf 3375445)))) (node (node (node (lf 598021) (lf 136347495137291) (lf 7010591501604692099110) (lf 598021)) (node (lf 1417261) (lf 1026919677798285352) (lf 1417261) (lf 1417261)) (node (lf 7896134315035445444742) (lf 963872583295090746) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 110621361574202983892762670) (lf 8781343814799604269076) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 936845490254913676) (lf 1116992772206690358) (lf 7969849224932702535736) (lf 936845490254913676)) (node (lf 12282388643) (lf 1117019159478976552) (lf 12282388643) (lf 12282388643)) (node (lf 14966972615) (lf 963880279876485192) (lf 14966972615) (lf 14966972615)) (node (lf 3293443) (lf 5903651740395191353366) (lf 3293443) (lf 3293443))) (node (node (lf 85232590957989897410068490) (lf 136347495645195) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362543157) (lf 8633895980591412068404) (lf 4362543157) (lf 4362543157)) (node (lf 5973401673) (lf 1117021358502264922) (lf 5973401673) (lf 5973401673)) (node (lf 3375413) (lf 8781559988681230073878) (lf 3375413) (lf 3375413))) (node (node (lf 55528894308389) (lf 102263037575196) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738356162593) (lf 864791189650931766) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789605) (lf 7010501415318493364236) (lf 15369789605) (lf 15369789605)) (node (lf 3162463) (lf 7305793446681575456800) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 155659) (lf 3506539) (lf 6494019616045590200356) (lf 155659)) (node (lf 56627600613411) (lf 125351037075484) (lf 56627600613411) (lf 56627600613411)) (node (lf 13624713411) (lf 1116992771199762486) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526599) (lf 7674638245168773726220) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 774698310208405636) (lf 128652189450280) (lf 7674755353052736733222) (lf 774698310208405636)) (node (lf 3288719399) (lf 1116994970222805032) (lf 3288719399) (lf 3288719399)) (node (lf 119311039013063) (lf 963875879145603136) (lf 119311039013063) (lf 119311039013063)) (node (lf 2023635) (lf 7305649324896429572116) (lf 2023635) (lf 2023635))) (node (node (lf 46732801187861) (lf 105558753935371) (lf 7305793463174249873470) (lf 46732801187861)) (node (lf 99517749035156) (lf 819749698637578284) (lf 99517749035156) (lf 99517749035156)) (node (lf 6107619411) (lf 1035945568885194828) (lf 6107619411) (lf 6107619411)) (node (lf 3293455) (lf 6789140491931134230550) (lf 3293455) (lf 3293455))) (node (node (lf 4228112411) (lf 98959536488476) (lf 4228112411) (lf 4228112411)) (node (lf 34638576050203) (lf 8412616116499787612212) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451407) (lf 7010429357724455305228) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326271) (lf 7969741122048971030554) (lf 3326271) (lf 3326271)))) (node (node (node (lf 1335435) (lf 3424633) (lf 7969822192339821985828) (lf 1335435)) (node (lf 31338833174565) (lf 1035953265466703900) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681079912863791333380) (lf 7379562422871689527354) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2040009) (lf 7969885229540465754124) (lf 2040009) (lf 2040009))) (node (node (lf 1695889) (lf 94567329153068) (lf 7969903260431649685546) (lf 1695889)) (node (lf 12819226791) (lf 1035937872303685672) (lf 12819226791) (lf 12819226791)) (node (lf 128656686538890) (lf 8486529200181396406336) (lf 128656686538890) (lf 128656686538890)) (node (lf 7986667575) (lf 6789194534027151147028) (lf 7986667575) (lf 7986667575))) (node (node (lf 963857191810515078) (lf 1053952273296474184) (lf 7969885260326791331908) (lf 963857191810515078)) (node (lf 101717107859607) (lf 1116987273641558060) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151174) (lf 1035945568885194836) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3522845) (lf 7010528442413815775254) (lf 3522845) (lf 3522845))) (node (node (lf 1318945) (lf 1035922479140667420) (lf 1318945) (lf 1318945)) (node (lf 35738356244535) (lf 98964502904884) (lf 35738356244535) (lf 35738356244535)) (node (lf 1777873) (lf 7969669056758351577100) (lf 1777873) (lf 1777873)) (node (lf 3195211) (lf 7969885237237047148570) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10000375941) (lf 102263909990428) (lf 6494019617145101828134) (lf 10000375941)) (node (lf 102816082665643) (lf 1026915279751708712) (lf 102816082665643) (lf 102816082665643)) (node (lf 56630687883331) (lf 102260621803578) (lf 56630687883331) (lf 56630687883331)) (node (lf 130857656139946) (lf 7969669061156398088212) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 270353) (lf 98964502642699) (lf 7969885249331675054128) (lf 270353)) (node (lf 11879686289) (lf 1026938369496236072) (lf 11879686289) (lf 11879686289)) (node (lf 6375989323) (lf 109959619117128) (lf 6375989323) (lf 6375989323)) (node (lf 8523735103) (lf 7674728321559367811092) (lf 8523735103) (lf 8523735103))) (node (node (lf 729109) (lf 136347495596043) (lf 8191327257303536304202) (lf 729109)) (node (lf 1515577) (lf 9150620983040286703660) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 1117010363385856086) (lf 135804116066455) (lf 135804116066455)) (node (lf 3309867) (lf 8191210135125922136086) (lf 3309867) (lf 3309867))) (node (node (lf 11476983971) (lf 864791188308672540) (lf 11476983971) (lf 11476983971)) (node (lf 106115691372703) (lf 1035926878798266420) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504007363) (lf 6272613637970259607564) (lf 15504007363) (lf 15504007363)) (node (lf 3490133) (lf 7453250305681208459296) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1138699) (lf 9329164316) (lf 7674674288259443916838) (lf 1138699)) (node (lf 26941055082509) (lf 98964502642728) (lf 26941055082509) (lf 26941055082509)) (node (lf 8486466157489704943750) (lf 1026922978078392378) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911055) (lf 6493974571253223391252) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812127763) (lf 100064887291958) (lf 7674728341350577111096) (lf 1812127763)) (node (lf 6863008549520194945170) (lf 136347898544168) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 44535523156041) (lf 109959619231816) (lf 44535523156041) (lf 44535523156041)) (node (lf 3547567) (lf 7010456384819777716246) (lf 3547567) (lf 3547567))) (node (node (lf 102264984453258) (lf 1117018060974129252) (lf 102264984453258) (lf 102264984453258)) (node (lf 8120639541) (lf 9150422829054728552500) (lf 8120639541) (lf 8120639541)) (node (lf 8120901717) (lf 1035953267077333092) (lf 8120901717) (lf 8120901717)) (node (lf 3506485) (lf 6272613645666841002010) (lf 3506485) (lf 3506485))) (node (node (lf 88253503491431971867082756) (lf 963875879145439260) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11806208975238511067168) (lf 9150449851752004452406) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 61029808365607) (lf 8191093036038052151308) (lf 61029808365607) (lf 61029808365607)) (node (lf 3514795) (lf 7674737335355692335136) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548883) (lf 3260783) (lf 7969759141945038684196) (lf 548883)) (node (lf 10847144907794660253730) (lf 117653516222492) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 14161600707) (lf 9150548930943806783542) (lf 14161600707) (lf 14161600707)) (node (lf 135805726941351) (lf 7305739392490930634764) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 94567463469188) (lf 9060728872) (lf 8191327237512327004198) (lf 94567463469188)) (node (lf 4228243499) (lf 105558753935400) (lf 4228243499) (lf 4228243499)) (node (lf 14027399365) (lf 1053947873035190336) (lf 14027399365) (lf 14027399365)) (node (lf 1728691) (lf 8191093040436098662420) (lf 1728691) (lf 1728691))) (node (node (lf 98966046916740) (lf 1116998269764829248) (lf 8781532989073698357310) (lf 98966046916740)) (node (lf 34638441930775) (lf 837764097147093036) (lf 34638441930775) (lf 34638441930775)) (node (lf 48933972254741) (lf 136347495645260) (lf 48933972254741) (lf 48933972254741)) (node (lf 3277079) (lf 7969732112650693017622) (lf 3277079) (lf 3277079))) (node (node (lf 6375858207) (lf 5100601372) (lf 6375858207) (lf 6375858207)) (node (lf 1414164371814563866) (lf 900818889976905780) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 12913288357382577569822) (lf 7674512144379207122956) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3178821) (lf 7010528444612839030810) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597603) (lf 3187075) (lf 7674701308757696561188) (lf 1597603)) (node (lf 3825541159) (lf 1053968763756265500) (lf 3825541159) (lf 3825541159)) (node (lf 109964384813188) (lf 8486367067296275890234) (lf 109964384813188) (lf 109964384813188)) (node (lf 61030076604459) (lf 5682272796012252938260) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302663) (lf 900818890580885556) (lf 7231952435987167510576) (lf 1302663)) (node (lf 26941189365801) (lf 5637767208) (lf 26941189365801) (lf 26941189365801)) (node (lf 44535388921869) (lf 8634112159970596012096) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577781975) (lf 7010591491709087449108) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214780949) (lf 109960491941960) (lf 8191291225207982391364) (lf 2214780949)) (node (lf 105015642841239) (lf 1035922479140995116) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311441748119) (lf 8456454228) (lf 119311441748119) (lf 119311441748119)) (node (lf 3211559) (lf 7969786155846221561878) (lf 3211559) (lf 3211559))) (node (node (lf 12953329823) (lf 819754091852234780) (lf 12953329823) (lf 12953329823)) (node (lf 69823350956063) (lf 9150548929844295155764) (lf 69823350956063) (lf 69823350956063)) (node (lf 122060287901856) (lf 6272586616372495335436) (lf 122060287901856) (lf 122060287901856)) (node (lf 3440973) (lf 8781559990880253329434) (lf 3440973) (lf 3440973)))) (node (node (node (lf 13221666949) (lf 9328754716) (lf 7453250308979743342630) (lf 13221666949)) (node (lf 129205167038635) (lf 94566456066088) (lf 129205167038635) (lf 129205167038635)) (node (lf 12027736550504854519879) (lf 963872580610719802) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1957999) (lf 6789095454835348815892) (lf 1957999) (lf 1957999))) (node (node (lf 5436088337) (lf 100064618512438) (lf 8191264192615101841456) (lf 5436088337)) (node (lf 3691421747) (lf 125351037190184) (lf 3691421747) (lf 3691421747)) (node (lf 7449862223) (lf 1035937872303784008) (lf 7449862223) (lf 7449862223)) (node (lf 1040505) (lf 7674737328758622568468) (lf 1040505) (lf 1040505))) (node (node (lf 729145) (lf 117657073041494) (lf 729145) (lf 729145)) (node (lf 66524279136309) (lf 1116987274044571692) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076770979996205891734) (lf 9150621006130030886998) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3457325) (lf 7674728322658879438870) (lf 3457325) (lf 3457325))) (node (node (lf 15235113123) (lf 1026920777309929500) (lf 15235113123) (lf 15235113123)) (node (lf 864796144299327662) (lf 7379535399074901999670) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 8634112179769926238370) (lf 7305631306099873546252) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3424599) (lf 7231952427191074488352) (lf 3424599) (lf 3424599)))) (node (node (node (lf 614411) (lf 100059182333963) (lf 7231979452087373643814) (lf 614411)) (node (lf 1351106279510409228) (lf 100060658843688) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 4899528773) (lf 1116994970625966138) (lf 4899528773) (lf 4899528773)) (node (lf 1958065) (lf 7305631310497920057364) (lf 1958065) (lf 1958065))) (node (node (lf 14161191059) (lf 102263910203450) (lf 7453376419664914595896) (lf 14161191059)) (node (lf 1387139475112869924) (lf 810742496564248620) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1513254010252492816) (lf 1026930674659786824) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3227913) (lf 6493974572352735019030) (lf 3227913) (lf 3227913))) (node (node (lf 15944730714125) (lf 125352782102539) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120639529) (lf 864790090139303988) (lf 8120639529) (lf 8120639529)) (node (lf 136903762043081) (lf 9150639029324633423974) (lf 136903762043081) (lf 136903762043081)) (node (lf 3424567) (lf 7231844337501482516506) (lf 3424567) (lf 3424567))) (node (node (lf 125906229436579) (lf 1053947873035026460) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115288670369) (lf 7896107283534492270646) (lf 106115288670369) (lf 106115288670369)) (node (lf 13208400242012121219142) (lf 7231871351402665394188) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3457381) (lf 7969903254934091546656) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 7231916400593078714404) (lf 1138821)) (node (lf 127005875298467) (lf 136347495596060) (lf 127005875298467) (lf 127005875298467)) (node (lf 8338874188302428700867) (lf 100064014581814) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892581) (lf 8191183108030599725068) (lf 1892581) (lf 1892581))) (node (node (lf 385055) (lf 837764098019508268) (lf 7453313361573549899818) (lf 385055)) (node (lf 7449600047) (lf 1035933474257109032) (lf 7449600047) (lf 7449600047)) (node (lf 1663051) (lf 8486466149786613104704) (lf 1663051) (lf 1663051)) (node (lf 8121147495) (lf 7231871355800711905300) (lf 8121147495) (lf 8121147495))) (node (node (lf 3691175955) (lf 105562445430848) (lf 8191246185913173721150) (lf 3691175955)) (node (lf 93696104730989123407855638) (lf 864785694911365164) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1531272257522401300) (lf 125352782102604) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3244315) (lf 6789149499130388987926) (lf 3244315) (lf 3244315))) (node (node (lf 14966595743) (lf 128649974317084) (lf 14966595743) (lf 14966595743)) (node (lf 105015911211163) (lf 1116991671688069172) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967038111) (lf 5682272791614206427148) (lf 14967038111) (lf 14967038111)) (node (lf 3162439) (lf 7969786158045244817434) (lf 3162439) (lf 3162439)))) (node (node (node (lf 172037) (lf 3383707) (lf 7969876235535350530084) (lf 172037)) (node (lf 3825606697) (lf 128651317035036) (lf 3825606697) (lf 3825606697)) (node (lf 125357748953220) (lf 900822185693216826) (lf 125357748953220) (lf 125357748953220)) (node (lf 1630363545428901930) (lf 6272568606372032331796) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1695903) (lf 963869285632622644) (lf 7453340386469849055280) (lf 1695903)) (node (lf 11215841098488869093392) (lf 117653516222504) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1495237412451287052) (lf 1053947874377547840) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2039929) (lf 7674674278363839266836) (lf 2039929) (lf 2039929))) (node (node (lf 270359) (lf 136348502523980) (lf 8781560015069509140550) (lf 270359)) (node (lf 135802505322647) (lf 9150548925446248644652) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311441649815) (lf 125352782102612) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326247) (lf 7305739397988488773654) (lf 3326247) (lf 3326247))) (node (node (lf 2617548835) (lf 963869282075574300) (lf 2617548835) (lf 2617548835)) (node (lf 96111964126363120197550110) (lf 1053941275965472820) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7181492323) (lf 7231817308207136849932) (lf 7181492323) (lf 7181492323)) (node (lf 3211601) (lf 7010501426313609642016) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1368199) (lf 6040027147) (lf 6789194543922755797030) (lf 1368199)) (node (lf 8633859947400709554314) (lf 98961147199528) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 127008023060679) (lf 102263037788218) (lf 127008023060679) (lf 127008023060679)) (node (lf 69826438291503) (lf 7453178241490100633620) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14026940557) (lf 100064886997046) (lf 7231979461982978293816) (lf 14026940557)) (node (lf 12550840499) (lf 1035953265466703912) (lf 12550840499) (lf 12550840499)) (node (lf 16040730831) (lf 8412679177889687191624) (lf 16040730831) (lf 16040730831)) (node (lf 3187075) (lf 8191264177221939052564) (lf 3187075) (lf 3187075))) (node (node (lf 50031738724379) (lf 117656804900950) (lf 50031738724379) (lf 50031738724379)) (node (lf 3825655849) (lf 819754093865517108) (lf 3825655849) (lf 3825655849)) (node (lf 48934106603593) (lf 1117018059967332442) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211569) (lf 7969885235038023893014) (lf 3211569) (lf 3211569))) (node (node (lf 55528357404707) (lf 100064014286876) (lf 55528357404707) (lf 55528357404707)) (node (lf 860289795624386718) (lf 8486340043499488362550) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1603336999258325028) (lf 6125057699778824273932) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3440987) (lf 7969822190140798730272) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1663115) (lf 109960491499560) (lf 8781505954281794551846) (lf 1663115)) (node (lf 97318390243469) (lf 1053942375476805672) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933703852101) (lf 900825484630753344) (lf 48933703852101) (lf 48933703852101)) (node (lf 974947) (lf 8191075026037589147668) (lf 974947) (lf 974947))) (node (node (lf 12013756563) (lf 1035930178205564986) (lf 7674755362948341383224) (lf 12013756563)) (node (lf 1387139475112755220) (lf 8486313016404165951532) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1712329) (lf 1053952272424058952) (lf 1712329) (lf 1712329)) (node (lf 3195149) (lf 7305631311597431685142) (lf 3195149) (lf 3195149))) (node (node (lf 1279038238836817932) (lf 126452897923174) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 136902151184565) (lf 8486367063997741006900) (lf 136902151184565) (lf 136902151184565)) (node (lf 52232909840411) (lf 5534689831825006821388) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440955) (lf 7969714100451206758426) (lf 3440955) (lf 3440955))) (node (node (lf 125906229436549) (lf 109956800512028) (lf 125906229436549) (lf 125906229436549)) (node (lf 869299194036617376) (lf 9150485880549023481910) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15504007367) (lf 6494019602851450667020) (lf 15504007367) (lf 15504007367)) (node (lf 3408231) (lf 6494001601647080685604) (lf 3408231) (lf 3408231)))))) (node (node (node (node (node (lf 155653) (lf 3391851) (lf 7453232293481722200100) (lf 155653)) (node (lf 8412526040113556504708) (lf 1053952271081603100) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5033746499) (lf 963870381587464246) (lf 5033746499) (lf 5033746499)) (node (lf 16577781959) (lf 7010555458514021908492) (lf 16577781959) (lf 16577781959))) (node (node (lf 81000833945388945089052676) (lf 125353386082344) (lf 7453376409769309945894) (lf 81000833945388945089052676)) (node (lf 96768634421388) (lf 102260219002920) (lf 96768634421388) (lf 96768634421388)) (node (lf 114912455614661) (lf 900825487046672448) (lf 114912455614661) (lf 114912455614661)) (node (lf 679987) (lf 6789140490831622602772) (lf 679987) (lf 679987))) (node (node (lf 3557007381) (lf 102263910547514) (lf 8781587028970692018232) (lf 3557007381)) (node (lf 101167217918116) (lf 7379517379178834346028) (lf 101167217918116) (lf 101167217918116)) (node (lf 5839167571) (lf 136347495596108) (lf 5839167571) (lf 5839167571)) (node (lf 3211535) (lf 6125057705276382412822) (lf 3211535) (lf 3211535))) (node (node (lf 4228128799) (lf 136348502573176) (lf 4228128799) (lf 4228128799)) (node (lf 136352328261812) (lf 900818887158333492) (lf 136352328261812) (lf 136352328261812)) (node (lf 1826911) (lf 6272559594774731063308) (lf 1826911) (lf 1826911)) (node (lf 3244351) (lf 6272640667264605274138) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1335431) (lf 3252619) (lf 7231952429390097743908) (lf 1335431)) (node (lf 1035927981531652230) (lf 125351037190172) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 55531042054213) (lf 9150639002936354357302) (lf 55531042054213) (lf 55531042054213)) (node (lf 2040037) (lf 7305793435686459179020) (lf 2040037) (lf 2040037))) (node (node (lf 1187975) (lf 1053936880133685292) (lf 7969876238833885413418) (lf 1187975)) (node (lf 11745452199) (lf 963880277192015912) (lf 11745452199) (lf 11745452199)) (node (lf 99740291233317385855918090) (lf 1053947873035239488) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8523800631) (lf 6494019607249497178132) (lf 8523800631) (lf 8523800631))) (node (node (lf 118209782145171) (lf 109960491647048) (lf 8191327250706466537534) (lf 118209782145171)) (node (lf 105015777091751) (lf 8486403088396713525292) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232641470535) (lf 136347898544204) (lf 52232641470535) (lf 52232641470535)) (node (lf 3440925) (lf 7969741119849947774998) (lf 3440925) (lf 3440925))) (node (node (lf 14966579351) (lf 94563100622876) (lf 14966579351) (lf 14966579351)) (node (lf 102816283967642) (lf 1035926877187506228) (lf 102816283967642) (lf 102816283967642)) (node (lf 14967054545) (lf 7231799293808627335180) (lf 14967054545) (lf 14967054545)) (node (lf 3342663) (lf 7453340374375221149722) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630618117) (lf 98959536390155) (lf 8191246171619522560036) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 900814488306286632) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 56630151028807) (lf 9150485882748046737466) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407411765419) (lf 7305586274501646270484) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 2214731789) (lf 1116991672695062580) (lf 8191237171017337569328) (lf 2214731789)) (node (lf 12953460911) (lf 136347495596072) (lf 12953460911) (lf 12953460911)) (node (lf 6376005711) (lf 1026930672914759752) (lf 6376005711) (lf 6376005711)) (node (lf 16711884985) (lf 7969849205141493235732) (lf 16711884985) (lf 16711884985))) (node (node (lf 270357) (lf 126452897726548) (lf 8781623065464292442182) (lf 270357)) (node (lf 9076626847213796245654) (lf 8634103141776224976940) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653068487) (lf 128651317035092) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195179) (lf 7305766419586253045782) (lf 3195179) (lf 3195179))) (node (node (lf 11476967587) (lf 1116991671687872540) (lf 11476967587) (lf 11476967587)) (node (lf 106115691405487) (lf 9150611980239078457396) (lf 106115691405487) (lf 106115691405487)) (node (lf 15369789635) (lf 8781343810401557757964) (lf 15369789635) (lf 15369789635)) (node (lf 3391829) (lf 6789149504627947126816) (lf 3391829) (lf 3391829)))) (node (node (node (lf 335889) (lf 136348770959388) (lf 7231952430489609371686) (lf 335889)) (node (lf 26941055131685) (lf 1035926877187244072) (lf 26941055131685) (lf 26941055131685)) (node (lf 8486430125394151096454) (lf 1116994970223067194) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943847) (lf 6051252713483388846100) (lf 16040943847) (lf 16040943847))) (node (node (lf 1204243) (lf 1116992771199516683) (lf 8781505964177399201848) (lf 1204243)) (node (lf 12282388627) (lf 126452293746728) (lf 12282388627) (lf 12282388627)) (node (lf 16040714439) (lf 1026930672914874440) (lf 16040714439) (lf 16040714439)) (node (lf 3318163) (lf 6051225692985136201750) (lf 3318163) (lf 3318163))) (node (node (lf 102815008776339) (lf 136348770959450) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524816023605) (lf 9150404814656219037748) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120901719) (lf 128651317035098) (lf 8120901719) (lf 8120901719)) (node (lf 3391797) (lf 7969930271034297679894) (lf 3391797) (lf 3391797))) (node (node (lf 55528894341157) (lf 900825483422728220) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592305) (lf 7896071254737473241142) (lf 4362592305) (lf 4362592305)) (node (lf 15369543845) (lf 7231862344203410636812) (lf 15369543845) (lf 15369543845)) (node (lf 3277151) (lf 7674728328156437577760) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 286731) (lf 3539307) (lf 7010528450110397169700) (lf 286731)) (node (lf 30239724216359) (lf 128649974611996) (lf 30239724216359) (lf 30239724216359)) (node (lf 14161584323) (lf 100064014532662) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526567) (lf 7969786150348663422988) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 79174300680324) (lf 136348502523944) (lf 7969903258232626429990) (lf 79174300680324)) (node (lf 4228259887) (lf 102263037575208) (lf 4228259887) (lf 4228259887)) (node (lf 14027399367) (lf 105559156752448) (lf 14027399367) (lf 14027399367)) (node (lf 2023603) (lf 7453223277486374420500) (lf 2023603) (lf 2023603))) (node (node (lf 98966046916740) (lf 105559156588555) (lf 7453367415764194721854) (lf 98966046916740)) (node (lf 101167217803412) (lf 7379535393577343860780) (lf 101167217803412) (lf 101167217803412)) (node (lf 14430134467) (lf 1117010363385823308) (lf 14430134467) (lf 14430134467)) (node (lf 3326223) (lf 7010501420816051503126) (lf 3326223) (lf 3326223))) (node (node (lf 6375596059) (lf 100059182333980) (lf 6375596059) (lf 6375596059)) (node (lf 32439015923739) (lf 8486403092794760036404) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825364451359) (lf 7231790286609372577804) (lf 69825364451359) (lf 69825364451359)) (node (lf 3350935) (lf 8191102050933888303130) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 3449251) (lf 7231979450987862016036) (lf 1597579)) (node (lf 2751782949) (lf 1053967664244621340) (lf 2751782949) (lf 2751782949)) (node (lf 125907571876035) (lf 864793388674187322) (lf 125907571876035) (lf 125907571876035)) (node (lf 136354878750920) (lf 7674755338759085572108) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 1302667) (lf 819754097288069172) (lf 8191264189316566958122) (lf 1302667)) (node (lf 16040452263) (lf 1053952271081603112) (lf 16040452263) (lf 16040452263)) (node (lf 128656485138570) (lf 8634103152771341254720) (lf 128656485138570) (lf 128656485138570)) (node (lf 16712130791) (lf 7453277320681902964756) (lf 16712130791) (lf 16712130791))) (node (node (lf 963870385950048390) (lf 1117002667811340360) (lf 8191246189211708604484) (lf 963870385950048390)) (node (lf 135802102669479) (lf 94566456328236) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151126) (lf 1117010363385823316) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227941) (lf 7453250300183650320406) (lf 3227941) (lf 3227941))) (node (node (lf 2214846493) (lf 1053936877918584860) (lf 2214846493) (lf 2214846493)) (node (lf 69823350956091) (lf 963869282344288308) (lf 69823350956091) (lf 69823350956091)) (node (lf 1777825) (lf 8191029985643268849676) (lf 1777825) (lf 1777825)) (node (lf 3244363) (lf 7674755346455666966554) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11074117765) (lf 109960223064092) (lf 6789167522324991524902) (lf 11074117765)) (node (lf 129204361732267) (lf 1035922479140667432) (lf 129204361732267) (lf 129204361732267)) (node (lf 12027664488512367419458) (lf 1035930175722324026) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 130857655943338) (lf 6051225691885624573972) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 401425) (lf 837769595577647158) (lf 8781541988576371720240) (lf 401425)) (node (lf 12953460881) (lf 1035945568885194792) (lf 12953460881) (lf 12953460881)) (node (lf 7449731147) (lf 963880277192114248) (lf 7449731147) (lf 7449731147)) (node (lf 8523604031) (lf 7969876226739257507860) (lf 8523604031) (lf 8523604031))) (node (node (lf 466977) (lf 136348770959444) (lf 8781623067663315697738) (lf 466977)) (node (lf 35737953558581) (lf 1035922480751755308) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061571270) (lf 117656200626262) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326251) (lf 8781505945485701529622) (lf 3326251) (lf 3326251))) (node (node (lf 12013854883) (lf 900819985864507420) (lf 12013854883) (lf 12013854883)) (node (lf 105015911309487) (lf 9150639001836842729524) (lf 105015911309487) (lf 105015911309487)) (node (lf 15504007331) (lf 6789122472035066576908) (lf 15504007331) (lf 15504007331)) (node (lf 3539285) (lf 7453277327278972731424) (lf 3539285) (lf 3539285)))) (node (node (node (lf 106507) (lf 98965106622504) (lf 7969822193439333613606) (lf 106507)) (node (lf 11068262641749675245580) (lf 837769590141796392) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1646665) (lf 9150620990736868098106) (lf 1646665) (lf 1646665)) (node (lf 16040911023) (lf 6789122476433113088020) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659219) (lf 900822189384204346) (lf 7969876246530466807864) (lf 10134659219)) (node (lf 1482805) (lf 6715425585324827770924) (lf 1482805) (lf 1482805)) (node (lf 12396576851988690042896) (lf 8486529204579442917448) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3383707) (lf 7453178242589612261398) (lf 3383707) (lf 3383707))) (node (node (lf 837756402512576650) (lf 1117018059967332363) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4362543145) (lf 837768495193604148) (lf 4362543145) (lf 4362543145)) (node (lf 8120901705) (lf 9150639028225121796196) (lf 8120901705) (lf 8120901705)) (node (lf 3522869) (lf 6493974574551758274586) (lf 3522869) (lf 3522869))) (node (node (lf 88255274378863047984037892) (lf 105559156588572) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115691389105) (lf 864791192469504054) (lf 106115691389105) (lf 106115691389105)) (node (lf 56631493189671) (lf 8781388846397831544844) (lf 56631493189671) (lf 56631493189671)) (node (lf 3375461) (lf 7969885240535582031904) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548899) (lf 3285391) (lf 8781415881189735350308) (lf 548899)) (node (lf 10847144912193109426215) (lf 6040485916) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 15235342531) (lf 963870384271835190) (lf 15235342531) (lf 15235342531)) (node (lf 131407143297191) (lf 7453313345080875483148) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 253969) (lf 8456044555) (lf 7453277332776530870314) (lf 253969)) (node (lf 7449468971) (lf 963875879145439272) (lf 7449468971) (lf 7449468971)) (node (lf 14564270277) (lf 1116998268757901376) (lf 14564270277) (lf 14564270277)) (node (lf 135255098540210) (lf 8781388850795878055956) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 98966046916740) (lf 1116998270033264704) (lf 7453376422963449479230) (lf 98966046916740)) (node (lf 31339772698647) (lf 864785691555921964) (lf 31339772698647) (lf 31339772698647)) (node (lf 1531272257522516036) (lf 8456454220) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3293463) (lf 8191093041535610290198) (lf 3293463) (lf 3293463))) (node (node (lf 10805829787) (lf 5637472284) (lf 10805829787) (lf 10805829787)) (node (lf 1414162721943142426) (lf 98961684267060) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12913288357382309134366) (lf 7969660049559096819724) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3195205) (lf 7453250302382673575962) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7969849213937586257956) (lf 7158066364012550996100)) (node (lf 31339370061861) (lf 1117019159478976540) (lf 31339370061861) (lf 31339370061861)) (node (lf 1026930679425286276) (lf 9150449853951027707962) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 58830516477995) (lf 5903633724897170210836) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1433735) (lf 98961684070411) (lf 7305739412282139934768) (lf 1433735)) (node (lf 35737416605737) (lf 125351037075496) (lf 35737416605737) (lf 35737416605737)) (node (lf 42336231399437) (lf 9150620994035402981440) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781943) (lf 7231952420594004721684) (lf 16577781943) (lf 16577781943))) (node (node (lf 188437) (lf 117653516156939) (lf 7674755370644922777670) (lf 188437)) (node (lf 100617327796375) (lf 1053936877918912556) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610110881991) (lf 1035953265466703956) (lf 122610110881991) (lf 122610110881991)) (node (lf 3227943) (lf 8781442895090918227990) (lf 3227943) (lf 3227943))) (node (node (lf 12953329809) (lf 864790088797028380) (lf 12953329809) (lf 12953329809)) (node (lf 34638576148527) (lf 963869284760207412) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859683) (lf 6493947545257412608012) (lf 1859683) (lf 1859683)) (node (lf 3457357) (lf 6125057710773940551712) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221798021) (lf 5637373963) (lf 7674611237864660615206) (lf 13221798021)) (node (lf 129205167055019) (lf 819754091852234792) (lf 129205167055019) (lf 129205167055019)) (node (lf 12027736550504854511682) (lf 102260621869114) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 69826438324327) (lf 7010456383720266088468) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5436219409) (lf 100061195714571) (lf 7969930285327948841008) (lf 5436219409)) (node (lf 3959857203) (lf 128649974726696) (lf 3959857203) (lf 3959857203)) (node (lf 14027448523) (lf 1053952271081701448) (lf 14027448523) (lf 14027448523)) (node (lf 1040449) (lf 7969885233938512265236) (lf 1040449) (lf 1040449))) (node (node (lf 1269787) (lf 1035945571099918422) (lf 1269787) (lf 1269787)) (node (lf 35737953558569) (lf 7084369478396991160372) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076798002144061472918) (lf 1035945570495938646) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3506477) (lf 7969876227838769135638) (lf 3506477) (lf 3506477))) (node (node (lf 8338730055520019054755) (lf 1035927976698888220) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 864796144299327646) (lf 837769591886659638) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1876069) (lf 7453205258689818394636) (lf 1876069) (lf 1876069)) (node (lf 3490135) (lf 7305739403486046912544) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1155211) (lf 100064886702120) (lf 7453340380972290916390) (lf 1155211)) (node (lf 97318390292645) (lf 100061195714600) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933703852103) (lf 900825483691229248) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040730801) (lf 7453205263087864905748) (lf 16040730801) (lf 16040730801))) (node (node (lf 10403111059) (lf 963872584167505978) (lf 7674737348549831868472) (lf 10403111059)) (node (lf 1387139475112869908) (lf 7896017206044386557996) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14027448521) (lf 9150620998433449492552) (lf 14027448521) (lf 14027448521)) (node (lf 3293449) (lf 6789122477532624715798) (lf 3293449) (lf 3293449))) (node (node (lf 18143888187405) (lf 125353654730852) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115288719541) (lf 7896071253637961613364) (lf 106115288719541) (lf 106115288719541)) (node (lf 16711885001) (lf 1053968765098475622) (lf 16711885001) (lf 16711885001)) (node (lf 3522871) (lf 7305631313796454940698) (lf 3522871) (lf 3522871))) (node (node (lf 99517413499013) (lf 1116998268757737500) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115624272048) (lf 900819987072614454) (lf 106115624272048) (lf 106115624272048)) (node (lf 13208400242012121219110) (lf 7453232280287582666764) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3506533) (lf 8191264183819008819232) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 7305703376888051138596) (lf 1204357)) (node (lf 127005875364007) (lf 8456405020) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613893) (lf 9150611981338590085174) (lf 1613893) (lf 1613893)) (node (lf 16711999717) (lf 8781478918390379118604) (lf 16711999717) (lf 16711999717))) (node (node (lf 647199) (lf 900814492802809900) (lf 7674674290458467172394) (lf 647199)) (node (lf 11879702699) (lf 1116998268757737512) (lf 11879702699) (lf 11879702699)) (node (lf 58829979623499) (lf 8634040102376557953088) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121147479) (lf 7453232284685629177876) (lf 8121147479) (lf 8121147479))) (node (node (lf 3691241495) (lf 109960491532360) (lf 7674755366246876266558) (lf 3691241495)) (node (lf 93696104703966975552176150) (lf 900814489111822380) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1761367) (lf 1117019159478976588) (lf 1761367) (lf 1761367)) (node (lf 3277083) (lf 7231871356900223533078) (lf 3277083) (lf 3277083))) (node (node (lf 10671579287) (lf 136347495235612) (lf 10671579287) (lf 10671579287)) (node (lf 102816351084699) (lf 98964502839348) (lf 102816351084699) (lf 102816351084699)) (node (lf 122609909481630) (lf 6051207673089068548108) (lf 122609909481630) (lf 122609909481630)) (node (lf 3211591) (lf 7231952423892539605018) (lf 3211591) (lf 3211591)))) (node (node (node (lf 303109) (lf 3473791) (lf 8191237164420267802660) (lf 303109)) (node (lf 10920724719606218145828) (lf 136347898544156) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1630279) (lf 7896107285733515526202) (lf 1630279) (lf 1630279)) (node (lf 1630361895557480490) (lf 6493929535256949604372) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1695919) (lf 98962086723595) (lf 7969849220534656024624) (lf 1695919)) (node (lf 11215908654132681342992) (lf 6040485928) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1495239061920055308) (lf 1116998269160849472) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 8121147481) (lf 7969822183543728963604) (lf 8121147481) (lf 8121147481))) (node (node (lf 3825475607) (lf 136347495530507) (lf 7969930297422576746566) (lf 3825475607)) (node (lf 135801968320663) (lf 963864886713696300) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415255) (lf 1053968763756265556) (lf 135804250415255) (lf 135804250415255)) (node (lf 3408169) (lf 7453313350578433622038) (lf 3408169) (lf 3408169))) (node (node (lf 2885984291) (lf 98962086723612) (lf 2885984291) (lf 2885984291)) (node (lf 96114251527134608856825886) (lf 1116991671688183860) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 6913024067) (lf 7305604284502109274124) (lf 6913024067) (lf 6913024067)) (node (lf 3244369) (lf 7453223284083444187168) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1630343) (lf 9328869404) (lf 7305703377987562766374) (lf 1630343)) (node (lf 8633913991695816810634) (lf 98961684070440) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 118211393151171) (lf 963872580879171642) (lf 118211393151171) (lf 118211393151171)) (node (lf 13503516619794991923246) (lf 7674539170375017906196) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 11879587985) (lf 1026920779927552054) (lf 7305766438277950718008) (lf 11879587985)) (node (lf 12148170915) (lf 1053967664244621352) (lf 12148170915) (lf 12148170915)) (node (lf 13893198023) (lf 8486466154184659615816) (lf 13893198023) (lf 13893198023)) (node (lf 3195139) (lf 8781559987581718446100) (lf 3195139) (lf 3195139))) (node (node (lf 50031738740763) (lf 117656200593419) (lf 50031738740763) (lf 50031738740763)) (node (lf 66524279136297) (lf 7896026217641687826484) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526426882133) (lf 125352782102618) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244337) (lf 7674755344256643710998) (lf 3244337) (lf 3244337))) (node (node (lf 29140078370853) (lf 864793387331960860) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581121) (lf 9150422830154240180278) (lf 1581121) (lf 1581121)) (node (lf 1603336999258325028) (lf 6272631652368769122316) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473755) (lf 7453340377673756033056) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1155085) (lf 9060319272) (lf 7305793449980110340134) (lf 1155085)) (node (lf 792728653582860428) (lf 1116992771199516712) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436416069) (lf 8412616123096857378880) (lf 5436416069) (lf 5436416069)) (node (lf 974931) (lf 8781370836397368541204) (lf 974931) (lf 974931))) (node (node (lf 14161240211) (lf 1053944576715079738) (lf 7969903268128231079992) (lf 14161240211)) (node (lf 101716973740197) (lf 8633886968994110799916) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027399313) (lf 1117002667207360584) (lf 14027399313) (lf 14027399313)) (node (lf 3244301) (lf 7453205264187376533526) (lf 3244301) (lf 3244301))) (node (node (lf 1279039888305586188) (lf 1117021358502264843) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105565532897460) (lf 8633941016587685855284) (lf 105565532897460) (lf 105565532897460)) (node (lf 1558297154224275530) (lf 5682263784414951669772) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3506491) (lf 6272631660065350516762) (lf 3506491) (lf 3506491))) (node (node (lf 810742502000967812) (lf 963880277192015900) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 106115221553312) (lf 900819989488533558) (lf 106115221553312) (lf 106115221553312)) (node (lf 15504007335) (lf 6789167508031340363788) (lf 15504007335) (lf 15504007335)) (node (lf 3424615) (lf 6789149506826970382372) (lf 3424615) (lf 3424615)))))) (node (node (node (node (node (lf 286725) (lf 3441003) (lf 7969741127546529169444) (lf 286725)) (node (lf 1026919682631049348) (lf 1117002666804314140) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 6644359235) (lf 1026920777310175286) (lf 6644359235) (lf 6644359235)) (node (lf 16577781927) (lf 7231916387398939181068) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000834017446539126980612) (lf 125353654517800) (lf 7674737338654227218470) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 102260621656104) (lf 1433647) (lf 1433647)) (node (lf 119310502125765) (lf 1116998268757835840) (lf 119310502125765) (lf 119310502125765)) (node (lf 1666396739890462770) (lf 7010501419716539875348) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5704491029) (lf 900825487650652224) (lf 8191327247407931654200) (lf 5704491029)) (node (lf 101167217918100) (lf 8412535047308448284716) (lf 101167217918100) (lf 101167217918100)) (node (lf 6107603027) (lf 8456405068) (lf 6107603027) (lf 6107603027)) (node (lf 3244303) (lf 6272631657866327261206) (lf 3244303) (lf 3244303))) (node (node (lf 6375612447) (lf 136348771008632) (lf 6375612447) (lf 6375612447)) (node (lf 1531963) (lf 7896107282434980642868) (lf 1531963) (lf 1531963)) (node (lf 52232909938767) (lf 6493920523659648335884) (lf 52232909938767) (lf 52232909938767)) (node (lf 3277119) (lf 6789149501329412243482) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597575) (lf 3375481) (lf 7453313358275015016484) (lf 1597575)) (node (lf 8486322024707295297670) (lf 136347495645212) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 55531042086981) (lf 1053942376819408950) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876169) (lf 7969876222341210996748) (lf 1876169) (lf 1876169))) (node (node (lf 1302673) (lf 1116987273641295883) (lf 7453376411968333201450) (lf 1302673)) (node (lf 12819226795) (lf 109957203165224) (lf 12819226795) (lf 12819226795)) (node (lf 99740291233317385788735498) (lf 1116998268757950528) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986798679) (lf 7231889370199221420052) (lf 7986798679) (lf 7986798679))) (node (node (lf 118209782210711) (lf 1026930675532202056) (lf 8781650082664010203198) (lf 118209782210711)) (node (lf 105015777091735) (lf 9150485875051465343020) (lf 105015777091735) (lf 105015777091735)) (node (lf 65427317907527) (lf 117653784674388) (lf 65427317907527) (lf 65427317907527)) (node (lf 3473693) (lf 8781397859094644441110) (lf 3473693) (lf 3473693))) (node (node (lf 14966841503) (lf 94563637493788) (lf 14966841503) (lf 14966841503)) (node (lf 855786745484361882) (lf 1053941275965423668) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14967054497) (lf 7453160222693544607756) (lf 14967054497) (lf 14967054497)) (node (lf 3408201) (lf 7969849208440028119066) (lf 3408201) (lf 3408201)))) (node (node (node (lf 2483200005) (lf 98965375057948) (lf 7674755351953225105444) (lf 2483200005)) (node (lf 90068884532267570048622602) (lf 94563637493800) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 56630687899719) (lf 900822188511789114) (lf 56630687899719) (lf 56630687899719)) (node (lf 129207851638955) (lf 7453160227091591118868) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3288473613) (lf 1116991671687872523) (lf 7453376415266868084784) (lf 3288473613)) (node (lf 106114751766673) (lf 8456405032) (lf 106114751766673) (lf 106114751766673)) (node (lf 7449747535) (lf 1035937872303718472) (lf 7449747535) (lf 7449747535)) (node (lf 136905708208312) (lf 7305793440084505690132) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 5972959253) (lf 128652189450324) (lf 7969930299621600002122) (lf 5972959253)) (node (lf 9076653869361651826838) (lf 9150611975841031946284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976533143) (lf 136347898544212) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244331) (lf 7453340372176197894166) (lf 3244331) (lf 3244331))) (node (node (lf 12013838499) (lf 98964502642716) (lf 12013838499) (lf 12013838499)) (node (lf 106115691405471) (lf 1026919679543509044) (lf 106115691405471) (lf 106115691405471)) (node (lf 15369789603) (lf 6051252709085342334988) (lf 15369789603) (lf 15369789603)) (node (lf 3424597) (lf 7453232291282698944544) (lf 3424597) (lf 3424597)))) (node (node (node (lf 598057) (lf 9060728860) (lf 7305739406784581795878) (lf 598057)) (node (lf 26941055131661) (lf 1053941275965161512) (lf 26941055131661) (lf 26941055131661)) (node (lf 8486466154191170060422) (lf 102263037837370) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943823) (lf 6125039689778361270292) (lf 16040943823) (lf 16040943823))) (node (node (lf 1543675923) (lf 1116992772475125814) (lf 7305793459875714990136) (lf 1543675923)) (node (lf 12550824099) (lf 1117021358502264872) (lf 12550824099) (lf 12550824099)) (node (lf 16040845519) (lf 1053952271081750600) (lf 16040845519) (lf 16040845519)) (node (lf 3350935) (lf 6272586621870053474326) (lf 3350935) (lf 3350935))) (node (node (lf 86871821664394) (lf 8456454155) (lf 86871821664394) (lf 86871821664394)) (node (lf 3825639465) (lf 819754096684089396) (lf 3825639465) (lf 3825639465)) (node (lf 66526426865737) (lf 136347898544218) (lf 66526426865737) (lf 66526426865737)) (node (lf 3424565) (lf 6051252716781923729434) (lf 3424565) (lf 3424565))) (node (node (lf 55528357404677) (lf 105558217064476) (lf 55528357404677) (lf 55528357404677)) (node (lf 4362592289) (lf 8412580088802280210486) (lf 4362592289) (lf 4362592289)) (node (lf 125909249589412) (lf 7453223273088327909388) (lf 125909249589412) (lf 125909249589412)) (node (lf 3318163) (lf 7969876233336327274528) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548875) (lf 3162479) (lf 7231889378995314442276) (lf 548875)) (node (lf 56628540153895) (lf 136347495530524) (lf 56628540153895) (lf 56628540153895)) (node (lf 15235326147) (lf 963870381855916086) (lf 15235326147) (lf 15235326147)) (node (lf 127008828350631) (lf 7010591487311040937996) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 774698310208405636) (lf 136347495235595) (lf 8191264187117543702566) (lf 774698310208405636)) (node (lf 7449485359) (lf 900825483422728232) (lf 7449485359) (lf 7449485359)) (node (lf 14564270279) (lf 1026926274868314176) (lf 14564270279) (lf 14564270279)) (node (lf 1859795) (lf 7674584206371291693076) (lf 1859795) (lf 1859795))) (node (node (lf 10000416900) (lf 1026926274868150283) (lf 7674728344649111994430) (lf 10000416900)) (node (lf 1499191) (lf 837764094328520748) (lf 1499191) (lf 1499191)) (node (lf 14430134419) (lf 117656200593484) (lf 14430134419) (lf 14430134419)) (node (lf 3162391) (lf 7231862349700968775702) (lf 3162391) (lf 3162391))) (node (node (lf 4228112407) (lf 105557411561500) (lf 4228112407) (lf 4228112407)) (node (lf 1414164371814629418) (lf 8633977045384704884788) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825364418639) (lf 7305577262904345001996) (lf 69825364418639) (lf 69825364418639)) (node (lf 3408193) (lf 6494019610548032061466) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335443) (lf 3473785) (lf 7305766427282834440228) (lf 1335443)) (node (lf 31339370061863) (lf 1117018059967332380) (lf 31339370061863) (lf 31339370061863)) (node (lf 125907571875973) (lf 7896071256936496496698) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925227) (lf 7969903243938975268876) (lf 1925227) (lf 1925227))) (node (node (lf 1433739) (lf 819754097556504628) (lf 8781559999676346351658) (lf 1433739)) (node (lf 16040583343) (lf 1117002666804314152) (lf 16040583343) (lf 16040583343)) (node (lf 1053955576127045770) (lf 9150611986836148224064) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16712130775) (lf 7674638249566820237332) (lf 16712130775) (lf 16712130775))) (node (node (lf 963870386419851398) (lf 1117002668079775816) (lf 7969903274725300846660) (lf 963870386419851398)) (node (lf 135802102669463) (lf 963864884029325356) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511405016791359471638) (lf 117656200593492) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3309861) (lf 7969759134248457289750) (lf 3309861) (lf 3309861))) (node (node (lf 35736342749213) (lf 1116987273641295900) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738356211743) (lf 8486466143189543338036) (lf 35738356211743) (lf 35738356211743)) (node (lf 1712289) (lf 6051225687487578062860) (lf 1712289) (lf 1712289)) (node (lf 3260747) (lf 7969903251635556663322) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13221601413) (lf 109960491499548) (lf 7010528451209908797478) (lf 13221601413)) (node (lf 102815948431523) (lf 1053936877918584872) (lf 102815948431523) (lf 102815948431523)) (node (lf 12027736546106405347394) (lf 1116994970222952506) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 129207784521898) (lf 6125012668180596998164) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 663569) (lf 900819990092513334) (lf 7674755358550294872112) (lf 663569)) (node (lf 864788446912544912) (lf 1117010363385823272) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6375989319) (lf 109957203263560) (lf 6375989319) (lf 6375989319)) (node (lf 69826438225983) (lf 8191237155624174780436) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 729121) (lf 9060728916) (lf 8781650089261079969866) (lf 729121)) (node (lf 31339772813353) (lf 9150638997438796218412) (lf 31339772813353) (lf 31339772813353)) (node (lf 8191327264458147414166) (lf 9150611998930776129622) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3391789) (lf 7305793441184017317910) (lf 3391789) (lf 3391789))) (node (node (lf 15235080355) (lf 100060658843676) (lf 15235080355) (lf 15235080355)) (node (lf 105015911309471) (lf 1053941277307781172) (lf 105015911309471) (lf 105015911309471)) (node (lf 15772442819) (lf 7010483400919983849484) (lf 15772442819) (lf 15772442819)) (node (lf 3359063) (lf 7969786161343779700768) (lf 3359063) (lf 3359063)))) (node (node (node (lf 221195) (lf 98965375057960) (lf 8191183122324250886182) (lf 221195)) (node (lf 1351106279510458404) (lf 864791188308672552) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 44535120453701) (lf 1035930177333149754) (lf 44535120453701) (lf 44535120453701)) (node (lf 1076488969238724782) (lf 7010483405318030360596) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10403094675) (lf 102263910137914) (lf 8191237175415384080440) (lf 10403094675)) (node (lf 31339638579237) (lf 6862999537914772619308) (lf 31339638579237) (lf 31339638579237)) (node (lf 12396576851988690042896) (lf 8634103157169387765832) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3178761) (lf 8191048005539336503318) (lf 3178761) (lf 3178761))) (node (node (lf 18143888236565) (lf 1117018061242564708) (lf 18143888236565) (lf 18143888236565)) (node (lf 66524816023593) (lf 7379562419573154644020) (lf 66524816023593) (lf 66524816023593)) (node (lf 14564384969) (lf 1053967665586847844) (lf 14564384969) (lf 14564384969)) (node (lf 3359031) (lf 6789122479731647971354) (lf 3359031) (lf 3359031))) (node (node (lf 99517413499043) (lf 1026926274868150300) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115691389089) (lf 900819986133090358) (lf 106115691389089) (lf 106115691389089)) (node (lf 65428391780391) (lf 6272640659568023879692) (lf 65428391780391) (lf 65428391780391)) (node (lf 3391845) (lf 8781541979780278698016) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 9518817198302440800260) (lf 3309935) (lf 6789194542823244169252) (lf 9518817198302440800260)) (node (lf 10847144912193109418018) (lf 125351037141020) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 14161633475) (lf 1026920777310224438) (lf 14161633475) (lf 14161633475)) (node (lf 135805189808295) (lf 7674674273965792755724) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 647185) (lf 9329164328) (lf 7969786166841337839658) (lf 647185)) (node (lf 4228243495) (lf 105559156588584) (lf 4228243495) (lf 4228243495)) (node (lf 14564335817) (lf 105561572671552) (lf 14564335817) (lf 14564335817)) (node (lf 2023543) (lf 6494001592850987663380) (lf 2023543) (lf 2023543))) (node (node (lf 12080816260) (lf 105562176995392) (lf 7674737351848366751806) (lf 12080816260)) (node (lf 34638307581975) (lf 864785692092792876) (lf 34638307581975) (lf 34638307581975)) (node (lf 1531272257522515988) (lf 1053967664244621388) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3326231) (lf 6272640665065582018582) (lf 3326231) (lf 3326231))) (node (node (lf 10805829783) (lf 6040125468) (lf 10805829783) (lf 10805829783)) (node (lf 11584834533905444192282) (lf 1035926877187440692) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 105785658223678075989245982) (lf 8191020978444014092300) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3227973) (lf 8781415875692177211418) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1089541) (lf 3416479) (lf 7305793448880598712356) (lf 1089541)) (node (lf 3288670245) (lf 126452293746716) (lf 3288670245) (lf 3288670245)) (node (lf 1026930679425286276) (lf 864793391492759610) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1630363545429098570) (lf 6051207677487115059220) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1695879) (lf 98965375320116) (lf 7453313364872084783152) (lf 1695879)) (node (lf 26941055115281) (lf 136347495530536) (lf 26941055115281) (lf 26941055115281)) (node (lf 44535388872717) (lf 1035933475868033088) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577650871) (lf 7305739396888977145876) (lf 16577650871) (lf 16577650871))) (node (node (lf 3825393685) (lf 9328869452) (lf 7969903275824812474438) (lf 3825393685)) (node (lf 105015642742935) (lf 1116987273641623596) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610110881943) (lf 1053967664244621396) (lf 122610110881943) (lf 122610110881943)) (node (lf 3260711) (lf 7010591492808599076886) (lf 3260711) (lf 3260711))) (node (node (lf 105563922088080) (lf 900818886352863260) (lf 105563922088080) (lf 105563922088080)) (node (lf 34638576148511) (lf 1026919677798596660) (lf 34638576148511) (lf 34638576148511)) (node (lf 6913040483) (lf 6789095450437302304780) (lf 6913040483) (lf 6913040483)) (node (lf 3490125) (lf 6272631663363885400096) (lf 3490125) (lf 3490125)))) (node (node (node (lf 882795696851353733) (lf 9328820252) (lf 7969759143044550311974) (lf 882795696851353733)) (node (lf 129205167022243) (lf 864790088797028392) (lf 129205167022243) (lf 129205167022243)) (node (lf 118210990497987) (lf 1035930175722389562) (lf 118210990497987) (lf 118210990497987)) (node (lf 61030076833839) (lf 7231817312605183361044) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10805715085) (lf 100064886947894) (lf 8191327243009885143088) (lf 10805715085)) (node (lf 3959873587) (lf 136347495645224) (lf 3959873587) (lf 3959873587)) (node (lf 14027448519) (lf 1117002666804412488) (lf 14027448519) (lf 14027448519)) (node (lf 991297) (lf 7674755343157132083220) (lf 991297) (lf 991297))) (node (node (lf 32437673631771) (lf 1053959969877868630) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362543159) (lf 7379517383576880857140) (lf 4362543159) (lf 4362543159)) (node (lf 9076798001593970114710) (lf 9150639020528540401750) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3522861) (lf 7453376400973216923670) (lf 3522861) (lf 3522861))) (node (node (lf 1351717) (lf 1053942375476805660) (lf 1351717) (lf 1351717)) (node (lf 864796144299262110) (lf 7896044233139708969014) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 195719848542276) (lf 7674566187574735667212) (lf 195719848542276) (lf 195719848542276)) (node (lf 3359067) (lf 7453313356075991760928) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1269899) (lf 102263909990440) (lf 7969849215037097885734) (lf 1269899)) (node (lf 97318390292621) (lf 100061598367784) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436416071) (lf 900825484228100160) (lf 5436416071) (lf 5436416071)) (node (lf 1712305) (lf 7674566191972782178324) (lf 1712305) (lf 1712305))) (node (node (lf 12013723795) (lf 102263910252602) (lf 7969885253729721565240) (lf 12013723795)) (node (lf 11363446580124630417428) (lf 810742496966901804) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14027448521) (lf 1035937873914544200) (lf 14027448521) (lf 14027448521)) (node (lf 3326217) (lf 7010483406417541988374) (lf 3326217) (lf 3326217))) (node (node (lf 1279039888305635348) (lf 1117019160485757030) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 136901614297269) (lf 864790090541957172) (lf 136901614297269) (lf 136901614297269)) (node (lf 136354006221000) (lf 1117019159881777254) (lf 136354006221000) (lf 136354006221000)) (node (lf 3359035) (lf 7453205266386399789082) (lf 3359035) (lf 3359035))) (node (node (lf 125906229502117) (lf 105561572507676) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115624272032) (lf 8412616117599299239990) (lf 106115624272032) (lf 106115624272032)) (node (lf 13208400238163494748198) (lf 7969741114352389636108) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3539301) (lf 8781559994178788212768) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1335429) (lf 3391859) (lf 7453277329477995986980) (lf 1335429)) (node (lf 819750800901554310) (lf 117653784674332) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 55531042021443) (lf 1026920779055136822) (lf 55531042021443) (lf 55531042021443)) (node (lf 2040039) (lf 7453340366678639755276) (lf 2040039) (lf 2040039))) (node (node (lf 647215) (lf 94567328809004) (lf 7969822195638356869162) (lf 647215)) (node (lf 11879702695) (lf 105561572507688) (lf 11879702695) (lf 11879702695)) (node (lf 58829979607107) (lf 9150548936441364922432) (lf 58829979607107) (lf 58829979607107)) (node (lf 8121147447) (lf 7674593213570546450452) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838725143) (lf 109960223162440) (lf 7969903271426765963326) (lf 5838725143)) (node (lf 105015777091763) (lf 7896107278036934131756) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232775721031) (lf 126452293746764) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293467) (lf 7305658333195195957270) (lf 3293467) (lf 3293467))) (node (node (lf 12819095707) (lf 8456044572) (lf 12819095707) (lf 12819095707)) (node (lf 104466155454634) (lf 963869282075836468) (lf 104466155454634) (lf 104466155454634)) (node (lf 1827033) (lf 6124994649384040972300) (lf 1827033) (lf 1827033)) (node (lf 3227975) (lf 7453313352777456877594) (lf 3227975) (lf 3227975)))) (node (node (node (lf 565253) (lf 9060024331) (lf 8781532974780047196196) (lf 565253)) (node (lf 1400875) (lf 819749693805658152) (lf 1400875) (lf 1400875)) (node (lf 43435608825923) (lf 900822186095870010) (lf 43435608825923) (lf 43435608825923)) (node (lf 13355938164155175485482) (lf 6789077440436839301140) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 7600842271574581133446) (lf 98965375369268) (lf 7305793455477668479024) (lf 7600842271574581133446)) (node (lf 11215908654132681310224) (lf 125351037141032) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1695823) (lf 109956800544840) (lf 1695823) (lf 1695823)) (node (lf 1693419988264353848) (lf 8191183112428646236180) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 5972959255) (lf 136348770959436) (lf 8191291226307494019142) (lf 5972959255)) (node (lf 7010591510958326464662) (lf 1035922479141044268) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122609976631495) (lf 1117019159478976596) (lf 122609976631495) (lf 122609976631495)) (node (lf 3457321) (lf 7674674279463350894614) (lf 3457321) (lf 3457321))) (node (node (lf 2886000675) (lf 1026919677798285340) (lf 2886000675) (lf 2886000675)) (node (lf 96114251527134608588390430) (lf 98964502954036) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6913024035) (lf 7453178237092054122508) (lf 6913024035) (lf 6913024035)) (node (lf 3293521) (lf 7969732118148251156512) (lf 3293521) (lf 3293521)))) (node (node (node (lf 2751602693) (lf 125353654517788) (lf 7453277330577507614758) (lf 2751602693)) (node (lf 8633913990596238000266) (lf 963869282075574312) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 127008023044291) (lf 8486466146488078221370) (lf 127008023044291) (lf 127008023044291)) (node (lf 13503584176538449985582) (lf 7969687075554907602964) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14027071633) (lf 1035927978913873974) (lf 7453340390867895566392) (lf 14027071633)) (node (lf 12148170899) (lf 1117018059967332392) (lf 12148170899) (lf 12148170899)) (node (lf 14966972619) (lf 8634040106774604464200) (lf 14966972619) (lf 14966972619)) (node (lf 3227907) (lf 7969930269934786052116) (lf 3227907) (lf 3227907))) (node (node (lf 85231410240267290920763402) (lf 125353654517850) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8120639543) (lf 8412535051706494795828) (lf 8120639543) (lf 8120639543)) (node (lf 5973401685) (lf 1117019159478976602) (lf 5973401685) (lf 5973401685)) (node (lf 3260721) (lf 7969903249436533407766) (lf 3260721) (lf 3260721))) (node (node (lf 24741763391493) (lf 900822184887795740) (lf 24741763391493) (lf 24741763391493)) (node (lf 35738356228145) (lf 7379562420672666271798) (lf 35738356228145) (lf 35738356228145)) (node (lf 195719848296484) (lf 6493992581253686394892) (lf 195719848296484) (lf 195719848296484)) (node (lf 3490139) (lf 7969849211738563002400) (lf 3490139) (lf 3490139)))) (node (node (node (lf 24740957921293) (lf 9060384808) (lf 7674728331454972461094) (lf 24740957921293)) (node (lf 96768634470564) (lf 100064014286888) (lf 96768634470564) (lf 96768634470564)) (node (lf 5973286981) (lf 8486403099391829803072) (lf 5973286981) (lf 5973286981)) (node (lf 974899) (lf 6125057704176870785044) (lf 974899) (lf 974899))) (node (node (lf 7748434236364146507923) (lf 1116994970222805003) (lf 8191264197013148352568) (lf 7748434236364146507923)) (node (lf 101716973740181) (lf 9150395803058917769260) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027399313) (lf 125351037141068) (lf 14027399313) (lf 14027399313)) (node (lf 3293453) (lf 7674566193072293806102) (lf 3293453) (lf 3293453))) (node (node (lf 1302559) (lf 1117021359777448042) (lf 1302559) (lf 1302559)) (node (lf 1116998273120780468) (lf 9150449850652492824628) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1558297154224275482) (lf 5903624713299868942348) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3522875) (lf 6493992588950267789338) (lf 3522875) (lf 3522875))) (node (node (lf 1026919682631049378) (lf 109957203165212) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1597507) (lf 1026920777310109750) (lf 1597507) (lf 1597507)) (node (lf 16577847527) (lf 7231889365801174908940) (lf 16577847527) (lf 16577847527)) (node (lf 3457383) (lf 7010510435711887654948) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 548869) (lf 3457387) (lf 8191102056431446442020) (lf 548869)) (node (lf 1368103) (lf 109959619084316) (lf 1368103) (lf 1368103)) (node (lf 13356277955) (lf 1053942375477051446) (lf 13356277955) (lf 13356277955)) (node (lf 15503777959) (lf 7453277316283856453644) (lf 15503777959) (lf 15503777959))) (node (node (lf 95117487743109) (lf 126453166161960) (lf 7969885243834116915238) (lf 95117487743109)) (node (lf 3288719403) (lf 1053944574500093992) (lf 3288719403) (lf 3288719403)) (node (lf 13490512069) (lf 105561572606016) (lf 13490512069) (lf 13490512069)) (node (lf 2023651) (lf 7231862348601457147924) (lf 2023651) (lf 2023651))) (node (node (lf 5704687637) (lf 105558217064459) (lf 8781623057767711047736) (lf 5704687637)) (node (lf 828761849185206420) (lf 9150404810258172526636) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 5704933395) (lf 1026938369496236108) (lf 5704933395) (lf 5704933395)) (node (lf 3260687) (lf 6493992586751244533782) (lf 3260687) (lf 3260687))) (node (node (lf 2080595991) (lf 94560953106460) (lf 2080595991) (lf 2080595991)) (node (lf 34638576115755) (lf 900818887560986676) (lf 34638576115755) (lf 34638576115755)) (node (lf 69825364451415) (lf 6789068428839538032652) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309887) (lf 7453232287984164061210) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1204363) (lf 3408249) (lf 7674674287159932289060) (lf 1204363)) (node (lf 26940786663461) (lf 8456454172) (lf 26940786663461) (lf 26940786663461)) (node (lf 97926090784102505085681668) (lf 1116992771602710582) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16711983305) (lf 7453376395475658784780) (lf 16711983305) (lf 16711983305))) (node (node (lf 1433745) (lf 1116987274916986924) (lf 7674755355251759988778) (lf 1433745)) (node (lf 16040452267) (lf 1026930672914726952) (lf 16040452267) (lf 16040452267)) (node (lf 113263322349706) (lf 105561572720704) (lf 113263322349706) (lf 113263322349706)) (node (lf 7986798647) (lf 7453250299084138692628) (lf 7986798647) (lf 7986798647))) (node (node (lf 819742003734659206) (lf 1035937874518523976) (lf 7674737355146901635140) (lf 819742003734659206)) (node (lf 135802505339063) (lf 900814491930394668) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232641372183) (lf 1026938369496236116) (lf 52232641372183) (lf 52232641372183)) (node (lf 3490077) (lf 6494019608349008805910) (lf 3490077) (lf 3490077))) (node (node (lf 8191210140627843104918) (lf 1026915279751708700) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1564735) (lf 1116991671688134708) (lf 1564735) (lf 1564735)) (node (lf 14966988961) (lf 7674521151578461880332) (lf 14966988961) (lf 14966988961)) (node (lf 3162443) (lf 7453376403172240179226) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630814725) (lf 100064886702108) (lf 7969930278730879074340) (lf 4630814725)) (node (lf 90068884532267569981440010) (lf 963864884028997672) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 56630151012419) (lf 102260219150394) (lf 56630151012419) (lf 56630151012419)) (node (lf 130857656139978) (lf 7674521155976508391444) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 5435957261) (lf 1116991672963498036) (lf 7674737344151785357360) (lf 5435957261)) (node (lf 12953460909) (lf 117653784674344) (lf 12953460909) (lf 12953460909)) (node (lf 5302214727) (lf 1117002666804346952) (lf 5302214727) (lf 5302214727)) (node (lf 8523735135) (lf 7453367392674450538516) (lf 8523735135) (lf 8523735135))) (node (node (lf 466965) (lf 136348502523988) (lf 8191291228506517274698) (lf 466965)) (node (lf 9076653868811560468630) (lf 1026915281496997932) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068439) (lf 1026938369496268886) (lf 135804653068439) (lf 135804653068439)) (node (lf 3260715) (lf 7969849206241004863510) (lf 3260715) (lf 3260715))) (node (node (lf 15235063971) (lf 837769590141796380) (lf 15235063971) (lf 15235063971)) (node (lf 106115691372719) (lf 9150620987438333214772) (lf 106115691372719) (lf 106115691372719)) (node (lf 15772475619) (lf 6125039685380314759180) (lf 15772475619) (lf 15772475619)) (node (lf 3473749) (lf 7969741125347505913888) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1188989886728896516) (lf 8455946251) (lf 7453313359374526644262) (lf 1188989886728896516)) (node (lf 24741897609229) (lf 1116991671687872552) (lf 24741897609229) (lf 24741897609229)) (node (lf 8486466157489772093574) (lf 9150611983537613340730) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16040943791) (lf 6272613642368306118676) (lf 16040943791) (lf 16040943791))) (node (node (lf 1812111379) (lf 100064618856502) (lf 7453367412465659838520) (lf 1812111379)) (node (lf 12550824083) (lf 128651317035048) (lf 12550824083) (lf 12550824083)) (node (lf 1712209) (lf 1117002666804461640) (lf 1712209) (lf 1712209)) (node (lf 3449251) (lf 6789095455934860443670) (lf 3449251) (lf 3449251))) (node (node (lf 102265185853578) (lf 9329164378) (lf 102265185853578) (lf 102265185853578)) (node (lf 66524279119913) (lf 8633913994989921583156) (lf 66524279119913) (lf 66524279119913)) (node (lf 5973385289) (lf 9150621013826612281444) (lf 5973385289) (lf 5973385289)) (node (lf 3473717) (lf 6125039693076896153626) (lf 3473717) (lf 3473717))) (node (node (lf 55528894275589) (lf 105558753935388) (lf 55528894275589) (lf 55528894275589)) (node (lf 35737953509409) (lf 8486367065097252634678) (lf 35737953509409) (lf 35737953509409)) (node (lf 1892455) (lf 7969732107153134878732) (lf 1892455) (lf 1892455)) (node (lf 3342687) (lf 7453376406470775062560) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 286739) (lf 3244399) (lf 7453250307880231714852) (lf 286739)) (node (lf 10846928735012546469922) (lf 8456339484) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 13624729795) (lf 8486466144289054965814) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941383) (lf 7231952416195958210572) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 94567664820362) (lf 136348770959400) (lf 7969930279830390702118) (lf 94567664820362)) (node (lf 3154468903) (lf 105558217064488) (lf 3154468903) (lf 3154468903)) (node (lf 119311039013061) (lf 1035933474257272896) (lf 119311039013061) (lf 119311039013061)) (node (lf 1859763) (lf 7969732111551181389844) (lf 1859763) (lf 1859763))) (node (node (lf 12080816274) (lf 1026926277485690944) (lf 7969876249829001691198) (lf 12080816274)) (node (lf 34638441930791) (lf 9150422824656682041388) (lf 34638441930791) (lf 34638441930791)) (node (lf 117661905731730) (lf 125351037190220) (lf 117661905731730) (lf 117661905731730)) (node (lf 3227927) (lf 7453223278585886048278) (lf 3227927) (lf 3227927))) (node (node (lf 6375596055) (lf 109955994943516) (lf 6375596055) (lf 6375596055)) (node (lf 1414164371814629402) (lf 9150485879449511854132) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12913148743045081579550) (lf 7453151215494289850380) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3547567) (lf 6789167515727921758234) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3506553) (lf 7453340379872779288612) (lf 1597587)) (node (lf 3288670247) (lf 125352782102556) (lf 3288670247) (lf 3288670247)) (node (lf 125357748953282) (lf 8412580091001303466042) (lf 125357748953282) (lf 125357748953282)) (node (lf 61030076801099) (lf 8191264172823892541452) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1695883) (lf 837768496066019380) (lf 7010591507102250238000) (lf 1695883)) (node (lf 1450033) (lf 109959619084328) (lf 1450033) (lf 1450033)) (node (lf 44535388921925) (lf 1026926276613275712) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712130743) (lf 7969786154746709934100) (lf 16712130743) (lf 16712130743))) (node (node (lf 7896026205551422750854) (lf 109960223506504) (lf 7969930296323065118788) (lf 7896026205551422750854)) (node (lf 105015642841255) (lf 94564040474668) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441748167) (lf 136347495645268) (lf 119311441748167) (lf 119311441748167)) (node (lf 3162407) (lf 7453277321781414592534) (lf 3162407) (lf 3162407))) (node (node (lf 4362346525) (lf 94566456066076) (lf 4362346525) (lf 4362346525)) (node (lf 69823350956087) (lf 8634040095779488186420) (lf 69823350956087) (lf 69823350956087)) (node (lf 14564335777) (lf 6125012663782550487052) (lf 14564335777) (lf 14564335777)) (node (lf 3342667) (lf 8191264180520473935898) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074183301) (lf 5100503051) (lf 7231889380094826070054) (lf 11074183301)) (node (lf 129204227498147) (lf 1116987273641295912) (lf 129204227498147) (lf 129204227498147)) (node (lf 12027736550504451858498) (lf 102263037722682) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1071985919098699946) (lf 6272586620770541846548) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 3288604689) (lf 100064886882358) (lf 7969903263730184568880) (lf 3288604689)) (node (lf 1466419) (lf 117656200593448) (lf 1466419) (lf 1466419)) (node (lf 7449731143) (lf 1026930672914825288) (lf 7449731143) (lf 7449731143)) (node (lf 14093884494345342271550) (lf 7453376399873705295892) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 5973155873) (lf 8456405003) (lf 5973155873) (lf 5973155873)) (node (lf 3825655861) (lf 1053936879261270060) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061571222) (lf 1026938371241181270) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3440941) (lf 7453367393773962166294) (lf 3440941) (lf 3440941))) (node (node (lf 12013887651) (lf 100061195714588) (lf 12013887651) (lf 12013887651)) (node (lf 7084410014100092207262) (lf 1116991672091082804) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15772442787) (lf 7231844329804901122060) (lf 15772442787) (lf 15772442787)) (node (lf 3408215) (lf 7010591498306157215776) (lf 3408215) (lf 3408215)))) (node (node (node (lf 352267) (lf 100064618266664) (lf 8781478932684030279718) (lf 352267)) (node (lf 1351104630041640972) (lf 900819985864507432) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 48933166964805) (lf 9150639005135377612858) (lf 48933166964805) (lf 48933166964805)) (node (lf 1958097) (lf 7231844334202947633172) (lf 1958097) (lf 1958097))) (node (node (lf 12013707411) (lf 102260219002891) (lf 8781532985775163473976) (lf 12013707411)) (node (lf 31339638464533) (lf 7379508371979579588652) (lf 31339638464533) (lf 31339638464533)) (node (lf 1513254010252525584) (lf 9150611991234194735176) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 3211529) (lf 6125039690877872898070) (lf 3211529) (lf 3211529))) (node (node (lf 18143888236557) (lf 125353386295396) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120705081) (lf 864790089602433076) (lf 8120705081) (lf 8120705081)) (node (lf 16711885015) (lf 1117018060370149476) (lf 16711885015) (lf 16711885015)) (node (lf 3408183) (lf 7010483408616565243930) (lf 3408183) (lf 3408183))) (node (node (lf 125905692565667) (lf 1035933474257109020) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115691323553) (lf 900819986669961270) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029808136231) (lf 6789149493632830849036) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424613) (lf 7674755349754201849888) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1106053) (lf 3342703) (lf 7010555471708161441828) (lf 1106053)) (node (lf 127005338427555) (lf 126450682986524) (lf 127005338427555) (lf 127005338427555)) (node (lf 15235375299) (lf 1116992771199811638) (lf 15235375299) (lf 15235375299)) (node (lf 9076870067985174806694) (lf 7969822179145682452492) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 385035) (lf 819749699509993516) (lf 7010591503803715354666) (lf 385035)) (node (lf 7449468967) (lf 1026926274868150312) (lf 7449468967) (lf 7449468967)) (node (lf 972891882211819716) (lf 8412679173491640680512) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 8523817079) (lf 6789149498030877360148) (lf 8523817079) (lf 8523817079))) (node (node (lf 1237015) (lf 105561572507659) (lf 7969885257028256448574) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 9150449846254446313516) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1531270608053633044) (lf 1117018059967332428) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195163) (lf 6494001593950499291158) (lf 3195163) (lf 3195163))) (node (node (lf 12819112095) (lf 125351036780572) (lf 12819112095) (lf 12819112095)) (node (lf 105015911276715) (lf 1053941275965358132) (lf 105015911276715) (lf 105015911276715)) (node (lf 14967038159) (lf 8781316788803793485836) (lf 14967038159) (lf 14967038159)) (node (lf 3342661) (lf 7453277323980437848090) (lf 3342661) (lf 3342661)))) (node (node (node (lf 106501) (lf 3359103) (lf 7674728330355460833316) (lf 106501)) (node (lf 3825541157) (lf 1117021358502264860) (lf 3825541157) (lf 3825541157)) (node (lf 125357547602052) (lf 900822185156345914) (lf 125357547602052) (lf 125357547602052)) (node (lf 1630363545429098538) (lf 6124994653782087483412) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1433759) (lf 963869285364187188) (lf 7969822198936891752496) (lf 1433759)) (node (lf 91880723694654925561987088) (lf 8456339496) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1495239061920104516) (lf 9150639008433912496192) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1117028512710705334) (lf 7453313349478921994260) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 5972877333) (lf 128652189450316) (lf 8191264204709729747014) (lf 5972877333)) (node (lf 135802505322663) (lf 94566456393772) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415303) (lf 1117018059967332436) (lf 135804250415303) (lf 135804250415303)) (node (lf 3309863) (lf 7231952421693516349462) (lf 3309863) (lf 3309863))) (node (node (lf 1335331) (lf 98961147199516) (lf 1335331) (lf 1335331)) (node (lf 69823216705591) (lf 1035926877187555380) (lf 69823216705591) (lf 69823216705591)) (node (lf 7181475939) (lf 7010456379322219577356) (lf 7181475939) (lf 7181475939)) (node (lf 3178833) (lf 6493992592248802672672) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1237127) (lf 117657073008668) (lf 8781415882289246978086) (lf 1237127)) (node (lf 6862972516324592599178) (lf 900818886352863272) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 118211393167559) (lf 1116994970223018042) (lf 118211393167559) (lf 118211393167559)) (node (lf 69826438291535) (lf 7305604288900155785236) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 11879456909) (lf 963870384875814966) (lf 8781623053369664536624) (lf 11879456909)) (node (lf 12282405043) (lf 8456454184) (lf 12282405043) (lf 12282405043)) (node (lf 14966989007) (lf 109959619182664) (lf 14966989007) (lf 14966989007)) (node (lf 3162371) (lf 7969903248337021779988) (lf 3162371) (lf 3162371))) (node (node (lf 32437539397651) (lf 1117010364392734806) (lf 32437539397651) (lf 32437539397651)) (node (lf 66524816023607) (lf 819754093328646196) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777753) (lf 1117010363788755030) (lf 1777753) (lf 1777753)) (node (lf 3178801) (lf 7674737329858134196246) (lf 3178801) (lf 3178801))) (node (node (lf 55528088969251) (lf 1116992771199516700) (lf 55528088969251) (lf 55528088969251)) (node (lf 864796144030826654) (lf 8412553067204515938358) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 195719848542244) (lf 7969714092754625363980) (lf 195719848542244) (lf 195719848542244)) (node (lf 3391835) (lf 7674674284960909033504) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1400971) (lf 109960223064104) (lf 8191210143922015158310) (lf 1400971)) (node (lf 95119232770189) (lf 1026920777309929512) (lf 95119232770189) (lf 95119232770189)) (node (lf 5973286983) (lf 7896107289032050409536) (lf 5973286983) (lf 5973286983)) (node (lf 15973613744) (lf 7969714097152671875092) (lf 15973613744) (lf 15973613744))) (node (node (lf 14161207443) (lf 1026922978950807610) (lf 8781541992974418231352) (lf 14161207443)) (node (lf 1387137825643986964) (lf 8412526040109193527340) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1712335) (lf 9150639012831959007304) (lf 1712335) (lf 1712335)) (node (lf 3178765) (lf 7231844335302459260950) (lf 3178765) (lf 3178765))) (node (node (lf 1279039888305635340) (lf 1117019160754192486) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 136902151184567) (lf 8412580087702768582708) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232909905947) (lf 1117021358905032810) (lf 52232909905947) (lf 52232909905947)) (node (lf 3391803) (lf 7674566195271317061658) (lf 3391803) (lf 3391803))) (node (node (lf 125905692565637) (lf 109956263641116) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115624206496) (lf 8486403093894271664182) (lf 106115624206496) (lf 106115624206496)) (node (lf 16040911075) (lf 8191102043237306908684) (lf 16040911075) (lf 16040911075)) (node (lf 3359079) (lf 6272640672762163413028) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1597573) (lf 3424627) (lf 7969786163542802956324) (lf 1597573)) (node (lf 1035923583015338118) (lf 1035945568885194780) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 46734412161093) (lf 9150620988537844842550) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892553) (lf 7674701295563557027852) (lf 1892553) (lf 1892553))) (node (node (lf 9961593105864873607178) (lf 963864887586111532) (lf 7453340383171314171946) (lf 9961593105864873607178)) (node (lf 12819243183) (lf 109956263641128) (lf 12819243183) (lf 12819243183)) (node (lf 99739700883462732043010058) (lf 963875881829974080) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523800679) (lf 7969741118750436147220) (lf 8523800679) (lf 8523800679))) (node (node (lf 5838921751) (lf 963880280480464968) (lf 8191264200311683235902) (lf 5838921751)) (node (lf 101717107957927) (lf 900814489514475564) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232775720983) (lf 1117021358502264908) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326235) (lf 7453232285785140805654) (lf 3326235) (lf 3326235))) (node (node (lf 14966579355) (lf 810742494416699420) (lf 14966579355) (lf 14966579355)) (node (lf 104466155454618) (lf 98962086985780) (lf 104466155454618) (lf 104466155454618)) (node (lf 1827025) (lf 6272568601973985820684) (lf 1827025) (lf 1827025)) (node (lf 3260743) (lf 7969822186842263846938) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1409392645) (lf 9328459804) (lf 7674737337554715590692) (lf 1409392645)) (node (lf 58827831877675) (lf 837764092583575592) (lf 58827831877675) (lf 58827831877675)) (node (lf 56629748359235) (lf 8412616119798322495546) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407411962059) (lf 7010438369321756573716) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1187857) (lf 1026919680415924276) (lf 7674728336952530599984) (lf 1187857)) (node (lf 106114751783085) (lf 126450682986536) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436465227) (lf 963880277192048712) (lf 5436465227) (lf 5436465227)) (node (lf 16712130777) (lf 8781478922788425629716) (lf 16712130777) (lf 16712130777))) (node (node (lf 466967) (lf 9329164364) (lf 8781587036667273412678) (lf 466967)) (node (lf 9076653869361651925158) (lf 1116987273641672748) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976631447) (lf 126452293746772) (lf 122609976631447) (lf 122609976631447)) (node (lf 3522857) (lf 7969822184643240591382) (lf 3522857) (lf 3522857))) (node (node (lf 6644097059) (lf 1035926877187244060) (lf 6644097059) (lf 6644097059)) (node (lf 96114251522628260181950494) (lf 8486529193584326639668) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15504023779) (lf 7674539165976971395084) (lf 15504023779) (lf 15504023779)) (node (lf 3342673) (lf 6272640670563140157472) (lf 3342673) (lf 3342673)))) (node (node (node (lf 335877) (lf 128652189450268) (lf 7969786164642314584102) (lf 335877)) (node (lf 8633913991695749628042) (lf 98962086723624) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 127008023109831) (lf 9150548933142830039098) (lf 127008023109831) (lf 127008023109831)) (node (lf 13503584176538181550126) (lf 8191048004439824875540) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14027202705) (lf 1053942377691824182) (lf 7674701319752812838968) (lf 14027202705)) (node (lf 12550856883) (lf 125352782102568) (lf 12550856883) (lf 12550856883)) (node (lf 16040714443) (lf 9150548940839411433544) (lf 16040714443) (lf 16040714443)) (node (lf 3252619) (lf 8191327227616722354196) (lf 3252619) (lf 3252619))) (node (node (lf 85232590957989897477251082) (lf 128652189450330) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35737953542185) (lf 8486322028001467220020) (lf 35737953542185) (lf 35737953542185)) (node (lf 66526426882121) (lf 126452293746778) (lf 66526426882121) (lf 66526426882121)) (node (lf 3309873) (lf 8191264178321450680342) (lf 3309873) (lf 3309873))) (node (node (lf 55528357437477) (lf 1116994970222805020) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738356228129) (lf 864791189114060854) (lf 35738356228129) (lf 35738356228129)) (node (lf 15369789637) (lf 6789140486433576091660) (lf 15369789637) (lf 15369789637)) (node (lf 3539291) (lf 8191210140623480274976) (lf 3539291) (lf 3539291)))) (node (node (node (lf 42334217805837) (lf 117656804573224) (lf 7969876236634862157862) (lf 42334217805837)) (node (lf 96768634470540) (lf 864793387331960872) (lf 96768634470540) (lf 96768634470540)) (node (lf 5973352521) (lf 8633977051981774651456) (lf 5973352521) (lf 5973352521)) (node (lf 811091) (lf 6272631656766815633428) (lf 811091) (lf 811091))) (node (node (lf 1220629) (lf 1116994971498381370) (lf 8781560007372927746104) (lf 1220629)) (node (lf 99517816152213) (lf 810742499382820908) (lf 99517816152213) (lf 99517816152213)) (node (lf 1712273) (lf 126450682986572) (lf 1712273) (lf 1712273)) (node (lf 3326221) (lf 7969714098252183502870) (lf 3326221) (lf 3326221))) (node (node (lf 2214846491) (lf 128651317035019) (lf 2214846491) (lf 2214846491)) (node (lf 136351858475188) (lf 864790092957876276) (lf 136351858475188) (lf 136351858475188)) (node (lf 1558297154224209946) (lf 6051198665889813790732) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162431) (lf 7010501423015074758682) (lf 3162431) (lf 3162431))) (node (node (lf 1026915284114751620) (lf 1026930672914726940) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4765294659) (lf 1116992771199696950) (lf 4765294659) (lf 4765294659)) (node (lf 16040911047) (lf 7453250294686092181516) (lf 16040911047) (lf 16040911047)) (node (lf 3539303) (lf 7231871364596804927524) (lf 3539303) (lf 3539303)))))))
set_option maxRecDepth 524288 in
private def p42610 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bae28d859aa58b016424592c4a5d320743fc52c188064b0290ed21d013d4b9e14791eea5cb037c97147a990661ea2971c077053602f2254c07909514b8606b80bca5bf027c38088310dda019c0028204a5bb0b2405e45958d9a1652951c3f1036912b603c84ac8f334a8c3cc52db80b20a7405e52d988f613aa969c18900da4b4a96bc3e3056d4b5626b859aa5a703a418a921ea5934b2425652d1806e0212384c09f0e124b3e3f288150cbd4b3625f8403259711d422647058e0a027a964c025017947d68fa809e8e0b1c14963d24b00cd4b1630384668e171c2c04f52c38d9a0efa960c63109494afe380809ea57b11d427852bb84c20ae2102c20504214abe957809ea2fb45f415e481d906a20743424a6b875629aa95cc5ff0aa94ade0279168a56b0b1c1fb52b387120ee2958c3e10579487690e8212a55f1c1c3c2c8130f094ab604f870110621d5c15e52ab84c20b32900c015013e480436d52a98fca1d22906c07724194a9e1fb8382a54b060c8ae52a390621edc27852a180ae068c29a81288f2b208c3ca529f84024a760e1827ea53703ac8f85299892610c23d1c78b0f454a5e3688a06a3a3474493547378e6e027a94ac04b04ee4a4e0e181faa5231c0c04f52038712027c901815ca2bb130c04f84f122ba1c02947c3eb068d4a360e09212a3bb03ac02b91dca517492c37d4241871209028efc05923bd4a2614f83d4a50f01bc1204b7b8da62dea3bbc8350eed4a164098746a5071efc3c586fea503020493fc7490fca1bf293ec0d704f20b3293dc07301ae09e491c52798da22f32371c6e30f7d49de1d59246a4eb0a7410e473d90321cf2939c3010d860dfa8efc29d23bd1f5e41a87d6905320ac41452718e12027a3e1c8350f8549be16982f2a4db0b4c1c7517b8e8245ec15b5235837a48d48f7526b85a60bc2934c6d11795499e36a8d76a4cb0b541db838ea4c7035490a5261967e161c59c525f89b202f28f4c0a5015647a292ec159248d496e4d786d1135947c602b81a123e1496618081faa48f0b4c9235257813e48043a1525590621d02929c6d5163149462d18550a49f06f42f78214a49b208c399524b90461bc2924c5af0ced487e04f921f0241491e17891c7071d1dd641c8774a48b02e41ec5243996e49063688cb8a47f1d0c91382b88df320cc37c523da3d60ae291dc5d723ef1a148fb87eaa473012c044523780de06f4916923584861cc4919c8330e85487690e8732a43305fc0b7809f01061cde38088310ded1b963d186e3813e1b9438546d98e5e1cdc36c86e30dda1e8490c479d8e0a027a36fc09f0e021c1436c86df0dda1e7490cd21900cd48c6411879ca45f1cdc3f287a0a45b06f4108522b8806149c229522981020adc37c922790661d62912c0792447134c05e522190461c3a90fc70f243b208c382521b813e1c2415d875f8dc61d7a90cc0070899485e3298af8a42b01cc8f4470d90621c32909c2a900b20c8c10e521190261c6a56dc1e315b547e68fc872ea41f20c4397471790661c5a906c1c304bd482e4188798a413027c38086d9240f1edc2755205813e480e38b920190661c0a8ffc3ef07a947d68fa870882cf01d40b351fd814a0b328fdc0eb024d1c4638888130e6947e641886eca3ef20e440d516b80f245aa8fac20f23e71b8c39b4803906a200a8f8c325024d081639b809f0dc61c220fec1fd003a08120b5c07502d547be0de820e82d703cc0b551ed856e47ae04f875710621c028f4c0490111479e52791e58da229428f1c0a5014e0f628f0c0590552477e0e0821ca3bb068409351db80b20aa40e0821ea3b31b4459351d7803e00c40fd43d380ea05aa1e8c3d3016e0f423b9c0b907a91ba63748772a38f471c3ba51d58396073434951d382b205d28e8c8270ec720d43b145298d4a111429451cf85ae0c128e6c6af06ee1b128e5d16f0065472602581fe8edb20e43b651c790721d828e2c5050a29470e08f8318903f207c34251c18e461f1641587c48fab1f5441c87208dd71bac3ea857aa37f0fac33b51bd8afa0e3c8ddc7dd0fd21dea8dcc7c1236f20e43ea51b581b60b32373c7d10af61b9c3ec51b38a5246c63e087cd90721f328d7c10305e546b61cf83a105ca09628d5c2f323531c8c3b2c82b0ec9469e16582c301794696284857ca34719c41fb51a1805a00bc2e8519f83a20a9c12c519d823e14aa8cdc2a504ad46661518258a32f15648cac5030a25464e00d802f0861464671282692181463e0e281c3074546361cf83a3231701dc0e182a504b146262a2853d01f9461e17f80ef0215154e2078552a30b01e426d840f0959460e075810aa30317e4349517f821600b4100517d8e5e45ee41887568eff20c43bf479f8f3e45e64098710a2ef016c26d917588c645ce2fc86030d2545c616c8302816b02bc05a8032a2df07140e38692a2db016c26d8460a2d7137425651698602042a8b3c4e501794596078850ea2c71a1c346854ea2c30c0408a47e190621f828afc0eb0219457641887b68aa701e426d84a68a9b154c344854ca2b301e42049158a2b7135402d8483080e118a8acc4d3094d455e0fc81f100654556153825aa2a7072412b4639893618e28a8c8270fdb20d43f644fb89361602279c4f309f602f241bc839106d449607d8164a0ef449488c85ef20ed453e0e482a30449) (q (ReplayFast.packedGroup 6 0x3e1c6de8039037a032c117826504861d143a18749104620cc3f287330eb21bf48f782b7010204041d68127005e4cc2223d339032a0a2c02b818907124cfc093828b00de0e240de82470e8620cc381874510461ccc37886dd031200bc0719281019608bc04f922d097a179c9a0817100720054033844708d6118c71353418bce12f46c78037002a019c223846b08c63b3a99fc06f1be63a6c13280e702e20914942815ca67306548fdc05723f50236387808d1f2e4174849806d03120e2414a81bd048e1d0c3a488330fca1c0c38e932d1f96032404f932f1d5603ac02b81270256068c86884cd218a14e40a690cea65f01b4073816d02b90236387932f1f2641440368189045e4ce47e48143011a3a9a99ec5cd00650236075804907c20a2c02b8127025602940a6808d21514ce60ca905100ae049c09680eb1d4e4ce41ed9317029242a42b78380a673065402b812701d63a9c00d812d01aa08bc0c4806d0516023499bc1492151023606580730a7214d485290ab099a47b4130808ca66b1bc4411875b05794cce3b3875190321d42997c70f265e015c99993351eea050c72c80eb024e4cdc0a58f9ca66f03ac024810b23d20c0413e533580ae4cdc99c9334a67700f423e8066a67303ac024810ca66f0a2c03781bd0712091c3a188330e061d1441187330de21b740c480e7250205b4065822f0072027c916801500ce12f42f383fd087e11ac2318fe6a66b0a2c03781bd0712091c3a188330eb239cc06592b1845e4ac2999c06f0516015c7c38fc5019606241c481431d3603ac093812b014a068c846933310661d0c91c53338e06027c26690830a7205348454741861e08c48f7472f837a01bc0c88faf0a8a14d47d38fad08ee019c37688310e5e1d048f783b5048d4cc60de806f0e8a1d0c41188330dba1bc43998703002a019c916809f087e11ac2f384bd08c63e9a997c70f265b065402b812700364cae06a808b80e6022a994c057032a049a993c06d01c603ac0ae81711d554c8e07180eb25024c86990816f02da363a990cdd302e239ca001c06f0712091c3a487e50dfa4a040018080a6370a2c06783e1056d4c56121874310661d6498e82b6a50301bc0c4838926420572913d2270e8548d694082448e1f1c3c91a907321723e8c84f8f45051201b40de8187027205040998fdb223a3b0406a931489df1edc2775315a42a1694130911f04861d0c419870325fe16bc88d52b380da4c8a91ac70f246a41748288f871e3e0e240c492b300de0a2c06a923926521d0c4198703263548e60378073048e09140dd82612472400a959c1391f891c6e074818901960e24037828b0e360584957908d02724c9c7e252af8b0a487c09085890e261e1c1df45858b0e161495783be8e3701bc38d88130e8e091409c813304c23f149318e9aa46b1c3c14a9235062a3bac7978f2b00da062411780cb071206f4123874310661c0c3ac92b31ebe4c549588efaa62b03540cc9315263b0f6c0da5315819608bc14a82b704c2498c2d28e4502923d72959c0cb013e4bfc2688f5b0cde3d8291ac295246a3e5c7c98eeb045e01bc0de813923de3dd43998133104639643a2926304c2090a91ac29500da062491a8389037a091c3a28743104620cc399878123de4acc98a83db045e3cbc115901d02660dec1808eaaa46b3cac09c8fc9028216ac854470fa63a1c3c91a905d20a23e1c78f8df3051601bc1c480cb031200dc13282450e861d2441987e50e061bf4040816f1f8a4c6c994d08d264f169498fc14121154c6e14592ff2112050498cc5af211548d618a93191dd51c3e98e9235263a4c6c0368189263e41748288f1f1be60a2c1c480e904ca09143a28743104620cc387878102420efc09c81410b0e3f14992d08b0b4a423298fc18900da0a5498f90931e5e381c1c481bd01d2030401b82470e8a1d0c41188330dba1c3c3998703002a048410a809f07fa111c28d85e7097a4314234c05b08d14c7e14a806d263e0e240de82470e8a208c399822f23dd4c7e7958dff02723f240a090a90b4a00dc85580cb263e062414a822f028242a409c8fc900da239c2d790a725fe130c38092d3243a20c428d85270bce1bb4852806708d611ec232840721414c7e14a85890b0e4b4a98ed07321723e8c84f8e1d051201b40de822f0196099491f8242a6374c7498d92359f0e3e5c6de8f93052a08bc035826524694c6e98e806d03124c6c0c4806d052a4c7c8498f2f071206f4074932382c24c869428246a63f08bc53a531da63a3e1c18a8eeaa63b01b40c49319263741748288f1f1be60a2c1c480e904ca05841229285a50a1c6a98cc06d052a0c547978f2b1b4a08bc0658389037a099491f82468f0f1f943c35317a1260f7484c4783852a06241c491ef077e1ccc4118782a62b08c411790b4a6274c4478f831120cd4c4618a830f1e751ebe3c587ae93d727ac3698a26a61f01ac062826900820202986c02f086d4c2e03a819f25f54c2602c81950652049a983c1c105564bce02c92f2a60b065405e5303838207fa92bd257048d455603b9154a6030a9c33652ff81a6130c04f47078e0e027a90cc4b1018e486297ec0df09aa02f297dc0df25f3135c05e52f78e6e02124edc9c7075e276a97ac5a50aa14bce300821ea5e301bc90f52efa4161bb2372c0710dca4b32976c7170f35) (ReplayFast.packedGroup 6 0x54235844107fa118485247418e3606f4144843d00060c343a08dbd04ca090c3a2822f106b49349734741837a0a243a08745249a08bc1074741848e090c1c482651c3910f638d8003061a10f485c8f9721260a441c481bd048e1d143a3924d2422083c3a0822b216a407402588351f96449475583010272460c7974835861a424c0de90b905223e5c1c482470e8a4934107822b2332407221ec71b000620d47c9909f00da062421e8fc902863a9c18681391e5603ac024909f019608bc144814d029642a484c92a1215640bc10781b922d2403a817d1f3241e49c43ab84c32636429c13080d9011110f6144822f205e427c0c4806d061a3e0475380e7087a06e480781492152012c06a80cb23d248f4913c261011147a62d285af2156130c853519b897a179c2358443214a14e4233443d9f023a9c01c80cb045e0a24107873123e61bcc93884bd0292019c36d90a908d60ff421e919b214940be79581331d4e3e06024932a906b1c6c1448003061a06f441a8f811fb608bc09c814325ce3d1476087312466090c131902f009245a40a590dca2d303ac8b44f81845e3e028cfc24724661e027c0c1bd05120c3497387312466091c121838904c2098c7ba8f81028604e472c8eeb01d6012c8f48703021604a418091878d6a0cfa41ac1bd05120c3406a9187045e4b9c3989233048609841318835205d466e29c8460a30f0c341179186a333012c995518781aa06f414492e70e6248cc1238243071209841318f81106b012c044434581ce20d219ec33d0d160d128bfd22f08991c6e001830d1f0e41cc828905d07120a440c4871b1be64cfc13280c5048a1d143a39233244248443c28759077e453c1f083dd1f8a419c8bf8f1f01d64adc8018235057145fe074812102c205042c393248e373e1c839818920a20a441c4905d00060c3438d8fc507c20ee40a187811d3648cc024824504c202428bdc14b20cd1c6e7c3838903121c6c78f819501aa0a440da923907b61d1c3c283b8a2ef0644957517583221612080c28702011d0614a8740a2db01ac914516180d64bda8a9c05b22e91b9626386e49073103c8bb483585224a02120c06f048120ce06692d89063130c278482b80e24b022cac4d10b29208e14a92d290431324915481f809e45fa40dc05b25f9206626092ca902f01ac9684815809e4962409c04f22c10576036815c810b01ac042424380de090a0b0c06d02c102060358080894301c4250415f80da057a24fc071093d128e03884a2810701ac041424780de091a252c071094909160378244901b20ac40f47fb90561fea3e8c82b0fa11dc641587708fdf20ac3f7474d906a1d3236ec8230db91cae411872a8fd320c495f46d790621b5a3d3c83110191e3e41887a68efb1e3c3be476b8f1e1daa3aac78f0ea91cfe3c7873e8e531e3c39447dd8fd21f723e9c7e90fa51f263f487c88f6b1fa43da47278fd21c9a403c819100d1ff640c87fc8f6720643d947f190321fc2370c8390dc1200641c88008fef20e43fb478b8f16205a3f3c78b0fcd1efe3c587be8f2f1e2c3cb47e58fca2052396c7e50e591f8e40987e28db720cc36d479390661e4a342c8210d091b8640d8684802b1b8400a46dd8dba005236dc6db00291b5e36b8014a29f0e240c48291077144960bf932ea2171354962474980b249d23a1c077233d1cce03b91988e1f01dc8cd4703809e461a253c079094d02460398090843b016410e44ab80f212aa112c0590449088602c8220843f016410f422380b2088a12fc07704bd095e03b825684b301dc12c425b80ee096a380c07722a5097603b825c88c7016c231412780ae049a096c057025904be02b812e811301cc044408f80e6023a095c057025504a602b81288de301d4892416580ea05920b4c07502d1119602d846488cf016c233446180b61182223c40f22d9027e02c914e811b0ab492f40038e1e000c83990b9011a3f6c7d1817f213e01b40a1809f1d8104068bd8242813f03ac0678057024e04ac0d1911f013e098c817814b23de437204fc22f037a0a2412192370e8a1d0c2f3882310661bc4381809f25fe133488d911322b614e4885933b2239023699c8ec11f4642e40ca909f00ae04b4046818b223e14d40a4911c811b00e411780cb01ce06f403682890292447429c853522260eb488f40038e1e02340808f9720ba424c703806d03120a541c481bd0182091c3a2874910461f94399871d0e824c9c85a93291f9605bc99780031d56099c8f7901c82030a2c08084471f0e36f47c98f75045e01ac13281bd0486489c98d4447851601b422387011bfe3f24065822f006e0f840b7814324523a9c134900f029642648f7c301009e460a380c18900da0a2c02b8389037a4c8c123812702561d0c0d188330e061d64065809f045e032c380826505711c066e98e2f029a133471686fd8a72389a223c06d051641447e28df30712032c0b7803704ca48d2080c1011f26414411780cb031201b499c8ea7032a0a2c02b8127025a00b400d80f701ea111c0dc900f028e052484c90a90a7214ec29a90a50d2642ac266809f0d861784380838103fe20c41ed82610eae0ada223c22f01960624036803901ce0a2c0a490a90a7214d485290ab075b133404f82050e021c0c41888330dda1b6c033843f0029040699c81950516015c03784471cb2))) (q (ReplayFast.packedGroup 6 0x1c6e914822f0e353c3e0258e2f81b2022a38dc71b01b248a491b8e2f02863964024922725a138be38d80d9246e033c91480031c5e0124913925e9c5f05fc06780d9037a0a1c03780730286053409c8ed71c8a015c19281a1025a14d429c8ed91d9e133410285ef011a3b6a38dd229045e38bc06a8003048a4b5c71780d5048a48a400180bf037a4bdc94d8139247e1c6c78752fd880e10c238dc3010e354bde0bf80bf014a0a1c03792f70286053409c8ed71c8a0c9409685390a363b3c260847524eb1fa438586ed0f4649d2122c2451ee94bde0a18ed49c5f48a41178e2ea5b345bc0ff4e2f800648dc71792d782864b4e72c929b02723baa717d2372452000c06781bd1c5e4a6c09c923f204a3c3a968c0cf24bd4afe36185749c5f05fc067828700de01cc0a1814d02723b5476b8e4500ae0c940d0812d1c5e146c29c87e90e163b3c37687a308ea49d60339273800e112a91bc003048a3dd41f68f811cb207a40998eeaa45301147c351698a4e0482892c5330b3538be25e8ed50986131476c8edb034a45a2716c53502591cd6022822f04891bf60279124875b101c2344245808a06f40658245246e091402280030e6a029c06e80cb037a0a1c1d686fd24ea48a40378e1302a204fc7168da5267203ac18692a125ce38bc856d24d21591bf61d680cb037a0a1c1f6929b2452065c0de8e2b1b4a061c0a08e2d0dfa49661c283d48dfb01bc12392332522130c2d28e2e875b06f437e925907591bf60cb80cb037a0a1c1f692550dda49646c78e2b007204cc0a480671b4a38b423a83250dfa04b292cc0cb245149560de920f24aa45ee1078247061a389e1c283ce8e6b0914022800324b2065c06581bd050e01bc39a92731c26054409f8e2d1b4a4ce4075830d02524a8497385391c5e47cc8bd8e26a4e706f403783ed253636940c381411c5a16bc2d28e2b1c5e130c93891f325524afa92cc045037a000c0cb8735048a4b141d6473581960a1c037826526290eb66c781471c2509160658045037a0a1c0378003048a0eb473992cb1faa4a6c92c8efb014a02a406c818701d205047f78ff124e60c34973873523e645e493881210986146c2cd8ff2a4e7497c13192731f754b2e03781bd075a39cc0a8813f1fe23bec0d080eb024e04a4950830d0a723fcc9738fe703164a168f9916ca4b30914001806f050e01140de80cb075a39cc0248089204a09f21d6c0e7007204cc0a381491df63f547f88325034204b429c85351fce3fcc0c583ac82bb05749428246a3370e140ae50258096022a122c0cb008a06f40378003032e0354965919b019609140a3925923324092122c0cb1d6e09148cc8e8aa5970354962c19707da06d2960c18702824a4476b84c30b4a3b6295fc20f048e0c34957c38507a14ab6271840708c549d60de828700de38ac87c8265048649d4080528189823f9a122c1bd050e098c122824324eb0d5441ac8350e8907a619281e889df1fa4277525f837a0bba92cc1bd247f098c177523987fe113291bcdd324530994177519ba4c6098498e810085df0a1c177518783f6071c3265183880e45f62438434a2f7062c8b6c4cd24e145a615680bc8fa71f4c34251258602207c381810b0bc203c434983270d820dfa022c0451f8a000c8bd81431d364a6c09c8f1e8e37012408a43e3810249fc121424580de098c0dd8100808b0a1c00180451be6099406283e3046a08e4801906707da091494d83011e3e0e0c361931e848b0fb46f98037032e3a6c0b880810dee495412283850e360f3c05381b48e370c940998f1e87c737cc0628265032e0a1c03783e31d3605c401f80810dee051c099814920ce3c7c8458325025a14d429c908d2106062c26687e887c737cc38d83e320cd110622086f287c70f8c801813f1e3e42e6027915e8e3737cc1f1881320050f8e0628265050e06ec177d23f04850116022823507c50116177804500051036206840b0d25011638d90671f023a6c02283e2a15b062c261879c8e57062c3f4471b864a3e0478f81331d350f8e8cc900285df0bbc1f1814720cd0bbe00182ef07c73e0474d42ef87da04cc78f81e9a3e203d41d183d0808b0a1c131804503760bbc12181e90e561d12001c003061a1c6c1f190b91f2e424c1488389031206f412387470f0a0ee43a0c6d3077d10f6027870323060d1a1a2c17106890f8e21e871b07c61d0484f8fc9215a052c84c50ad9bfe3f241f08f9302de42b48078139028645a479550ad8512089c062804104d245b21f1c71b045e000c38d87411f2610f46ff9125018a427c14483e3262e45f484f8dff224a0f8c84c9317006e06540628289061a083c0db81b9201e42b48b68261028e3a9c075804f02521ad419f82ff03f542b60ca81711d4e03ac38184e9a30e04a21f1c037018a0624036828907c61cc48f986f90de649c4033919b201e48a404184e9214e169c85584d10cde42b28cdc0c5241e1d5c144826925ad0f8e144830d041e084c0db81b9201e48a41f1919aa46b14e4915c48d08cd466e01b80c5051245b4130919b102a3a9a8cdc0c5031201b414492ad006e0314144933500ce466c99b522982e245a68f78ea6a24b427c19e8f2b045e0c340628289031201b407481331d4e00dc00a902f8372204c80744418ebe0ae200ac20f0e6a47cc8bc86f324e2048425e851b00ce) (q (ReplayFast.packedGroup 6 0x644938870725521f943f1824704860e1c13085e925a63ec22f4c1910d9a19842f785e90bda16442c985090fa614b232bc0030cea37ca2c4c28f037a0e240c49257048e1d143a3924d24221e1410a815f077e162432b914c9be7000c21e8f87262e3c7c06d828f037a01bc84680b702fa06540cc90ad223637cc88f50c5a5524c12856c28f037a01bc1c49257048e1d143a39221249a1e1480180e9062a04849598215077e45d432b867122993d867ad84c51ec13c7e14781bd00de0fc478f911b21ba08c40a8813f223a3d14075933925420c3488f90ad25cd420e06d90738092022a7c3c5ad262e3e1a7e2ced5028e43e27c3cf87051e06f483993271f0e41cc06d908324f63f12846c0db0369420e0de828f0712091c3a3878503120f6c1dc830d265a4c42839d0dd028e3b027c3c0db07e243447c34ed989863b627c3c0db051e06f47c3907301b60e24123923321064a8c997508380de04cc9608ed49f0f0fc406d8f8724fa3f14839cec102664a8c7a24fc5851e06f41c4818924ae091c3a2924d1f8a06d40ca819920073d6c2618f5e9f8b04cc18a8e8b04564b9a7c3c0db24a93c7e1c4919f22d937ce2619312887b000c7c3843d1f8a052c0648143029a04e48338e9b21163c7c075929b254241cc8468df3097a130c2669089210614e4244812b08c23f2e190832d1f77104c20886929be73f140bf9257001e06ec901900324f63eea21ec43d019a03048448df3218a052498c443d80064d5474d843d20ce054409f908b1e3e03ac0ca81290a72420c98a84751f954c5621e906702a2422c09f8f1f00064d5474d80eb254242340ca81290a72420c2668f870316146c9ae9073053e0fbc98a535d80de0a4492b870b00264d6e3d1844a887b000c7e580031f0e4d5474d83f101b643441f880db20e64d6c801830106f60e0c357843ca6b706240dd9257098606d40cc908ca6ab036c0a3813320ce4a8c78f520380de0a44901525780de0a441c49256a3f347e41085327a64e08c49aa4835837a0e249968247061a20d29acc4d508c54d5e2448466a6ab06f41c49327061e20d41235353853e0b329a8d1f9041d4d3e338864aa69b0b5c181534b8cea429a9a4c4e108d14d1e1869345870a0f629a1c48708c549669549258a68319d47f7533f89861fa299dc027024d4cde02b81a101794c86016810a9f774c847dd8da502de3bea99ac6f50f7e13c27ddcfbb23de384c0b78fd49f7737940b78fbaa663188c1c15327a64e384a951c19525454cbe6d283451c894cae0d18126a64f0d1475b532589a2130c7d886731f55496692c8246a63f0fac0f45313a6264a42982d30505994a069408feea63b068414f83eb064a0f3a98dc17f030e3bea98bc29f07de065c98ad09307a945ee14781bd00de1e74938924d255245ea989c2cd24664c161308242a5a70a8416652af80ae4c12942c189030e3d1292fc18902fe3f6a92ac0b7036947a62da85daa2db0f6c1f8914f061a4ce498950d1832e06d2862ce9b216b0124717509387ae417616f83a29f9719d48444f97878a02f2797c29f034a4bea38dc1a50e353aae086811501de0c0a703c3ff0895057633280bc808b146c094400380060574022905d1f2e424c85a828f00da08c40a58151027e051c7e590cf1e5e3aac0cb8f81267203ac703830d254204a406092e721a214e48f9818b22da43128b3d22d0e72452e3c5865a811b068402b808c820304a40178460808b05740018045051204047c9909900da08b4065814b02a204fc0a38fc921523cac75381971f024ce40758dff061a0ce41988129254200dc298853921561a4c852818b099a49c43f491f30dda083c03381b908d611c480790a1009e178480ec40d08691cd619c83310d251c6e15691668dfb13842a28466848b17043264101808a0a240ae806f037a091413280c504861d1492686fd1f3a08b4080835525cd0916022815d0dfa36f47ce822d0e36052c122471b9f02051c72c46fd8e6a05fc067806f008a0a240ae8003045e050c0a6814b027243ec75b8f3b034203ac093812925420c3429c90fd25ce4a14878443f89c21182177d14b09a245220aec0030e360bbc82e925f21263e5c0368e0707da030401b815d1d564a6c797818701d21bf40a090cf032e06f414781b50b5e169405380a9219a434492a84c30dda1e7410280670dba179c235843f07fa118c86246fd84561bf480e415d87da065c0de828f01ce05c40a48133219e3cbc192812d0a6a43440c592af02b90f8e2f0869285df1c6c001804505120bbc8f48f931b7a06f496980cf02e600fc1f151e9a3d2050c09c8ea725363caa97fc2d3071947a614481bd25fe00dc8f452ff8286363c94d81391b494bde25a8082a3d3033c0b783e384ca0f8a177c0450e3647a47c98dbd037a0994062822f05dd47a602282890e36000c39a8dff1f9203141f6822f23d23cac192929b1d4e052485492298d860e028f4c06d030e04cc0a08ea7215216bc6ff8037214e47a43f486ed00ce11ac23d84752142429402892fc808b3e1c02290508e37000c38d922924bf497c7e552d780620802968c4d508c1497e0a181391d564a6c797523f85f60802914d2271f023cbc0998eaa8e37000c38d92291d4e4a6c7958f8102723f22914d22902863f2291bc0a7014a0f52914d22702663caa913c3ed03d1) (ReplayFast.packedGroup 6 0x16d491d410f822a006c08750a9854a0f5a853c40f08c542962b38518a143175484cc7ef100910e617b86810bb510be217801f0871420e026902f881210c2801c76b05e13fd634785e49fe71f6c3d984b89fe30b641d14fef8f861fb42ea867f0a253f560fa83089f930b641844fc58d6a15527d8c6b506813ebe8e3926e9f5b09441d14fab8f8a1de27d3c5c10c8d3e8e03680711d8214147cec7d90f8a14527c3c2a507a93dd63c987b89ec317142e180329ebf0b0496e4f5d821205e27aac75504dd3d1612886489e7709441ce4f1f858e19da77dc2d307253bae0e182589db701c40378ed69db30abc0d483f69daf16dc31d4ec18a0a1602753c7a1246247cc3ce800b042139ce03980d50179396600d81fa9c8b101c24284609c574ba42f94e09809a022a1dfc389077d37ce180804f0401374e06680c1019638226dec44d106b4bbc033479f8332037497c46738a4e20843cf81208caf171c32345ed85160f849388787077117ae2f590c908fa42f22f5c47108ee43022f4c1650036022a2c4c0f3265105ae0cd816a887b066c093427981da07a60c983d2802b031c02184b50109000e00181e920a200547e4814b0286053409c90991d4e42a47958279045647bc8074279a536427c14a80c91f2605fc03682791bfe00dc9a580eb254242ac261843d0e0909e694d909f052a3e4c0bf806d2696012406b80eb254242ac06484c30fd21bb421e80670076403c13c8088887b11ac23a90a50a724afa00acf9300da005484c823102a204fc0a390a91e563a9c0ca80eb267204a4950851b0d6a14e429890ab214a062c26690831bfe00dc2c480c10879162623a934a887b019c376920b0fd2112c14a83fd07fe427c850833100a2124c34985df086900561f8843d0b120054115900f060247bc1c18f2b0d8605048544589819a16b4853401581b600549518f2a802b3e4c21e85891bfe00dc1f880db00da061c074902f002a434484f4015852a00522c4c3f101b601b493190d104f24a8c84f900f1e564a1414a81b9007603a400ac315002910f675381331e56036c951434580da0a540c491f483d3000c21e81e900c6032406680c1268216b41a243e589ee4cda1a2ce2b068a420c7e24345868a3d6c0a085ab22890d167d5828f244e20d488d41e9887a0a3c0de806f000607a41a28f750296050c0a681391f3a39647d68eeb01d64a6c9508fa31f5e060c1f28fab0b123e9c266927123e64aa43f282470bd20edc3398fb10bde19822f4c28f249e19cc7d845898a7212240958fcb25a10f960a58f9d0286396409c8eeb25363e8c0c1814d1f5a03ac9508faf051e06f403784c324e21fa438391f325521edc3f182470bda4b9c18683b70256146c2c9434583d2000c21e867506890e2e2e7933c868b0a3c0de806f07160a7c2f48345014a05f40d081a50b1204e479d900307c9162614f806f1b7a3f541f2d27107d643121a2c38b0bd20d14147806f07ca17ac075929b025243f47ea90f90b12061426185390fd243c43db8475106117ae2f4829f051e01bc98d85eb02723d6c79d90031ebe0fac3f4917b0f6e019441845eb853e0a3c0de806f1b7a3f5493883eb24b10f961c585e9068a0f94075929b254216222f4c28f0462052c96545899faa053487d43e587160a7c14781bd00de4c6c1f292712552091c1c285e9029604e42c48f3a8bd306f4147806f24e24aa41238385053e3bec09f8fd50b130fac1ea43e5853e195c0a581391e760fac1eb83d5063a0e8a1c5c345051e06f4037925f07ca17a408b80eb0346162488d8fdb223e052c0a684c3223a49c43f4870723e64aa43db87e3048e0e2c2f692e7245a0c34353831902561dbc28d85390b1e444c2bb85eb103917b603284f08b1306f492b85891b7a0c340a6812b0bda14e43a3c747098613348994747a28e130489b45eda28a130c8a445e9a4be06f42f692570bd204e43388f608e8300bc07780f108d21cbe304860f0d2517a60de828f0712091c3a387851df60c543a0914e87cb497c14781bd00de0f94075812702520c342f4858922363f6c88f814d098644743f485390f6e4af48894589851e06f41c49257048e1d1c3c2914f1b7a06bc33885888bd3497c95085450bd2495c7ed814d223917a6940814d228a130489a43e5a4be0a3c0de806f0bda0e2492b83e5200603a409c8315256645dc7f943e5837a17b492f92570bd20f9432bc4bd1fde3bec26081411fce44947f845ed9fb604e47a245e9851e06f41c49257048e12f43a38785229e0c5477d8f5b029a13047ae91251ea90d1633a81bd051e1cbc2f4931f0bd2497c2f69257068a068c32b81431b7b3fbc2618ff2868b12f42f480571b7a050c1a28fef1ba6131403980d71fea0a8405e4dbd897a17a402b8e731daa195c0a684c51dae3b6c95082a1004e4b84991472f8e5e051c0a18fd48e5f39cc0a58eb68caf3b6476a45ed9d82050c7ed45e98bd23bec0a18e448bd304cc09c8e7283d310f4001865703d239642f6908d01b602dc0cb819503323e8c7758faf264a17a22f6c28f00de0fbc1f890831f463e746de823102a204fc18780371f5a3bac97380eb032a47cc95081291f5e1cbc29c9271099a3e9a2f4c28f037a01bc0c6931283d3036c0a3813302923e747758fad07e216bc2d28fab1f5e17a40f48fa28bd3130c14781bd00de)))) (q (q (ReplayFast.packedGroup 6 0x412433883eb265e19d482b904d1f7e414c26582992431046603b807526f901f645c933b015a00a410e8261003201dc03a81ff112a01f4442885d11b622d44ae815926f901f603b80790c960984014801903fe02b410e807300d201d4317883f10e6222445a81e503b222040ac8db11dca3e0c7c9807d0236046424e86dd1f2a0a5c265879c916b01dc03a8f7b1bb60fb445a462f80ee01e432580ad0052087403a81df1ef6403c7fb9013117a18bc2eb87f50eaa08bc136489584c200a400c81ff11724cec42288e5015a02ac03b88951b661b441ec897303be402a6d9c261005200640ff80ad043a01dc03a83a71b66077c42e88db12ba05649bd8f829b6719c49b248958da2225245cd33b015a00a410e826100f201dc11f88b907d64cbc9a78db29c0736646d783151b6d36ce46f885f117a427c03980751ede394a4a2c1731dc122e605680ab117224de1ec83f6917308fc1308073004e006401483ed126e0e247018e4f256e07ec45c88bc926f09840398027003200a403a8db31ed64adc0fd88b910be251449b810500fe35ea7c6c0ad0052087403b80751dca3e0c7c68f91062a3ed29b2c0ad0052087403b8ff7201222d47dac22f10e537e603980771bf205c47514e0384ce098c7014e6d916a376c4234e6790a2056449a4db380e601d413382631b65393e6f08265202d372603b8e4f1b9205bc0b88e669b93393c03980771b0605b46e44ddb80e601dc6ed816f1f6923d6039807700ea056403f8f6b1b66098c6d848bda6ca217a45cc079003201dc01482450c9a07fc3478308905f1f2441786bc916b402c78283151fed22be2db823f0c6d22b624d857a908b009c00c837902160d2499d807300ee01d442288af1196211c45688d505a60bcc3b487c9116a4e3c28288d8916b22f471c83ed1c7d21164228105020622d2422c845020e2152457c8af004e00641bc810b11e222e442a48af804e00641bc810b015a00a410e8349267601dc03a88af1092211441f82d505e61d843b4876d0f9223d473682d50272053445e83190cf61452736ce651c660c541178e6d07d639a247ac379107e009c00c810b00ee01d41f68065109a15cc9c39388915f009c00c8379021602b4014821d06924cec9c688af10ea0b4417987690f9223d41f883ed00ca23ac2b993871c6e08bc71d5387a70e050418a8e9e91eb01cc03a8e3911ea14149c7c1410a294e36013801906f2042c45c4e399c6235e40b78e3291734cec1a48379015a00a410e88b90ade38e29c5c48b08c538e699d80ad015601dc03a83d91c724e2645e8e3e9c7301d49c383151c724dca9c3c1411d8522e616a807700ea22e41798761270e22f408f831512a238e60ac8e4c917b38e41c48e30917301d445e88b902b2047c718538785aa1db43ba838f02b225448e1c6a923854e16281855d0a29239699d88ff11ca218c0ac8962a7071aa408f855d020a14ac8d88514a13f009c00c810c9e5708fc24d909f1e560c548285381893618ea9bfc5151eff0bcc7bec76b0f953dae039807700ea36b47bd82651ef9239647288629dd30c041bf4ee380e601dc14048e5869201e400c8077005201d4774826111ca3b8c0ea9247118e0c040ff824512fa08fc7c883ed1c9d3b8e4728ee9015a00a410e888f00e601dc03a937f1b5a3dfc7718f7b04ca0fac1f681391ed54dfe03c807700ea077c4b6824512fa08fc9bec22b1f0523969be88e49dd323944538ee926fb0edc4c2537b862a08ac7714f6fa6ee0c547188ee102e63662774c07300ee01d413f83eb07e23ba409c8f6ea67702ac99d53798bee1a4a9bbc07300ea3d9c72681731b5d4dd63f885d49ed3077c8624e4f80e601dc03a8db11ed205cc727537392ce0edc46c53718b6e175a9b4d369108d4dbe0398077058e09fa9b2c15912bd394e03980751b9b37347294e219d8605c47104dcda6ca39b40b88dcca6db1ddc3b74e539ca63dba9b5c07300ea3db46da81731ca14da61db886891d31b4447453678d5a1b126dfc17302da36fa729ce5302e636da9b2c16d02de36229b1c1711bad385e75d8f9f02e2385a9b0c2a30392087a9afc29d26812ac655e8ab108422a829aec4e122a54d560e781d10d254d2e34981d107454d0e037828724e14d060e0821ea67b101c9a1532f81b60fc416653278996100c2f78452a64b17bc228532380e213243f4531f852a06443ce531b8a8210442344e1d895e12d470e5319833a0e641e9531781b64c560cb80bca627036c0cc80bca62343ac23d9100a60b3ae423d8eb2a5f3138c23352ef8536191c12c52e9853609cc970c1c304ad4b76017810ca5971b5465a52c199ae1b4466a52bf8a16150c2098692a56716dc2ed52a380a64072942d175017a01d41d15281896212bc6c5527d8f8a201292fcd93028235e292cc0dd01aa364241ac4c108ea20d4228523b87da0c341e882d906f5489e2588082a40715e424f51f588fe11ec7a951ef809e04428cfc613044945de318865ca2eb01dc15280bca2db19248c240e581ca03a46bd514d80a600ca8a4c5c9228f1acc3495145850e06ec1318242a26f14cc899c4e108cd429e26d90a6a24b06741cc82a5079d447e1cc870ea23b1abc1ba86c4a2270f0416f839ca1fb0a7c1ec50fb841a0d4c83050dda0d60c4479150c58b6a175a856c7f70fd542ae3f685d6822b) (q (ReplayFast.packedGroup 6 0x4e46be538f8f964e363b582f8a7133ad423a8eb8a6fb1a443458554a6f711dc23e90e4a6ef11ac0128021002e10c49bd810d26ed4dee0108017021a016c23b847d1d894dde02d8ed308e23b2a9b9c47522014dae23f90f2a6d306f4102536585f24d3e24e85dca45b0a3c916533ba49a0842986c2271ccd239e36888e6a58f3f5c23a8fd29fc73f8423a8fe2a587008400b810ca43311ac8fcc025002e10c28d7c6bd0dc220928a5c68d0d0e1542850d0a1045608d4847867520bd42868029047045e19d480f50798ec60be27e8cd7d030235e279bcf3702723f427b9c47121d136ee6dd8f7302e237426ddc17302da36ea77cc05b00ae3be40998e70a0b7078c2ee50538fda1f3a826c5b50fa5412600980051b7940562da85d4a01f140c294500b858e0fea804c47508f64392801c47508f63b124a1c0571ed521f64a1887ca003041c28c4e6d8d5e0dd47364ff780b2015c0a0814d1ddd3f1e2908f029f6b400411a905a9f2b0bcc7c8c49d0ba9211e42390c49e233c4409c8fbc9f1b08bc0a48e809f17016402b8f839e4604e47e34f7b80b2015c0a081491c6d3dbe16881e10b6a43144a9c6a723ed250e4a1820d11a1235e4a988d7041a21fa7b5cf6b029604e40a18e3c9ed73dac735813f1c653dae09981471de53d2e10a871102413d0609c81431c8d3cae13982cc9e53041c93787690f924e12792c2c703f53c2679c81391fa53bb643f811f10dd3b96117822b20293b867fa83029cdb016402b82d706851f4e35287d30a51399e14482049ca71b6410841d38d1a1a440e94e5184be393e16f839e9c63066c70cc5390251380e1ff846f089537e60dc8df7852e08426f6c4eb1bcb4b1c3dd4ddb816a118a6e4c4e308c536de30393409b6702a4053866c9b5710242534da7851a03143ce4981a3aa08724b9c57902c1257e0c88299258525760c380e9024125560c7927092a30fb41ce49458a1624d620b869291ff0a3c10a48f9831a048247bc24322961d2a08cc1190cb523ce1b5836114cd23c626f863f082e12b23edc8070fb523a6400876091cb23940818107142923964de81051741237e02c821f005202f20bbc7d502ed236e03f887491b31ad434948cb884614643e387cb0fe21dac2ed868105e9228e21188a18b6e175244fc67b0cfa4dfa44ec4210ba922660cb9174912f1ed43f948818b82092c324442d8b6e428431a442b885610b4019487582f6470428b487380364c3242fc1df056609c242ec04d0121215e831847120c9215682590670c6241ba424c5b70bae211e80187f4908301cc03b81f5050120569b78002862347e4033400380d2000c18888ff1132232c99d80ad003200a410e887506b6205410688f90c3223dc0ff81df1e12232c05680ab062a0f648104815913201e4039801900ee00a48258def20ce099413390591ff619d40ff85e320d2418c25788ec8623000c4658069267601cc013801900ea211442488f3062223c40868854862301a442288f31102232c99d80af015a02ac36286ab11b623e433683d9120623ec329811f1e963d041878f24800701a499d8847062221144408003113e210436288db102a228a420c84100e6009c00c8075021a227442ac105023e16ac71c48158c5a4cec05780ad01561aac450866d07b222a432983b71e96438c1899078800701a4440933b015a02ac03b800310aa217c11f83d910d20edc40a4855908a215c03c802b004e006403b824511b62174362857310aa04344268435023e108c72081471e6d000e0348881108a4cec05780ad015601d4001815910e61b1446d83d90b36225c46c823f12aa161c4c048d980ee01d47c78f83061e3e42439c027003204342d58872800701a4440884500f201dc03a937311b208fc001895f11b61b142b9807900ee091499d80730056006421a85a912a224d408f88b491b701e403b86870c992366440933b015a02ac03b83d9102923560829384902b41347948313212d0c46423881500d2229c431933b015a02ac0398075127a01fc4b181591b3236d418883d91b6d233e0ef85dc917b19d41fd487380ea01cc439937726d60c4c4a28e309173083471545718ae24d9a45ac8b51b4e12bc6d148b5896212cc7a848979f423bb41898f8a912b38646d583131bed2206056885b80520872423c8d9108e056444b807900e600ac00c807700ea2354467807f1b6208fc46f824511b610dc42d48458ade4d9a40ac8e9108a2052439cdb51b320c4c6d7485b884a36e2422c6d110d21b44422815912cd2116368933b015a02ac039802900ea08741ec893f00fe380a342c6850f92144a41fc7c90d0920a67358e5102de361a034c84511ca01a49b788158da222a2317c5d7093b1fc43b341e585a246ba0eec2d105e501a642288e500d21b4448141d980fe126c6f241198fca49c203ece6302de35fa034c84511ca4cec45c807d00d220fc08c909f1b91046641f83f107da3e340ac888080d301e403b8245015a00a410e8261069201cc034881502320fc41f68f8d117a399c0ec807f1bf208bc6f641d980f201dc4238f2b10b504666e4884726d20b5434e838d0ef220a442a85690d7901a603480ad0052087413080771fee04641179008823301d403b8f7b015a00a410e83eb265e39b2034c0ad00520874130807900e601a403b81dd023208ac8288ded046a) (ReplayFast.packedGroup 6 0x232c17c8cfb0ed215b43e493df1aad53167bf93dea9872f3c3298bc6a9831ac422c854aa42f485c57f54bf8972225c2ed54198eca5062a5ec7f1114152ee25c8897114152e63288676a96f012c04854b5820e0bda4f2ca0f0da62792a59c2d106a20bc2a58c6d1138524d620a8934a95f078ca41c4252905505e6438d19222616dc0f1862f29313e4636886d502122c645a38b2b222616dc2128b091f22505a9d1c031003e4e8aa49c0bb0152524aa56c5b90ca618d2a55cb9b0da62dbaa54cb77294f1b4c5e254a580fe12e2a51c6d1178952863688d42a93f1b445d4549d8da228e2a4bcb4f292e3092a4dc76b05ed52665958c01292f078c16882f6a92b0b7c1e0839ea9270b34a1654918f6a12e29d1c41708124e8aa47c5e50c4a10c2a46d47d28671b54a19548b8fe61fd43b587c9290e0bdaa44c1e11539521e3418516a90b1f2428c54839ef2225c25c5481849a092416f8e51079a5112a3fc34d153551f651d86d313e551ee64286d31a4539ee36886d5190e50d46574e619cc239ec0b78d96a85b134ca16547983c243124dbc9b7137251de2129194a86b1094a1a509382ca424aa3ac2df079a0e72a39c3a328e30e74a37c19d02c951b61568676a8d70f843668916a8d31ac430b54158d525052a33c35106ce29e2a32c0b907ad1fbe40287ef1141329e65386d30da23292653cca70daa3592a07d1bb0725499e93386d3281d499e64a86d51a89490e92186d324cd5186a3094638daa4ffaa30cbcf0da62df2a2fc02f003e0442a2ec01f0401516e2858032a8b315bc356854aa38f471c97f54258b721a7ca1254578a2e51563e487f2a893137c1539448a8a71f6c2c0544984be00c4256463d8a0a16e434f863d100a202440687dd059e512476054518682513e0cd80f302c95136413944b8ec61f0c17986830a2951260a9839ea88328e46a18ae71ae651046128109041a39f2a23d1c102f55116349839f0d5e0f5aa21c6ab0c2e1a4c16f8748a8832b9c0f08d6c928b105401786ad0aaa251416f8126a87f4594349543d80660b9ca1dc50d0d25509e2db9427114550e62828ec12372144aa1bcbbf286b16dca1385d4a8671b444fa54318a1a048c7e24bbf94c22ed45e28bbf16ba22e628285b90d3e194c45c542f81a64822a16c4df0ced50ae36986d518e150a677d91c724d5509e84c863aa84b505431e542399121b4c6964c919a861b4c648463d8b72194c31e5421901a201431d541f8756319aa0ec1c30bc9506e2119196907f16d441f541986960772a0bc35103b93afe7588ebf0d9a3af2a0ac80d1009504e0c980bca4d349a45e65411a71e1462a07c6d1192550365d486d1174d502e3688caea8130724151825ea80f286c3688a18a80b1a0c17954038d2e1a745b2540196fa4ffe3688b7e9bdb03346f652578312495a6d3c06b1b4d4ff606982bca7f7130c2c94835819a20d2339c18f0ce50efe14883be8e83138c3a046e5819a1b929fcc68f073d4fde0c98164a72f01049cb4ee584623b924b9c18b12e523ce1b788f2a64b133c99252f7818e4bda98bc29f262d4e0e281938284830a4412053f581a220c2415c4c7105516560c88594a49f0a4c92753d583964f529dec0532779127e25f849ea7e7067c0b2427581ae09d29cdc03f27354fc60ca81289c6303cc718519f8556467a21ec0f30879205e0608816a7df0b641ce49a7833e269a7bac5fb1ee91d0e32087428e030a8c38053ed8bde394a9f5c06d00de3bea9f4c2a701794f9e27085331c894f961cc83f6a7c7070410e53e185be0cfa9efc10727094f763f785d6a7b70a7411153d9805a006c10053d7803600bc21a53d5863e08829e9c1c104414f463f4800d08954f3e3488342a79b0fc4846536385b20e7a7d2c0d9011d394e8248e5291ff06f447f4f79884a4aca710ce211f4937066e093631ef14f2e352869b0d4235d29e4c0df01b616c29e3c6b50d6611929e2c3a304e646329e1c36f06d22db29e0c42508462a7a9dfcd3d084a346a4d3c0fb07a5268e4d189a7084a26929dec2732777178c9dcc1c303fd4ede0328ae8a76b172c01953b3880e4b4224fc401095e127a9d8c3a307b14ebe2ff8dc88e670724399501b852a0c3c90e4fb59f6a08bc80d53ad81e647c29d5d3ab275a267c0f089a6a75b076c0ef89bca757261c4cb81e31311486603c805706760ccc8ea8693082e00ca8fcc1a107ad3f86128827c9eeb1a1c34691d51c070a7410f427584ea01340444479827e3922213c479096a031c26083ff084e380c91887bb09d5109e23c84b50086031c2ae84271eea13aa074c06d01d2061c9004df78bde37da77cd2191fc247e477c53a982863bfa8fcc46b00ae11dc23891f91ea548662d48ef91fc2486402b847108ea3d427f0c1331fc14e9e30c8434a74b1414289530d83724c329d1c1fb0bc94a1e94392a926854e861869124a73f143c3494dc182e605b46e04ef99df23f84099805b00ae05247ac4ef98b563f849cf80ff1df14e7e0a18fe0a03708ac80d539b82e64e6a9cec06f037a1b6a9cdc0c301054dde35a83469fc34ddc2d48fe0a72704e47214fe19fc211ec9c9937700ae016c7ab81390b563fa29ccc6b10aa94e5e13480849fc34e4c90c937700b64e5c2d58fe0a72f016c02b81391e994e5609c8fe2a72711d4238921926ee4b0c2d48ec8a723))) (q (ReplayFast.packedGroup 6 0x25146a08ca30c3a301c69d82250c52334c5608421191d25162bb863d294120ee31e85770952137c2698f1f192115de2bb863d230a126425484ab0176134c26f8031005e007c20a84170812187465182250c46322c3148f1f04b2080c5d084df09a63c7c31180b9093232c441d8d331662334467f81e30842251241dc5b90ca61a7ca568805100e1fec41d85f30be251645058165059e0e8440683a70d9e148c601820d157132c669c8d05166e302c66b8d3f158a10840f18c8f841a3ffa645c4a90aee12ac20a8417230a00bc31e8ca30c3a02e405d849928b2424c0b2823d288a508c1678cb10da6322c6478509284932c66988d39181614242db94151dad328e16f86af0d252e865d48ba117262e8c5c194ad08421fba2bbcca30d8e15da4dbc9b704b11b1e25484ab09a6137c78f93a28aef328c31e84a9095602ec05484d309be00c4017801f1e3e080c12c8089281a15dc6a28d371a062cd40f18a1900fe37a43638dea8aef134c26f9113281a02a478f8089040602e43688d311a72341459b8c0b0b6e078c16883510d3a059450d82f100fe1d846d68de90aee1b82651c63d24cd2bee3288a39855e19da518c42529c928ae2828a298a063522505c165074527c620f943893cb1094a1c4945a07a1b1c81d48b9843a185a31ec9e50c46279445c863d230a27c44a294db095212ac4e089ab1456282c26f942d0062007c20481e3084a1d24101861d206a40f47ff85ef146127c65a788b90c7a12a451c84df1e3e1b4c4f849e58c7a22e451c86d1146d27460838514936f1714a0e48b9969e2bec31e918500f2126425484ab017602e426f8031005e105431194590c3a27944a2825929b605949d591ad074646fc167868b0d8a155c45c85b70bae1fcc3fa87c90ed652d44db48b993a228bc5118a291172265a4f2cf1f2126279411e9435145e1b4c4f64bc1869a0bc257dcca317822bea651c63d194601e425484ab017602e4a168031005e007c2048259040632ac6588a3b28fa444c9d589d7141a28945168f7905a21a8c28285b723ed32c6368948d02ca4eac5078a2f133a46b4212836707d6408a655d4b11389328e31e8c7f058e523264dcd6f0da632b263fd42d09512f065a784a9095602ec05c84df285a00bc20b84091e3e424c13985e4969f134c2544b43884a3fba59dd4bd0f8e144a44ac6d5190d18f644a863d15f74e8c255463d912a18f459d8b4f29b631fc5a18afb021212a425580bb015202e426f942d006200bc00f840904b2023c0b2820302260e8431483ef1cc21b1c7488ecd03c24f0257dcafb095212ac5cb80a90062007c204842500fe023c1018de303be29925a1cbc11686042425484ab1a2a02a426f802f003e01fc04781131b2e1b1c6ca4c7f9ac635b45e685050212525c3b487c90a2e10946904b4f8c7a22549348109169e1b445a68d6b095212ac63f8d1e969f18f444a9269021235b45a784a90956348463fc0a9005e007c204842500fe023c0898d8a967722544a2d4930951225631e84a909a6137c78f88950c46490a44ac4ab005e12a405d80b909a6137c78f9093003e044c0b28417082a18f48c29243285a51144a294810c3a18a413982cf0d16260444a86d3194632ac63f8c9b196214142ac858720992256a208bcc8c7b18f473d88950212461403c8499095212ac05d80a90172134c26f942d006200bc00f8415082e10249d1808f04b20594089949322260e8c8d687490d160fbc30b8e610b622cec3638e791b2a05bc72f4b3b8212505c3149459286e04bc2db8e391676078ca7285d7084a526259dcb09023e2ceaa0bcc2715d235bc5a8834d03b6531a7c8c0a901760b3231ece7b112a461424c84a9095602ec05c84d309be50b4018802f003e105420b84091e3e05940899093047a09cc2f294170da63e44a228945288618a416783970c7a509c63b8c7d0a06509231ecca10c7a32a27c8d47b15363e446565417895202ec255802f0172424c11e81650812105c20a803109be04248c28499282e2514a4094430c5250dc76b9427100a2feca0c8c82a86f34646a78d6919e2111420f8ec4a82f51ec5748d6f1f2310940f094e49cf7225473d86d50da2042424c84a9095602ec0548031005e007c9d1808f040609640898f91282e01fca578d7f03b62b7a73dc499095212ac05d80b909a6137ca16802f082e102478f9093047a09cc2f28e7aa42f03540444bbf820a145244ad4e9230a01e424c84a9095602ec05480b909a6137ca168031005e007c20a841702ca022c0899437274609641019493290652548d683a3043a0fac1f782cf0d16185c5df94a928b204bc44a81051cc1225636392170ca62e545af807f112952a65cc8afd14ce530c03f81df1bd550de0b28f1f28c252ac8499443288a188ca40823d059e52a42129436a9d31ae436894612907126425484ab1736134c26f8f1f15fe4e8c534807f178a077ca41509382ca424c1d054e78da631d27bfcf7f0a315396084948b256552663f587f510021dac76b949929c708f488954e1820e5216a4287f2a9bf109445054dd83c22942a6dc2df22260f0435783770e660cfaa6cc6af06ee0cfaa6bc4250ba9535603f89c2a9a72e6c3688b98a9a30b4435386e0923b3be448e54cf85a20bc2a66c6b30685532e06d92550599532639993e086bf0d7c57454c78aae) (q (ReplayFast.packedGroup 6 0xf4a72cc02d1cb1422e845822f219d572620f8d12ab8f102401955c5881250b425355c386d20dc453455c18956170cadfc4090bc956f600e8031291d4ea69d48e7702723922addc65d0f161e22adcc2c7050556de15683d8a75304cc9d455b59fca56ce0a18ecaab6313243a355af86fe402aad6ca690da2299aad5c2c704fa0fdcad4c2a504bd090e3188242ab4f105425355a586860cfc0d08128a86b2364ac19434a16f42dc117906aaa030294a8055a38552087aad0c2ad0cd9567e2708462ab0b56145a8559d98e20ea4613559b8b823e9c32681c32b01236616b88d889d313a419e559986da0d5c53e50c7a17e11c48635105a1c244143669106945353f45148d2eaabf17bc5704ec3aabe3b0aab4c6b32ae61a4aaa9d5532ad1565e1d58bd0ab2b101cabe4cb9986a08fc65c559394fa2a2c1d48a9caae3076ca144a6baae229ac536559184ba56047d35555aaaa3b947fd558f83b649aaac6c3432b1703dc3495589958a4e9456b558796d208fc5e555859aee08fc63855838d6a50eaac0c64d0cce095aabfc381060555f616d82dd006555ce1709572aa8f01640599546aaf70c8434955798172118aabbc53b2aeb14c434948f386be1b444795555846a5552ab9c2e3006555c61d783b714fd55be77c8876aadb0aac10f467b8cf6144aab5c20d20c155a661983b717d1559e185830905ae0e02ab2d06b045640a2a9dcc6f0ca631aaa9cd53b2a71558e35a850d05c61a4a294c5090b0e14a2ab0cc5924d62ea273dc691067d0d7eab08e7b06be2f3aab0ccbb06d22dfa73dc3631cf52f561d583af17a9557e0998f46aabb438485b83e11fb1556e1ee83df1f9955661b08a68aaaf3ac40a18fceaaab3b9482c54f18d6e1a4a615c0510862044416b840c91e753c4479836515350d56615835506d629ea615cbe906b22a6a5f0cc2b076e2f82aa9c3af07562f6aaa8d5211df2553e368892eaa9b37ac529835514a9552e07780f10d25541634b9504aa93065c1ea51c7a4d60eac8e35257837a495aaa3c05701620f5419e55458b3204942aa4fef87063fbaaa1c6991aa553ce89e94f2aa833f640a18ebaa27b0da489e4f9787863e5aa9fd5410ace54faaa0cd2d0ac2335a644cc890ace5502644cc890ac231d2a9cd539192554ee2b4953aaa83157463b553f8aba3382a9ec017004a016c21b8496aa77158c6445535aa6a159c2ae8cdeaa73157464e55378ad215ac6694b2d8ad2158c59655359a56158466a55339dd64fbaa98cb350aba2ce29a7d34f05e13d461ae8b649e9b3d4423a8f4caa5f0d9453d46e78d52142424d85870dce4672a96c5512656152aa3fd47f09f554ae05380a507ad54a65a481e3178d549e0f181e1149d54962038464aa4713dc27f9284aa433be4495519d8b0e4672a8fcfff0d7954762818ac6aa37047c79f55198d72499aa8bc29f07ad545641386bca33b14248ce54ff884a53fa465c1071195544e3698c84aa232c5ca87c6d316a1543667d950b8da63202a62d4c5274946468c89038aa13077c574550785a24dfaa82c6a10d463042a81c7a90f711f4628487d0aa0302a42cd54ff8846331aa7ec5050a1234aa482cef9120953ee2dc86369917322c1ae8b5ca393070c8e454f98d0634d23edd1a707f515fe31a87db0afd4ed635886930b9317249da54f780a653d6219803103fd0d7e1af8cbaa9e735b4a78c8f316f953be157826ca9db142c2e4883aa9d7142c8a4478fa50613aa37bc78f0ded1fbe3f794aea50f0a1c94347d18d521f42a74c38122e153767be8516a8ff51fc9595423a8461d823e8c11f0fa152f60f194bca9930b441a79416a98f51547bc537f820e159c9bf47d18fa215f259dc503084a157459d54c5a8aa4aca375c6eb0fd5530e37087eb26e14b2603c92c8a97b537457f54b58b6a2072a58c1331e6137ae1b08deaa95f16dc31b534ba6963242a55c26f29531d543fa54a1841a17ca3e8c7d10a55526626f89350959525e76094938fb618d2a41c0310a1d520628b9455114112de24d84b69a4f078ca674c05980a047c693547fa36e1faaa3ec425274a5116a2a85dca25b107c897912d09623892a21c2d10a0a4dfaa20c41f1efd50e60248110a86f041c7bf54358a16455aa13c4dd095150962858692a84746dc2be4bc185a2076c5e0541d8e665066191839ca1530e8c854839ea82f041ca625415893652b29e1c41f232d1e460e18d488daf1b5c3c88428a61b107c41793a4a37f1ecc3e351ab803a00c421849f1893627c28a3c5bf228d44f61ae8a5306da2d4a898d3c3171e0d84640504d9df222c281ece39073935b61b483611ad940ee79f81331d753ffe34b869d0d3230827f7c129067939ee5bf836d14d139e61cf83a100ee38e272fc07500ee0e8271cc2e505ce00ca6f5c34f06ca29b26b6d47f17d1352614d82589a7710242564d3583b60bc2699d113078253223e8c7d10fb134568988471227933fe03f81af1ba132c635985cb0d25301e3468689180d32461d1839f054a0962647c1e11495322e1a8836714ed301e10c8616974302e40b24b338d1e0e72598c2d102060d3c8d5817895831b444e24945990e01fc58c483b8d621a4a3fdc62f05f118f6067930c8aef20143fd85f2840712ac41d93a30c7a15dc680883b16662e942558409082e105400f8031095202ec69a820303c6) (ReplayFast.packedGroup 6 0x56447d4dc19b82397282ec01900520802454c6d111513d9624d94930af5395e13382651d0112ee03f84ba9c973f3c09c8f349b8b01cc03b827e80fb01f47254dbb9b8a3d940b88e6282af563c99995e882ab05540ab9200927f01dc03a905c920705c46e348f59b76395a454c90312ce24fc45488f510d15bc603c80770c99205672f88149fe301dc03a8ff0a5db20849768972addf00c401782e8a7cb4f9413f56ed8b8200bc1288f45048a5bae26f84a6add301dc03c8244adcf09447f096e585025b8e06b808aadc345c4ae7804f2d7d5b7e9b08f750c915b763688b90a95309c4a5485daadaf5b5c5d356db86ca2b0ab6cc6d1193d5b5e2128b98adab1b4456256d3945e07844ce52d780a64b5c21a489783c2266a3ffc4bb112e1772374c6e90ffd5b463688a1aa3ef094488945d58b6a47dc2ea56cf80260842b66c5b529a15b2e0e19656ad93286408389c2ad8f1b4c6ab56c5820e2f1ab61c107171d5b0622f854ca3d7034c8f554538d660d1a2bfc57f093618e433f94528aff126c2bf56bf84a209540ff54a18d4e5282b5cc1e1069a0b44424432f8c2e5ae41978692ad7b0aa48f0821d03960c0ab5dc533088d5ae61548980ad6f105425656b588ee40fab59c04901215ac616d8302a18311ec8605583ab0600cab06c4e52c19195e27284dd0cad40460cf9010ad5f083416a8316ad5b559c1c155e58d6246ce29889808dd714142db84250baa126c3754f6da32a140c8d948ad8a1222b273dc5c72bc936d673d8db502e23db2b55c6630cad39ee0b98db49b5f05cc0b68dae98631a2473d4be7996a30c41db8be6ad530aa410e53ed899e4fb261ec23f186e126c61e56a78182019ab15c18301a21c2a7b8c2a704bd39de353820d2c55373e26a84669b7336e40b8816d1b9d36e66dc81731ee1395e72b8d8c9b97372c6c04e5d9b2639740b78e76ad4b39540b78e6e9caf39c40b78e569b9739340b78e649b6b372c0b68db4ad472b7453381e3149d5a860ed81df17852c16b508b5d03b62c12b50c1e103be2baab4fc6311251216e42d80bcad3b0c041fd569b845e3c8a40fc301103d5a660a6814b02723cfab4bc14d02723cc2b4ac223043e0cac8ea4a038936280ab49d35504ad5a4694b8a04ad1f13746d5568d83924bcab45c6d1159d4ece2fd86928907120c9d94d3b89a634eab44c2d5071d4ff60d1812ca3d70a348f593fcad0f342c08f8bfead0b04c409d8d868f2f01bc143826323d91bfe3cb86fead070724151821cad031aac356967f844602dc09655db81e6576ab3ec4db081e11a2981c1fd260659ee16b8373009e0c12b3ccea7089a59de0068013040959d67ba935f0bc959ce2688660ace303ac095566f8556088a5efc1a102590d8eb378bdf06c62d5ab37c35706a22dbab36c10903b91106065844100cd59ae25f84ecacd30b643495667820a1462b32cb290da22caab31c4dd094d54c6348868b0a9d2cb65969530acc30f1c1f9458d8b1a1c1ab2fd42d0cca191ab2ec3c907f1596e1b991ceacb30dcc9a656278b6e1fc440396270bad595e02995bea37746ec2be565580ae39e40798032aca71b4c6395223832601d406e9222aca3034c27651ff832e47fab27c643272e4d8c101564da3aa0882b25c6072679592603b82a30179096e26384030895074612d825703a2191a8b4c18f22d1591e06c84d32c8b022c00f84a6ac87050c09c8e3aac83170432447a58f861e92b1fc31521c158f60658066ac771e5421456398b8e3d12b1bd1a902e958d632184acac67016402b96318d1e1a1c1a1562f85a61b82b16d0ad0be958ae16a83a9062d58a63f68803218a589ea5781d5047a09f2b12c25127dd56c67a282511665184e309956ca7fb0a349fe43bf83120efaa24c5832b614e5e3219448818b03149cb562381d64fc2b10c2e507394e1e09993868bdb060c2f64f8d84563e32917c5ef264e48bc109517f8bde45fc6fb42bf858a0afc05e561f80a2464c086561d820649bab0dc7ed0bb958660ac857cac2f0424937561580a210c2b09c2dd060958468e991a924dd51b614f946cac1f141408285152382474ab06c2a12625582e0d983f6ac130a0c14082bf04bd1c0632487010c2d581e09196058aa2567c2a755ed82460d0aac1d5732b05556e344868b01f93f76af68c9287cf556c85d83e71fb9244e369891292331b4448c56038d1e1a1c1a049198daa2462b00c6110d2557fe2828516abfb198c335825eabf70144088559dab3a32eaafcc22b20c157de2e295bc8833142c20c554380ea0f4c0588032a84b1ad4a1253cba796550aafac28105060b0412f55f386e257c61ae8a6cabdf4d8c0cb90a8abdb32042ac8c9cabd7199caef8676abd308fc13648e9847e563c4748636abcf296c52b841f14b157963318648a8771ac4a1d55c780ea01dc1d14e018bca014470055bf80f2571a808c1a5073d3806adf948e9bcf379c84a8e0b04ce407a6f3cde704c609a47004de79bce099480855e3814202b416655e18536096aaefc29b05421922aeec29b04ad0e3611f838cabb7066c09455d9a15e38341349020abaf0c9c1cf51fd816e47f2aead23726a54b4e6d992d2a5ef010c97b55d38386097281dc4792075574636895c296c70d641b28b62ab9f0b6418255cda92a0fb49b1837e88f3051c23c55cb8b8219c432450cf833a))))) (q (q (q (ReplayFast.packedGroup 6 0x48d46cb55e5816e4bca91acd7f046a5d8a407c80f2457364c92f814d032a35f2407c80f245635f2407c0b70272052c6bc8d87101e360419482232bca5db2407c0b92f0a04e46bc814b1b0e1b0cbbe8d8d019205f40d08d890532066c6bd806d0f3a493491892352d9e146c2ba846b0926203c22656cfa64a114c03296ceaefb123429c8574a46b179c2f792351b1948aebc28195032606640cb8d791af636546c4977d1b025e0414c86cd00da05f405c870b10461e2c28d85270cbe36342f3922aaf0b1344bc18d950346497abc1c4cf09a213142658d8d1b2a36446c784892d755df609c8d7d2efa5e0606580cd2ede3612bbfc52708a15df60cb8d89053206646ca86cd09a2064c6bd806d02fa02dc383870b0f0a1e2c32f85e704464d8418683bf1b055dee0068d8308a6179c9b05779ad0601bc6c15777861a0872bbac0cd0e095dce92c9390ad6f1924b5b577189c611a2bb7c6751b215886260829d019a11d4b10976f006a00ec01e8d7f1b1607048ef85e30652473c10056218dda492c905844d0bce4d8410f82231b0600b419a8d892e5e05f40c48d7b2c420f4abb7c475019a130414e874b2bb635ec036976b0bce18042268d9724625db419a8d89053206243ce576d843a00b4095576b853a4d7c11197291afd5da606d92aeaecf12fc20084a0aecb13043378d90aec719c46c25761855a4ebc271802b01795d7e2f3975b1b220a8c6c1829d1b0a0aac6cb828526861f9432f975d8d9a36542d385a31afa04f46c9575b8546360c037829d1b0a0aac6cb8285017602dc06984c50e161e2c32f86cd2eb3166c6ca53fb9b2e131406985e7050a02ec28d845927f635e40c697571b020a8c3068d8326861f9432d863122da363ababc18d062a3d2c3ce921f249a003c10a4f4b8012002c7a5575585525c546c053fb88ba4feaba9c06f037a08bc7335751850a0a7414f8d811b1206f418a895d842a1c444ae574f84f6098c11a8a42ae9b35e4ba5c3351b115d2607a958aae8f06ec147822b04215d1606d9390ae8704e4ba0c1271af15cfe28d85272e3916260c7818b030a35e46bd85891af95cf66bc813f1b0d5cee2a28d94ae73122c6c85737834a166ab9ac62d04bd5cceb428d78ae6311d423b8d910b46364aa4cc64329315cbe03782910f394b96144828f1b0a4b946c1572da4b25cae26084bf098a36346c78d970bfe59f2b94c2370456361c1948d80ae4f08e47ba8d84a29b10348a6572582a24a846c95723834604a2b46c285050e0a241468d831b025a346cb57219b0a08d4069828d26c20ae41318d82ae3f496423a823500761d2ab8ec12f1af15c6e0cb908ca57b1eec27848f781a613c2407c3ff1b151e9e2d28d948e970334033465781a61e9c3db84cf25790ec6318828700de4514131874b24661e2c3ac929122ee0ec415d4415852623da114d71b0c86365c6ca84d105360b3434882730612195c20a8d7f1b0206e431682970cb6203c9268df9042a08a4186837b1b0d5c6e14d82cd0d2209cc1848657082a36046bf868d0d125adc05c84df09b613746cb8d8d0c2e36542f783d51b121b341158ae28caf094410184dd2d6d105620a86572bfb02e4253465785364d84a0481c92bfa18746cb80590d220b34139830925c63e1c32b8d891b2a1b341af96ad1b0d4da60379368ae3344946bd57178bde133c918924d089a004c6fb571581a60a5c117923d88ea4fb288fc289040a49c491e81b7037a1f941308d830cb6447c387862d072e3242188c00100160c429cec1a1025a14d423b8d92a49f0ab47ce95a0a2ff45fc6be932901e635ec0c48d8907da54ac962517f82fe10f46bd405d899e17bc0de806f052e45fc226822f0f361e849188d8523e6493c186805d2e2a1e7202ec0c900ba35f49ce80e326515c5621e8d7b02fe06246be8d8901b64b129fdc299098a1184231851b0a8a179c6ca86cd0322197c9fd87e310215c4e2f783ff099e114ab88cfaf24d94bd697a8554a6f317f49bc570f890e4eba897c47108ea44baacec4f90b61507e18191cf1b6b013c0864b6f96de0da41b08c8496df2dbc1b78b98905336d44144c6d958a0eac5414c21a83e32b25f3cbe718da0ea46104c2f983a32bc1d48c6897af2f5c5f283b7185d2f5e1d783ab17ad2f665f383af07562f627ecc5370a5e1a4a77fc53d0a864752779cef31fb204fc77f4ef3828205447795553aaa65672719c141029205347194da1ae1e099c1318da0ae1f366c1328f0696fb324c4f9810916f926962a48692933f5c3c4d28107133d5c3e081810515e155762848f6487cf0f9caae4f379e6e052c09f8ef6ae074a047644ed5ae063b542598d90ae0712d42578d8e9bcb03346f29702ab7b00c40e695bd086d5c360298436ae131004b84570bae0e13b2b84c4af2e0618c4b83c7b90f521282b82c30d249d5c0e257966aae034d849af8280a2ef0a4c8bb40118022112ab7fc3a3033a0e72b7eca17020e26fab7dc107020a27127cec68f0c824ec22bdc5051f3a15eab7cc21f068d27eeb7c8a110ace27eab7cc5610aba27e2b7bd53f0da63222acbc3af2b2d5bd66058c5907523252630cc6118260ea464f56f397221b4c5b651bd82b246f2a49c2d5188937ee03f8dfaa40301fc084817a9cbb140c2ad8514977f14145df4dff847e01e4039807700ea01fc6ff8db10936) (q (ReplayFast.packedGroup 6 0x62493891f3074e03dc07a801b005a0c3419688ff042a48743498d83037208bc7288d7f1b0a1704b5f92e887bf03d407984d1099e132c6ca8d8d1b1e4624b3e42c581ca0b1435886b302590b162f38d9701e635ec0c483a70132360407b80f5012e00bc00d802d0d26171c2df809d1b060e940de8389058a090412382610c62363c1ef936903fe35fc8b581df1b2a1b3463443df805e12f425642c580da025c9199291099e132c6c691851b1d02761cf825e813303cc6bd806d01ee03d404b80e5013a0c3419d833506521a4c6c48d8703124b946c6858f0132171c6cb82c52812133c6c1838925e649c43c3914f07b60f741ef8d85211a35f2979d4091b06008401380e5017e033405e8d9109a6363cb938631150d4b9604e80f501ee0cec349802d0c1a087a30ac60d0c2a1a4a8ffc4a5070a5cd238fc0e5025a182e35893b28b1f00b410f409d805a087204bc097050a00b404e821c894725cc6c7409d812e02746cb82991b120cd4191973c858b0b8c0798335073d027604b8285005a4bca04cc60b2c01025e1428021004e00b40728d8105120a3c6c28d83012e02647af8258813336041478d83052a36241628399005e009c010801b1c72025c14b8d97005a190404c8d952e6e1434a1e854701f902666c0828f1b060a5c6cb86431b1e18b414a8d89058a0e646bd838505123614013809700424c5c6be92e51b22027404c80e30af225cc38f87af0fce1294251858f08064a0428d8d8d1c8a1b760a68d92858b36041448d8501ca009c1428097052a362401080bd051e360c016870f058a3e1a04bcd81051e360c1448d85052a362414b8d97050a00b4072809707b247fc1ea825f05c635f41f586412b1a0ce4b994097852e365c26f8d8f09c6363420184e51b2a00841478d830512361414a8d89013a025c071802f0036009c1c28e39073235ec2bc89730e321c7c3d784a50c5a4f146bf81b900761b72972c2971b2e039426c92e4ae0b4d144b956b789be18fc256566b832245fc1928d88a413063c0c581911af235ec6c48151275a361a8b6c0e502513bfe26180cd0fd21edc2a992088dc704a46bc41cbacd63bfc6ca81cb039a3f646c98d970392360c01886e308c6592c2358d8b22da339626284e71b1e3b54904863108025c1a371cd971b060a4c03780cd09b6115c6c7864f0c62162e262847f19f23394278858b0dc559ae01884692cfa5dc423284bd1b1e365cb358d810392360c31884871b164a042009707106559ae25e966aa2bb06148ae566b88d6121c6c59281080200f44198ded0f7208ac3d48d7f0942070cb1ec6311b0558ae24592d0980f0b846038cb092bb0a5c29385ef12b9206e26284cf099636446c68d8f00f2206ab10c60126814c7e26282990f390d160de806f019a08c4187834525ce35ec926931f2e5e36540c68d7901e65c92af2cd89031a35e40c48d7b01e603948bf8321073a0f4a9e6c22f2c79486603c84dd0ce2365c9e68d7d1b1a362c23584e701ca125caf285e70bde36049af829d25b63dd402a936127b6087c01697452d6e48646bc55e587fe1304226814b02721e8c6c38d790a6a58849fe95db1b020c946bd82971b1201b4b1553cd89ce169424b5209819a139c6c78ed52cd546ce156917981ca203e1f583d68487090c6c0867508df08bc6c2424387fe133c23785e7089a48c42ab82431b0a032c11a8d7f24be4a341948d892d0645fcb978d82848705346be80e5279900460088191030a36246be819b01ca4232008c475019a133c149806f0e0e1fa438591790dda1e8c121880f0bde36049af93db1afe0c3401d80672ed635e4293801122d1203e0378293099e090c066927123e61c2c3d1847501ca1b7cbbf84511af2146cbb58d812e0a04b2121c0cd24e247cc38587a308ea03942f386df10325dfc22880131af2146c094812d05c603dc1869729228e08546bf93d91b020ca48e7419b87de0fac6be814b1b0d0666149824282fb47cc47f40e581ca5e1c6c897891b1a02e423d8d8b267a17fcaf240e5af0e364407284c31b2a068c0cc91b281cb5db46be80e500da35ec0cd923481cb03946c0880f1b2e05f4144976282fb203c6cb97871b22033490480e51b0205f496f822f2ec55e3e29c8d78aedb5e1c6c880cd241203946c0817d0326065c6bd8d8900da0a5496f822f101e3614915c6711b2d48262f397891b1a5e1c6c8817d01725db49158463214e101c6c7807125024822bb6c0e51b020a54bb6522baf1e48aabc8d33d1b155e3ebc4848d1b195e26bc38d9101ca36040be97891af206840cd81a3032a36246bd8d951afa0a5403680d108ea4572bc6c03d1b155e2e2368e06af134e44bc38d91098203946c081930332065c6bd8d951b1203342938822aedb5db46c45787901e5e163378d96aefb19d46c2576d832e06848d9d2351af918469aa825e81cb03940ca8d7d016e203c915814b1b2e361c19482232eda18448d956cf8c0e087a072c0e52bcb203c6cb40e5abca039491ac1391af103960e081c91b06072c0728d7d0326065c6bd83a51b120e2433886139b0635fc6c2827b04c628fa072c0e51af206546be80b7101e052c6cb8d87246a0ca49f140e5816e5b3c186880f027201946cb8d7d246a064c0cc81c1268203946ca86130bce36348b48527099a1c543d18450ad9f02dc10e81c1101e) (ReplayFast.packedGroup 6 0x2ec05380f31af603dc07a8097005e00840138093031605fc0c48d951afa362438d93170552365c6c28d81045e02646c6973127d902360798d7b01ee03d4017808d0eb2363404a818b1b2a02662a2917308d10256013802101ca023405e87ad1afa49642c88d972ed236142628595017e02546c480991b0203cc6bd806d0e5e447a3d6c7591b1a16446cb802f0f5a13442628d951b2220462a2962a8e5f1d646c6872f1b1e02340798d7b00da03d404b802f0bce59f4231918908d64cf42458d951b163bfc6c847ad81e635ec0bf806d012e009c01080e5011a02f405f870b0f7e1d646c6872f1b1e03d401787ad0bce59f4231918908d6122c6ca93f51b211eb604c8d81012e009c01080e5011a02f405f87591b1a1cbc6c7859501ee03d401793691b0612b432286930a92180c23447598e5e363c2c88d970b2a009c01080e5011a02f405f80951b1202646c080f31af601b404b80e3005e17bc26787591afa05fc38392711ca24874753820524221f946ca84ad061a004c31684530cc2161c9a281608eb302fc91e92588e5f16446cb84cb004e0084072808d017a02fc04a8d8901e635ec03680f5012e038c3978d8d0eb2048c8c483d91b2a0e140c5920512e51d663978d8d0b22365c2658595004e0084072808d017a02fc04a8d89013236040798d7b012e038c01784690bce2b4cbac472f8b22365c04c8d810bde406a2c8c595004e0084072808d017a02fc04a8d89013236040798d7b00da03dc07a8097005e453c31685911b1e1cbc3ac87ad0d2619047ce8d83061a048c0de92e70e62493491987a90f3a091c0ad88108eb3023407280f301ea03dc04a8d89229e16446c78595004e008405e80bf1af6025c071833907b20f5c1c283db234e361415e87590e2e25cc6ca85472e6d1cbe07280f301ea03dc04a8d89229e16446c785e70e5e406c6c645918c7e190c2c88692a29f023404a8d8901ee03d49bc95a0a0371654013802101ca023405e80bf012a362404c8d8101e635ec04b80e3098e2b4c6ca8e5102fe35f492c84751ca53946036921d2cf20c349ce4ad380da062c90e8707061a4844b8248118c5a171c2529771080636322cac0270042039404680bd012a362404c8d81045e36141188d87064a0faca95459186724ec2046c0951b1202646c080f301ea5e042ca808d045e36141188d8707464c72046c0991b025e042ca8d8301e635ec0468d8d09c2136c2718d951b1e365c0c585790c621644569408d811a364404c8d812f0216546c184bd012a36240798d7b00da025c07180e51022365c27284df1b2a363c0c5870724e248448f98973268e4b9a408c1bd097a03cc6bd80971bee17bc39c93690f46062c40c8d9508061ebe26e8d8e811b5e042ca8d83097a02a404a8d89013236040798d7b012e009c26a808d09ae36346cb8d950bde062c9b44595897a02546c480991b0203cc6bd80970b2a062c6ca84e509c2135c6cb8d8d1b2217bc23a8e530462361c192917e8b2b12f404c8d8101e635ec03680970e0e49c438592110fca1ebc04e8d970b2a136c6c685ef10222696316865a902300bc255459581e635ec0368097097a02646c0870724221c2c3d7809d1b2e1e7491880e3005a363c2c8825f070a25cc6ca84e109ae36346c885ef259916466c78d97097a01b404b870b0f5e49c43f2862d1f4e16442bc8d9509c236342f7865a8b2312f4017801b094a100c2008d8d22fa362a04ec4bd01c600b427184e509be36346ca8d8f0af225cc20191fe812b03cc6bd806d01ea025c071802d074e062404a82c50b2a484404e84bd09c6139426f870b1b1a36546c787af0af225cc20183890b22129204ec09501ee03d49bc802f012a027416280f31af602646c080f501ee009c01080e5017a1eb433680e50c5a26943498641102126962a3859a813b025416280f31af601b404b81890132360401780f501ee009c01080e5017a1eb438587af0b2a48441d380e3005a36544d28d8f0af225cc1c48d83013a19043168693094a100c6c685492ee126966bd84ad0c5a190c408d2571b051eb63d68d95099a13246c68d8f0fc75dc4b5b89a48f5b1d746c684c109fe36423aec5452ee1165604a82c501e635ec0c4806d01ee03d404b802f0e0e16546ca875d098212fc6c68d8f0a8a1cbcb3e475d805e03d407b809501e635ec0c4806d012e02646c082c50e0e009c01080e5097a02f42ca8d950eba364492c92fb1afa4ac46c24595898613346c6872f2e723722162c021004e039405f80cd017a13646c8409581e635ec0c483a70132360407a80970042009c01680e51b2e0b1405f80cd017a364426a84d709a636346ca8d8f0bde1b342bc809510221eb4b39882b0b2318b404e8d82812b03346c884d71b2a134c6c78579012a1f8c2c842c59b2e03cc6bd8189013236040368097058a0f7c383879d0fc648c4728851b0b2a36342f7932508a6004c03282048b2b146c0798d7b0a8a36542ca85790aa6363a728c0f31af601b404b8189013236041ef870b0f5e49c43f291f3005e39446ca901b0bde3634b3e84652c56363c2438d910af2127c6c5501b8d9a0e9c04c8d8101ea03cc04b802d01ca59cc316809d1b0623fc186812c9ca302646c080f31af601b40c483df005e4d246c685ef1ca2361c118901a9ca34ff404c8d810bde03cc6bd806d012e))) (q (ReplayFast.packedGroup 6 0x61c036809724e21c2c8f987a30cc219cc6c2822f1bee004c08f84528ce702346bc80951b0219841898d87062a362430a91788cc302646c684cf011a35e40c3809700da1c2c3d1927123e602546c085ef0bdb17b490e46158132363426780951b0217bc0468d79030e01b404b830d0b1e49c4385921d23e61e8c2f6c21500260194226458f813236340468d7901c6008401380e5017e033405e8d9109ae134c6ca86731b1d025601685ed012a032c7018d84812b054c2f68615005a163c15182a9053a360c6c48d85012a1d6a2c7c5ed0b1d185604c8d8d011a0084013802d01ca12f426784cd1b2e36541558225017a0b8c307c0fd0a1a54022f6c02d0bda0aa410e83231b0e023409f8d788bdb5e042f38d890bf6180430780991b1a365c267808d02a6556c6bc818700da025c0718021004e00b407292710e16487c3c387a30a36149c2908d951b2618542f68d8525f61d246c882e306821b0c96685751b1e124c90c45ed811a35e42f38d890c02365c2fd860f013236342678187012e01b4938878701c6487c28d86150fca00b43ad8d830bda0e1412b940904c218b433080991b1a133c0468d79030e01b404b83ab243517b604c8d8d011a35e4036818701c6025c90f85211b26149c2f68d948eb702646c6808d1af201b40c380e3012e487c2908d930a4e36541c485ed8bda1c462d28d7c8c2b061c151975b1b063644bae83be8c1f02646c68d97099e02346bc818700da025c071802f005a039418684431b0a032c10e968325221c2c05d8d830e2e1e8c1c48649095a363c201897308a64bac6ca460989aa364204cc615011a35e408d808d1af218547168d810626361c18a8d8915a61c442f3830d012e03947288099101e361204cc08d1af218541898d87062a362404c83ed27210266388875b0c12183c271809701962b4c2f3822f26d2360c0468d790c2a0c546c48e51061a00bc00d8021004e00b407283cf224a50f46bd846100da02623adc09701962b4c38885e7045e4da46c1808d1af2185418a8d89061a365c88f875b00da0f6cb8c475b8196447c15e800b26761d6a728c29f054a36146c180cb045e4da2716c6070e212b4e25e87110c2a0c340468d79005e006c0108027005a039492f813f02725e0c6c38d7d1b2e467c30786091b020c546c482ad07da02f41e7943d2e59204626285ff1b2d1f8e6c491751b051eb60468d790042009c0728f2f01be362496d83151b011c4601787ad0e22118a3d6c615061a02346bc802d017602a41128d81062a0c4c6c48d87258a4e4230ac61509c236540468d79097a063c26a8d91019a038c04b84db1b1e01c490f851f1b2604e438fc5ab1af9185630a8d91011a35e438f8793827216bc6be471f811a497a30ac02f0e22118430a871f1b291856066802f0e22118c2f384610a1a146c0468d79012e038c0c784c3243e01b47a58d7b1b0203e430a472f8e5e019a3aec22f279a1cbe002820e8e3f023438ec53324bd1c46046848d24bd184e38888fe8b235d1405e4443853a00b4bbb43df89c2136c6ca85791b1d0e9690f8095861a0882046c09701c600bc07980f501ee35ec036808d012a0f7c6cb82a1055a0a9c6c28d891b06032c1c48591074a36343ae8d950fc6363c4b984c924090e9604683df1b2e0aac6c0871f054e360c1508d85045e4b9c18680e5025a02341ef8d97055636041538d83037a025c00d82a11b0a08bc0798d7b055a36241c480cb01ea0e9404a806d01ee038c01686130886058438e921125521c1c12084cd04c236540ff854707c5110e04683df1b2e0aac6c082a11b0a08bc1538d830e3e06f404b8211019602540798d7b00da1cbc3779291098e13042218d8f1b224f348ac978c8e5f02341ef8d9705420ab407a80f3054e0e946bd8d891b060e2400d8d85055636041178613037a025c05d802f005a48cc3c98241048e098431681ff095a174c2f18d8f1b16100c24d8471007a10a238fc08d07be365c1558d8101e635ec1568d89054e360c1c481bd054236140658095017601b404b802f0e624934919879d048e131c316871e8b230f7c6cb80f701ea4de21efc09501e635ec03680f701ea025c2c88d850e5e0f7c3d691731b191eb62679291019a5dba1efc72f0e6202342c88d85053a36040798d7b0536360c0de809500da025c1ef92910f5a36340318df68f5b023404a80f31af601b404b872f07be4a440668d91017600bc9c5472f81e635ec04685911b0a0a7c6c4829b1b060e2414e8d81037a02ec04b802f2466091c31686310e3f12b46c74591811a02ec07b80f5005e00b42c88d810e3e363430a84690246088238fc0f31af602342c88d81055236241518d8307120254065806d012e133c3838785005a03d407b872f074a0abc38f8d8707ba0eec8f58a7f0d9a36441fc87598b4e365238fc0f501ee00b4194871f04411cbe11c8d870652088430293b28b2308bc06585911b2a134404a80f31af601b404b879d246249c48f980e50e5e36342f78df7243a004c18684530a3604b2397c09501e635ec0368097011a02ec07b80f5005e165423591528b2b4b7c38285e7007a5e422c8c02f0b2213142678d91102236322c8c0cb012a03cc6bd806d012e1e7404680bb005e03942c88d8d0bde5c5c90e8477061a38b46c945918a8a11a423085e7013311ac96f4095811a) (q (ReplayFast.packedGroup 6 0x17bcbab8d89004e4c4c1f7847509ba3e44992822b1b1e1e846bf87e504e658f432d417d81260b146ca8021012a35ec0908d852616364404c8d8d074a360419b80972479048604c8d8d074a36042f782c51b2a024c19b8209011a35e404b8021004e08bc04e81811afa1e7cb8a8d90812708241d28d81013236340468d79012e024c10a8d970bde5d5c6c4829f054a36146c1822f2eaa48b46c887390f464c9cb898d8f22b2362a049c0bb04120e946c082c51b2a02646c6808d1af2038c04980cd019636446c287ad05420a6c0908d971b061c4c2f7817c842b08241d28d81011a35e404b80e3055a0a9c6c48d83031a0c549784209858a365404c8d8d011a35e42908d930ce602646c6808d1af214846c982c51b2a08240c08710841302346bc811f0412362404c8d8d011a35e42908d930a360b146ca8021004e08546cb85a30b4a1c6c33880e0841302646c6808d1af2146c1d28d81012e0c5410a8d970b221e74948924b249a110c22284490e5e0e946c080e30412017c36d4443812e1e749269231074a360404c85ed1b19085622183a51b020b146ca80951af602646c68097004217bc251879d243a48c4926822f042a3614009930b089a11d46c844a3858a3654010802701ca01c46c784dd12e5110e1628d9501ca02ec2cd43a5874a02346bc8443053a361406582a91b12063404a8d7b01f603e4305975e874b0b146ca84430546360c0378097053a3614065808d1af20aa46c4818d0176038c01680e525d60e92221c0951af603ec017801b0042009c016821d043e17ecab443378042009c07280bf019a02f426b8d90858b00b41628d8108860aa4bbb82c51b02110c154808d1af2063c04c8d8d0a4e02546bd80fb01f2025c071802d22d21c543d184a3243e01bc038800d1b06363c22983990bce50241128645066e1a4a251c02d0b1d110e1628d81005a362422184a30196361414e858f8b1e179c10f44a39b12128c04c8d8d01c602346bc844322d21c543d19221058a36040c78527012a35ec07c8097005a487cb97800d1b06114c15185e70b2208946cb8fb10d9a256a251c0991b1a038c0468d79088645a438a87a324420b146c0818f0a4e025c251921f2e5e5dea251c0951af603ec0658d85053a5a542f3858e88870b146c084431b0a032c186808d1af2063c04c8583012a35ec07d802d044208749cc975e858b02346bc82c5062a19846c442c58946361404c8d8d058a365c2f78613011a35e40c78527012e038c2c78f4b243d19862518d85013236341628d970bde184c0468d7901ca0c34189880f1b0d184e04c8d8d011a35e4071829b053e360c6c483150c2645a2162c4a31b0a02346bc818f01323634293809701c6039415082c50b22487c33083151afa36241f7908c8b2300bc2c846618946361415082c5011a35e40c780991b1a149c04b80e3243e5a1418683152366362230ac6431ee1183e2f7822f0139128e065808d1af2063c04c8d8d0a4e025c017822f013a17bc6cb84a30b2301bc0388d831b1e136626f9634894702346bc8097031e04fc6c380991b1a149c071921f0272497c18683151afa36241f69228813b3a9cb3b8452812b02646c6808d1af2025c0368187012a36042c88d850946032c2f3809d1b2a149c266870b0f46114c009822f0409027630a8d9701323634bb2809d1b12009c2c88d850cc2008407280cb09b202f40468153005e006c3ad830d07b238e4307475b80da02546c0808d1af2061c2c88d850196128c2f38097045e487204ec5911b0a02546c0808d1af20c5404e45918c2a365c0468d790042009c07282a1058a164426cc6151b2e02346bc818700da02646c68097097a137c27284d90e16363c6ca8d910f461d6a251c6151b2e02346bc818700da02646c680971b0a032c4ae870b0f46128c26f84e509b2363c6ca8d910eb7100c29384750895128e6c2808d1af202546c0875b062a3624186866102a600bc00d8021004e03943c3808d1af203940a9955b0c2a365c6c286610eb60c3404a8d81062a36245698d95004e008405e80cb030e025c036895d25221c5c07180e51b660f64321838509452b4e0138021005e006c016924f07b250f4b9b495d811a35e404a8d810eb60c546c4830d1b0a198430a8d9702a602646c6802f0036008401380e5097a131c05e8d8f1b66190c3c3c3d91c724ec23adcd850cc202646c6808d1af2008401380e50f0e361404e8d89019618546cb808d1af2061c03680991b1a025c071921f0a36149c6ca84e52e6d027633080cb0c2a365c04a8d81011a35e40c3806d0132363404b8021004e03944ae929110461d6c38b87a90a36149c6c18d95013a25cea8080bc92bb02646c6808d1af2008401380e50f0f12f426097730179198606586151b2e02546c0808d02a6556c6bc80991b1a039405d82ad054e36246c183150eb613342608d951b22166c28692508c2b02546c0808d1af2061c04c8d8d012e17bc26786150f0e36140658661062a39446c447878c2a02646c680951b0217bc0468d7905360a7c6c18d89037a5d4418a895d0a4219846ca8d930ce703342d18d908c2b02646c680951b0217bc0468d7901c6008401380e50c2a19cc05f80cd0196163c05e8d911b0a0c5418984d709a636246c38d951b1e0fac71392ec8ce702646c684cf012a36042f7808d1af2) (ReplayFast.packedGroup 6 0x39402e8d7f012a360c91687312466025c0cd8d8f00f202f4150829f1b2e36242628344833701746bf80951b063614074922d0e6248cc04b977d1b22004402d80e5093212fc1a28d89053e02f444381998bf217fc3278d970c62222204bc1bd2efa36446c28011017612f426d84e3068a363c6cb8d890332066c9554095aefa36446c2801100b6039497193bd09b6362c6c7803d08f6379202ed77d1b223614008805b01d2039402e86ed241e5d1c6fc8d831b2e138c971405d80760234072874b08fe04fc1dd8d92802319d404a8d8d01d203946c880cd08ea13040088d8f259a48c43dd805d1b0601dc96d8d810ce213b46cb9281052e1c1c9de822b1afd01766c680e91b2200446c792cd0f4247cc19780971b020a3c47f922d00ba1b9418682311af20a4e8bf8d86812f0cbc11e8d8d01d236440088d8f259a1e6c3d4809501ca01647ba829d10b6025c96d864f2226365c03a82930c6220ac6bd86e502b623ea197c23d0022363c6c68d9108ea0254072832f1b023dd414e88df012e4b6c327861f2d3e365a197c23d01d24b343d091f30f3648cc0de828f245a1b9411886711b0e365caf28199053e4aaa14dc30d062a5c7202ec4c108ea033411e828f1ca608c46c383eb1b12579418a972f249a23fa008c09501ca01e496d8d811b22363407486711b2e0a5c383822b046235fc6c38011058e469c1f58023002e015c6c481ff03f635e418a861906e62372008c6711b2e364414b8707045635fc1148d83002236541188d8708ea5a3c6c583ff00ba167492f422985363caa04acd8d01d212f404a86d90ce219d46cb8d910b1636047ba97010946181430e87151b1e13746ca80111b0608a419786931b120c7c16b86cd06be361a38ac475019a1e64966458b84c212f414b8707045635fc1398d83002206f42c54707819a48f236cc2c70129128eb4191df0501025607484bd0ce23e446cb86751b22033423a84a30db241246fb8d810bda35fc01d883509961bb490592cd1b1e137404a8d94894719d46c88f91011a03943838d810bda35fc11b8d8707e235f425197428e0f11d425e82970462361c1f883eb1afa36240c186e51b1e13746ca93f50d9a4b3c3de45eda6be477c30c93028b1710546ca86310f5d025629380951af1132e23a874a877738646bc40e9aede0eec3388d9701d236042f78d8d0bce17b48538d8f099601c402d8297011a0394066858b05364b8c16684e104e636546bf822b037200ec3048d930e0e1e74926820f211a0c34389d7431af91c1e0c2871e8c1311fc99a874a8b1703341dd86711b2e03a46c085ef1b1a179c2f690a71b1e132c03882971b0606f431886091b16101c99e84652b3e3e446ca82610c9606642c592a91b262554bc74609899611ecb8445ed88d603a46c086711b2e0a5c072805b091612342438d911b16182497185ed1b06365403787128bdb039402d92e31b06179c38385ed2cf91c1e6728d90877703a46c085e701ca19c433a82c3058e365c6c882970bde363402d83bb08d6121c6c5860925c602f46c1807919c9182627084db1b2a363c038871287770334072881b07b6182485384e11b1e3654038819b1b121b340c887070e161e143c583bb0cba45dc1c2862d2bc2360a389c4871b1612346c9846b24123bfa0f5c22b037200ec3a581eb0e5a1bca304c05b017a00ac23140e9aede179c9b08d8301ca19c46cb8293053a237c3048d8d097a3dd406684750022365426e864d1b1e100c31880e92e023e42074d35f1afe00ec14e821f036e4f6c9b0965922260b1c3899729046e35e46c380e92d2a269c6bd471395562994526862515b5182614e860b0c111c468ea821e8573098c15c4673851a1e72330c08d22d918ce260846d247114966c68d810512033425e808d01ca5c546cb84df09ca363c6ca8071080611d429292710fd21e748f986ed2462112cb9f830d0e5d149604680e5031e35e404a825b0f421e8c8f986f5074a1cba291c1851af90e1e6cb84df1b1e13946ca8475080601c40db80cd097a02340728207038207246bf8d83050e098c2c492710f3a4a1c9549231228a112c22686332e7e149429185271c5635e41c3974a8b131624309c18f03225d32305c60b09c6072e0e596ce8c17164407288de8bdb151492f4591811a039406d858f9afa5d0c29dc14b1b0e128e194923488df4d046bf4449807602fc0a680671afa08d406d8d8488870a2404680e5249649343ae925f074b0c340934337845e0a2406585e7062220443f442c59b260a340658477058a360411793ec858b4f4c194925e842b122c85393590826191a104c47708fa36348ad8d8a82fb17042f241218252049c298853b2af50266203970e812f0aac30088de812b0234072804481270614991408d805e02646c6808d097a131c10a408d811a35e4010802701ca0b146ca8093012a365c27280bd2ee6025c0908d7c812f05f404980951b2e16441628d95066e08241d28d81013236340468d79012e0084013960d08ea361493a84430f421e8c8f986f502361d72221c0991b1a11d404a8d97058a365410484e5005e096c10ac4a71b1d05f604a8d97074a36041628d950042009c0908d7d2c1a11ba090c08d246902560468d79272205f404982c51b2a008404a8d7b024236149858d91041202346bc83a51b020cdc04b80991b1a)))) (q (q (ReplayFast.packedGroup 6 0x17402d8011006a360411780cb01ca45d46c1848b2c56429c2f38121245a5d4c6c5920f007a1bb49e6847d1b2614e4b5d8d79031e365204dc48b214d017602e925f008a363402d80e52f06365c04d8d95098613246c88d8f0912489433590a681375e0c6cb80451b1a4f9c2998d8b0136364424480e98bfe4be204dc03d013601146c68011006a360411784bf08f61d2c6c786ed066e59f202ec0451b1a023407281290a8a365426184d12f0a3642022c08d01ca017404d804480bb02340728205061a5d040ad8011006a3604117828900ba364410b80cb1ca6063c074411b861a0234072811b2e8108160ad805d1b22004406580351b020a2411782170cde365c72984711b16084c39c878b023a48bc6c789a51a75047604680e50a360474371415b811a0394022c15b008a081210bc5ef2f09081610b84cd040a365210bc05d1b22004401a8d810512032c3079784840b5cc402e8d91002200d46c08289045e032c9f6978482b701746c89785002200d46c08d7900ba3644144822f01964fb4267860f08ee149c6c985a31b29017621d8011006a3604144822f01960394b8a852508ea13046cb805d1b0601dc15380bd00ae35e4102883d012b1e743829275249a001408f820e80bb00d46c08011045e0a2426080cb08ea394c2f397151b2e10ec292808d037a01746c482ad012a08146bc933700ea01e46bd8d8f0316100c6ca92a12b42110c31687450f56091c0ad84a4840b0234072818702ca35ea04ac0351b0206f403784c108ea0044144822f01960234072879d24ea493428d820f023e1b8a02ec0351b0206f403784c108ea0044144822f01960234072805d0f3a49d4926851b0536083a02ec4c108ea004401a8d81051208bc04680e5031a35e402e820f0e72483c37693cd000e04a428d935a80bb06346bc80351b020c341878292806b004401a82ab147200d41518d830556365c00880cb00ba11ac04a8d7f040a08e46c3848b092a12446c68d931b16090c162420588d60a8c6c1806f055236241558d97050a032c24584911b1a362c267803d0e0a04660c881831b2a169c6be40978916363204ac03b046a019c379875f0129017601a82a31b060aac6cb801100ba3634303910b26b2429c2098d8f0c9e18c404b93d3284a4f54199973c812f360c1578d7f04f608d408c405d812e01748ac8d8e80bb00d41518d830556365c04b805d099e0aa46c48011019608141d88d7e840b070402985e327a618ac10081cb85ae0dd418240979b1611c402e80350546360c00882af012e4f4cba78d7e812f362c238803d00ba00d41558d97099e0a8c6c1806f050a004429d8d7d012e08d411c8d7f1b0e16bc162409781961c14309875880bb00d41558d97099e0a8c6c1806f0552362414280ad00b2004406585e70c0a17ec10d821700ba363c0908d8b007a0ffc23880971b79048673d8d3a80bb365c2678d8300de0abc24c86310806193c04b8a79155611c46c5805d1afe09ec08cc26314990176065808d00a6178c8a6805d040207fc16c8d8704c22a1c1ee83b523d9025e2f384cf019602340728235047235fc6c3805d1b1611c4121844d1b2648c4090879d031a35e202ec0530bc648fc8a6403580b2004406580e5006a36449128d8f00e2025c6c6805d098e100c11a82390cde35fc6c38d9726824a349f18329051a179c6c48d79031a1e74918844d104203a6b988d94812f00d46c8805901ca135405e802b0c0e122c9ac405d806a364402c80e5093201746ca84d72c9202f46c1866f1b2e18c4337864b1111017601a8d9100ba11dc6c9808d01ca16bc2c7405d898e01c401a8d910022032c3378d97051a162436f87050bce00ec23740358022039402e8d8d0982025c2f386011b2e0a340748035046a08e46bf8d870cae4a349f183290cbe196c6c48d790c5a1b340c68d950dca363c26e92c8806b032c2658035000e00f401d88191b1635fc3d085e303821d7c95d81fe81d3130423a80cb2669025e02e8d8d00220abc07293411afe00ec11a84cb0de61d7cb90821f070e237a04ac2870571017630381cb0c0e039427188de80233614008977d1b2201746c0829d0c0e182a02ed77d1b223614008805b01ca046402e84c5097e365c6c782a100f202f202ecd852456361407480951b060a3cbbe8d91019a0174037879d249a23fc18681190022016c04680e5012e363c03c80bd053e066e6c48199862a5d0204bcd8501d202546c1828f2efa3644066809700bb046404a8d83037a01741188d871b0a004402d80e901ca026caf2829f07d602f433882cd00f2365c1308d8f0c62105208cc0951b060a3c02e82311b0e5df46c880cd1b0a004407484bd09c2136c2718d951b1e365c04b966b031e35e204bc63100de046204ac05d0462361c1158d7f2efa36440668d850022016c07292e304524ef427084db09c60fc41f58d8b1b2a363c6cb8d7d1b1211ec038829725490176bbe8d91019a3614008805b01d2039402e8d87012e4b8c04a84bd09c2136c2718d7f1b2a363c6cb81b900e237e414b91f30336081204bc05d1b0e5df46c880cd1b0a004402d80e901ca360c037828f245a49348f98097033202f425e84e124e236540cdd66b12aa35e20cccd8300f2221c0cc8d8e812f360c03780cd05420a7c6cb8d892bca4c7a02ed77d1b223614008805b01d2) (q (ReplayFast.packedGroup 6 0x2a40098d8b00ba360418a921d0eba046404a85e700c2003c26588f91b1a146c1d6405d8002001c6bc8d89031a004405f80090fd21bb40098d8b014e023407297431afa4f8c02e8d7e801300046c480071af2004405380a3011a01bc038800b1b06363c0048d7f0386595c6c5809700261bb4907811927c6360208cc315041d025e00880a7045e08746c0401380220234072809b24b21c4a004c001000e35e46c482350012360418a887080135de4000c0071af2362400880011b02004c04b8d8b2ee602340378d83039201c46c780110146595c6bf8009061a001c6bc80a909ce04646c280e124be0174376870d11f2146c7228d8d22d21e9a02ec0110152017208cc0071af25d140084097800e35e40088097013b5d146c24097802601c46c7806f1b06001c6bc80112ee6027490581c90022029c9b096cf012d027600880a90dda026c11c93611b0e17ec359831f008b569c3494013800e35e40c68011017e029c3f4879d0dda48c404a8013008a36146c5809b046a35fc6db9341012f36342f38632812b001c6bc9773002101160038d79031a004405f87e90dda02a405180a1011a139c0098d8501c204fc6c3831f065601146bf805dae3e592c6c6404583824532009c5910021000618680071af236240c68011017e02a492f81391afa496406d8d85045e004c0228d8b1c8a363423a80950002002c9a893cc808b00f404d847b0e0a1bb4005920f041d004e00880071af2081c6c480bf011a039428d86b510460d1c6bd82df07a5001e00880bf011a0394330851b000e037c06d8d911afa004c90580452e86052c0a6853b1b0e364c6c083250a7236246c68183052a11d49e840458022001c06f8d910cc21304261973b1b19004e3db8011000e036c6be86dd0022001c06d8d7d01be364433085390a6a36346ca847527e9001e33080071b1a14e46c9804508fe004c6c840458cc2001c6c685451b2a14e46c2805d1b02004405f84430f76004c4188d90802719840038d8d0a72364c00880dd029a35f2003cd8500ba3604144822f0cc2146c00386ed2416483c0228097042e0844009844e812f198428d80070dda482c0228d8500ba3604144822f241e02340728d910982112c00983a5041d011600386ed1b0a01746c082890cc2146c23a84771b22364c10b8535008a3652003c08d01ca049c6c2805d1b0208bc330851b002202fc05180a1011a0c3435a80071b2a14fc29a8d9308ee11240338d7f007a056c8b7914d1b15001e144822f0022133404b81851afa496423a84cb0eba001c9ad8738812f004405f809d042e04646c8405d9b0a198428d8011017e02340728127066a0ca46c48d87051608e402e8d8d012e1bb4b92853b1b2a35f4266861324b2046623a92750002132a04bc05d1b1a3614072808d024e0cd46c4828b0666198435a851b012e179c2fd80450d2614fc6ca40978efe039404681270652361c11c83351b120f7414583330cc21ad41868011017e029c9a08d7f02a2364c9508d95099a184c3cb9323077a360c6c786cd2932365a02ec0e5011a049c1948d870cc214e40a88d92808b13349058011017e11442298475001a496429187e8802304640088d79031e06046ca8d7d0b4a497a008c0110cc100d62038460802304640228d8d002235e40c7871d1b29004604b8d9100ba01146c680351b02004429c8d9308fe110c3dd88f68233025c6c8805d008a363402d8011006a3604144822f0196023407281991b0604646c5803d08f6026c38286ed00e2002c9078d8f041e136c1869175033504660cc8d8300ee025c6c8805d008a363402d8011006a3604144822f0196039420381190f3a01c46c784db22ea02f46c482a70242179c9fd831108d6111a090c0451b1a01c46c784db267904660cc8d8300ee025c6c880451b1a016c00880e5023204842319175017a11846c482a727f5048608c924d00ba01146c68011006a360411780cb09c6136c6cb8d8f00e2058423285e70242447c6c441618022032c02e80351b020a240228d8d09b6363c03892910e2e08bc2708d9526461d5c15e83db017606646c180e50a3606f46c483d71f0e0c341c28399041e35ec00783df02c106f600880351b020a24065805d008a363426d8d8f00e21c2c3f384e11b2a138c6cb86cd0b25066604b8d9100ba01146c68011006a3604144822f0196039403781bd26d24d0c3ce85e725521f94925809b1b16101c08c90a71b92118c6c78d97017618c48f582470cba0f6c1d5917b1b11046600880351b0208bc04b8d912496026c6c580451b1a11ac2428442813700f423d874a812f19bc04b80451b1a026c2f38dcf033204646ca81850b5a35f208cc5450b4e3f4204dc09b1b1e365c0228d8d09aa039402d8199023245d46c18631006a360402e8011051208bc8b341998136363c03880451b1a135402e805b002200d46c08289045e032c072819926d204843f14199802200d46c082890196026c6c7807100ba01146c684d5045e165404b85e71b9e08246c985390f2635e2090c05d002200d46c08289045e032c04680e5243a0c340cc41198232362204bc045012d026e0228d8d013601146c685e7091604846c480451b1a111c02e8011019600d46c082890a365d5c6bc85391b26150420784d522a6056e04680e502a2049c1908d86824301146c6840f09aa) (ReplayFast.packedGroup 6 0x42462c495d80a6178c8c148ff93b6237e46f88ff13e9256e8c995fa91ff0edc4e448fb8bf24cf2061c0c322c123e6b64810502062e9a47bc3a92d11237e1d583a913b122263478612845b08b4aaa436391122ddc1b28a9686971a3c30b429586924d9c1b18b99190a0d2c5ff4291852a0a4482548dd9efa0bda444c36b06c22982443cbd7185d184634586910c2103e607c816890e31a7434b8c1290b754143548c26907b397c8d644a38d3e128a121c2e3048520ee266977e906b1abcb40483186a639da415c4c52ca1208e257976690431304bc5481b84ee4722408c2c704f9203e01b96a68f4f1ae43d347fb81b238223f3d19318551f8e171958c8f5f1a848ce47ad85d652f23d3c69727951e8635a95448f3f19cca9a479785c232c23c9c6470c9a138c9f4478781aa38223c2c04f23950cce01780310666049c09580b708ba0892199c33306763eea3bfc19f00151d7615386431dd51c2634493ce8323064436687088ddb1bb43adc477225d1bb6376847d08fe449a376c6ed22511d6680490f28e971a1c347832e8e630aa411146d78b6a156c39845bd8b6a16f436b47458d4e5aba39dc48d275d1ce60e18f708aef0b1c2bb95b88e631c1c8ca472f85aa470a396c5b529411c7e2b1951a8e27159c7654595979a16545bd89c124f22f2c5cb8713171a2e940878bb9020a107c2b393a50f821f3438f856f0b562ebc350872d233a536c5b0472d8d86402a38fcb97171a2e9420f871e8b2b2f345b389c124f22f2c5cb8713171a2e940878105083e159c28c87c1236e16545d7856f0e3f188c38ec42f1d9516564e085030b2a2ee238ac76d0f811c4e31492688e1b1094a3b8707a6ea1f1a379c4250a06041446d46ed88f644ea374c1090a311b9608481748dc7175c24e8632894716e432985f28467325408489f4845b128c119822d1ff91b7e2e385cb04bd1b760fa95668db315a469646738ad6158c2b48cca897b12f46d08d9e8cd739648f746618b7e20ea32fd6ef1f75195e2a880eb2a5918ce16982f68c270d041a182a90e21183e7e1860b82723c62302c3752699169e1bc83030d161b122cac5872c3116462da94d68b1f0b5ca1a458b887615422c4c65329f515de94f81fc87170e2c326453ba19a411411390888a4b14d4aed45238206041c4f344dd85a64d3a26bc6012cdd131e02d959488a722d47a744438886114c55944bd80f6368478282691e4d128e11b901689130dac1ac8bdc890b3eec2304479803a00b4086446f814e4952229cab10886107c553444f80a24072224c26904ca4032221d3c11561105e25a84b322351056b7e810502062e8a1efc0d5011d0f760849410879f154c1da8496877b3ecc6e382671f7d0eee1d483b719050ed626984a68763132490143ad884a52021d2c0f128b50e1e2cb85b109aa15321bdc2512dda51ca1afd6af0dd252821a2d3012b420e7219bc0ed27ed0cbe7dd8464865707843fd43299fea0c2218ad57d0d250c465ea8be2858b193415ec4df1b55083e0f0820f05f10ae615c823504563f0215ccfb7045e3eca14dc02d003607fa149c25105010a3e20b84aa840b081435e426b95f608ea131c1f91f91091e5da8a5f15ea3da45db4243a92a444c1e080f326c20d1a10ec6632c710576333815c843742ac39d4217aafa0c22109d67b2cb1084616b83031f6207cc0918032841f12742ec420983c22b5a102c6970d32357c56b80650c3e33a20e4c36715ad06f63999452837315b42a641b7820a041c4dd419b959a0d945d841998332391c0a38f3c833304cc09f8eb88307464c0b24161a07601740a081491c79056e344869106810486a5685b90aed047605b821e82370b1c1f941198d5e4734a6c834107e63dd4aba95da81cb5a64779409d84d64ccc178409b85a2505a04bc5630d790256128864c811b1a3c343833e80bb054423c4013898606443f44011855a4c52007c10f1ed5002e07681648013033c339400781a24cfa002c04d2b7d00060038d792722000400880db2d1a3612000c001012a130c6ca80051b1a001c38e972a800b001c6bc801109825dca000c0051b0200040038d790022029c072813f0272361c6be8323251a0fb41e78fc906f500160038d79000a35fc0dc8009001e1bb4907820f0626361c0008011017e04e408d8d7d0fd20fb4005400f800a35fc0dc803b001200040038d79002202fc054806724be04fc09c846b1b0e35f492c80db0136132c6c28d8b1b1a003c7228407267a146c29785e722a6399c91d8f4a800b00240038d790022028c04681391afa496400986ed0136362c0028739249a47cc3d1805d00de01c46c196cb1b1d017600880071af204e46be92590136362c92f80bf0f3a255408e8d9527ce363423a9273099500160048011000e35e409c8d7d24b2004c376809b1b16014c0028001027e361c1f6925f041e0c3491440058136362c00880a3014202340db80050066132c2038d8c802700040038d79027e361c09c8d7d07da002400880bf011a483c00587e90236061c9738d7b2632360a005c06f00da002c6c18d7b2742083a007c011000e35e40c08d7d24b2063c6ca847b08fe362c9f38d928013001c6bc8011045e0272000c0071af2004404e8001001208d411780971afe07046c04009802202fc0038d791b120634004879d249a48843f486ed0002))) (q (ReplayFast.packedGroup 6 0x10944fb48d78f923972468c2d50dc123367d2808f01ae19da461c32517bd23065a195149063056441848b78a0a041c458c8dd13a122ae24c96aa8e03171c3804891a8aa4e12445c159177e3eacb444883a6e235fc3fa442d893610b21c7c3a7071d21fe24c89e490fb00b4a41487ba9ae0b544a94877821230bc000486f84a22ccc04a486b81222174025817c84833354a7f8cee83770e640b340418082099c0dd808124fe0902432c3ef2e35212e56e836914c1189e07581288b7b5d24094443388e241f2105c1f5050502ce16988468137047c229405d85aa082c1d9831680b315a40828ad2804b3a541158e80804704341844021820a38da00bc025002e02cc4c1401780b2008c012809b0042005c368835906ca01742de88c281372244368888a80bb239c47040258c52009202dc5732399015e2388fe8804b026c02c805d004a0d74a90402586922114311835910fe158443d830d1dda015c01280170866220c2108f53061a0d64776805a80bb026c02e806510dd017631380590692015c0108017021601742d58f6a8c4f008c01080170b7b0434b2d40b380b21b441b8889080b70d2402d80571b1e16bc7a640a380fe09c204dd54f00b224ac43b835906ca233473688b080b3026c02c80a30da225e44ac869b129a21944178d868137016405186d11df2016c04d856d09f2189424b892f12de106c34c90150fe220b435e86d10ad2253204dd55100b301644228629123a3be448f8059013639b4466811f25863be402b8e3d020a212a04dc91d1df2247c02d80570042005c088904d1286058408385a5150d016677c802306ee0de42de8059123e2474466809b209901662de802306f20ddc2b986210c4e016445b88c110d622ac10680b28c4f21f44a080b311a10166011837706f216f43108573002e00840888057020e016446b94170aba0b449d4886f07e208bc6ca405980b23dec74f45bd8c52015c356805b0ade15442808017004600841bc811106ee3be448e88cd209a55bc168810705e61da43e4861d0a2a249c1068f7a8167016402b8021002e047c791810b1ef5028e05189472a4218944b484251271028e4a380b30aae028c4ba95210ada255c8ca87c70fe2189480a89688167548427c8dd0816315748ca40a38c3e5482011c0b300461b0c2de4023816602c40518057004636dc6d68ca30c4e06d49d44dc7a9623aba651cdf7194608bc6ea8dc69bef36b465180b100b23e2c802908d046a417a6f9c149028238ea6d6c0b1014606d46db80b3004637cc3138dac9be7375465180591bcb053415c4627860237cc31383829bab36dc33a8dd18c4a54f26dbcef90162028c01080171b6e42344258165011604346d68dc09b6f328c05980211b6e37440998dd51b8e4adc7574dd5994602cc02c8021046a08bc80292b71d3d374602c80572d363cc26dbcca30162028c6db822f036a3fda6dbc141029a015c6db8ef09b8f328c02c8dc70282407c115905e9b8f016402b8dbd9e0e08ac78b4dbb9bce050425e4db78162028c0da4da58982112a4bcc56312b124be497861f12f1328e6518da5111536b602b8e329b4b18a4ab74da19c664ea26cfd48705e5147e28f8f489b2f1fc4a6b4d9580b2005c011905f0456407c3138200950f38f475a85271d7902ce05985bd950e16f2651c6d50b7902ce02c805701661c24b198ca32a8d02ce2de80b3016218a41eb8d950c3a367c1d78d969b3f3be402c892721f621da6cbcef9125d36563148ef91199364e79990cb0a42435a6c8c6ab0d89363e02b8f36922b13e433b4905884a1b5a2dec905122916ee2dd85bc9223147c7a34905922218a448249118da224426c6c69307365a4a6c5c509237936261528610985716d46154d87820a39726c0c4b1102d01f66c0807c9b0b36140b8816f1ce93616000816d1ba9360e03a94129b0336ec0b9816d1b5935fe3aa95e89afb28ec5128587144135ee0558ff107a935e626784509a771ad42a8914b0d221c5a438c69b10e11e0625f84b109d64a0c0424717a84a560a28fc7170a4e147c88b4717a232148489143bf83120efc1c487810e2e057a5f2c02f27e522d63688a0e86db22d460d8a7706da2f9245ac8b515ba0d4c65648b586b60d5c54b4453916a114c6d284b51eb5339626084c5097e44e2665c03f02e2489a658c4c509e130be8f795fb0bc930ae3f887fd0bb208ac2fa4c03812a137c7a24bd78de21a4a5e6c4ff0ced2f2e0a18f00977304cc09f8eb093c338fc0a38f3491ff094413f472b80da1caa049c4bf01a2024c90348df91fe237c4f04bb58b6a07842ec4bb1a3a21af24e0c9c122c52ebe3d68a69174b077c0f08afe972f33ec2ac8d56971b2e342ae856918212e36601856318112dee262942e96cf395c0004b61834206541fa91fc95f7573c8e783d095eb03240608dd095b70944b204ad3884a5214a6b47a58a3a147c7a144818ab2465c3d2848091ef02a405c81b4913b16d444e483191ee4db441840fb82d2059ca2780fb005e02e423185549567067c0b34ab1ab2e3112543c6d30daa260a53cc5690ad627e2532c1411c7d28e6a3683d493cf286c2b28a0693b75bec50d810317512726347868d01fb048c07e49c1ab3e452a4ddc56b18e91b960ac961723521b920a7c14f23a5269e0ac850523765a224d2c5532b4e15424b9cb6b13c2) (q (ReplayFast.packedGroup 6 0x4fba1b6c69d0d720db435e88270f8627b46468bbf1941075e11790ae808f1b54023869d06ba1af441387ed03ae4dc2023c0470d3a1ae41c0835d0d7a209c3f6937103aa1076ab3830322e20b6cafa80491d55075e0eb81df162a230458941d79522230454740478daa1a7489e86bd104e200c3e187630fda1ae41c08b771db64dc445089e9008e146c087919714aa26cc5b881d7020a228c20e85151d762db42838495091a1b6c75c8eb50f3636924f4c69d227a1af4413876313d21f0c6c391978a4607726c3c9b31b0e2dc28cac10305f13ec67d8810ca3131a2c8a651858da2321a5bbcb7703ca27b2665c105020e26d24f4cb7303ca27a20e9c24d03a5058e0138162938316fc4e046d98d0e1b62658c0c71995034e0698cb090b71a6c42d45938986164a8bfc1c122fd17b616385ec83cb0d3c0f241bb833a06ea6c4c3971b1105560368154858b0b14324411986ee04621afc6a706bd460e1b3832a8243194c0904f9d855a3e72304c2d7283d0336066860896f70a345bd4007830a001a2c9c1850b2545fe00e95bca2fb0a74b4a4297852e4fb28bdce5f2ca9405e3689016a2f301447555177ace2584c09549bb8ad226ea680c4211a0134b6358868f1a5a25ba21bc051086d45d62069614a2db1b442b14c4788461084623516b8a060b548d74d7b815a35ea2afc55f19c2156c66b4d2d88ba185a2afc55f0aca34b28b4c3b70e5d0d5ea9c835717193d9e8e28d469b9707c46db4daf834a43f238fc35d0e3d352e1688f7e97cf050479a49d1a38a39746a542499f7e20420b1c02f003627444a9824902c602f25eccbd917cd240e6e58daf12063d9a893c699224d459e2b48d38a2c715a469f4023806200bc00f81ff004545861b4835d14a50ea66008c870752313a65cccb91631455e5b083f5034a15528a7c02f0a1654b28a6c69105ba54b28a5c1a5034215325f5d599153a0d6c5f5419189a206426dac303060a0a6c6da5145816e096489d4db785b636da89dc3c527dd44e633f85daa25f1b543688beaa24f1a6c34e8c0ea21701fc8855125a37e12e2891c6d114693dfe0848f7ea23f0424a20511b81aa09fa88cc36f2be1442e0828000a1f7043c00043dd883e0f7286bc109000143363698ce0a19702dc1e29532a1570b4c458508d8da229f246bd6170212235c3b450899f7e09f2826c0eb2e45412647b85b0a08b552c086503d857e582a81dc76b28093f362868fcc826b04d48e2501b814e38225a5c6991695405e36a8945286540362ba816087cb13fc1f24ffd8b82558a7fbc0e102b93fa69b0956d0c913c16aed8f049fa319946d54fcd8d6a581a7e0d16b04053efe812827e9f6f24ac2e1858e9383170c4e04fb38b723d927d8d1a12a953eae36a940a9f4b0dc41b78a969f2f00c400f81fe82b7056c3884f8b8da233d27bed623067907460e8864a9ef728bc5a3807f1a3106f616f83c1292a444ca2781bc90971ae41b8884a9eeb0a9436f4f61803a07cc18480492be90f2e1e583cd01793d7e00f92dc9eb70c14780941e9e9f576c9b14f4b8da23d0e36a8a9c9e7b0b5c192812901d60c12799c103035e39aa798c1391e79238616f88e1073d39de13e8e7704fd3cbe27b80bc8db31a3430685548ac7158c36c4f2b81da05a2793c1c322253c5e16f83c128a2525271fce3f24dd3c1e1e083f49e0b03ac6e04f0181d60d0a77fc7e32b493be61e480bc9163140c08488b09b1f142c6c74ea781da0432455cea717f2310c67d8cef140a335467382d50d46056428292650ef21dec40687dd0b6a16dc7608cf3115633da779c50529ba49ba753ce3d0da23a9a776c3a703524ad2753cea719ae33c42b48a0719ae1a74a8a87c3020a14642128cc89107077c4414eeb8da23b1636a8c829d7b1b446224ea78da22fea558c6d119e10eee5588bdd15620eec6144e9597f61b445fc4ab195620ea4acb8bfa9ca308fc7284e7984fe45bc73bc04b040139ce9aa825c9cdb513c1a34e679f76454a72bcbed198a083454f4e5397822a9a728c49b0a120564a07858082ef05dc2c04e4782061b8a71fc159284538f61ae837114dd38ee3f58801295d38e61b88a8c9c670bec6514e2d832a04b2713c1db03be2e22709c453027e383e7138e13096212bc7074e13a1ce12d47094e279c2a43e425990e89c332a9c6fccdf914ad380e5538a9f155610b45524df983c6290a6fbd6971f993756abc91fa9ba316f41a34db788f20c226d6c16500160a6c7e44d9581ae023a6c1c6512941005e00b8d829a77005c69d4717802e1c5a3c2c0170f091e4e00b87928717005c1c54217802e085a108c01704210e9600b83a48b93005c2e44d8f802e4ed218ac0170629057600b815c9aff005cbb04005802e0012651c01722992d0e00b96568023005c0084b33802e55a2543c0171ec1279600b943c93a3005c81e42bf802e0afa4c1c017244525e600b960c8b1f005c2c74975802e3e5a4b7c0172af925a600b952292b3005cab947db802e1f6a4abc0171c71254e00b8e788857005c2154899802e22624a6c0172625251e00b91749287005c9424941802e3d7a49cc0171ce51c6e00b871a925f005c8d3492b802e455a05ec017017913ce00b84f28067005c01945279d8a3b342938e40924f1fe4a50491f90061fe248ed3df06c24e3a473c50529b92386aed834091bb) (ReplayFast.packedGroup 6 0x3b40868049069617f41fb90050732180e6f391e68bfb0b0c1f5825907390d2e3a496a907ed008e1a5892306f215d43cf87410bda36dcb2c825d00461864110860307ee19dc46185fd0d6e30dc8028a6f15022aac5518a43047e047c7965005a00a08ac117901ea00b417c11a9004986f1bb42ef8a4da75224a602890448c07248c1bc85750f3e17b4b2c892912460de401182cb0bda59643a0834b1b6e097430c961f0c051b9e3738a4d0b72292a51fd04708ea4102301cdb704421e7c2ba85e50d1e1d2c18486ed2ce2226c2428f11242a08ac8028df504ce4152242d1d91649008e1a5892306f215d43cf87410bda596431588ab147e0fdc461848500464ea2242c3f711860de42ba879f0bda59643768603233a30dc2424a3f92460de42ba879f0e8217b4b2c8a3f1252008e17e8051004610d251fc92306f215d43cf85ed1b6e59643a488ab0e8209741a58a3f12530c2416e8928947f18ac2ba86ed0c0617e43cf907f208a012451f844323ce40e485182671c4928fe850822b08f640e21a5c92306f215d43cf87410bda36dcb2c84e70cea0fdcb54834b147e3f248f683c3216a26dc6f390a123cd28fe1a585ed2cb236dc33a83f72d52248c46183790aea1e7c27383490e82097489385e5147e1a3c18490b51bce42845215127ac3e4ea251fc6190aea1e7c33a96590bca16cc3478309216a379c03286e7949e291c51f8a3d148a449c8b5434b8bda36dc33a83f70e820d2c16c8fc9192203b4a37434b924619d41fb88c306f215d43cf874106961b9c61bc2fd27510d2e49183790c5617b4b2c8db70cea0fdcb54866f186e1a2c1a54c3792460de42f6965911561d046db825d0aea1e7c18490b5186d43760288434986f19d46f38065130f2924526898711462912491c5ed2cb245dc1fd83f5060645c418591790ce219d48dd868b0d1e3aac770801f0092248c2d3862b0c2e46742304923874e155c2ba861d21ba12ac61b8e13124530de8e587588e8317b46db88110e8230dc1f685ad1e3e3dc47e48dff866e4d8a61bc8110236362418147418bda56e49b78db72b56402c95a82d91f920de485a80490aea3c7c08680f126f236cc38d85b08dcf4b4426a84670c32008a2fec61925f117b68e885ed0cee481461b87410bfa37fc31585e306e6135c1808315036219dc97c86ed0f3e04b43738dc7a40e08bc6e352079d3e04cc7915205a3a217b433b874105f617f430c93790536008c2875203885e1bb28e8c5ad062946be3688cc68e830c5461b85fd1bfe17b41f981970b5a19dc15687412cb6573c1ec50c18bc61bb23a0c79f009e11e408691ff03fe1d04376861923b642cc44d4dff86f2246a2fecc370bda0c540fa81ed03e6430431585ad1e3e17f42fb85ff235e41146ff82fb07da40749bc86ed11564d8c0c986f09bff0fccae78dfea18307cc0fa8c370bda0c541bc861d239a1b148bb83f323b61a2c0cb8305021a00bc0768465086a16b478f86ed055a56849d884df2182206c7098cbd0aba32fa860d0b30dcf1b9c5554c378b560c52491c9f717da30dc65e888b198117b618a82c707e20fbc2f69177067a16ac48d8161009e11e40ff86190bc21adc822491b8c461b143458db4862b248c1bc879f0aea246c18a83f711864ea25ebc62b0d6e17845eb4e2fa182434a6ffc8ab2b5210bc13f8e2f0dda17fc78f431592460de4804891b2cb60b1c2ba879f062a006c494c12b27510c563cf8575275204ac07b802f053618642f086b70629248e48d91771ed5246e18082ff22ee402c6da86230aea0392475cdcf23a258aa44dcaaf0da22ab2426c929123623ac44d884d1bfe248a83fd07f08f6423a8ffc5e329e947ce7fd8def04ce412a86ed19d08cd421623b847f210942de1068cc4a16742dc118823920bd0c4e85983132c7e3cfa189c313061e3d1a859d0dd20e942c68598471216146be1b991aea3db0b647e48c9100a23a9a2f5c5eb045e421e83f8471210d47ae3688cc8a2ef45dc16b90b88f2309cc3c851d58bfe1bb28e8c6031f753fe611c823704623fe28e5c34923963cde2218f368dcf29bc5578aa3154a1b9c54f51cb846210ce219847b08ea41ea219c433210900e601c80370001472623386ec9eaf04fc7a6cf4d08f611c47ab50f980a2014c185509b8ac22b32804c3731fe201a27b9cd4d1ab2161c6b747598eb240247b94631a20643e4318909aa37b11dc9b551bba3be5ac43a451b3a92a310a8d7d65b0c121accaa551ad823e2b328d4c11f1835469e695811f1811467e55a849b15a9465e8cb90ea9147041421194851145467605d9244a1730c0c85c83048c1b18341a1519788e243d28bcd179061512062228480a2931b4455b4b33aa0216c22e4d1490b922cca066c4c30199372e33f85168ab7156c4604329a38a4e9407f841b0651361e2dc8c8d8ca65282508ca11142e11144fc421783da085a5bbc675216a0a0a58ac3a32dfe002a023c047162715a4a8c49ed8c4a3baa023c6d5008e490236dc1e1299d011e023912e883b0bc433e86bc808f1b5402386190d720e0402386db083a3d2c35c838106ba372c11089e904ba1b4465c8cb5041a412a4f4cdcb05b245c4ae78c9103f23a9a20ec1f508391b6e1ae86d50d3a1af441387c30ec6465c4d98b71177e2dd21b6d3db2cde19da023c0470daa0db2283d1e12d06)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42341b983f723c20c041bc85e3070e462c2f58677055a568405c84e3276210f44a14991a16e2fb22f5cc7f07ee19bc2d48da1087a47c401793590bd6226c24289911caa052447a8903000239842f7807f198926466e0908b13ee280c4fe45eb8cd217ac2b3856b143117ae33495b50bd6264272ac9f90ad228121c3c5e30bc24784b2f838701c257ac4ba93372b36429c4a1c45d1286226a1c3c4ff0cde25d43878986808b0e9401183f705f640241bc80450c5639541c3802306f20e9417d804507ee40241b9829b296e462c2d480e1200625d477788aaa00702e4505919c9ddf0e941c3837907ee0a6c8f8862b00460bec180842f1ddd2666221899713262664a6289949ddf16a4777852f08b90e1e1bc862b00460e9417d804507ee40241c38e5583da07cc80184ff09ee09244ba95a8870f008c1d283f70602402414d94b71caa47c41c3913b0b62038438d8676a2770e941fb829b23e20de4180837323c2402427f8975115615ac4a191278ace2b0a85ec1f1211b16fc6c7505f83da07cc801cf1f0bee363a777d3790ced3b4624d81209cab0a6c89d466991ea11c46dc80010cd205bc72a48398dda152441c80651bae4e1c09989a514e126464c9841f1321363ea1d8d8f0065011631586b12d56171cb2f80449d8f429c6e48fa69c87400c76484711da111767a6813308ba19a26ffcdff08a5390623d8475217937fe09989a59daa5c0c7634943928604cc0a18eef045e3bc24a1c9431cd208bc7324943ac8604e41178e368cd339bc2388e7088bb050c09c8e4108e2390a1d2c3a508ba008c33483090d221a2c34782dd0b52179433b859d0b5602641fb91f10aa919a6b0f85e50d1a1a1c2e185a90cee16742d593af07ee4a6c2aa445d874a0dcc01186191baa1794b0f83090d16453404c915b0ced0e9622e83a506121a4434582dd0b560de4315802307ee47c42d486770b3a4ae21d2c45d0b5611741bc862b06e6008c6db83a507ee0d2c94d85a90cee22ac315842f0bfe10cc82f842f11563d342219394874b0bf480483a507da37fa1d2c3f707860f144b48943134a3c7c33483a4934b324412c80ed1415250e331867688bb0dcc011894306121a2c8a682dd1f9210bc6db900906f218ac2ff860708ba34b402a89a50b5a3c7c1ef49a587ee47c4a9885992cc60f64b5580a72b56023a4a1c02306f218ac35882fd085e36dc8048373211a0fb494d8943070e2694b5583a500ca22aa846c3790c560dcc1fb8dff0b5a451445549438886008c1bc862b0d620bf42178db720120dcc1f6929b070e2694b559127074a22acad5856b13362b7456a8a4f156a2b9403f849b29750e961e183c5211a250c4b482831e3e021c1d293789bab1a3434786870b8627041848dd50cad45168ea8676a27747c49d451279ea604e47f24f63acb245c41ec4dd7a3ea3d8a6d4cda90272375a851c35d06e229c2850cab119dd426e8469355269644ec0054dff9bfe0fda846c2d9210732448a2800a8e03198c380507d8b8a179282fcfb5045e11d48635047a35a3d3a03ec07d0456240a81cc06515b9407eaed833c8e3f46f438f4e3dad06135cb204aab9c7a2aac5564f4fa11a29ea796c5e329ed3c567098602986f33dc3688cf897af384c68f40039fe2000a555ce3d06b22fe2526d1db26be0fca4a8d26116a1246e7098a708e8315ac84d4603a35e33222d3c5a720d6050478c45a782a204fc79140c1aeea1c140608e14862b3c0c78a82671b39091623f847d20f9008e01182452cb236dc18a85a712360de42ba879f1246199c33184d70c561adc80285c102fa24a43a08fc904ae5604841860292375964181917107e61a3c55545a7862a09146db8023058e0fc433885ab22e2169caee8986862b09146db965900460c541bc85750f3e246c1fb88c312a2198c35b862b0b8229340be4951804609146db831512360fdc46183790aea1e7cb2c834b200a19dc9d4879f0aea42d4adc91e72c3e05f422191909237008c1228db7062a0de42ba82c70ce219d41f589872bba3f249b1877f0b610c5680583fb060645c433895dd12a10916011831512360dcc1bc82fb07e2248c33286670cc618ac35b81f50bc21a4c12292e12b9a064c5eb424583f207d4ad38244924716b433b491b862a008c491965b2b9e0c14347891b07e62aae0cb85ad2bd60f6248dc9232b9e0c5401182c70ce24ba42d5891b130d248e18a8023009e0434013892307e6065c2d68677148706cc0ae4923858e248a4c3ce7b2c8218aa4a8c68f0c91248e23c804f03fe043431186190bc2572c076954b25d2525435b42458c9a09142e781fe8e831e1c105471fa6e643d2373d06508ea41a22f6c8c31e9d0c4e8a48ab4804717b46db874100460c4c16c91711f9247b464889510bfa0de407685ad04b21ccc2ba879f021a02ec802801f08c21bb444d431380461d042f68db72cb2097449185a70f3e0c4c1a483f10e3e40144c386190dce379c93180d5061238247fa49878f3e22ac4c383df1bcd1c7e11086070c3222ac2d69202862717b449185a70f3e1d046db825d004659648bb830b24c60c4c6f383f32d5242cc5278a3d0e3e291a189c30b1d56007c93191790b4e59641f7867523760c4c77088ab262241fc2558e13046229c2491c5ab00471d042f68db72cb2248c1bc85750f3e008c16c8fc91922) (q (ReplayFast.packedGroup 6 0x3bbe6488ed10015015e7f1847b00ad3b4605b82592dfd3a5667b8cc70936339a22ac42528ae535a0dcc4550371398621e90a903420e7a72ad0110efe42a2397cc6718361cbc6a64e4b829a050477a4e2f8d1611648a64df7873a5bfc1eb4dd5a14e4ab43234225817608926e4c4e50b3512f609984bc9b33355c08f8c269aff36a478882691bed3236334948c8b9b429c39e80310b9923764fc88dd13fd31867af90dc8c63318423e863098c3442423b910e987b319c11f8b44977314146a049e19772278261bc0bb28c930b66a08d3d0ca635125f0d53b18e12f5e2da85f117ab42b42eb45cd8b9a195a188c31118c12f4e321825c86230c441db8bd518592f4623f8477227d2d8665986d31ae92c8e36c8aab8da2542a451d6e504f905460a888a31a6d280e3698d6e93d352343698b1700fe32124ccd5530aca2646b7a8be107560ebc5e9498199e2246e3698c7a9147107c2118d1682a310842118d02827f04fc0a88be6827f3d1c09f90e0904b448423a91168297392c0a5813f1de91cf62318dc9214e02ec0e846d99d8a33ea32bd5810c8d193e21e91dd073d18c623891168c1b286462b8b351a0634bc8d3807f02b2366226dc4e309b6193a301cd571a8a4e0c51d45bf8a0a0eb222dcf7d07f10ef6b788716874b0f149b1434b9f761542022c6a3041a0482011c04500460d2cb2d8213074a0fec35a82d70c1242e428692f50b96184a1d2c023069601141de81b107490ef61a5804500460fd41e483a58d6a0b5c109965b2cb2182482290b9004e0d0c9af85bf0db2180c2cb82be8697011401183a507e60fec0d981b1069616b42d585a10cee35fc2a643a5808a008c42282c71b2a000c1d281b1237624bc1a5859709ee0ef432b81f10b562704b6095310a9a0c142a9845b09c63b1cb0f92ef1e2a1cf4988860d08fe18c239ec24504621cf448d4657869621146da86910d164bd422f862a877b008c1638003074a06c44978597008a0d2c18185ab2a610e961de83a503f2477c0118045058e000c1fa82c3108a195c4128305217a0434b0f802f130243f44b489e91d8e228c555889b1d2a183c1068f8b19e52606022830503f2008c163810d005e587c32b8d95108a02e42cc84a708c615342d48f1511473d5c3ac4825808a0b1c32b82ff1ed5195e85c8b6105ba049a1dec2c7074a01141fa8db505b20bfc87e8b611ed50e960118045058e000c1fa82c3108a45c418583031ec64674348868b16c2455c1de8eab003e0e9430c86568e7b384c1ae8ab48caf22ac0328f368c1b54dc5eb460385ae36d2263c4c7105117f60d283d88b970b5c82290b90c19131e1188902890b11c481f43a585860b1c497846307490ef687c84c6874b2d848ab894d0aa90916122907e86974ce4b098126851f08ec1178244847738bc23e847f217d011602283790046402414782fb069607c40fc908d0cea17842f181f506e649ec18081d507e20abc1a483a50aae3f64abb845d11365a4411d951f198e33548858b248477209c416874d0e7a08ec1de80a313210ef6591820d16050e960228023201219d41f885b1070f16642cb892e869701141b9828f06020bec1bc8023058e0a6c33886750c561ac48ef927b03aa0fc4a7b834b0aae17ac30b85cb0b8e17f445581690cd201944cc434b86961a341d2946886971ac434985f92a590a3e1bc834906e601141f883eb070e0a3c7e4830905b60d2c1de8ff501f2155c30c82c70ce22174aee8987090a226c3018c3700fa4a5c646448580ca280c6e6898113350ef61b9828f06120e1c011868b229a0b7430c8657080e4cf4acf80b9024e54c2147c04507d6008c1bc838705fa228c2ab961f02fa0dcc1f88db7069603fc15783490c320b1c1618675059617f44db85e5011e16cc1478c3d1136180c61b8485191a3ffc35e8f8b104a209c09c874d077a08ac10695e917a132366798bf919f6339c5f9c6a7041a3b42412cfff0d7a209c41688250f861ff43b68f8b191a2fbc8e28bf2991b08346469493063530f62ab8c3d0a7201941898a0308a604e44c08fdb1a5b467c5724c3d92860194501c981276e2a241db8a7a93033ffc35e86d1104e26745628ad70f862efa451c3870046587c1b986578c3237542f24387808a40241bc8373004618ac35882c7058619c4165838706121a444c08d2d011e10bc02a4387808a0dcc32b838690733c441158f828e93448423d910e8caf11e43a44387808a0de416382fd0ce219d431580230d620fc41b983870aae17ac30b868d0b8e426c45586170b8e16cc1bc80650cae40e4561899b11462b9232bc6d115be26745628059156d17ae2fc8fd8870f0bf435883870d1a185c1d2c53d0b610e1e35891810cad04de5618105133501161d283870bc617840fa81f103f201142d681b3204a008c1f681b106020bec804837906e642342d093d30b5619dc0ae8c7f0bd64ebc017850b1f764ca441c889b1b8e280c2298137134920e641c80650ad6449a2f5c54d0dda10648bd889b2b22121461b85eb140605244d24a03997a15a466345eb8dda422c61e9095045e41521c3c3790c560e9402285ad05f64024011905f074a01142d683790c5617ac1b9829b26520e1a4a1c94308e211ec88a4943a21a11d488445eb8bfe19da1c3c0230b4216ac2a64045804640241d282fb008a07e40f881f50122) (ReplayFast.packedGroup 6 0x8341c08dee80bb026c167868b05b60b74133805d00be04ac2028349061645e4b5981bf0a5a0d6460889d7160e2ffc60486f303be109409d8f0c8a5b266c55a8ac3149e411c212807f1b451016296860302561aa43808715160e29ec5ff840503be1094a2247158e2a288459c8acd19fa077c082944514551c5638a87c111aa400c50647158eda470a380ca191a062cd456191a718d2077c03f876f1e161d34b548271045e3c0a354cd371a9a28b4397871511a9180ea8286cb076e35446088bff18122e3428184250d0a3db42db85b50876308c3808c1e8a5b2f6c6338c5718be2c3c6268a8903be10940958a41023e2174786440598a630220dfcc1b06b22b720aad5dd2b95018e681807f1669017e133903907a20e041aa95530c4a15d43cf90e080bb099c51d8d2316a201fc5748c7101360b3c6ab8d450a06309c3548a3b1b320d64301810511aa15743e087cb0eda1f34370872900ba0c6c296840502f206fc266805f00c60552215cae3158a2adc4828ace862b57e48104267813610ac1338c550629183635e88270f86183218ac315103b1b442b1c37106ba29f218ac2db04420b74095831501fe274218ac871062a1b442b186bd104e1fb43e188870c1b230450788d51a190d5e7b48b2a862b1b4469c8d6915be353c51780211839099e215809b05ba0b6c347868b008e195c18a82670e02187c223431581360b6c34780470cae1a2c18a87011cf6198c223848b22890c5604d842b07020b74095831507be3daa18ad10b07020f4418a83568857026c81c82dd02560b6c3458047070205f421589292019026e04d8c05003600bc016830901da03ac4f48023207221cc30f809110f6290435b881d1f621adca8280ff012241142d98a290c1a13e48a490bf092e155c5698bff05aa20fa4f4c30906aa0e041e880eb2aa63cd46cc801b012227a47064c05aafe008c30f83092afe0c0c81c80ff0692274643886d10ac61af441387ed0f862744443cd3f1a72455c562409b81360c24443812b021a014430c8c55180931a66959169181130161e883812aa60d5464d90d91e6a5a1c21291a6910f0c2404d810d00a231541c08047221605f4b55861f0aea1e7c4558447232d21ee51d8d2316a2366443d8886951f2facaaa8f4294832f6c4ef8c6718be2c3c6268a89023e077c443c07f1b3521ee6b7950916a11f5eb208fa704ae02ec6d546d78e0218fe2a996aa8af71b4c5744357a02e3832133c3d12d6604ac23c83810442099caa983552042418479a822b208d099e133836f06e20d5c547426784420e041e8831520424184706822b1482576413395dd212d0ea682b822b20250c564438991062a1b4421283a8862b221c5ec83110dae264204dc3092d6603fc35b913f2afe04347af80511e8e008c27c8db704420c0c1a4812b02d21adc89d85b3229242fc24b85570b561f5c43d8a290c1a14543e387c10fe21db404d86710c9612642bd8315180a207204dc5b307ee19dc1d3863f0e5e026c602c1df0bad1f5e43886bd104e1fb43e187d7180a19c43258499229a1b444e88c691a7e455e7b48b36a29b1b444e88ac4980b21c435e88270f861fb42d986770c7e1b4460289d10bae2b140ef8b36a29319048a2d5dd0ced44fe81c957ea2771a4c287887d126a195a893c24f058922b66a68d591ad622b468b51218cde1bb288ccbcd017924a62ef8928a22f1704494817ca21b5ba4495817c9483290436a8a4ea2170dbcaf9510993362ad403f8a4e81372c1c59c809b165139a67348fc8a18f345c6ac849b1ad542feb3e90c69c7738ec9b84c9185b242fc6484ed199223b4437850c7aee2192a85fced11b59388e20f84451c4542f616c83a32dfe36b284dcc85196e126c652487b94f62a2455a8ac315aa2b7457085b50a0a21ea547ca9915222a3c54b9119213515fe0ac857ea11b423439650b7a18a42b4396509b8d32230284ac6a7041a58b47b4508da15a3da283fc4372e1a0c2282fc0a705820a948444cfd99fa34aa7c1c7dd09f5354669b8a2d18364e0c6a64c5ba1660bec8024c558c3e008a629cc1111aa275a628c5052a39312611093d32d61249e2db9629124d20fe6888a0d1a3620fc5df481d9aa234dc56e8a2d1ace353460d820d05aa23541ac8f830f821db418d455b8ab61af44138c490a0a230440e85b51895312662a905f18a1156e6298c5b0ab6312282fc509296941562798f1e9aa3354460886a5183d354635386a91aa140fe59c807f1a150c566358bdb062a317a72ec67507ed33f62128d0a980b39746024315823e083418a4c05980a114c67e50398c4a008a80fc5b5020a1152010c20d023e0082720ce41218d25468e088d48af7254459f857b16693d1e7af84791e8d28ae5158516a00710940584fe39a5634f42228cd4848313cc24b415182a209027edc0b902cd30866108d6e987b30f46b54eef88f23bba7eccb351a0601fc50c4db99b725a940004f8b884a51fa7c1d1a91a993bc628284549cd35b9c02482928997590c73481331de100ee01d84ca9cff2d9c73f4f7d881a4e7a7a3c5d1287d31a65178c691a9e356c2848f469ecf407c1cf4f6382ba1922504c41f084628227abc6ed1dd5397672e8f668be716d42f943578d720d5a2eac4250ba93d1e0ac85809e2b1a744604f119b662f324ddc6d513753bd62ab854d0f3d))) (q (ReplayFast.packedGroup 6 0x36540b486d12ba2017c56089d30d3220ba374c0f9064e026c8898d49235641f207cc61901f11a5e08386e88cfb19f434b8b4a8cfb1af441387630da226bc588961d15fd09761e095a881f303e4193809b0d72179434786870b8a19f412e827d1ee256a449183f6858b0154019884d0da219a4434425d864e03e435c809b0bca1a3c34385c50cfa097402f810f1152006c04882c50d0e27240b3859901f522a607c86b901360c9c2f2868f0d0e19f402f810f0bca170c2e2892900aa22a4019467d8782090c1f983c113b219f207cd1ab064e026c07c827d126e56e44f4899907820fda07cc85d00be256c07c919323560c9c04d86b9058a1ccc12e83c10cfb0fdc2d6867c858b1ae42ba89cc81f30c9c7888e092b72177c193809b00be1b1c4ad91932356106c49480f9139656440b486d12b862b044e686990d7a209c3e19589058a5554414956d249103e6193809b1252017c363895b0d6a46ac20d834916ae0c7c16f80f92b221b444e68ac10d321af441387c30b56274a5abc6930a023b443688ac10d321af441387630f8656242898b371752076cab04ac1882a34fc3748bc893a7562403e82c4939b017c6f3899f1d5e3a3c11a91e4926f0a0c3c383fa864f026c49b85c102fa56e43c3804d20164ad4a47831d064e10324e5d4951e0e06c40b249378c321704afb8fe90c4a026c0be86b923261704354867d02aa571432b467d85be0f04a4a8165289e067c0c983470b621ad42ba409b8136017c8b08371013719f404d86d11815026e33e96d5013624dc16386192bee088402f89ca926f24dc33e89cd0c3257dc11086d11252274a49bc9cd0cfa1864afb8221013605f449b885d0da2274e5628d0514362cdc5ed8d3e939b017c33e949e93971ae45ab467d8cfa159456086d10c4a2fea33ecc5315821864afb82210136017c35c867d058e227c5ab898a913f0424374467d98a62b0430c867d0c4a1ba408489cd083e272a374c89f289a1af233ec6e9104e1af433e86991efe274a374c7630f861ba4289898b29f22682629c05f15821b445b24ac180be314c560805f18a61864afb822101361ae4634817d126e21743688c6d14d131a602f8c530d3a31a435e88270f8618946388a5914ae107cb334c7180be026c62995f70c32088435c8c71058e2d5a638c6b912521b44636cb9b15fe2f2403f820d06fe37ba634c05f0aca1894b6e4937858e1c54adc8811049638243c380a5126d314e02f862513a21b4434e86bd104e1d8cb3687c3140e283c20f82c4980b141408494dd2cd92f6e10681db00fe37625c6c37f07f52d5e1bf955486b70d6c5ab4ad386e245820ecc1db03b12a3e3688a6893331e1c0d881b307da17942f493f8914746fca52472fa74a289a248c3691ea10b164e29001143507ae12882c48137026c130804702fa017c2e986b90e2a0f440f5837d29e638f43978487092226642b489908e5f53cc1be871507a2256c43d82e982923ac20f5c6b900be011c04d81eb02fa1c541e885c10e5e449c4ad919305d205a41be94f30c321aa46ea8a8f21c23aec7cf88a311be0eec0b68787258d2a3e1be9577148316ac00748a387a2438470b88de8e5f011c0be809b0e2a1ae402f81eb0b8246ac8c982e90c321cba38ad6e7009a0a4a0f5c26102fa174c235849309220df4a798e3d205241ac0f591008137011c0be86b900be0df4a798e3d0e2a19c4aaa8f4a80bf189402f86d10046290202fc05f05ae1a3c3128023008e1864348868b2c9a026c17e8e011f4e19c43688a8e81370c2c1a486d10c321ae402f82d71ffe1af441387c30c4a008c4518329194d017e02f903901361ae456986250aae186418189d90612587c3cf85e50d6a27041928a2a95a71b4435c861906060d241849039171a209c3e1862501fe2b4c9334b8d8d7a1a649654ad38a320ca4ae48ce894fb1894b0f4a419146159476248a38daa325202fc05f061229047b08db72bea097e4519073014e097a520c62510e205f2515ce6d073d27a6b04901b04bd266683090df204246f40f5487b93320eea397c6b71ef9017e02f887b05ae3f24397817d1ddd1cbe8b88fc908f20b5c39791ec93b34d84a0c487b8c4a21ea4e8c6d1107d24167c8867690f721ec0be85e50d0e1a34739805f2cb21b444824929811e36cc46649058d721b54a4692671dd6405c6438cb9083e04146fe96b31d4921ee02f82d710e3587c184483f8ad615a466b474d98da2a42397c051222e3a9caeb47159f4e1aa433b8f911b550dbe1b7837115391aa633791591f4d026e8b886b90701017e02f86b9207253a202fc6b900ba5ba4001804680bb1b442b1805d00be026c01186d1037e10143548b2b1802341434e85690d7a209c30f87ed1ed23472354c09b037e101401186d10d521c064ec8c0b0de701642b4867911811aa62b68db70da213e430f869d044214b48b186030ad2286a301c5b50c06016459b4603841a16d40ef807f212a376421d885d092d14b646086bd22a2221a202c6d1183a28bc69c82678d3a459c35e88270f862efc6ad41bf8da22b7c55b8a7d0d3a2b1409dc5691181026e36a86d1008e3eac7a5948d225e405c6438b1903be325421288cf0fd61fcc3fa87f70f6a1d54a52826f093208f432596ab0ca21cb465a405f8da240e45f586d50da2011c7a5912f202e21ac30c8e3d196a) (q (ReplayFast.packedGroup 6 0x15942ee8c830fd61fd427c861f0fee1cfc1358cb484371b442b186d109ba0d6c02e81d50436008c27c8f1f0c3e19442888ac5216e34fa10dc35b004613e402e86d109ba1a740ea861f0a5a458c2da90c504361fac3fb8569158a09ae106826b0e591c0603f820d1be1183616c82511f5a1014b7f802f02c9180eae796e105b22c5226ec81d09b9156e9b78f1f0236402c33281b300211376368870086b713744e684dd06b618342ad84dd00ba075430182d10da22124690460d80ba183473d96ab0cc607f440d8f1f0aee007c1da460d89ba0d6c2ad84dd00ba075430182d1108e1b4468e46038da230022adc4dd0da22e6a26ec6d50ab644f42ad86d100ba075430181fd008e44bc26e82d1043a211c65a4603a7fe156e36884910da2180c02e81d503fa18346058ac505a25ae44238d431a7e08742ad46038da2180ca018ba91792230430f89ca8c0701740ea85b5218a1fac3fb81fd1436179c3014a1b89f20b1c33b8b651b0629a24e5cb910aca2ea2379c9cb2dce1a3c00f840480bb017419386f31f55097e12f95f493d3161caae436f8da20dba379c6d10de601741b749d3884a145a379c6f300ba273636a918493975b9c7d68f3b003651ba42fc07f10bd1bce35c805d28661bcc93344dd8da230d416984dd108e1084775861f19690d6e1ad836706a229c24e4c0b7054a3d8a4d7ce09092d017602e800f2cb257421adc35b14b1017602e800f069256e48058f8106162b4a02ec00f06922b4c35c800322e2017248ec107123926762da9094842f007410b46db869a1b6a4ccc2d7231125ce0178fcc8f2706843c9485b8a36216a454c0a12079221e0529088902b36b40b34191853206423d6c0d122b9092616382488f273cf45ef41218d3e04823bbc6d113b519ee8be8346837f159444f40598b725572007c059001e1b440df867b156e26745628ae70212537c1d6903b0fe919ee33d8a0f1a0a348408485b7230519ee0f082eb0c1a350c2db89db2305183617584250bba1fd43b58886801f06fc368800f00b20c9c2ad8ab7141e313c68281e12c2e127434b455b8ab618340f096d30de62b12306c2d309ba211c21584250c3e34fa2adc2eb151625cc62c81e1084a4d92007c00f058e3f8202cc6d1064e01640df4405812a0e5660184a6837f1e4c368800f080a204401184f91e3e0a9cb2c861f1ffe08f4adc82c7037e39a433d83d9074e065c05281a520e616c418485570ada0b3c35e860d0ab6209c50d8d3102b21ddc1ca4405864e1e4cb2c84048f271b444e28b9b064e2f143798ba88cf739a401182831b8a09f41fb93970c8206c40d985ab0b5a1e1c3c98496837f56e440882c7004613e430f8f1f1b6e3c447b890731f91003e193800f2cb206fc368867a8d2f43142ee8d1d0846187c664467b8cf61a5c6828a0f0ad2227a34bc7ad0d2e221c3b387f10bba20542128ac4910f276c17c4815919e10ac212861f110d1a5e59b89af084a04249b2467b94d22ea457f8b9b084a233c3f987c90ad2109433d88c0837f1b4419381bf001d180e35c862a837f59645e280599a72459c34b400f801e0c9c0df400f801e315402c45118ad23c5202cc6d1064e1ae41bf810f00b22e944ed8e82885710942108cd686af10942ee413b938a01fc5cd4059978a2d1c5178f7b0206076c74196b31bbd003e7ff8327001e1b4456f8ac502762ada007c0590da2003c0118db709f208848b1832722ce155c2b48a1b1a0a180c60542a98d7a209c3f6852d06ae347202cc00f00061b441938fff0d7a209c3f688870f861ae402e8fc901fe471428a867f144e356c02c8d12801f1ae419388a906fe18ac28889990ada10ac154856d001e205405c812d1481003e1f78bdf001d205640a83f5036224ba154d55504460aa41f945118d720dfc19386d122ce458c5d7810f2046431474187f50a221dac50d8c0b03ca2ea24ccc327021e1ae41bf8fff0d7a40a475d882711ca10544cf87ed03c63da4547442b8da210ac56f4937855a0fda454c9990d7224dc1bf8fff22da22a249bc9371333000c19386b900ba0b647e48f5f20fd24de1938999085e13e42b6841b064e24dc36883271ffe1ae41bf88a9085e106c8b190150fea1dac4e487ad299e1c0460049c996ca27145348603173526668bf8220926f1b4460e8d5b145e34e46028bc491530c9c43995fb085e106c35e88270fda124c75d88e5202a10523fdc7871c121fec5994889aa024f22434c1230c25213634c8bb08f03031c3c0482f888a38a212fc04904bd1e0e2e0864d1fa259023b9c6d124a514663688c94836f14649d281b6846708cc5bf4327864e017c35c88f300be0c9c31289bb0d721bf6a309267113e50ca374c0bb0ee519f6346888883d3444ca4a936103d10c9e31280f993a2186407c42c585be0f0488987331ecd07a6a27833c81f303e4163805f01360c9c07c81e90cfa043c3748d950d7257dc16185e5043e19d42e1808d2c620fbc0b582c48cfb1ba435c81e90136179434380f907d61a348be868f068e05ac2e185c500be043c1f88d95064e19d4162c67d0aea14e409182c48cfb16c46e086fd0da21bb450341e9905e464c37481e901f20fc41f791ab064e578402f8d9501360c34161821f0da216acae1909d21c219f48f995650f063e7a417d1932356017c4ad86e901f20b0c10f841b00be) (ReplayFast.packedGroup 6 0x53e09a8362828f04d438886af0692043c5248147029e0d245ab8f6a828f0d245248147029f0f241fa41478232173409a810f149210bc0a386712dbe36540b3814e828f0d2409a810f1492291408c83f9078e07445e6814702520d247b5414783fa00b400d956d0e1e02447fc8147089129262d591cc948b29241b28af68aff2eec4e18afd17322da42ca95870afd290e0be8cf6943712d40bd487d90fa293a388c71115b9247e557836717210d861b08aac8c6f247c31b49bd966a2ce44d690ab161d19068aa864117a656424cbd1b12389244e1b28b9890fb0d9457e471186ca2f0a1d6c1c11fd1053e0a783ac80ab015454343ad954e19a44cb436f843e21f43884237846e2e4a0a7c349098e0d944de4135829e174c1d6802900320d241b78135269a07fc4c2936f122527269339243158251ea1d6c3ad1436053a1d6c3ad029e0b5c2e98349042236d21eac6b505ae59645268f5a875b2bcc59e83d5026a0dbc07f8a290af6291452583ad24cd0f5659e8af3029e0b5c09a836f0ba60d24521934d03e607b408e86871fd242e47af8603067a10dc91b89c901160f5405c84a70c8e15ec525866f1c25290e0a782d70ba6290a59ec14f15f30b5c1a483048af715ec54d4af38692053c16b85d31397272c6da4a8380ca3352525c36b190929161b58cb694831acc52047cd8c3e29320a7c13506de053c447872586ca231a371d48b0bb918ce6378a371aaa35841698d8a8c4328dc0848d408ae334f40848a3283d307a43598f168a5704245614529966a04244d6414f8a5204d4479836f0ba60d240a782c72016046c1a181a90366270c15f84f70a563c7c2ca8b370ca201ecb13872511f205ea0a7c36f026a14a453388f30ba60d240fe8afd03be053c16283c11e0e09ac5e7810f11f23a4c3648e84829f04d41b78b69174e299c57e85d303fa270c08788f9029e187c0cdc06506c1053e53381df0ba62f1c3158f690fe61c9c3e488d5033615b4747814f177514ae163942d02ba5aac78f84f50c5514a609a88f306de0d2429482c72016046c1a181a903660f1c05e84f71e3e156c3288b3700f623e41b2899b15ca589c392817a8a530d941a4836f026a23cc5618107149e078c2e981fd021e2ba42948a8907823c1c2d08e850d963a42294c6330dc61da433f85b50f92145c57084230c3e2ab21b0c365171d091e2b8965a836f296c55f8a83148a264c2da81e31c8d04d61a486af0d8a15cc42285d30c3a0bb40db8621026a091c1a487d306d62f6a123cb9f0aae0d2421185130f821f343e9836116fe0d94634852916f104d61a488450ba61abc362861d05da15cc2ab8b9f026a091c2118365170d091e2e985130f8e1fc44678247176a2cf209aca4b06ca2bbc5c58b91170a3da434f85870fd61fcc3e687c9026a14aa578c1e103be2bba525c4230a261f1c3e087f10f9a233c52585d90b6a0d9457c4a4b975e0784602852915e518861a485d30d5e2114362861d05da06dc2b9855716e22dd43e9836517062bc45ce8ba317523da4829852885db0b5c5d291cf023a07b49a641b786922114357861d0c42314436285730aae06dc1b08c3518562a7421185b518a6144c17687c114ba1f3429441b78d5e1b1408c81b70fa716ac80541b78c3a15cc2ab81b71bf22a9452b8a8105a622da0dbc423036e1f1c3f8901514c6416c525462186921abc36285730aae21143108abb14b62a8455c8abf023214242da8a8305a61f4c2c38ac4973f1414281836517552dc61b28b7096eb0d945cf436186c20d941b58b7486c32a541b08a5e8c4331c452d457185ae1abc01185710c420472615cc2b153131c61b08a9098db538480a4b7186d62dc25bcc36b16f131a61b58b7298a71a7c3508aca953b2a745bfc36506d62dfa54ed559153930d6546836114ad30ae1b08a6296f30d945bc4c05991e2be25f5d41b18561f1a5d2c2d7174a0c1c14d95a523b64d041a080b702512f6e1b28b6c974b11e408ec11d2b463c04ad2411d86820cfc08e862682b71abc0ad833c889310bc22190190892378a0a3c10f028e2d9e0008b6704d23a8a5c9c2391d010b1669986b505892d9617195ec96af16f48d0812882330b7c1e0811929292d2e49a84aa966f09fc14181c304b9074605e815d285a0742599c68d0d223bfa342c42317250bb62828685274a0bb43e387f10bb12c461b08c7295cf159c8004ac1a98e274a547d6c719392a2e69184251a8929c681a8475206d29662da94a886df0dbc2e995d105ae290e1a48db49483533407595a481fb143407e436faba20d244e5836e94371acc1a491cf05ae42e430494cd0bf6552a4e5c023269a07b48e782c72016046c27c86770782156c7b88f8104fd2306ab6935f0ced0afe05e82bf2cc10d0e0d8965c84231ad416b830303da473c7af90b90422476c1a1484989c6125a423c15d20a91cfead49409067d0f9627f89c907c91a7605b80b90cd91a5e1e093e08c2f123430b452d86fe046a288c03128b913760fe800e86b732d454e8f6916310aa61288df68437174c154821b13990aa610d90a306b6008c10d805d03aa13e41548f1f0c3e19443688d0509ba42b434b42a984360d6c3688c010d3a2adc011861f055215a468244dd980234743968ab684d706c4521421b84361ae402e81d50daa1b447a5912f194e499c5f5947d084a)))) (q (q (ReplayFast.packedGroup 6 0x4c47854b19a17608bc83a47978a7204aa10ccff92aa9074e3cb821903a51f5e3ac8eea8eab2bc46fc46418c821f5a3a1c4f90c521d54312861f27723e5c14d8b3300a62d941e784971632513c3a1867725d2180c8f893628e870a9c3a186652ee24b8498d85492cd12c669dc804f00a652dc58c4b658c4a4ee402780530c522ccc14d8f970c3e13e43aa94b70aae15b42878b650cee0a9c3ae92e10c0617b458c4b65a772013c0298b331f2e52dc97486030bda2d947c884a716332c646ff86d11a2d2d9630185ed05b2084c1f586b726c61a4c0a98645163237fc5fe8d0f1a0e2d5c3e84417882e387470f4b579a1e161c6834b199bfe34623aac61f09f22c6431481d50ba6086c57c87f50eaa1fcc3e48b3316ae2ca459a8b3f28fa109428281490a2d2d5ea5b81d500ee08f4137826d055e19dc153866525c22d5c13583f701c20f144a34b57a91a01fca3d4b198ba64ee430f81d5047a18a4109948d16322be4a3d95110fea01fc7aa4b19a02e1b4436a8b1929560d6a599c1c31922574a57cd0c5277e177257bcd5d182e083456a4231a1b208c48384af38e92316c4364a87894e29ae7c8965e94cb1b446774a519f5a1a3c04a49fb83be29ea4c8c1e323d125164199503093d243e3698a8c906712fc257883291bb103483f45218a423ed411a822f1f8d1e960a48f8d028238da290cfb50a4236f228fc7a50a3d22166f2900490db29acac9431180460e0430e8310890306bc4fd43e99caa16c419b95ee8623008c1c086c307d20bec442802307020c4402986c120390c4618885ed07d20c0417d80230702120443688398b5a36823c6cfe508e23faa240c3e9062217b41808da1004623dc23783e905f60c4444295ef002e03746fb881b0bda0c049e983810d82008423cc935094d0c4601183810d86221421783e90602008c442831107760f44240843d025a02940ca902508f237344fd448187760f442154479a21e388446e43e980460e04361847907d222140118fc9085e0c46188913308ce373c824447980460e04361802307020fa44428c610f1a5acc23c82212ce20bf44368af309ce16b44a2844309021b4ca9f8d7f14a11e3617e86c316ee21b21f4c3e91f920c2401182dd02560f441dd83810d8610ae5328ec287d3243cb3882fd00460e0444283490d821b0c6db82211ebe3184011899122ca1a4c2e886f307760f4441c81a91f020a0c15783bb07d230a463a89e31912583c63c43e987d21e343e186d32a7e335c503842b2ccd20e6725883894cb0524532490f80460e04361890e885733c42158cc8948337dc14f93ee93232a845378aa30886047c2ae8f52921f36dc1108023121e008c4b689450cea47f47c8859b0b6125b623791b5128b5bdc802490f951a237e3698aae917f594c664427bad064f6c13d48858046188c1c0431187a20c42436c6ed0d820cba188c63111be2f644c88311088a04142b38ed290d33f540fa8ff4804337fc5f68a9f13ee32f46628021197d20be106811f1c6d1c9673a81331df91c46543847511e91a269bd91968c13384423a8e1487ab32045028f33171d091e00d82e3203904d63448b32823b4194266906c811f023c01383490c12023c08e813506e21c9209ac86d06d2223a08ec623011e04d4123811d121d091e1b58884823b04d4047802906920474442824706e225b208ec135011e22fc1b28884811f047430c811d026a20bc08e8c55011d0476047834907aa04749a691cf009e07c4434858e87ab0474047813506920f54422871086c73e1c944827e823b047430c813506c60474417c61d0e210d8e047965b0046596408e82d706921f34520411d823a18941b1419b95c22b942dc819a823b0d24047836313962d5ca5b8023023a178c3e9c6d10daa2be44a2411d86c6023c5ab8349139604743e98023296e3d7c2ba84650e820dac0328af68e832ab45708acd22121d044174b57811e0d249a64b3d9a1615646634945992a32d464f89f5190625147118c8695f3373c23392f912092bde71c8c8095e73e4433a91c8939707d49a6411d86c6023c1a4811c8fa72be4047411d8d5e0b5c8e7811d03e24d321b1c08f06c604d41a482ed0e233e9456e836b19590bb635782ec8cfb28b46338d59218e30f40ac8f9286c7023c16b834913950afe343867c84bb043c48988f91349023e047836306921c44479900b02360b1c0d981b1057e13dc2ad8b371c12409412e47118c460d8e047813506920d8c38887d32399244e4898ab484bb21f413e817d04b911b66dc88f508da2a1e6c28f771b0a36fc72d448195322a442408a92949b30bc8f785c104bd292e9b0821f2cea029c8444a49a6c2568c1ce405580aa1792451c8a31a2921a634685c310d11dde3bb88f8948b0fbc42548698d6a25644348032914711d423d912a90fb17140f785e49097446c844471190961c42224c6b516c9023eae8808e828f4f0c20f88a2811f023c22481468fb747f47c8859a8893188c47941d19bfe2ad20cdcacd15d22ad456a89e915c9053eb3a917f043d023e0a38625069211240a7808f014a02a43ed408f821e23e443e808f0002066c0e84449821e053c47c887d07be00040e8836529aa2e620e8c99b00fe2ad207ec2e301f9053e3118147826a0d240a388450e21051e0a381350c3a1c420a3c14f028e053c09a805b0e21) (q (ReplayFast.packedGroup 6 0x23e47494789811e4084a2783f11f72129ca2f8b328cbb19dc4c183f687730e14316830d0cba0ee2366d5c7202224bc88c465d853213444af86cd2b750ee614c83850c5a0c34a278f13031a0ee43c4878b0cba133c2a990428cbb0a6416f865b0cba179cb3e8a4926ed07a68898a430c8a47dc4908a3f292a0f0408c808f2cbe07a4a2783f11545197614c865d0cb61b342f39043149217bc8034a43a226095416f96ab149252541e08a430d0e39b2521c64705be571c1e08a43078219948898253292a005c8d14aa383fa043c00788f9123e38d409c8e6294870b2c5214a3f85be571c1e085c1147e191c3388a4384d60fda3a0d0050e8128fea4a91f712424e8c8898255078257f416f86f1228e292414b4921a226008c1b986252dc1247eb5188812d42549c57e488195ba5a845a2436986d2023c1a78bf886cb023c1b2834f14dd1ec60d2894683d717040f5817c8e8b07d402f46d980461b6438ac023155502ce0598b850046433463b44b986ea0c42248cb8702350e561db87448167338424880b30c463362059c0b303c22a8a059c4b9072a30ec3d880b319b50e5625c87b119c2336c2da839519ba194c55181e10bae38ec3f5823d0fee361c5f891130e290e5667087151546338424885d305d61ec466d892107162c747b487f50ed6349c08c8bf087170944163881111fe39dc9ec85110096071c1ca838a897312e455147b199c21b4430e8cde8e2b1b4c63b44b9811e0d345f8415783b6055a248c6d119bd0f9e3698cf0876b28fc23f96b48467188c3128233064e2e3c1b083b51886570431183270c4a126467d8aad198e18646798a0507ce2c940be841b0972124403d95b9155512e650287b10eca585c66a4491998e126425c43e7ab1e01fc3b387b3100e12e4a56841b14850ed6312862304660c9c5c78a05198e2ab467d83bd08120ed47e08b2510d601fc0ed8de10d965a3c6f443bd82fa17942e18fc0876b102438a8fc0846708cc2f0861904e24e8c7e083ad052d09c62f1861903de292c1018e4f013908ce312862304663af462142338c461894591823303aa188c3128619076a0d843128623140a09c40d481032c22339a138c1d524d61d9c3a886250c46331c50292b5164a01fc13882af07ed0ed6368891f19ea1a6441f8bb08467188c31296dd171d069e63f942d077a129c017893523de50b4047807904fe190c1258677017a16a40d3832d0f3e0f9c88282331d750b8e04e82970c46189410185e3011e1864853807905c60ed425484910cde22042d692b50b3e13fc2d480bd23de069c19086891dd60f52248c297076a12a45ec809d0c46189410185e30c3212445ba86431e3d124672781d5011e429c24883830eb21f5e6408ce719f62e3c5028c4302b249da248d0a709211b1e1c187d689a733ec64083ab18850ed604e82970c4618942f18619214e02a426986c7076a1246775808f061d0ed60478367aa1a0c3e1c18758852f027403c93a30956129c2e080bb015202e47b18297173a393c9704297813a4e8c25584a7017218940be82970306393a14bd3a3094e02a425585c100f202e47b180bb2bee095a04ec6230c4a1864853807917420a5c0ea85e30bc22de45e991d7076a12acb3184a7017602a405c8f63047a4b841cf82cf170e02748ec87590866250c1878a3d06ce2baa04ed0a709222f6c94b809d055e50b204ed1eb00fe1b4404e8b9097b71b4448f44918eb2250c45186cb09212f4e3128623170e09845bc82970bc6188c3128619214e046ca79804717a6409456d8bd908820eec4368857045e42c25ecc67104e659025e9cb790236011c31194f304c20a5c2f186250c32429c16484ff0882029c05280a9094e00bc5d28bb58eb20eea5d2c25121252de614b85e30c321894853862316f202a425384a9274609841648b87023653cc5d2866f2b62554c220d0d920c2436c857803d051211c41178440974b188c08d94f30c4a2e925bcc2970bc2178c0ea8ba10c46189430c90a700f240945bc91d7076a12ac25380bb0172137c7b1823d25264b84027839f059e2f4c1a48677055e4cbc5da87110866275c519820d13352f4e5d583f307ea0abc5e98bd90b561bb25eccbf9155a0d345c74bd38eb22ed65928b8f198e281403f809c975753cc5d2c7592a192de614b86250bc6186485386230d8e0df4a798b790eb22fe467d8aad190233cc1d7956a96f3188c8128675169e23fcaa985ad0b523f3c0a690e08d8f1b1c12482c7256a190c49142978c46189430c90a7064e57040be8dab22b202a426f8e09174a1c54adc837d29e6554c5bc90e320c2436c7068315018e11d414b4ba5ab8205f43c18ba52bee1902304cb87155a29ec5339109069e18225d2d5c102fa188c3128dab01721024b478ba10c32429c4a9801b00a20e7c348868b024e2e1c2aa900c9743189410195c102fa36ac05c8182840717845ce8b9f005e05940b480a5204a2b6c9f9820295b72b6c128867104fd2e7e25584a7080a3f6a5ced1d71cb22e842534b9383ee07bc019467b8d0e1a3c33d9602827704ec57f4b878702008c1bf4b7f95362a241d58ae896f3409c83490f3220608acaaf4b77a00a44246d44b7590964ad215bccf319f6194c67b40cf819e09a498781af056d2dc6047910b06a92da69a695fa96cb40c48168de12056109c8194b339d0a) (ReplayFast.packedGroup 6 0x5882065c5b10196033402e9199052a05f426f8671021e00042938edf1d963b747578043098612d46f68b81197a27dc11c889e8a4f19c4066805d0b62149c294826b162514a603b801900f237148c34527821e19c426f829502fa16c4066805d2332032c63f89a50ad232f228fc3831d75137e066805d019610b214ac0cb019a017421680cb0b62033435c8295036623cc4dd84de852b16c406680cb00ba06dc89080e90aa64ebc018801f052a17fc27186710d72004429383f324cd0a5689085ff09c619c402e91990d721594896851f0022149c98883f3011e0a52293c67103f6212c980826b0705147e0d98b6f09bf0e0c98841b7803200ac21893af224105f6065823a819b032c2d880cd02fa10e40db823b847626d40828b828477332c08189f8836f032c066817d0b6210e411d8b81197a16c406580cd02fa10e430e81d50ca206dc8e6836505f21d9c3fe86230476330c54f8bed0e5a331221cc42d03cd06de2d880cb019a05f40db823b8c4619c421793d90a2207f442591ef103613644d241b78b62032c066817d036e08ec216c5e3085d08ee0f386231985079e1de9120836f06dc21188be836f174c21781d5021e3b2c764847f1622330447382f882fb03340ea80cb0b6205f42e98151036e079c49e8a0d1a22340c28281090a2e53943e58d1f0ed609ac5b782f883cf06dc065817d0ba6054406681d511f2079c11d89d30cfe522c2ed423b99aa08ec3fa876b05f20bdc04782d1181108ee959889d1a82198c69e41e78f8e1f2c3f8876b087106de0be80cd03aa032c5dd8b99174e2e3c47c850513a62b043e385950fe2198c44e8bc682fb033406585b1035205f45e189c317762e645d38b8f0a0a107c47c88db15fa07bc0f38a6682fb03340ea80cb02fa23e411d841b019a075406585b1035206dc50c8cd51a065b6c17c87690e4e05ec03d9121275e154ca2f89a4836f032c11d80cd03aa16c40d481b7198e2814087836905f21da4393817b00f612d476a8eb904660fb41c141b7819608ec1b780cd036e1f2c2b391c486df34bc688841f19cd08ee06680cb047634bc5128ce7021206dc3e590a48477033406585b111f207540d481b70f9657fc50c8cd52db6584417c8c570ed21c9c0ba817b02a6018c8c78ac303cf19c42f18619149608ec1178244836f07543b582f905ee023c168952e82fb05445168d591a6e141408485170f961dac17c82f7011e0b4460d40cd819616c40d4865102fa06dc0a880cd145a345c5e18d591a6e141408488750a2e236c03d87c70f962d1414088070e5208f48e9863918ce1bcc6b540cd8b62032c0be81b702a2194406688c717762e64216859504d623cc1c1865c819b032c0be81b702a210bc08788f91d0e3b347648ecb03c2079c06641b78c3a032c2d88671077a137c1b780b328b24d9c2a686910a1a4ca49848195289e47c48e6839f036a035414189810a3e06dc9e08755131e295c08486e28a3f043c8028af10a3e276c66594e68a3f3e3473e436f819619c42d883bd09be187428d851f055a0dbc293852111860862293c65110f22abc29d826b121d147e28d80cb0ce216c41de84df0c3a10bc28f8529021e18d4333836f0a42110c4c78aa1020a149a1b7c36d0d5e0dba31ac6510d3a36cc29d81b5239a59bc290c521200914ee2218e028a530654a278129005a006c017956d12a6065409691cd08de23dc49c828312da110c3a6898f154e295c08487550dc5147e28d80cb0ce216c41de84df0c3a10bc28e8195025200b4ab6812d239a11bc47b893905062d944b68e188a3b147c48844df8b62032c90183bd81d24ebc9b386ad005e142c2a781951f96049a0bec6232bee1864ab680cb0b621944338817d077a1e1c4ad92ad050611cc5339005099b11dc7da447388e62b0c4cd910921ad11ce1da90051f6a076c84284730a52089c75643bd8ca216c406595f70c3255b4338817d0bca170c9d786ec82fb06a45c78361155a331c5028cd519ce1b940848505188613340be85e5077a33dc2d9849b0c6a14ec402880b0eca1f143948a1b1b3d13365028cc70352106c3c388db05062c92089c019004e218c49e88c71296044c15ec1091349032e2d8895f057a133408780cb1dc619c4141884b0c5203541538939255e06c41c18160819716c44af82bd092e154c33883df0c4a043c02e862911f2097448f8001134a3a0c7408e8d1d223a2c743806b22122ca41c183ed019620cc1588e8500261eda266c625021e017432880a909c6137c33288f70c5226bcadc88f90ce22694000891f1a2e2ca468f8e8104ca38ea15ec2bd0b621e1c087895f00ba11ac3388625050618a404c88f9123e3a247408e8d1d1e3a4474584cd019614743cc825a92bf19c40ea85b10c4a417428881fd0c52187cb86884b09b2206c24b84e3047a06a4980826b11fe23cc1c18e0f0dee1b444ed8c4f1736283cb088d128def348c6268b99238e32121d8c40109660ec437b8082925f11aca9284651b9e00bc0958dd6897b12f4490cb671cfd1e2e00e93208f1311fc23b91148d9b440c23a90f68943195425044519c0e114487785ef20c51976087842f00ba054447c8eb28773043c88289db1d7507a68fb808f124228fc0fe800f03d2444c12994950782290c321865d05be1b348fb8921147e07f412a811907b6247c3c483b9021e))) (q (ReplayFast.packedGroup 6 0x6063138e96819f01ac3f4875725221be482c8219019e3fea0bfc0dd1f8606140bf818120da3e142928f18879f037424183cf0a72183a1e7c0dd1f860ece0a6906a85df41a4373847b267a418a174cfc30c1e050c8fd8e96857b023c10d8c8a80bf24ac02f426d9326040c52d420b8ab2403a061c62b041641cc704886880232d844bb82e9018631ac163826d00223c7c5e684f712e908c61a6966c80230af411e82310cca35c4272866f0ca200445e380391a7a15c42ab8d5d238a1f1c40386391a350af611880a904920ba2118c97705d2030c635826d002208c416389752b42094413f80d52b5d09b61748011046214b2008c0c318d60ba413682d91e76008c16392b50b5a19dc1a284e50b560042136c2e9018631ac81c8d67004625dc1e183c5058e13cc33b865104da07541d982bd05de180a1d9c0c318d60ba413f88ff047a38ec6b842ef84da0c041f682e903aa40e40618c6b1ace0b6413b83a3275a36842ab8d1b1aba51f469e42bd85d2030c63582d904da09dc1d182c712ee0f1401183c309e619dc6d985e884db0ba41638977018631ac1e28023078613cc33b8fc91fc20a0c6d9907282f308f471d40c385de0af46ae8d3d146608c460f82e915c20d34b3687690e4e1d843ba91b702120b5413081590dca1414779826d1d8215f49368179030a13241d980c285df35746b38231183e28cc0ac8d3d0a0a35d493287790f8a346c08289d285d30ba41778d672a5208c460f8bc705a234f42b893bf05ee522c3b483bd8bb60e3e3e48dca85e70a1c3d642ef94660ba45e381031692346c03f810f000221ac4944231846231ac1778bc705a6346c519808f020649bc3b087690eea1c9c13681591ab909b61c7826c85df0ba41b98023046225dc08d900b148a0f241e382ef09e6156a174cb4900460ba43128d6685df502416b965b06e659640e187910e7e56a435a845a8463023c0f483c1292a444c11886b504862f1c6b88d1b02a628cc081826d0e461c843b291b705e61a0c27d8d5c84db05d40bc81a900fe4ad45a44243acb60dccb2c93610f22116a118c243222608f4a4a83c1011e2b849b0869706e62f1c17783bd256a0fdc5a482af04da1d3c3b282311a790ef61b98bc7292a054c04781a914660d56081963705f10bbe0ed8b4927ee4ad2174ca3315c2077c69e81051aba4efc69e95ff0f8e1fc457c42bda0722f1a118d6c505f108b62c184c905dd030e02180c283a331cc5b68c75057a278a0b3c54b0a9a143499440398b62032c0668167004600e430e911d03a20f441dd822d06921b149b383bd0d1602cc18293390a3908b601181d1077608b463c8a8d1906278c63e8c2917ba05641ca936d2d1108b611686d3140d08b60e888df0da62fec6748cf5106231120e8c0230b620b641f495ef060a513c0c983110de21ab42a740398072059c06680cb004654320b3c67102cd06de353823082cf004431480390c4a187c64d948d036e1b4c6428ca51926059c65941b79a4635146ba8d6502cf141480f40118072032c314861f002216c432881b103660dcc804815d09ae059c16d82dd05f60b640938f712a6209f40cd83df18b636ec59641678b6206c40658011201206cc0ae8c7f0c4a00e431483730c3e19440db84970876138c1a2930102ce212c33e81d107be0c2407f91fb1b762d3459a8b3f0b7e2ca20e8c1d52332204c14d8af9024e1fac0e887f7045a2f5c39682318d3e309a116cdff1a3506de46e887320fe1adc09381b8802300e406585b10ce218940db8303060a013c11681b307e6043484f801110e62122116c305066e187c312822d07465b8447b8344845b0c0c182804f22be4c1c116833d055a5522116c303060a013c8af86292aa60f4409f41b78ce2187c01c80cb0b620b6416b862909ae079c1e89553036e007c87c83cf092e138c234953126720c2c8cc947b0af6105c11841e7836256dc1f941b781960b5c33884d70d1618a416c86910c4a00e41e89553036e4b64116857a836f0b5c31482d92aa60f446e2896f06aa3d7c17490e0819b16c40db846b085e079c06641b78072032c0db862308d608e404c8871087311ac01182d905ae0f44aa98789104908e623585e52242170c9d741b7819611ac01180390b6207d40fc8439036e47fc33893070bc24484074858f04720bec17f82d915f62bcc147857a847311ac89093af005e008c1c0810d060900e601c85b100ba4664065867109be008c3128527043608e2293c0230c4a0dcc16b83f31b6a156c59b44df962600e2237c69d1e2206d211cc6d122cd05f616c8a40807319c402e86b9019600e42358023036e03343a281f10bc2178c89080e9275e154c2c780470cae2e1c7af95ce819b11ac217862b0bfe448201cc05d03aa11bc31280390da22adc56f8ac528fa2b5a01cc46f0c4a032c02e93070b621ae401c90b310260dcc804826b1b8e513c99495cd005a0a6c7b8884a8073017498380cd0196017498385b123321ae48598c5b102600e46e98239045e382c86a84c309e21ee437c8dc711ee05f41c042398b6201748cc8dd32166204c35c90911bea130c27887b90df2371c47b8239070111be065829580463baa0bed44f065a05f47cc4239a89e0cb47c4817d88f232c484540cda11e08bc869403980023b7c76e8eaf0986031c01c84f10f76492c9e68e9f08de) (q (ReplayFast.packedGroup 6 0x10a2042c0a5014e02a449c8def00d600dc06d9059019e41a401d906d0986064405f82191ff6203c06082690dde0a3414386f920de412c6c080850126419a079c0db20b2029405380a9127237bc0c880cf20d2013c02882191ff6418c40782692516005206ec0f50a724fc2006c00d20cd036625a878f25ed035606a860e807700eca804099800e1a3c3458691014e098413280d8807700ec83180cf20d2037483280f30a6a41ac21380991bdd03ce06e80070d161a442a885a50c1d037629985450b4d00ee067906900761314260810120dd03666c6904a807700ec83585351e32001c0998e9701a703bc028810c807700ec0038557029a169c0a48fc306624ce474b403b800e02a405380a120c202646f7803b1f86253482c828b01a641ac06c8189031a3e1478c8149087a3a5c16f827881b300dc0358007032202fc3828219038a014c2f1814904020bfc74b40d3a0c2028405480a700763f0c4a69059051602646f7803700d6146c0038191017e14cc29a90651e320634385870502661e8c10c8e9704b607140778b4320cd026606a8fc3007702641d9400781a641ac0038def01aa116a003c0d320d6001c0679069014a00ec83185a70292109c74b90650a8a189a01dc0dd014202a400380a701b23f0c4a680d320d6033c83480a50b4e052474b862701d6151c2a2853f081a1e1401d906481bb001c0679069096212d4833968f20c503661d980d3800e034c2d28fc2807741647fd803b25160312069c1a900cd026629a860a80cf03647e14013891a14dc2978e66800f033c834906d098606440339065000e37bc0098fc301b6416401b800d20ce12c41cc8781056237b2006c03701b6416400680cf20d2130c0c880bf013213ac6f687b904321be440b826104ca037204cc0cf20d202a425a8dab20c5024e25a84d90812418a009c0cf20d2130c0c880bf257a06a40c880cf20d202940509231029a183c0a182e920d63a5c07586270a361ad429888211b4a418c1fe878516d1003606790690986064405f906f001a416406d8fc30026419c20184b109d6024c3dd87b901321ea42504013a0de003482c80db1f8606440679069014a004c9fa87bb0f6e02643f086590b26183c0a1851b030102660c880a5246235e441d851b1e32050c0c040139f86061403580cf20d2130c0c880bf014a1e74918814d028641ac74b845100a2102494c400d80d6033c83484c3032202fc05480a5055e0a3406987bb0f721edc92586f90fd2004c395803b031e41847c283991e3200dc83380f302fe12d409390630672569c8b78b42800f019c832906d0322033c83480d701aa41647e1800720ce01c4006906f051a1eb2006d067080603547e180d720b2033c834906d0322194404c800d20c50266261803d106612bc6f687bb0f72024c11a87950f520a1c2148e3b10450036833807101aa3f0c06b9059019e41a40c8800d05e6412a006c04d01ae033c834800d007609dc9dd403b843200ec7fd400d8dea1efc0064007819e41a42618191017e001c278400d8322033c83484c305dd001e06a8fc3019e41a42618191017e1eec3db92310132001c395800d0c1e3e14225851b2bb5026606b9059019e41a4054828d050e41bc8258643095a00c41fe86151032179c1a24067a0da019c04c906708d2416406d8fc30376050c74b4469881e0a34143906f09b2412a0ddcfc3014a11a204cc0cf20d2130c05280990f721ea437c81bb20b2035c06d8def1f8612c49cd8e9708d30534307906b0a72189a0ddc0cf20d20a2c146828720c241bc8258483093e15e40dd8f84813306440679069017e13ac25884af1bde418c06b9059051a0262033c0cf20d241b426180671bde03542348fc3019e41a426180bf0f6e1cac0a6860f1f0a38c483544698322033c83482ef817e13c2033c0cf20d241b42618191017e01ac0338f19031e0bba033c0cf20d241b42618191017e02a405380a108d23f0cbb49059006e0e64833840f091e1cac7c284c900ce37b437a84b50f7e418c0698099813241ba264c0a1043203cc21e95db0d6a14e42a0906b0f0a12560a48e96891f06440679069017e1edc27580d3096a41bc241c09920c50e6601b905900d6033c83484c3032202fc05384b10f0213ac6f6826104ca1edc10c904b0e56004c9708f8507324182234d06d030a01ac06790690986064405f82ef8fd21edc17784ea8323033c834819108fe41aa177c4b10aa6419a0c8c469019e02a40c885ff05dd064623480a90906123c831933d080e39142f385eb0a723c640c8905901b6183a0c8d06d20de02fc05280a701420abc24a8def009a03544ab89591f860f641fc906128d6064224ac0cf20d241bc146906d098a02fc054806b12aa06443f290610cb618b46c484ad10a9123e067847b20d1120e067906908d24f9c23d906288d3033c37341018132419206fc16f00163e1206ec75d2095033e067866f20dd033e06e8fc308d241ac067906d01b3183c0a18535209a3a5a067c46920d6033c06f90590ca203646f780dd1f86029426881851b4e48c424a845110ae037405480a50c1e14e408044519f86183c0a18e970c4e146c29c845120c911a606e845b829a3f0a1e7c48b22a505fe04282652632412a067c0dd1f860ecc1e79065099e037c82c828d01b237bc06e8fc3017e123c0bf842d019d) (ReplayFast.packedGroup 6 0x2dc49148007030e075c03283ba830f0f4443690d921b611c444d413781aa188c2e083270bca1894011818707a2554c71e8b710702587c18a81371d61061e2e086250046179406a862305ae1ad48ba87832bee1b7432040d58b8240e406a8fc914fa179206ac2d903e25ba42e081f91b1e29242c7860d10d6189406a818726c60e8c1528188830f189406a85c12dd2163c0fc944f030e15342a98fa70cde00e20c4d52b23f230dc9a98899030215342d8866f042906062f186250c4616a4009867716e248a43ae8759000e383c72b40d5add20b642e0858f0046183443585990b3a167c85481652bd603548c983d70302062436886d5190632542b2912c8303189401185c12dd2163c16c8599215203547d386710c320eb42f1860d10d6188c008818103161b4c5a88d4514762ba467d841f00fe0acc702418b962e2fa46408c9313e62a6c20f870083030b642e0859f2bd637dc3119513030106269f786d10301061e75392292b9d06063118d230b8218341938743004622520bfcb0f16a20eac58b4179834a20f20b9c04900963f220b7c3cb01e505ae33784d70ce2001c7728a7b155a266c5338ac3237a352a0afcb0514a628f40f18a76823b2ebc56f8b4703b62f12088c975073903ce1c1833e81bb1ac4356862a819f033c1ac808f0222306c5b880e30046187c00885b501ba302460b80f30203041477840cf8222038c080834916e2008c08e84f9019d047680585ad1e3e19448b881d52b9e0b6456e8603162a05e457241018222038c1a4810115120b646da410181c60404088808f01ba2b745b88a7b0d46008c16a861f15aa00440ac85b524ca1de4406850515850406080835915d10446071903916e1042e2ab8bbe8203023c2b18c2681e7023c8518bfe81df45c4ae7918d01da00ea073c8f921f5038e0478ad316c6023c5698a67069e29ea06fc08f1039037606e835d06b2266a06ec08f13ae0dc44c540d9820a040c5ac40d597ca598a069c20d000d033e0478349058e402c0f38f1e81932c946638cff1901031e748822b1d410316114817c818337acaa6835906d62d4a055d3610431026631480228127121ca924085846e3a0c11a8ea881071a640db4081833e598c0ae8fa680f3383c55a820d17fd019e6a08105146d010e27295a0808313541e7403b821e04340279170802b05bc1d8400d85fe47ba003c00d1f86001c2d69068800f00540068fc3000e16ac8359073092900de07595fa802b00548318037092641ac2d381491d2e01448af4037800e0054831800d1f8600dc83585a70292065474b81b501d60144011810a806f00342d58fc2802b11ec6f784b5001a3f0c01b801510ca00ea00ac00d1f8621948308015096a031c27687b7002a031c03584e7008241bc14c87e9031a062478c944f1f0901064bc803f8b5600e201dd06100ea01dc72f8f8520960e2447640379bde416401d879520b237bc01b803b896a1bec3d587bb102e0314415826104ca3fec837904b03861d74153825920ce18b4bb34037a0b212d4021806b2462492c4078219046a00dc74b804f0076043474b403b9d2e00bc07180eb01da3c642d38f85030e2dec837873b20ca0ffc260844d104210a435285bb17aa17ca01bc00d1f8603fc0a4813320d63c6401b9065091a037429c93f1005e03dc8b98464806f06541ff88210852146c2e993f1025a473c9ec4015898a130c837897920d900360d4800d02863a5c30790b9021d00360d4814d20d6019c836818502863a5c30780eb01921a44345868f002a37bc035803700760c3419882df05c20b5c83095fb20c6020c0209065023a00fc006816b1f09003601b906d030a03240b783b1001a419a01fc0b7050a16f43ce851b2462381a006c07902a6418401b906d007e020482582910019020603582570c2a0984837808105321cda020c0eb0a7204a4aed80ab1f0a05bc1d89067081e59f422387850c2e3fec30a80412095020e07595fb20c611ac42b847b0a7241a4a2f92d0807700546f781a9029a41ac03381431d2e183c075843d2ce21e5c7c2851b023a05bc01d403f9f0a4184836803f20c6014408882ff05b225bc7fd83fd08120104225906720961e6c2bc86110f5218b4252403f9f0a418401b806b20da0ec4703906724625cbc3ce904b0532593c837403ba0ca1c0c7fd80d320c6215c1ff844b0f361be498792f720b219d4834401582863a5c0039072801b0e240368585071201b40af83bf24221632003c007002a37bc0068fc301aa03d4052814305d23a5c16b9438802b00ec83680cf20d2130c0c880bf002a13ac3dc86f9007e00dc041403f807e3a5c0068fc3014a037a00ac0cf20d212d400a9062807f033c834803b20da00347e184c3032202fc01f817301b2418c00a878f010500560679069015212c4049400d807641b400380a9014a029c49c80db1bde41640428e97001a1c6400a826104ca02648258f850316073c12b817101ce466a00ac00d0df6029405380a9127237bc0679069002a360483180939b56419a006c0851d2e029405380a9127237bc01d906d000e0644918813302923c6483580f527e2037428d906504b60032042c0a5014e02a449c8def006e00ec83680070d161a440c880cf20d2028407783371f0a062c0798085038a0bfc3c283fd040207ec2e985e304c2418c25a80150dfe))))) (q (q (q (ReplayFast.packedGroup 6 0x17c311801d000a189430c80cb0b82597c23383270bca3fa4026879f0aea1d0206ac05f000a17040fb85e5009a0a0a04accc7164a281403f8cd5031221dc5c7405f812a188c312805f0db1030e01183272a19025604a805f0c46001430c86250b8221ac06182330c9a4d849498327155a331c5928b8f140a01fc0ed8dd9045e3772061c0950c460014061886b0cee017c2e0862501965ba40c48c2f01aa15d401c40d58e3603842d2826b047644c43cf851e818702542e0866f2c823e9c94993a3291d025602f8623000a18642e0965f0c4a5ba404a84ff0cde030cb208fa7046622641f285a9094e517c6d04095800a189406580b30c465ba433b80d503aa07d404a826b256a402c1d3834901e604dc3688a07188a335c46b8b90826f28146218b8f24ba339a079c0050cee5ba413580d503ea075431280cb0166188c2e0965f06f605ac167859b0072155c96080f30da228144588b8e81e7281c4588b90812b03540fa81d5000a189431185c1226203cc04a88ff06f609c404582df2a5503ce77587d681ab189406580b30c46170419385e503d628146218cfb19ce1e0c0ac85870a1208f42be87df15561df40118efb171d017e3118625019615d402f40cd8b82597c011816b030d017e002805f013b16b42d080cd0ced017e31180050c4a186406585c12cbe119c02f80d52c823e9c33b8bcd26c25714b2384a72b4e167c2f281550c62027409b82530302023c16b847901e60cb434441818d6e21ec4368c5b1269055615285c10bca188c00286250c32032cb2f84672dd2055497083d103ea023c1c1868882ab0f2c1cb86b708f104deae285e50cee591c9b08bcd0c46189404e80c325c24d8ca278d8d0d6e03ce19e83011b41027601895c50bca188c31291d705c6080c0d3809c81ab188c00286250c32032c2e0965f08ce19bc89080cd0bc61e0c3fd859b03460c9c14193610f3e2dda02fc623000a1704b2f862501960fec1fb805f01aa19bc2cd80cc81ab1704b2f9641179a251a02fc3c9170d0016312805f01e6032c2e08005058e4e8c31186190ce25b7c06a9641003a006caee81e90a1e0a5c1cb94f081ab03cc02f82c72746170409b948e800b03cc02f85c1000a035409bc6712c822f64949400581e6001402f85c10ce23d147c88180800b007400285c10bca2f640aa40058c32188c00d801d00be03cc2e095df019600140a78155030202e41b18fef0139017e07980cb0b825ba431186250c3219d433896df0046111c09b801d0036007c02f910d00220014028826302aa2e7c7ea968f1b560b5c05c919d025e554c83b8d7d1b9a16ac21c851d016504de2e086712c82032c31280230c46577c09b8251059a15d444441378ce2590431280f30b824ba406ad02f0bc9032e06580d501e719c47d340d5819603cc09b80d50b825ba40c080a9017213dc60185971ec618641b682971f220fbc1cb83eb031216c4abb8c2f1ed506062e084a71b564e8c5ec85e4819704dc06a85c12cbe032c0c084a7003e4e8c0458ada8303186406585c12cbe03cc06a862309fe0db404e84a72a564e8c1bf855a81973e9c33780ca82d70f141fb40cb9f4e5ba40b5815d0b3204dc2e0809510d61864079864d013e597c31280d50c46032c1bf810f031e062c31183fb11e6027c31285e323ae0604707846307361d6441489f6831f043c1bf886b0b82193404f81b1031e23cc2f191d708c61d645d586d503a1063e43585c103170c9c2f28dd5043218220b5c4ff026e170404a886b1f4e03540b54189803600bc72c948e81e704dc06a86230b825ba40f482df0d6a1a4ca1284050c3221ac53595a70c9a3e9c9b0866f0ce203cc1e5816b831a038209bc0d50b82186431281370bca0eb40b586b5031259047d392e9214e597c5e695a70f421a4c4a382e283131894311861902d63ff40b481370b820354617808f0bca0754b74866f0ce2062476385cd0aa65094326823d252a062c1c18e0f0dee22d4414818d8b561684065418b84d60fdc18e855a8313170409b86710cce199430c816b1ffa1ad42f283ad01aa5ba40c495a70c86129c3d08693274602f41719237148a0c741fd41898b821794b74959b08322e4a0b5c5c1026e179430c83ad0c46189406a816b11e60df41e8809d0c9a3e9cacd92e90cde09840c4866f0cca186476396ef00264afc065418987a22ed4220416b8b8204dc2f28619075a03540b584f709fe19bcb208fa7042a02744a385a9229505ae2e095eb026e179406a862302d602e40d8837f2016061eacd91d7094d05ae2e081370bca18641d680d52dd20f6404e8fa72b361994454815c826f17042f186a92bd61e0c19386190c4a375420d862301aa5ba4afb895b0c8204dc2cc859d0b42165cb4789411f4e0a0c026948f0816061c1ec849106fa23cc0b54187811e509469d873506424ad438f83d4826f1e0c2f195f70c82170431280d50c46256c30c86a9064e375409b867104ea0b1c7d388f31b5602e41b1823311f20e0c9c441378f06178cafb86410b82189406a862312b61aa4af583270c3237541418e090f0e0134a47840b11f204dc04794251f8a1cd419092b527120f5209bc0a507b212441bf88f32aa63ac206ac62501aa04dc0fa86190b820eb4b74858f03e2188c01185cd0bc605540c483d116e20e040038689030e0eec0eb418987a2) (q (ReplayFast.packedGroup 6 0x2342dc80f9032223a45948b3913d22cfa07ccc5f18c6557462640d180be0fd2061c081000a372430c869c8143028419385e30c321894a5b80810fa5028631286190102009c00281bb034e1a746e44081804e1864040838700be00142cf83f7008619da046cd1f1ac231bc51b8b4d00fe05646e14081804e188c05081cf019e167406180cb000a009c040861901424b4c2cc85970b3e188c49481cf0c4a034407c85e51dc21a3434785c31382454c184929b011903e60508005004e02042cf80cb0c4616642cb861912524b4c0e780c301a257dc6a48625267a464c046829f212628e2046c0052bee35242ce92d30c46053c3128599031e15ec1d4808d2b0a075c55540d1a84e178c2f0879103a2545c0be955328f6105c88840c3819616642cb80270102167c00286190c4624a405092d3039e017c31288f328c2034406185e30bc2475c231818681870014311801125a6053cafb8d490186063c14f951712e6424a068c8f3226e0e0c08786cd07a9030e2bd83a92b0a490c36995110b7223a461940a18b3e19dc00286190b2e19b415586230c4a028406883270af6030c2ce8625200a08e495684cc81a3188c01380810c32167c05083270c4a5184a8683270cee165c002866d0556188c494862501a24ab44ad859d08e5034631188f30c4a08e489b830e8143165c0028027010218642cf86772b42188c49486250b32017c2f180a11cb2475c8f7813702ca118c02b8711128639040aa83e113e502862f085e30cda0aacad0930103a24fbc02395532a1a15ec4a18533051e1d22040c5970b3200144a080810c323c42040c5970b32250405e9089054e069a013c005284e00a400c8027005601cc3118625010221042cf859d086218640898ddb0da21bb44984081800a509c311862500ee578c30c8081034d01de0508077049201cc00c8029004607ec07c8963127a25f444788c710c6076445340cb819619440029427034e18643118625003200a402f800501a20c9c0bc80472bc6167c0c588410705062e49f808f00e600ac0138019005201d44e58a4d086220a4707885082f3008c79240d192ee2614329897c819706dc0e78623035a033c0db80cb0b2e16644a081cf02f2188c3128d95031a062c30c8011000a509c02f80d10a661514acf933d138200bc95f8e0f0bca05940068ab5098e2832068c651000e17bc8798fd321e23394068909a835b18640a740d180e203446ca8e110962347c5068655035a13ba065c18b0c321894899818d036e073c0bc8623002200142c182b701962a3c222859d185a07ac2ac88f321e906360db81cf02f2188c0c58619002218942c18005031a0adc0eb913301962a3c2ce81eb80220adc22290c1185a082c2ac8f6d0f9e0dbc3e1832883af165c30c86250702167435a89731f6e559c3f38f5f08c61bb20c6c1792661053e14e814e831719d40db41798c4606dc33a81b7070e18940bc8619226505e60028625004606dc0e786190022062c15b82c70586160c0c68183033e05e20c1c2c70586189400281d7031e20f40c189b683af189401183eb0b3a038c38f418d831a2f820e7c625064e073c163859f0b3a18642f181d70b3244cc7ab41d78b3a0b1c4a084e11ead073e193927b000a073c7c8804723fa186433a85e10bc607448eb959f02ab0014023808f0d72509c1c1815483a3163c2cd41cf8c3206ee193802305960b0c93d805f0cea178c2ce866b0376068c6d041bb864e475cacf859d0dda19ac72c80bd02ca165c94b86d10abe37020dbc651034f167c33b4195869a308a0c8cae91aca28ec5a8958502b255c20c6c2d3031a348c6bb8d571aca28ec7288b50831b194c3648632831716543298bce82df0b7c0b7405f8316017c2d685ab0b4200e433b8623031a06441c1418d8316017c2d685ab0b4200e433b818d032307d4a65418d831616b42d585a10072063433b418f873a0e841738164831b036c0da810f032a05820c5c5ad0b56168401c867700be466431285e30bc2188c0118f1f07de0fc408780e30772274404a88f926090556707875923d504de31289ed2a19017e311805e81ab4d648ad80d481e716e431b85f081ab104c2f240cd97a2450a065c69f0d4a355a04dccb7194a32ec64285b90ca63d92046c71f09a60c5202fc05f011a0fc41c1805f011a0fc4ab38865066e532c9b180052bee097a046c08d0136559c77090f91d55026e02f80db011a06d40ca85ab021e0582046c6250046038c3128023011a177c02f80db0b5a0b1c2d5805d1c12256c47c80951d7611fc75c408d80be0fbc2d682c70c3200142f28ee12cea170c338808d0b4212ac466809b021e23e412e89a51d7e348a02fc05f0c4a008c056c5ad026d020605680af0cd9017e491861908de00160aa85c100be03cc0298623000a18640fc801f0c4a032cb2f84672dd2129c7d3866f010209ac47986c68103170402f80f300a6007c002965f094e3e9c33780d502aa188c30c804f0096189406584672dd203840ae80cd010206062ba85b0810319bc07096e901021c6c3688eeb1c82015c236894307c227d20aac5c100be03cc0298623000a186402581f901aa1894065965f08ce5ba40aa81810cde03840ae80cd11e60d9a0c3c59d0dda02520c0c05f000a170400f965f094e3e9a0aac5ad00be03cc0fc8005026f063433b40f381aa) (ReplayFast.packedGroup 6 0x9c02f8557002a003419385b11e1e19d427f8009087618643128005009a476c02a805903de56a48444059864e178c3118e590cd605a44818669026e0fec1a4889b0da208bc5c88b2702ae311202ac04d001a0c9c2f08625000a008c6bd80470b1e19ca026c02700be155c2d88675001a0fdc5894015801a5b4400680090c32189400a87c70f66201c45a804d0da2281c5138475096d013620f8a0713fa50545004015802a22d420f9296802b1b444f3872e801b18643118625004e017c0028011002a013451b8a0d140a286451280c3083e52b440288090f8a1ed4006404d8c46005430c8011000a0024312804d00aa01646b08cf71a822b94611841f00c22d3403b8477274901de3e5876b178202349214061800a189431180150c320044026805500b2350467b841f1ac21414611805f00c2145c3e5876b00ed0236011859480ef490c011900b0b2a0d240ee40618c460014312861900220054026805500ce016602c8d2f15862fcc604405980b20dbc20f849b155a01145fc405980c2016457b8c170946048436987f921361d8c01182311775018632985b91a5a2b54a56949700c220240b8949080ab013400a86230c320044312800500aa2b0c5568ad515ca107c02cc10500c1015631186251506013400286250c4618640048011002a015402c86530b7201946738e95292e054c0ac91b280c3126caff927d29590166011808f1ac233dc6a08595088a107c0848ef31aaa31bc35a82df292a0f0478b89d91cd9015602a806519ed015600886d3213632046528c93295a20143e28567177d01363118625198e019455a4015802a188c9db40158c46189467d400d896e4e9427385570b61002630c86230c4a0014004800d002a043c7af802308c63e4405481f50e8a41cc1408011047a54349db80cb0d3e194c079401580be009c004800d0cea16c43128623030214e429b80150c32053c8538005009a006c01791932dc6118c02a80591e3e06247b5868f251e2e1a02cc0d10706112402c405580461b747c8404d8012017c0138625001a19d4311818101a21864853814f0b62001402680230dba559c4948f912bc6178c0098fb705f60162026c6250c46034402f8009001a19d400a805524f65b8c6ca8327009a3c7c47c8383260a0f5202ac62300be009c004800d0cea16c431281810a7214dc297801501a2155c30c90a7029e0abc002806100ee3c7c7b58b8707d61ddc1a3867b00020b3c16f80550bc60c9c04a8065221101560008055134a075404686d11a22340c45b8b98811b2adc595813b189e055c690406181a2429c1c1948d105201d40b28169014a02e40b7933d00b1003600a86250c32188c013805f0cee2f346e780d526b2178400f808b0b52142c7af800d284a1a4c5c385491ed500367af80d12a620034a2788292a8200f653c808c802b189430c8623004e017c338866f255a03a49d785b10a6e14e400f84130a161a4c82285e51ed600365c382fb063a4a9a004c6230c4a009c02f80050ba600342d88b4f0cde19d406483270bc63c3c04d8af5001215ac030878d225238a48a0801502723ea4a278f588013026c03880eb225238a48a08feb2286432401e840109660614116963b001103ae2b49537199a126c65e40c981363a540328d2c81373f9c0a69134801b189431180d100be15d4006809b0d6a2e1c784409b8b52188c3128575001a009c2aa850d0a161a349be800500be0324075809b064e23e49c98e7081371a3431185750a1a032406886190bc6026c75a87590475026e0ea868d0aea1434064850b16962e1c1c18077172624a404d8f271da1026e2ba855701a203ec47a809b018623e476740eb8c32008c1848305125635ec91481f111820d1a064d175021e04340fc85e4801b188c312811301d6032407c810f2c3e003477040c98226188c312857500be0014abb85c50bc20c9c075810f021a513c011830300924a6c9b1825f0af6523403280c88227188c312857501a21864013805f000a513c08983272b8257dc0a38b872d5a03e4a1894952b5601dcabb89290bbe01520a3ceb5061623e2089c0d10bc255dc07c8fd302863ad207cc321170d03465b8802301c503369c29001083e02ca065c06515c9030e51b8a250936283204dd1230d321af441387630da2276c17c89c4811b28142b38a1880e701cc496866910c50206921947b0936329a03ccc01161230946098bfb1832302c24d814680b3011c0088079000d009e2ce80c3000a186434e81a70c46030c02f808d034a4ad430c80050d3a02043129133004e032c2c181cf002201645478a29013611147f684812285030e04086190c4a44cc311808d004e032c2c180051b924b5406181cf00223c7c547859d1452026c22280cc8137026c00840a185be28aa04dccf7198e3ecc673408d8c46023202cccb7194a327402c8c84811b0014050808d0102032c2c187db0c4a18640cd913300222a3c06181a30d3a19dc2d18d9301a2026c2848ca481a30acca8740c39b924b5433b408d814202040658005284e030c31280230c4618644949133011a069496a867707d61674068808f06c2060c6d740d1a1fe386c87b9103220e12c459e8fe2811b188c05086190022032c0028081033624a406186250046017c0688349011a0fdc161883d033e05940c7802d1a9102362c18ab30afe))) (q (ReplayFast.packedGroup 6 0x1e948024075836e1a0c03a40c785a21a9c3b687f729a20c6c2fa8501022e162a034ce5f00d102169d793591e3d01e69ec92b6800f47349b38d91030601e43148023000e2d6c52e81bb01a5001e314802300f2060c0038d9126ce47340428a53018e02aa042c629004601e40c180071b22473404280d300ca2d52042c2210f160212063c11f088a15844978f592ce23b4a061c583074e1b3a042d3d327b6021203cc0c700f2030c0f086230c52073c1758007015a043c0fe8e831d0e11f41b240c780f2030c0f0862305d6001c056810f03fa3a3a061d3671b22001c0e786290156031c061834f0c460bac8e680ad021e07f40af8e8e818f159c2b08ab881871a246e7931080f3188c31481831b224d9c8e6809b00f229dc5648445069e158408f80c280f3188c314809b039e0bac0c180070d8a1a1c6c89367239a02b408781fd037e021489990a708ca373c97c81ad0596007c0aa93050c8e031c04481811daa0d345ab8078839f188c0e7862901364d9c6c89525239a0bac0c180ad037f06fc0328ac8837f0bac22281bf03fa057c2b09040839f0bac05693671b2218a4a9291cd039e174c17581fd02be06ec0e8821907f602ac2d683b483a347349b381830b6a073c3148d912a4a0bac2e981fd02be106c2ec80070fea1dac33a83b506ca0be20e7c34f05a2060c2da841b000e3e520e0c49d202906fe1a7856121e906f6843847d08ee41ea0d6c46508ce00c41124183835a0bac0c180ada0160b1c0564183835a0bac087862303fa18a40039367239a06f40c186750b624ff40b041bd9c5a05820c1c3f9010a2f7c0c141ad813236445d18d9126ce06b404c8bac835b02640d641b7884a51144e941ada39a36445e489bf16be4e0c2c38bb6800f001c362868b01fe0c146c88414800f06dc362868b01fe0c14136800706b206b2003c1b7035a1b1434580ff060a36448e681bb000e083413641b7835a1b140db8107037a157408f80d306b220d479f41bd8d8a1a2c07f8305020a26220ddc73127b60fca0dbc1070d8a1a2c07f830526ce04144dc41ad8d8a1a2c07f83050d2a36449b391cd0c52188c0d68b5b16be294c5aa8b5d088a06dc5ac41ada39a041c0d689ce836f108c5f541ad8d8a1a2c07f8305239a03620d3c0050c55067e3158663130d066e3698c98832b37cc6e34025804a08d41178e7c83230504229418fa5d25b843c840ed81da00ec13c40d386b2034a0c6c1f50605062e106816883133ef40a48e62830f0b647778fc882673bdc0998e6e830710bc79b41819412268c50a8a11139e267450b4179a6e216520b7c5b50db6078431741699892001a0abc505022902762d5809c82ab3b2423f8eca829f04240f082f9041e0e3c3b4414783ea181209dc26d020a041c4c441378c5202aa090c62909710446ae3811082274f4c13d40fb83d234ca07cc08f091103ce014821681d7023c6b640e98a160d2a06ac2d71c5d034605288a8819707a40de40c3925e43d203bc2d7067e0d040e0807722f502ae557890f1136008c52b80ab154215bc059836529923ca45378119150102ae44d91cd14de008c52b898f03ca1d84002861d01362aa42da94d1154a1414550409b8136023c5fa80c301562e22061c09b011e2fd40118aa706a631ea055c34d154d026e04d8c3f01562c841f38c7b00462e24850811917ea394c04d8c3f07ce31ec8508cf101562c840118b890ed2330c39387610eda1d9c3a8811917ea0b443518ccf0c3a33ac553820d1c4e0c5c1d389ff24023b6405140ab999e026c61f83e718f62ac467789ff004624941c58ced1712030c5fa8cf12cda1d9c4038cc319c6126ca5680aa81930b64b12905f0551030e4c0809b187e33c408c8a64813733c404d8b890046246a04dccf11236428404d926b0ec21db44ff82d3018647342ab8377108a333c45880b2818742846788bf5154e0e54055c61d19d5026e4ff82eb01362c847138aa6813733c404d8bf5076e0754408823d25fe1de43b281e4813707541bb8aa70c3a076c59082c70156204204ac1e90782046c162408d85a6078c93587670ec2201c3ba88af0d920e3203bc2d914920cd419d94eb11c101d60f085dd093a0bd2030c3750d5e0b5c22792a3060d017e3b687ea80b326f457e4055a07e2882026c5231365011e30f8010804f07a410d40198e5a42b480a4015ad06478413e400d9c5a2f7c1fb4009811e2b940ca8594800b0014311800924860014312800d0012008c00c808f002900660028625001a0024011859528ce0056a4e85950da2350c0df8cf88013003430c86230c4a00640048015004e574419381d50da21bf40238b9117922ef45d48b9b0d324c32023c89f1a0a34fc69886990b72126c35e88270ec6200ca59863b29c6302a013c0090032003419381d50c32189400a95d10da2009c5cd8b9116d62ef45d4815913e1009e44f8d3f109a3162004c00d064e178c004843b0c32189402f8005004607d4494801513da009c03a909f0cd1009e0028625001a0c9c2f08023008e0b5c0f881f90e2e0014006862500460c9c0fa86190bc624a43e94019801a0c9c2f080090c4a009c02f80050aae16c427b84ff0cea013400c802303f207c47f882d9008e1c5c33940198aae10ec00c805507ee011c16f839f289e15343394019805200646e281fa80ab25d41e58046809b) (q (ReplayFast.packedGroup 6 0x68e368897082ef01b403784f91e56156c9dc8f8e819b4dc484c8eda80e301ac368891680d70334036807100d6068c4b28867122e253c28281af02ed068e00280cd035a06f436980cd00da01c4035890d034606ea0dec0cd0da6241a0ddc0cd121106b6369890a83473b042128ff2819b06b401085730046155c0d180cd108604147d188ba819b00842b9856f0aae06ec036806b020e3e8c06688590f961ca47ae41bb80da01ac427893312a23d720d1c1ad004215cc011806d00d622cc42980070206068c47781191662234a0d6c1ad037a25ec76d8809037625220dec1bd114a2234035806f129206ec3a9826f03be06b20dec94903761dec0de88fd12762184036807100d6258476087df0e523d74462860d1cd216cc2e081d512d61094a5f41bd80da01ac037838527d60e441c988c5074e0b544718373269a596c79583f324f609cc6d841bb80da01c43ee8ec112c106b6002896a83473ebc9f54195908a0bb203bc1e92cb2084c1b991130782090c35a807682eb023c35e841d0cf218ba071c1750faa4692060c3c71df1001e07183490182001c047810f032a3dac2b78bdf07e906560718349018216ac00340c1811e03020b3cf410e49057e73c827c828b0b1c425900a825b4a7414140318062173c09641378402071c096c24f01ad044e1638b7480a7571c029803281b329c423d848481af1924b75864c81a7009456a8ac315123bcc5334089aa0a216c6ab4069a10208bc8614053838a070ca38918e8043014c28d8007239a00844618e2d27fa39742d840218c3a001c1bc86290112014c28d91cd00d2111c23381ad2a4a11946e780a9003e022c087851b00ca0082034c00706f218a40448053239a01a4032807d97163344a648bf680d3001c0348379021e20e2034c00706f2043c314808900a6473403e80d30dda08ec6d083f1233201a41ef40d3a356382411080d7085a148203ec00706f2043c31491cd01a646ac1108007011210b403e40d38c5203640038379021e022402991cd27a61bb46d080d3105e0fc45f7855d1b8d03660038379021e18a40448053239a1bb403e823b2d064f6c089892115de2c6ca648b0281a702dc20a820d023e3c8c78e8f1b1b3a109c7904089800e0de409d810f00a6146c8e6808901a6294c4c4811f1c9204ac0968e2d1e0a006c052808a8113014c2b0813680a7014c04480d38c46034c314800706f20d248e6813b0c3a29cc55e8443157e07040ee40d3800e0de4083810f0c4618a4055842f08861c4a063c41f15cd027ea6b867f13a502260298629000e0de408780890c4610ba044c00701560de452d813b0ace3b2c211862314c1014e30e805280fb36841f880d280d3009404f827c80a718a40038379239a057c034808900fa031c0298415047602dc1068245037606f2029c5e300a615dc0fe40c780fa001c1bc80c70bc64b5a063c00706f201f404491cd082a08ec05b820d1e1e091205bc0d9139e041c4d8407d816e0b1c0a2808900fa40148e6932d018d05160448166816f01f404480ff239a365480280d3016e031e0a282b8816f485c00d932880fb03fc00380c707e23684adc8007018e0fac35691cd087a01f41d0839f0d221a3c07a82e52a5a429c33892ee80fb001c06383f101fe02248e6843d00fa56e43568379069202dc31193ab0cea06549eb840d024e02e423183b50475065620a899f047623944ed83b50eb626742e689c7136202344ea416781fe034a063c0890292401205bc69101ea5bbc0ca952c811303fc0038379239a027c11093d304464f6c00e802d014e02dc0428127022612f44cf406982be1ab400383790692473403482072cde027c9ea82210e624f4c11193db003a00b401881cd0f160e7405380b70176049c23185510a9a14042c18649010a044c490842b034602240b3926f135626a44d087610b72031a0d1caeb15da0edc57f416781120b4c71f8b1f26fe2cba044cb011616541c586408584fa0222034c15f0d5a001c1bc91cd010a01a40b381a32a5a154407a81be834749ec28691cd000e073c0038379021e15342d08da082cf01a40038379021e00941638d9480d3473400383790d5a043c0b383f107d601a433a81a30a1a0e1c2a541a383a236840d185b083a3049c6d04167800e0de4356810f004a059c0eb854d0a961a440e841d7800e0de48e6810f03b207ac72c81d683d71ab42f085e3239a453c6e2887d03ee09fc1fb89e5054a17f20ecc00706f247349ec81d7a65636820b3c6ad239a059a0e8c6ad239a001c1bc81bf0a1a073e99491f107ed06fea9683e327b106062f192a2810b001c1bc810f02be1ab40c08541239a001c0df81cf005e02120e7c007239a4ca48f892b4837f06fc21e90a706f2073c093932923e202dc05c84630826197c1fb883d0ce2191a0e7c379005a00bc72c80f5004a1a4c1f5862322f61cf42e841bf8036007c0cad579024d06060c080071b420fc4117819483774d643118510830736e423e8dc0830306040038379239a043c74f814d0282399471b83f1265200942f193d68303057c0038379239a060408786ad239a3a7c0a68e6502cf16840b34181a14e06049ac959f021e3a6474f8e9d1d363a840a08e37128a10f42bc8e4c830300bca2f8e9f029a050473293291c6d057e03280b282ab078421282f50ece1da43f883bc81a7) (ReplayFast.packedGroup 6 0xb1c95a8f1f179a064c7974041a89e0d1c30f9360807b1a6c04b403380d61eb2016c06b0e1500a600d80290da22e44015c1e1015500a600d808f0da22e4466b883f039a209c0ba401f8036023c00f88270da22e4441f8174803f1fb40bc937120f2041c669401b803e0dd400d401f8036188c30e81948037004c011950d052a004e01585a9003e00b4180802b06ea006c00980050c561acc2ba8db71ebe427c2ce85ab286200cc024802905060b04140803d0d1a17ec36f8fc5064a028201ec05705ae55dc09c8f4c805300b400f8375000a18ac7af80230052171c54396aa805301ac009801b003e0dd401683010046017401585ab00ae16744518185000a18ac35985e701b20b5c5a58187007a5124219863d1c8200a4aea81af12861b2c65d403d864650744a1817f1842077c5bf402d8026006c00f802b0b5200f41ba82d70aea16ac01685f72aee1172016c0130056007c016859d06ea15d4a18803d05ae53b42d58005003616a40118677180e01040f980530066550c48c8072808349ec01191fd102a323201ec01f06ea069a016c01f06ea00b2015c0410036004c376801f06ea00ac180867500ba42d4038828300ca159c8848e248057007c1ba80232d5a006c02080130dda007c1ba859f0b5a3c3c015803d1dea513c0c1402b803656cc0154041800a0194221402d80465ab2015c01b00261e3200fc01b011e004c3ac85a90d11006e00f8619003500a64d6899b13be28b44418a36803f006c00f82d70d66103486e8308803f1acc16b92a280370014030862a802700a400f8013080e4f1c16b80230056006c6bd8ca300660144184401b8026101c01182d7278e006c00f8029008200b40424041880e006c9e382d700460102015c40700364f1c16b80230056010601a80bb0dd25b3c1a3402b8036101c9e382d7004600ac016c0bb0dd2117cb7c402b91f6558a014c013080e4f1c16b802b2b1600a42a088d88057004c01585f92a4900ae29c8013003e048c09288fb0036101c9e382d7004602bc05d86e908be02d4651821f00a24474b5684e8803f007c0094029806a02e4094401f880e00a4016801d086a24ac6db401b8056006c2e7804104aa136a00dc407278e008c00f801b25f900ae0158f2d030d010600e8407274e118a015c407278e0104054846308c200ac0f681d280570b5c011801f005619841234041880e4f1c011804101720f34a3a8163049a007a020c40700963fc49e382d70046010406d83052d5a1b7407993d71c65036e16b800b0745012e0e5814718c1010620393c705ae008c126801f003600ac349804106ea072c85c85cb057d010620393c705ae0934011801f00561a4c02085df18c1010601186dd27ad00ae01180f1048e072c36e401f9fe20b5c0198ca321f2014430296ac8027004c017801f05ae00ac20885c91f761abc0d3401380960b5c02080a9002501060258041035a008c6bd837501b60f2c0c6857481b7012c01181ad0dd20b5c009c01308c1012e02581ad01b6065c0d285b081b701040d68325278e0b5c0ec80db26ba153a06dc1d90a7a012c9d785b1036a036c33b41d98096118421f80a9036b008c0da85b0835b4f1c16b81ad08c2119405c86070bf237420d6c04106ea02140c6c45f034d0216042846280974b449ac804b010b0b5c8b985410c0e514a025c675031a13fc011804121a2012c9ac93c7010a17e4822418d85ae06b207ecf4b0af502161928da08097008c02084ff09aa012c6bd83cb010a434400e832506460dd407e82830e1e0a0c02e85a9110a36ec52740fd86ea008c18085a903065232042c01b219d012e26a80231af60f2c025819d0116006c1e9404b89aa008c6bd83cb26b24b4416b818d009601241808d8f1eea0212025c37500464b440c68d7b01fa00cc02596ac831b00740454041831a0104303935880834d6496882d7299a1504020418da78e0b5c0ec81eb275e0b5c011862b08c6063448241eba78e0b5c30e911d08ca14e4297861283b345cc2fc86070fc630c4a6681a10a8204a203ac42503c203e403a41d788421a1207cc0f906e2033a07cc629000e019401180f883931b4c0c740ad839202b20e8c567286d073e00388ca83931b0c01041c5a8f22b520c7c18f1aca073c3148ce8831f07145de86b9039e33a44b38ca7000a356c10d808f06e65964b2d821303aa063c63281c90fe220b410281d11682187c108916c83a3289c1308f97277207fc0e380d72d66358c11f8dfb1a2507260e78ce9218a187c6af41c5838a08240e486b9194e086c0e88827040a15a469841d18fda1d8c9b8926b1ac607a463241cf80ca2b5a0e6c107289507160028d5a83870c8407a932883830af453d41bf8a56299a0decad5011e305c1a68bba835b135400988ea834734dc6ac8bc32886306a03dc07b297505de7b480111cf6198c11e94ef0ced05cea558f78819b008c16b83730d6a1f347ad407195062b0a037c173012101b65cc89c300fe2bf2035c06b0daa01ac00281a300d601b40d680cd0da225fa036c1ad00e20014035806d00de06fc10d8027011e1b4448094291192008cb2c821306e605dcb2d41ad800a01ac0d681d500e201ac3689659037e06f446441bf80d61b440028970837b078403586d1112506ee18f941c831f444ca4a821306e6596c9dc818f10360cdc9f241ad8436)))) (q (q (ReplayFast.packedGroup 6 0x196288813680b7006c1884035884600a200cc019005218a401a4019803200d602d8ca68033016c4f580650c4600640878073020600d42358abb15a2159c211871c806b01cc00c805b0aae00d403481af00822a540508623194101a62ab80730032265450980a100d100d602d8019000e15bc0878073013e1b0c73588f70b5e11ac9828035271101ce00c80aa80b7016c045807280b7025c02d8029004215bc08c808f00ca023204fc103020e284a046c019158e297c55d8f29150901ce56a80051ab200645dd8097011e01cc6318a2502060b4c69781551a2101ce0398a2500322eec04b949502a60f040478005256a356456a81a903c20d52039ca2500322eec04b808f167e01cc008808d03d2444c6b0823d031e2b542c481db100a1d948ca408d98c602340028d58811b01cc0088b3f00322eec04b808f03c649ac3b387f1038901ce59f80191776025c04780cb031e318c0028d5900e602346b04097800a02bc04b808b1ab2025c6978097144a042460b8019037a59b43b387690fe21f2404f8d108167109489c89d2815f006404b808b1775025e00c802d0052025c055c06514bd025e010856f005a00a42ab8019012e303450e8d2505a2001c3118f7f0846351a04bc097004200b40148557003253243118c1514ea02860f081ce812f00b40148065157501a63118a22805b15cc0104019803218a404b401981162b5451280051ab2025c0348019167e0ac415a8d1100fe2b540ef846b1a5e109408288cf0ffe06dc3f9867f0e4e52fc0bd84bf035600b4278401980d20abc04580970392329430f801109f219dc3288ad5000a356400c8d1080d3022c0e48ca515aa00146ac80970142344427c82c71e3e187c3288011003300646b08f11124e014c0348c168033187c00884f91e3e194456a855b1a5e0dcc2128019182d02860458a25000a356404b8b3f15aa077c30f8d111a5e004403f842514b1025e04b809b80ca00a204bc023031e1b4c54a408b8da2063a034cc5500ed005625f84af08025c2a005c07d0016098416c83a327de5bfc7f883db00460b1c00a83c308d613cc13f861f1e3e40944258145017e36ccb4e93ad0c5a059c30684cb1b4223c4249848d0b3a021425f84f10f721ea44118033899604cc0348033050e0a2482740858e8e13c43de875f05760a1c144905080fb002c0fa8add05b201f401193ef0c3e00442da83a3058e266c0ea884b028a5a749d685d70fe62b546d087c902162b0a03ec00b00fa4fbc0be952b1f7d01f6889857a80170b641d196ff00163f2203cc005217900b63df802c80e35a2c56640498da60102023c03d123d00ae80a8046805300a402480230056187404240498116012401480790042001c2b780b3005608ec93787690f9201c466888d5140101260148079004215bc05980490056046430e807c809300a403c80210476001c2b780b3011600ac62089dd1872235405587cb00924e3203cc07100f1012601481e1009101e604b802b00f1025e015807119e9022e01580711715012630d809a805700a4311809b0b6a00ac664818f140e040466b402b813600ac01185b50da631cc0118c79008204044f1402b813616d401580490156026c0f080290056008404d856f0166001c055802928f205bc3f987f50f921dac9ef926b17de046461c402b81365bcc01586d3011602ac07c94790fea1dac17c810313c5022e04b96f280575bcc04d802b0116026c05594790fea1dac17c8103140d025e015809a811703e4055408599ea01e63698c7c80e318740144049805200842b780b3005200842ab802317021c345c14029800a026c024821b000a0124014809a809301c403c950d292a513c03880792a1a444c11e81e919ee02aca4a83c100362e3c16f892d000a012404d945303c20adc71d407999f601e438a8b8e80f3001404d80ab03c22fe4168807919f61a8c0388ce719aa14147b78011043a33dc2db94c280f333ec5558b25000a026c0118b8f17f20b4405583691a6a1d9c3f88151119d01c6038800500362e3c0478c4319ce3354b6181511de501ce35986d680e30014455401587820052035c2a1126d018657481df1add015e3698ac480a742247b8801d011604b2028cd5303362b2c07c8051004215cc0598d2900ae014c5d68557143e447c684405780a62eb402882d105a6303c08c8c5c80a70264028c0110da2354a025c629003501060208a910c52019463a40418a32324a01ec6d10239007e00f8b130daa023c368801f0d7a1a6465a8005195e1ae4025401f80821b4401e805126de0b1c00f811b20160d0c1e381b3017a13dc2cb803f807e3c7a00fd36f000a023c1b9800f00f2007c27f84f7018216b495a401f800a023c00785112e1a0b1c0ea936f1e3e014c95a83c9078e015c73b8f1f058e00144ed9089015200c4ad0861f0bfe390c00f809a80af483413b8ff680a70b1c9b7884b04d61ce2028c03d00ba001404780cd09b900f68b6808f007a1b4435e869b0f4e31545d9817503c22b3a01ec0050da200f46a74041811e01040288b130d79014636a80410da21ae40028caf0d321aec65a804b80965184a4481748097187c00d404185be525488983c10da2012c8b686b5008220fa025c08f0d7a1a5416f95c7292a444c1e081e90092012c1a3404980924d82025d44f2929012615187330c02) (q (ReplayFast.packedGroup 6 0xb1c844800b807e00240528113028a0194005805280cb0b1c13f808704fa001403240a5814e029401f800904a2034406983d90a59034e01f800901a2187c9b084fd011e09441638677000a01149b7826b0eee043c0708277004a034c18984250055034601f800904a213f405480d10ab6014e1b991e2807f0b1c48a861f0c5a0b1c32880c7055a00fc1fd869d1b66068c1e0805283470014022837f07b20b64005823d1c76075418490732b71031e01f92b480130024921400f801e031a04ac00f01290116007804480fb003c03e400b801e002a030c00f00c101b6007806c82ef003c0bb419b801e244a040c00f010106560078fd88327003c0df4089801e0222069c00f01a50156007805480b3003c02c40e7801e039a008c00f0021018e00780628323003c884418f801e27ea0c6c00f1fb9062e0078a8a830f003ca884185801e27220c1c00f151d05fe00796d682a3003c0a8417d801e28a20bcc00f28f505d60078b9682df003caa94169801e2df20b1c00f29f9055600788c6828f003c4a54141801e34aa09ec00f182104e60078c32826f003c6814133801e2ffa096c00f1a1504860078c84823b003c4cd4119801e302208bc00f15d104460078b34821b003c58b410b801e2d42081c00f197504060078d2281e7003c6ab40f1801e309a077c00f1a8903b60078c4c81c7003c62b40df801e2f3a06dc00f160d036600789f281af003c4ef40cf801e2a22066c00f1475032e0078b3880d3003c57e4067801e2a6a02ec00f13ad00ae0078ac280130024163805d0056245430f8db300a501760078009004616540158c6f003228dc003810302b2584477697108057003c01585951a3e2b940348005008900ae0078009005607d402281d50032347c6a0850500ce06da015c005001e00640118fc91a82141468f80ff008a10944e987c70fe200aa004c019001e032c2ca8b4d000a01140f1805d18de00249358761236e28dc6bb8159248e1b2c5dc857c8013003c00480cb800a003c57280f900ba31bc5a68d77008a31540088f690fd61db41ca8c2300e75964109965b0536043202ec00500ba003c68f80451a8210945a68a3700fe01bc57281df05b2019c07780011ebe0c0421b8de280bb0014007805d008a165468f8069801e3504310807480bb003c572403d85be1a4a013c4570195007e05d807280271d0c03c400f800a1b44013801f104e1f0c0078d39145e459c00940278da2003c69c8a2f01be099c60e4013977e0062007c00f011e086a007c21b001e1ae4933801f104e1fb402e81d5001e0d5c4e6400f801e007c41387630fda07549b88013007a1b446a180272ac100f601e82c700d1004e0ea803d058e004c034d65b007e5a72009c01f104e1fb40098179020e41e2009c01f104e004c014961b084a1d8c3f680270c3e4314625926b1729004e00f88270ec611ac009800f03aa01a4013961b03ae49ac6234069803e209cb0d84230fda4dc4680961a807b1b4401e80cd0436007c41387ed0ba6033c0349659042607547cb81ff277243140e380d70c3e35ca067c5d303fa017201ec0cd0436007c41387ed0ba64dc40ea96590079033606780cd03c61dca066c0cd28c5033e066821b003e209c3b187ed011e1ae42eb868105e25182066c0690436007c41387ed0daa187c368835a819715b412040c7912e270a05ac41f005102be2ac8028808b031c0228c671ade28b469b81090032056428280b5015e1b2c71f40c7818e00645e18add01f2280c6568023008a319c6b78a2d02b215b40658c1b0d460edc16a96890ef21dc41ca83190022045c69b84590a9a160c4d340cb85ae596c1b98f2b1f3e050485c8ee6818f2f0c56e80f9008a319c5018cad1a9a3dcc0638c1b2cb60dcc51680ff003205647958fa101c6413409c8ee6818f011463382d51ade0edc7b98d4d0032362c5164095861a03e40c58010808b01140638bc3145a032c5018cad168a345c04a8c1b03ca1d9c3a880cd055e220405140cd818e2f0c5168103168a280c6568d1700fe032c04a8c1b03ca1da4393817b03521d843b682d11ade1a8c06783f7074e0c6409e81a2812b02540f4949505be0f0435a941d1cd9032e5018cad1a9a032c0f48c1b1ee634dc9c18a2c8197031c5e18d4d1ee622b43ec87c527be34da063c045145a2d1468b806f00fe031c00081051a6d031e5a28a2d1a2e01fc037801905b203fc69b8f5f1b6a3bbc83f80d9019642f425380cd0172031a06cc2d90c9e513c1929362819b129c322965f07d629aa065d6ab0c5613e422981910272511c5df40c7902a4d8a05ac0f915b9011669b8d6f0da632b401f92b50782011460d403f8b4216b401f40459ade1b4c65682c7008a0944018800b1ced01163698cad058e35ac63f90c7016a2f0c0118add0c3e011400840b5861a28b408282eb069e043c1bf8eb6815f0424b8840ab8052031c0e887c70d02365a050c02305b2573c07695ee813f43b487385791f35025e0f182f8811b1bb424b80288117023404b808b16e6012c5f18a930c3a0144106812102d1022e04f808b0c3a025a04fc623012d01a600d8068812f5b6464e408b81162a4a046c0f91525022e64b804100a216d407c8107065501ce129811080d3001410d8fab00d2086c014805d03aa1b4460e8a2f1a7234641a8856507b901a6011821b2945) (ReplayFast.packedGroup 6 0xe1c8b8932f0b6100e6034801100ee030c3388038818700ac08c908d022100e60348011004601ac2da80770106037c3f587f3106e1f2400580190ada13e413595ff00720fdc061818a81bf535c2eb966503be0c4a034c06919565034a30800500160064a6981152bfe1f1c3f887510f6612eca5284e70936044c00440d78c3e18640228047006a177206ad0e9005243ca04bc041031a02d42894085802200640bc92670a0a16d4042845480d73fc40aa4043820e045a001c003070e008c22c853d0a8615142cc85a107f60fdc6d082fd0efe19dc3498f9d008501760f1862f012d014e01a86e2801b037c08480cc8017002c2d5800c801701ac09d802d00ba03fc3bb965b07ee002c0298fc927de09cc009400b80d604ec016877700ba00342b681410aae002c07f965b023203bca0380190b0e3f7c0b687d080d704ec016805d01fe1ddcb2d8119001a15b40a0811f001603bc015879300d6035c5e5406bacb600b41f68865060a0254ae781e72d7a1a2c3478616801b002c09d80ff001a01acace83ed02c101ae006800b027600b407f87772cb6068409382dd060a0fb4ace400d801604ec016805d01fe1ddcb2d802b00d606c406a83f1001a04a4029842b03864ca418480f729824f4c0a48b188253003403580ff027600b402e8777036206cc005965b1f924d8c21e854d0372257424584570bd204dc2538dfe801b01ac07f813b005a01743bb81b101aa0fc4005965b023203bc0158141001a047c09480531f92141c30f8011041a052479141299e92035e2c3801881ab596c08c802b01f20c1404a95cf05ba0354029812917ce4382035c00b2b3a04ea005c13b005a017407f87772cb6051c2d0859d00160fdc1c393fd1b41002e09d802d0b4203fc3bb81a501ae596c016800b122a01ac1ec80131f91035eb2d90fd07d6573a02ec13b005a1ddc0af813b005a03fcb2d8105023a033402e925b0d46059c06b82d5000a01140ef861f0022055c00c416781fe3f2409d801302bf04ec016803e8277008c04d813a82bb1b4c51a4145808a0784043804682371b4c0454117812e12744c84115800a05fc0224113808a01a4ad6804702ed03860028044805311c401440dd88ea00a2069c4770051034623d8028818f11f401440c18ace00a205fc47f005102f62228028815b02b401f40a7811e0702052c0f90729027e20590dc803f029c00f409d89aa4d5a043c03f28c10206a69819b03b90196007962480a703bc08c83b701c500ce210802880630194004801902f20204933805300624acc3f985b7297e1f24aff803302e25232032c06500a7014c014842324cd0196933801900620194a30810700fb522caff807b8bb61f2c340949a80cb014c2e9801b0c56198cb5585c71cf65a0c2a994688063014c2e9807b00ca061c018807d28c2006c06e81a7033e198c31f85c7049622e203dc1d500ca061c03d946100fb078407e407b8032499c28280530052108c004948101fe0c247e482db02f2020403d95f480a7499c029801900fa0216082948c80fb499c2829267036e05e2033cf69002101960ef80fc80a7075407e81e128c20064933850500a61fcc3e4817913a603fcab34053a4ce05e42c8861f002100ce2828f8a804f045c08080df00ea03ba00ac1e100cd003e01f8005008a0064013809d122a187c3288015047a094404380091c760754141800f1f923c448394015804e019404e861f122a13e42358005008a014c130908904fa02a405f9307013e0e8c58a8a0b289e00bc43993d9094e01f4788862d1b42059c265859d0e7600cc0c580150da6021204ec02700ca00140a8808721122f3404e809f8d221a2c16c815e813b0e8c37893790c55021e013806520be0014022823d04a20e5c004896929721fba032c027000a011401f80b9110e08f4128839700ca13e40a8800911421fac40080811dad019600480450cee19441a287ef0c3e0542013c019000a014c01f802701720f340d0819d034a0194479837d010e294404e809f10e657ec7b5409d80320114007c00f02fd021e00284a9094e14443794065804e0f34164803f018a53a2013c2c90032417c0028045007e0f5c49f82df017a019400d861f0022021c2da8ba504a239a40ae8fad10e6192c0ea81530932009c0be858127ba1f62043c03f000a00640228009291a499c0bc81050b7d019600c8005008a00fc043800f28c1014e01f971b00a5003e0048065001e0784189802b032616fa043c005174a4f643794065801252349338a3102f1014e2d685a10b5600e433b403f801600a4163803f013a4ad201fc005001610bc0a8802300520b1c01f867700a6204431593d90bfe47bc3bb8e4280a70b1c33b865100160014022823d0fde0024331862a807f4dbc27b84ff01820b1c27f908909ee00fc08d8899201500fe5c3800b807e002400580530496021c052806504a20014022861f002216d416380d1018e0e9c0cb83fb0692245418980ed026619441af40d1800a0114052803f0012014c005824b010e02e430f80110b6a4dbc163808309f22454135855b0ca2190c1fb87b1266e16c42b6849302fa0344141907306120b3c08a85d51c56132c113802a81a309dc40f8dfe814b00fc004800b00a6092c04380b926de0b1c27c891504d6156c1fb80c106fd021e9b7884680cb0f241b9811a80a7))) (q (q (ReplayFast.packedGroup 6 0x10bc30d809b14c6549452e80bd1d69009e000856f0041009606e8eb4803b54946e7801d21b1008e011801107a1007606890de802700043148013002b006c00b80110029004e009801b81320002009c001002e004c1e886290021004e009801780960002009c001108a005c0098304802f00044229671027e16ac0a54015813621b2009c2dd02562782008c0010c3a000416c80110d860c0cae7804f0d7e008c00d8013002a1a4c96c80c9234200ea00ac68d2089004e00082d90d860c0cae7804f0d7e1784822401185b2008c00d8e610002005400886c100b6188c16c80e90c3a581400980170a9a167c046401780021874011801b08c64ebc9ac80a9018a19da00ac00100221b0402d82d901d21874011801b1f9239542a6935907d1004e16c809f03023f22008c0e500360282006c61d000100263148000800743ac01490f4800300340018009007e00140058045008e07f40088013004e00041f683df021e039c00b8e851d1e1b2c2d28e908003000c0878009000a000c01f81fd008e0114005801500560c4c0c88425000221747434015801200fc0018005008e002c00e8001032a0054036401d800a000c004803f001a07f40058d9501220fdc012801d24250046001810f002200240058003000a00fc02381fd0062039c0ca806d002a0642018ce8f07be05340c44017832a157402a4011800600341a48009001600fc002804703fa005c2ab856d00b20014022861f0926004474385b500ba045200bc0050006002401f81fd008e002c0a8842f021e3a1a006c003001200fc006800503f9003600680f900060024002800b028a043c7414015800a011407c800900160be43b387f128f2004430f8052801b0014004803f00060034015800b2b5a004c06782d3008a011c0348312801b000c004803f005601c4002800b008e157428195ad023a145445887cb05a21dac05382f880070054004803f001a008c2b684f9000a36d416e82d71332000c2d895310362049a006c0150012002c0118049001a006430f8095002e00c4038400d802a012400280450012008c27c800b007e017c06d80f11e9e04f40c78db5270a0b3c3e387c10fe21d4401c800c80bf002401f800500e501260048005007e01240398118809300ac00480230c3e025200ac009004600fc1a48373002a03bc088802b02320014005804503be01240a0811f00be038c2f6806f032a00047748d9a80bf001402291690ede187c3f68066809300140228119001200fc08880ef0026187c07180111ed2017c0524015802a0024011861f000a0114004800b06e600fc008804901b63d3c09e88911ed1012601f801700220014022800b009201c40658f690fe61f2400c95ff084a04b2024c00b003200c62ae89970f5d005e0028045002216d4079855d0e1a040200ac009001600241b980230c3e0044041803f0026001400c80450a0a16d406f84550fd603b44688132801b140c35086e08013012403080310082040ca00800d0272005c0c185030d42001402280630f821f2c3ba962f0ed616d42db8011001239ec11e92ff002a05ba031c0170162060a00ac005008a003409c80312802023c00a926a801b010400680130116140c086803128020184002804503c605a4a45807b0a2d01860248041000a011421281208093499c024803128c200c40028047002e24740c14049a4ce0034018808728560b4c0758017282e060a018c031001a499c0bc80490da650ac0308009000a01140bc80171676060a030c005008a005c00c8085291a187cb55815902ea21fa024c03124ce05e40028045002e060c0068103027201240048019010a523430f96ab02b2063443f4049800a011400c85870dd500c607e8031000a01140248061021a03640ef80170306140c03181050309018e07e8005008a00c402480610242043406c8425002e060c032850303be01fc0318079002208f4a55901480cb140c0ef807f084a04e4032800900c600442da95390e19019611f817280c75aac30f8499224a025a030c6d3006303f408580cd020201fc07781030566001402280610316217ca54874f0cfe16d400b81830f8a144c008861f015d007e06a800f81a20374872400d8032018c0a9801f0012003c0028045001a4fbc11e81790b6e4e04018880902c63e0a006c06302a60014022801f0012003400b816324ce05e44e991b909f500360b486d30019018e00783a1047a0e7c1678e4f000a011400f80090b6e00c4044816302f2126ca10401f801e0014032886f2b62199400f8511094d007e332825104fa0a4c16496448027005c0028045003e004c175800b0032018c0998137010214143b387610fe25b3406b801080c7002c002804500c6044403a91e680c7002c02281e300c60b4408c842500f9018e02281e300160bac03482f7280e018c3b387690ea21c9c051817b055e06a45c64069884a0bdca4587690f9202ca01cc1770b6e002200fc6b505be005c0f4949501f60f040dd8347024604940b2400d801a03ba009c0690026315400b401380d20b6400b80230026189400f829b231a432c0b2401f85b23f246db9082802f00c4070401380d20b640358023003e189400b8651002601dc48a401780d20b6400f802300d6011401c80c30cee13cc27a84fd02d6005c1d240c380d20b6400f802300d6004c03bc56d09f2) (ReplayFast.packedGroup 5 0x1b4c023400b8042001c0048035018231b2003c0050016529c003400b801a00240058ba9179200d42da80c10e0e2ea4b3389c480171b4c003c01b0085000e001814e800300e4000400386920006003808f00060154000800f0025000602c800300aa003423384650e960004199800a802716a400f400f800601540274001800e01640018055001a01442338001065d002e0038051001600f402c80b900c616f419e400b800e000c09a85310e11000616f80070176018c00040078012000c029800b000600b400385af087a003400280132ce22f7c095967f01ea4f6433a8219073e0092003c013000e000c005800d001e14e400e400f80560014217800e804b017caab401d88ca119c01780b9025d002e0068013000e002c02c800300aa0094233805d003900960018013004a276c005805900aa009c79c90db00b601840988fd2804f105405e8026804b004c087800b1d62016c0308f6a8017004c001810f00b20154005802d0052004c001800b021e01540168025005616bc7b5400b93b602dc1d7800b020a0102001c009009a00b401b80571b9e00142178002809b00dc009800700560024026404f800a10ba026c05700c9000e0268002806f013c01b406580ca037404980bf21e9019605f80d121d5013606980c721c9002e005804c80c7002c37440618016434202fc00b10d900060ad800080bb002c61b405b801654aa02cc8450001015e9b3800080ab15cc00040538ade0002028c6af0001013e35580008097002c5364049801627ba023c00b152d01060058040808b002c4c640438016295201fc00b195100ee0058a9880731b0c00040378d8a0002019c00b14fd00c63698022805b004c003402b802600ac0878198805700044228013000e00ac7eb96231d7205248808013000e00ac2d58fd6805700240098007029a050c79891011d7200dc00f85390c4e02e4a2f84608047001456f8023005629a2011c00b000a2b7c0168ab7002e00240198011004621b4562842f0182443a016c001156e15bc2b98acf158a02d405887c70fe200b43118ade805b00042c8861d15c500ae005800105d62a743148ab7158a00cc05540278016046a010c00b0082015c00dc02d0001002e00080210d86002c00080270a36006c003810f001a0084004802b1d720094014c093013a3acc0688eb8804f00040148027157200b6314809a80530004314809b0002003401080290ade0142014c001005a000401886230036001c0148845148e2b2422180428063006c056402b800200842d788bc8053002400080210d86006c087800b000e00a4759809b0036579a014c0010036043c013800b000e)) (q (ReplayFast.packedGroup 2 0x10406080050002004400b809b008a012c019888b0031001600a80008007026c0184001800a003c2178007021e000c01080350042042406080008007000c005800d02b9003e005809b001a2b62001c009001e003402080350016001c01d80030091003e005800d007d00060008eca8017006c0058023000a) (ReplayFast.packedGroup 0 0x90006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42610 : (runProg 6 (evenMask 217) (s42610,get4 s42610 0) p42610).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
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
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  intro h4 h12 h64 h76 h84 h94 h110 h112 h116 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u46 := (R u110 Z2348 110)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u109 := (R u126 (R u112 (R u110 Z2377 110) 112) 126)
  have u106 := (R u126 (R u112 (R u110 Z2386 110) 112) 126)
  have u102 := (R u126 (R u112 (R u110 Z2388 110) 112) 126)
  have u78 := (R u126 (R u112 (R u110 Z2390 110) 112) 126)
  have good : Claims4 f s42610 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3801,Z7494,(R u1 Z4 1)⟩,⟨(R Z914 u84 84),(R Z4997 u78 78),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u1 Z1666 1),(R (R Z5463 u102 102) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2646 116),Z6978,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z268,(R (R Z4160 u84 84) u109 109),Z7609,Z268⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5103 u84 84),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z1839 u52 52),Z5596,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u57 Z2946 57),Z7084,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z441 12),(R Z4419 u127 127),Z7759,(R u12 Z441 12)⟩,⟨Z1328,Z5208,Z1328,Z1328⟩,⟨Z2083,(R (R Z5713 u102 102) u106 106),Z2083,Z2083⟩,⟨Z3382,Z7199,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z710 7),(R Z4720 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5352 u102 102),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6888,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3608,Z7314,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3840,Z7522,(R u65 Z25 65)⟩,⟨(R Z967 u84 84),(R Z5027 u78 78),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1724,(R Z5502 u127 127),Z1724,Z1724⟩,⟨(R u116 Z2700 116),Z7005,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4236,Z7661,(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),(R (R Z5128 u84 84) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1894,(R Z5626 u109 109),Z1894,Z1894⟩,⟨(R u57 Z3030 57),Z7104,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z519 u3 3),Z4480,Z7787,(R Z519 u3 3)⟩,⟨Z1370,Z5252,Z1370,Z1370⟩,⟨Z2198,(R (R Z5749 u102 102) u127 127),Z2198,Z2198⟩,⟨Z3451,Z7222,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z748 71),(R Z4922 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5376 u106 106),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u112 (R u110 Z2484 110) 112),Z6906,(R u112 (R u110 Z2484 110) 112),(R u112 (R u110 Z2484 110) 112)⟩,⟨Z3649,Z7359,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4056 u78 78),Z7548,(R u1 Z41 1)⟩,⟨Z1044,(R Z5060 u84 84),Z1044,Z1044⟩,⟨Z1770,Z5527,Z1770,Z1770⟩,⟨Z2758,Z7045,Z2758,Z2758⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z4294,Z7708,(R u7 (R u4 Z335 4) 7)⟩,⟨(R u120 Z1212 120),(R (R Z5153 u84 84) u106 106),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u7 Z1984 7),(R (R Z5655 u102 102) u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u116 Z3106 116),Z7139,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u12 (R u4 Z555 4) 12),(R Z4554 u106 106),Z7827,(R u12 (R u4 Z555 4) 12)⟩,⟨Z1390,(R (R Z5291 u109 109) u127 127),Z1390,Z1390⟩,⟨Z2230,(R Z5784 u106 106),Z2230,Z2230⟩,⟨Z3517,Z7256,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z840 65),(R Z4948 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1580,Z5404,Z1580,Z1580⟩,⟨(R u121 Z2538 121),Z6928,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3707,Z7412,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z156 4) 12),(R Z4115 u78 78),Z7588,(R u12 (R u4 Z156 4) 12)⟩,⟨Z1076,(R Z5082 u84 84),Z1076,Z1076⟩,⟨Z1813,(R Z5558 u127 127),Z1813,Z1813⟩,⟨Z2851,Z7067,Z2851,Z2851⟩⟩,⟨⟨(R Z386 u68 68),Z4362,Z7737,(R Z386 u68 68)⟩,⟨(R u121 Z1276 121),(R Z5185 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2021 71),(R Z5679 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3325,Z7173,Z3325,Z3325⟩⟩,⟨⟨Z625,(R Z4643 u109 109),Z625,Z625⟩,⟨(R u12 Z1406 12),Z5323,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u12 Z2251 12),(R Z5833 u109 109),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3563,Z7282,Z3563,Z3563⟩⟩,⟨⟨Z879,(R (R Z4978 u78 78) u127 127),Z879,Z879⟩,⟨Z1614,(R Z5433 u106 106),Z1614,Z1614⟩,⟨(R u116 Z2590 116),Z6950,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3750,Z7461,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3808,Z7501,(R u1 Z12 1)⟩,⟨Z921,(R (R Z5006 u78 78) u102 102),Z921,Z921⟩,⟨(R u65 Z1692 65),(R Z5471 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2651,Z6987,Z2651,Z2651⟩⟩,⟨⟨(R Z294 u78 78),(R Z4176 u84 84),Z7618,(R Z294 u78 78)⟩,⟨(R u7 Z1135 7),(R Z5113 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1849,(R Z5608 u106 106),Z1849,Z1849⟩,⟨(R u121 Z2956 121),Z7088,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z459,(R Z4431 u106 106),Z7769,Z459⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5221 u127 127),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u57 Z2095 57),(R Z5720 u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3388,Z7205,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4905 u78 78) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1461,Z5357,Z1461,Z1461⟩,⟨Z2415,Z6892,Z2415,Z2415⟩,⟨Z3612,Z7328,Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3860,Z7527,(R u65 Z29 65)⟩,⟨Z972,(R Z5042 u78 78),Z972,Z972⟩,⟨Z1735,Z5509,Z1735,Z1735⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7018,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4252 u127 127),Z7674,(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),(R Z5133 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z1921 u102 102) u109 109),Z5638,(R (R Z1921 u102 102) u109 109),(R (R Z1921 u102 102) u109 109)⟩,⟨(R u57 Z3034 57),Z7118,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z541 u76 76),Z4500,Z7799,(R Z541 u76 76)⟩,⟨Z1375,(R Z5266 u102 102),Z1375,Z1375⟩,⟨Z2210,(R Z5756 u106 106),Z2210,Z2210⟩,⟨Z3458,Z7229,Z3458,Z3458⟩⟩,⟨⟨Z758,(R Z4932 u78 78),Z758,Z758⟩,⟨Z1554,(R (R Z5381 u106 106) u127 127),Z1554,Z1554⟩,⟨(R u112 (R u110 Z2491 110) 112),Z6913,(R u112 (R u110 Z2491 110) 112),(R u112 (R u110 Z2491 110) 112)⟩,⟨Z3663,Z7379,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4068 u78 78),Z7567,(R u65 Z66 65)⟩,⟨Z1051,(R Z5067 u84 84),Z1051,Z1051⟩,⟨Z1779,(R (R Z5534 u102 102) u109 109),Z1779,Z1779⟩,⟨(R (R Z2767 u118 118) u125 125),Z7049,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R Z4311 u127 127),Z7714,(R u7 (R u4 Z339 4) 7)⟩,⟨(R u120 Z1224 120),(R Z5159 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u7 Z1992 7),(R (R Z5662 u102 102) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u64 Z3220 64),Z7147,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u12 (R u4 Z561 4) 12),(R Z4583 u106 106),Z7837,(R u12 (R u4 Z561 4) 12)⟩,⟨Z1394,Z5305,Z1394,Z1394⟩,⟨Z2235,(R Z5794 u109 109),Z2235,Z2235⟩,⟨Z3524,Z7262,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z849 65),(R Z4953 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1585,(R Z5411 u127 127),Z1585,Z1585⟩,⟨(R u121 Z2547 121),Z6934,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3713,Z7428,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4120 u78 78) u127 127),Z7592,Z194⟩,⟨Z1088,(R (R Z5087 u84 84) u127 127),Z1088,Z1088⟩,⟨Z1817,(R Z5576 u127 127),Z1817,Z1817⟩,⟨(R u120 Z2857 120),Z7071,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4368 u127 127),Z7743,(R u1 Z398 1)⟩,⟨Z1282,(R (R Z5192 u84 84) u127 127),Z1282,Z1282⟩,⟨Z2031,(R (R Z5686 u109 109) u127 127),Z2031,Z2031⟩,⟨Z3339,Z7179,Z3339,Z3339⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4686,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u12 Z1410 12),Z5338,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u12 Z2258 12),(R Z5856 u127 127),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3569,Z7295,Z3569,Z3569⟩⟩,⟨⟨Z885,(R Z4982 u78 78),Z885,Z885⟩,⟨(R Z1627 u30 30),Z5441,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2626,Z6956,Z2626,Z2626⟩,⟨Z3763,Z7469,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3822,Z7508,(R u1 Z16 1)⟩,⟨(R Z940 u3 3),(R (R Z5012 u78 78) u106 106),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u65 Z1700 65),Z5479,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2657,Z6994,Z2657,Z2657⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z4186 u84 84) u127 127),Z7627,(R (R Z298 u78 78) u102 102)⟩,⟨(R u7 Z1143 7),(R (R Z5117 u84 84) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u116 Z1856 116),(R Z5613 u106 106),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u121 Z2963 121),Z7092,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),Z4462,Z7775,(R (R Z490 u76 76) u106 106)⟩,⟨Z1347,(R Z5234 u127 127),Z1347,Z1347⟩,⟨Z2151,(R (R Z5730 u102 102) u109 109),Z2151,Z2151⟩,⟨Z3427,Z7211,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4910 u78 78) u84 84) u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5362 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2425 u48 48),Z6896,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3632,Z7334,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,Z7534,(R u65 Z33 65)⟩,⟨(R u4 Z978 4),(R Z5047 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5516,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2735,Z7037,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z327 71),Z4266,Z7689,(R u71 Z327 71)⟩,⟨Z1183,(R (R (R Z5138 u84 84) u102 102) u106 106),Z1183,Z1183⟩,⟨Z1928,Z5643,Z1928,Z1928⟩,⟨(R u121 Z3058 121),Z7128,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4512 u127 127),Z7809,(R u12 Z547 12)⟩,⟨Z1379,(R Z5272 u106 106),Z1379,Z1379⟩,⟨Z2219,(R (R (R Z5767 u106 106) u109 109) u127 127),Z2219,Z2219⟩,⟨Z3500,Z7244,Z3500,Z3500⟩⟩,⟨⟨(R u112 Z794 112),(R Z4937 u78 78),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1563,Z5388,Z1563,Z1563⟩,⟨(R (R u112 Z2505 112) u128 128),Z6920,(R (R u112 Z2505 112) u128 128),(R (R u112 Z2505 112) u128 128)⟩,⟨Z3674,Z7387,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4080 u78 78) u102 102),Z7572,(R u65 Z70 65)⟩,⟨Z1058,(R (R Z5072 u84 84) u127 127),Z1058,Z1058⟩,⟨(R Z1790 u3 3),(R Z5542 u106 106),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2825,Z7058,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z343 7),(R Z4330 u106 106),Z7720,(R u7 Z343 7)⟩,⟨(R u57 Z1239 57),(R (R Z5166 u84 84) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1997 7),(R Z5667 u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7153,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u12 (R u4 Z566 4) 12),(R Z4592 u109 109),(R u12 (R u4 Z566 4) 12),(R u12 (R u4 Z566 4) 12)⟩,⟨Z1398,(R Z5312 u127 127),Z1398,Z1398⟩,⟨Z2239,Z5809,Z2239,Z2239⟩,⟨Z3531,Z7267,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z856 65),(R Z4960 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1601 u127 127),Z5419,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2556,Z6939,Z2556,Z2556⟩,⟨Z3719,Z7445,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4131 u84 84),Z7597,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5091 u84 84) u102 102),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u4 Z1822 4),(R Z5586 u127 127),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7075,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4384 u106 106),Z7748,(R u65 Z422 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5198 u106 106),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z5697 u127 127),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z3353,Z7191,Z3353,Z3353⟩⟩,⟨⟨Z657,(R Z4691 u127 127),Z657,Z657⟩,⟨(R u12 Z1414 12),(R Z5342 u106 106),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2276,Z5864,Z2276,Z2276⟩,⟨Z3575,Z7299,Z3575,Z3575⟩⟩,⟨⟨Z899,(R Z4987 u78 78),Z899,Z899⟩,⟨Z1649,Z5445,Z1649,Z1649⟩,⟨(R Z2634 u52 52),Z6963,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3780,Z7475,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,Z7514,(R u65 Z20 65)⟩,⟨Z958,(R (R Z5019 u78 78) u106 106),Z958,Z958⟩,⟨Z1706,(R (R Z5487 u109 109) u127 127),Z1706,Z1706⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6998,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R u7 Z314 7),Z4200,Z7646,(R u7 Z314 7)⟩,⟨(R u7 Z1149 7),(R Z5122 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1871,Z5620,Z1871,Z1871⟩,⟨(R u57 Z3020 57),Z7099,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4468 u127 127),Z7779,(R u12 Z496 12)⟩,⟨Z1364,(R Z5246 u127 127),Z1364,Z1364⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5742 u102 102) u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3445,Z7217,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4917 u78 78) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1487,(R Z5371 u102 102),Z1487,Z1487⟩,⟨(R u112 Z2434 112),Z6901,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3642,Z7349,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3881,Z7542,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z5053 u78 78) u127 127),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5522 u106 106),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7041,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z331 71),Z4280,Z7699,(R u71 Z331 71)⟩,⟨(R Z1205 u56 56),(R (R Z5148 u84 84) u106 106),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5649 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3071,Z7132,Z3071,Z3071⟩⟩,⟨⟨(R u12 (R u4 Z551 4) 12),(R Z4546 u102 102),Z7822,(R u12 (R u4 Z551 4) 12)⟩,⟨Z1386,Z5283,Z1386,Z1386⟩,⟨Z2224,(R (R Z5778 u106 106) u127 127),Z2224,Z2224⟩,⟨Z3506,Z7250,Z3506,Z3506⟩⟩,⟨⟨(R u1 Z814 1),(R Z4943 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1574,(R Z5393 u109 109),Z1574,Z1574⟩,⟨(R u57 Z2518 57),Z6924,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3690,Z7402,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4091 u78 78) u109 109),Z7578,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1072,(R (R Z5077 u84 84) u102 102),Z1072,Z1072⟩,⟨Z1799,(R (R Z5550 u106 106) u127 127),Z1799,Z1799⟩,⟨Z2843,Z7062,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z364 71),(R Z4340 u109 109),Z7733,(R u71 Z364 71)⟩,⟨(R u121 Z1268 121),(R Z5178 u84 84),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2013 71),Z5674,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3318,Z7160,Z3318,Z3318⟩⟩,⟨⟨Z609,(R Z4618 u127 127),Z609,Z609⟩,⟨(R u12 Z1402 12),(R Z5317 u106 106),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2244,(R Z5826 u109 109),Z2244,Z2244⟩,⟨Z3546,Z7274,Z3546,Z3546⟩⟩,⟨⟨Z871,(R (R Z4965 u78 78) u127 127),Z871,Z871⟩,⟨(R Z1605 u127 127),Z5426,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6946,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3737,Z7449,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4144 u84 84),Z7604,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,(R Z5098 u84 84),Z1114,Z1114⟩,⟨Z1829,(R Z5590 u109 109),Z1829,Z1829⟩,⟨(R u57 Z2939 57),Z7079,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4404,Z7754,(R u65 Z430 65)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5203,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u120 (R u112 Z2073 112) 120),(R Z5704 u127 127),(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,⟨Z3373,Z7195,Z3373,Z3373⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4706 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1433,Z5347,Z1433,Z1433⟩,⟨Z2310,Z6884,Z2310,Z2310⟩,⟨Z3593,Z7303,Z3593,Z3593⟩⟩,⟨⟨Z910,(R (R Z4992 u78 78) u106 106),Z910,Z910⟩,⟨(R Z1657 u128 128),Z5452,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u116 Z2642 116),Z6971,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3786,Z7490,Z3786,Z3786⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3803,Z7495,(R u1 Z5 1)⟩,⟨Z915,(R Z4998 u78 78),Z915,Z915⟩,⟨(R u1 Z1672 1),(R Z5464 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2647 116),Z6983,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z269,(R Z4166 u84 84),Z7612,Z269⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5105 u84 84) u106 106),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z1845,(R Z5597 u127 127),Z1845,Z1845⟩,⟨(R u57 Z2947 57),Z7085,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4420 u127 127),Z7762,(R u12 Z452 12)⟩,⟨(R (R Z1336 u94 94) u122 122),Z5210,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u57 Z2086 57),(R (R Z5715 u102 102) u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3384,Z7202,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z713 7),(R Z4730 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5353 u106 106),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2401,Z6889,Z2401,Z2401⟩,⟨Z3609,Z7320,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3854,Z7523,(R u65 Z26 65)⟩,⟨(R Z968 u84 84),(R (R Z5030 u78 78) u109 109),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1726,Z5504,Z1726,Z1726⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7009,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u71 Z319 71),Z4240,Z7663,(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),(R Z5129 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1895,(R Z5628 u109 109),Z1895,Z1895⟩,⟨(R u57 Z3031 57),Z7107,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z535,(R Z4484 u109 109),Z7791,Z535⟩,⟨Z1372,Z5253,Z1372,Z1372⟩,⟨Z2200,(R (R Z5752 u102 102) u127 127),Z2200,Z2200⟩,⟨Z3454,Z7223,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4926 u78 78) u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5377 u106 106),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u112 Z2485 112),Z6909,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3651,Z7364,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4059 u78 78),Z7549,(R u1 Z42 1)⟩,⟨Z1046,(R Z5061 u84 84),Z1046,Z1046⟩,⟨Z1771,Z5530,Z1771,Z1771⟩,⟨Z2761,Z7046,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z336 7),Z4306,Z7709,(R u7 Z336 7)⟩,⟨(R u120 Z1217 120),(R (R Z5155 u84 84) u106 106),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u7 Z1986 7),(R Z5657 u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u116 Z3117 116),Z7141,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u12 (R u4 Z557 4) 12),(R Z4570 u106 106),Z7829,(R u12 (R u4 Z557 4) 12)⟩,⟨Z1391,Z5299,Z1391,Z1391⟩,⟨Z2232,(R (R Z5785 u106 106) u127 127),Z2232,Z2232⟩,⟨Z3519,Z7258,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z843 65),(R Z4950 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1581,Z5406,Z1581,Z1581⟩,⟨(R u121 Z2541 121),Z6931,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3708,Z7413,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z158 4) 12),(R Z4116 u78 78),Z7589,(R u12 (R u4 Z158 4) 12)⟩,⟨Z1077,(R Z5083 u84 84),Z1077,Z1077⟩,⟨Z1814,(R Z5564 u109 109),Z1814,Z1814⟩,⟨(R u120 Z2852 120),Z7068,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z387,Z4363,Z7740,Z387⟩,⟨(R u121 Z1277 121),(R (R Z5186 u84 84) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2022 71),(R Z5681 u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3326,Z7174,Z3326,Z3326⟩⟩,⟨⟨Z637,(R Z4644 u109 109),Z637,Z637⟩,⟨Z1407,Z5325,Z1407,Z1407⟩,⟨(R u12 Z2252 12),(R (R Z5834 u109 109) u127 127),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3564,Z7283,Z3564,Z3564⟩⟩,⟨⟨Z882,(R Z4979 u78 78),Z882,Z882⟩,⟨(R u64 Z1615 64),Z5434,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u116 Z2602 116),Z6951,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3754,Z7463,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3809,Z7503,(R u1 Z13 1)⟩,⟨Z922,(R (R Z5008 u78 78) u102 102),Z922,Z922⟩,⟨(R u65 Z1694 65),(R (R Z5472 u106 106) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2652,Z6988,Z2652,Z2652⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4182 u84 84),Z7619,(R (R Z295 u78 78) u102 102)⟩,⟨(R u7 Z1137 7),(R (R Z5114 u84 84) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u116 Z1850 116),(R (R Z5609 u106 106) u109 109),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u121 Z2957 121),Z7089,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R Z4439 u109 109),Z7770,(R (R Z487 u76 76) u78 78)⟩,⟨(R (R Z1340 u94 94) u122 122),Z5223,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u121 Z2123 121),(R Z5723 u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3390,Z7206,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4906 u78 78) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1464,Z5358,Z1464,Z1464⟩,⟨Z2417,Z6893,Z2417,Z2417⟩,⟨Z3613,Z7329,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,Z7531,(R u65 Z30 65)⟩,⟨(R u4 Z973 4),(R Z5043 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1741,(R Z5511 u106 106),Z1741,Z1741⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7022,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u71 Z324 71),Z4254,Z7675,(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),(R Z5134 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z1922 u102 102) u109 109),Z5639,(R (R Z1922 u102 102) u109 109),(R (R Z1922 u102 102) u109 109)⟩,⟨(R u121 Z3046 121),Z7122,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z543 u76 76),Z4506,Z7800,(R Z543 u76 76)⟩,⟨Z1376,(R (R Z5267 u102 102) u127 127),Z1376,Z1376⟩,⟨Z2212,(R Z5759 u106 106),Z2212,Z2212⟩,⟨Z3491,Z7232,Z3491,Z3491⟩⟩,⟨⟨(R u12 Z759 12),(R Z4933 u78 78),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1557,(R Z5382 u109 109),Z1557,Z1557⟩,⟨(R u112 (R u110 Z2493 110) 112),Z6914,(R u112 (R u110 Z2493 110) 112),(R u112 (R u110 Z2493 110) 112)⟩,⟨Z3665,Z7383,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4074 u78 78),Z7568,(R u65 Z67 65)⟩,⟨Z1053,(R Z5068 u84 84),Z1053,Z1053⟩,⟨(R Z1787 u3 3),(R Z5537 u102 102),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7054,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z4316,Z7717,(R u7 (R u4 Z340 4) 7)⟩,⟨(R u120 Z1228 120),(R Z5160 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u7 Z1993 7),(R Z5663 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u64 Z3221 64),Z7148,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u12 (R u4 Z563 4) 12),(R Z4584 u106 106),Z7839,(R u12 (R u4 Z563 4) 12)⟩,⟨Z1395,(R Z5306 u127 127),Z1395,Z1395⟩,⟨Z2236,(R (R Z5795 u109 109) u127 127),Z2236,Z2236⟩,⟨Z3525,Z7264,Z3525,Z3525⟩⟩,⟨⟨(R u65 Z851 65),(R Z4954 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1590,Z5413,Z1590,Z1590⟩,⟨(R u121 Z2548 121),Z6936,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3715,Z7438,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4126 u84 84),Z7593,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1097 u30 30),(R Z5088 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1818,Z5579,Z1818,Z1818⟩,⟨(R u120 Z2858 120),Z7072,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u65 Z415 65),Z4376,Z7744,(R u65 Z415 65)⟩,⟨Z1288,Z5193,Z1288,Z1288⟩,⟨(R Z2052 u48 48),Z5693,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3341,Z7182,Z3341,Z3341⟩⟩,⟨⟨(R Z651 u109 109),Z4687,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u12 Z1411 12),(R Z5339 u127 127),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u12 Z2262 12),Z5858,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3570,Z7296,Z3570,Z3570⟩⟩,⟨⟨Z887,(R (R Z4983 u78 78) u109 109),Z887,Z887⟩,⟨Z1637,(R Z5442 u127 127),Z1637,Z1637⟩,⟨Z2629,Z6958,Z2629,Z2629⟩,⟨Z3775,Z7470,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3823,Z7511,(R u1 Z17 1)⟩,⟨(R Z942 u3 3),(R (R (R Z5013 u78 78) u106 106) u109 109),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u65 Z1701 65),(R Z5480 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2658,Z6995,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4187 u84 84) u127 127),Z7637,(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),(R Z5118 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u116 Z1858 116),(R Z5615 u106 106),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7094,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4464,Z7776,(R (R Z491 u78 78) u106 106)⟩,⟨Z1349,(R Z5236 u102 102),Z1349,Z1349⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R (R Z5731 u102 102) u109 109) u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3428,Z7212,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4911 u78 78) u84 84) u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5363 u102 102) u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2426 u48 48),Z6897,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3633,Z7337,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,Z7535,(R u65 Z34 65)⟩,⟨Z981,(R Z5049 u78 78),Z981,Z981⟩,⟨(R Z1761 u102 102),Z5519,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2738,Z7038,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z328 71),(R Z4275 u106 106),Z7690,(R u71 Z328 71)⟩,⟨Z1193,(R (R Z5142 u84 84) u102 102),Z1193,Z1193⟩,⟨Z1931,Z5645,Z1931,Z1931⟩,⟨(R u121 Z3059 121),Z7129,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u12 (R u4 Z548 4) 12),(R Z4519 u102 102),Z7818,(R u12 (R u4 Z548 4) 12)⟩,⟨Z1381,(R Z5273 u106 106),Z1381,Z1381⟩,⟨Z2220,(R Z5774 u106 106),Z2220,Z2220⟩,⟨Z3501,Z7247,Z3501,Z3501⟩⟩,⟨⟨(R u112 Z804 112),(R Z4939 u78 78),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1564,(R Z5389 u127 127),Z1564,Z1564⟩,⟨Z2507,Z6921,Z2507,Z2507⟩,⟨Z3675,Z7398,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4083 u78 78) u106 106),Z7573,(R u65 Z71 65)⟩,⟨Z1064,(R Z5073 u84 84),Z1064,Z1064⟩,⟨(R Z1791 u3 3),(R (R Z5543 u106 106) u109 109),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2836,Z7059,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z344 7),(R Z4331 u106 106),Z7723,(R u7 Z344 7)⟩,⟨(R u57 Z1242 57),(R (R Z5168 u84 84) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2007 71),(R Z5668 u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7154,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z599,Z4602,Z599,Z599⟩,⟨Z1399,Z5314,Z1399,Z1399⟩,⟨Z2240,(R Z5810 u127 127),Z2240,Z2240⟩,⟨Z3533,Z7268,Z3533,Z3533⟩⟩,⟨⟨Z859,(R Z4961 u78 78),Z859,Z859⟩,⟨(R Z1602 u127 127),(R Z5421 u106 106),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2560,Z6940,Z2560,Z2560⟩,⟨Z3722,Z7446,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4132 u84 84),Z7599,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,(R (R Z5092 u84 84) u106 106),Z1103,Z1103⟩,⟨Z1823,(R Z5587 u102 102),Z1823,Z1823⟩,⟨(R u120 Z2914 120),Z7076,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u65 Z424 65),Z4388,Z7749,(R u65 Z424 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5199,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u112 Z2061 112),Z5700,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3357,Z7192,Z3357,Z3357⟩⟩,⟨⟨Z663,(R Z4692 u127 127),Z663,Z663⟩,⟨Z1421,Z5343,Z1421,Z1421⟩,⟨(R u112 Z2285 112),(R Z5865 u127 127),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3579,Z7300,Z3579,Z3579⟩⟩,⟨⟨Z907,(R Z4989 u78 78),Z907,Z907⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5446 u109 109),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2635 u52 52),Z6965,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3782,Z7476,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,Z7515,(R u65 Z21 65)⟩,⟨Z961,(R (R (R Z5020 u78 78) u106 106) u127 127),Z961,Z961⟩,⟨Z1712,Z5497,Z1712,Z1712⟩,⟨(R u116 Z2694 116),Z7000,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4208,Z7647,(R u7 Z315 7)⟩,⟨(R u71 Z1158 71),(R Z5125 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1879,Z5621,Z1879,Z1879⟩,⟨(R u57 Z3021 57),Z7101,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4472 u102 102),Z7782,(R u12 Z499 12)⟩,⟨Z1365,(R Z5248 u106 106),Z1365,Z1365⟩,⟨Z2189,(R Z5745 u102 102),Z2189,Z2189⟩,⟨Z3446,Z7219,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4919 u78 78) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1490,(R (R Z5372 u102 102) u127 127),Z1490,Z1490⟩,⟨(R (R Z2453 u109 109) u127 127),Z6903,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3644,Z7354,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3884,Z7543,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z992 u52 52),(R (R Z5056 u78 78) u127 127),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1765,Z5523,Z1765,Z1765⟩,⟨(R (R Z2744 u54 54) u61 61),Z7042,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4283 u109 109),Z7701,(R u71 Z332 71)⟩,⟨(R Z1206 u56 56),(R (R (R Z5149 u84 84) u106 106) u109 109),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5652 u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u64 Z3077 64),Z7133,(R u64 Z3077 64),(R u64 Z3077 64)⟩⟩,⟨⟨(R u12 Z552 12),(R Z4547 u102 102),Z7823,(R u12 Z552 12)⟩,⟨Z1387,(R Z5284 u127 127),Z1387,Z1387⟩,⟨Z2225,(R Z5779 u106 106),Z2225,Z2225⟩,⟨Z3509,Z7251,Z3509,Z3509⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4944 u78 78) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1577,(R Z5395 u109 109),Z1577,Z1577⟩,⟨(R u57 Z2521 57),Z6925,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3691,Z7405,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4092 u78 78) u109 109),Z7581,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1073,(R (R Z5078 u84 84) u106 106),Z1073,Z1073⟩,⟨Z1802,(R Z5551 u109 109),Z1802,Z1802⟩,⟨(R Z2848 u56 56),Z7063,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z368 71),Z4348,Z7734,(R u71 Z368 71)⟩,⟨(R u121 Z1270 121),(R Z5179 u84 84),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2016 71),Z5675,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3319,Z7162,Z3319,Z3319⟩⟩,⟨⟨Z615,(R Z4619 u127 127),Z615,Z615⟩,⟨Z1403,Z5318,Z1403,Z1403⟩,⟨Z2245,(R (R Z5827 u109 109) u127 127),Z2245,Z2245⟩,⟨Z3547,Z7278,Z3547,Z3547⟩⟩,⟨⟨Z875,(R Z4966 u78 78),Z875,Z875⟩,⟨Z1606,Z5429,Z1606,Z1606⟩,⟨(R (R Z2585 u54 54) u58 58),Z6947,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3738,Z7455,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4146 u84 84) u102 102),Z7605,Z247⟩,⟨(R Z1123 u94 94),(R Z5100 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u4 Z1831 4),Z5592,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 Z2940 57),Z7081,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4408,Z7755,(R u65 Z431 65)⟩,⟨Z1316,Z5204,Z1316,Z1316⟩,⟨(R u112 Z2074 112),(R Z5707 u127 127),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3375,Z7196,Z3375,Z3375⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4715,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5348,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6885,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3595,Z7308,Z3595,Z3595⟩⟩,⟨⟨(R Z911 u84 84),(R Z4993 u78 78),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5453 u127 127),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u116 Z2643 116),Z6972,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3787,Z7491,Z3787,Z3787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3805,Z7497,(R u1 Z6 1)⟩,⟨(R Z916 u84 84),(R Z5000 u78 78),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u1 Z1675 1),(R Z5467 u106 106),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2648 116),Z6984,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z270,(R Z4168 u84 84),Z7613,Z270⟩,⟨Z1129,(R (R Z5107 u84 84) u109 109),Z1129,Z1129⟩,⟨Z1846,(R Z5606 u102 102),Z1846,Z1846⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7086,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u12 Z453 12),Z4422,Z7763,(R u12 Z453 12)⟩,⟨(R (R Z1337 u94 94) u122 122),Z5216,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u57 Z2089 57),(R (R (R Z5716 u102 102) u106 106) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3385,Z7203,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z714 7),(R Z4732 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1447,Z5354,Z1447,Z1447⟩,⟨Z2412,Z6890,Z2412,Z2412⟩,⟨Z3610,Z7322,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3858,Z7525,(R u65 Z27 65)⟩,⟨Z969,(R (R Z5034 u78 78) u109 109),Z969,Z969⟩,⟨Z1729,(R Z5505 u127 127),Z1729,Z1729⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7012,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R u71 Z320 71),Z4247,Z7667,(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),(R (R Z5130 u84 84) u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1897,(R Z5630 u109 109),Z1897,Z1897⟩,⟨(R u57 Z3032 57),Z7110,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z538,Z4492,Z7795,Z538⟩,⟨Z1373,Z5256,Z1373,Z1373⟩,⟨Z2206,(R (R Z5753 u106 106) u109 109),Z2206,Z2206⟩,⟨Z3455,Z7226,Z3455,Z3455⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4927 u78 78) u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1499 u125 125),(R Z5378 u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u112 Z2487 112),Z6911,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3653,Z7366,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4060 u78 78),Z7552,(R u1 Z43 1)⟩,⟨Z1047,(R (R Z5063 u84 84) u106 106),Z1047,Z1047⟩,⟨Z1773,(R Z5531 u127 127),Z1773,Z1773⟩,⟨Z2764,Z7047,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z337 7),Z4307,Z7712,(R u7 Z337 7)⟩,⟨Z1222,(R (R (R Z5156 u84 84) u106 106) u127 127),Z1222,Z1222⟩,⟨(R u7 Z1987 7),(R Z5658 u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3120 u122 122) u128 128),Z7145,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u12 Z559 12),(R Z4576 u106 106),Z7833,(R u12 Z559 12)⟩,⟨Z1392,Z5301,Z1392,Z1392⟩,⟨Z2233,(R (R Z5788 u106 106) u127 127),Z2233,Z2233⟩,⟨Z3521,Z7259,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4951 u78 78) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1582,(R Z5407 u127 127),Z1582,Z1582⟩,⟨(R u121 Z2542 121),Z6932,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3710,Z7417,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z161 4) 12),(R (R Z4118 u78 78) u127 127),Z7590,(R u12 (R u4 Z161 4) 12)⟩,⟨Z1079,(R Z5084 u84 84),Z1079,Z1079⟩,⟨Z1815,(R (R Z5565 u109 109) u127 127),Z1815,Z1815⟩,⟨(R u120 Z2854 120),Z7069,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u1 Z389 1),Z4364,Z7741,(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),(R Z5188 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2023 71),(R Z5683 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3328,Z7176,Z3328,Z3328⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4647 u109 109) u127 127),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u12 Z1408 12),(R Z5326 u127 127),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2256,(R (R Z5837 u109 109) u127 127),Z2256,Z2256⟩,⟨Z3566,Z7293,Z3566,Z3566⟩⟩,⟨⟨Z883,(R (R Z4980 u78 78) u102 102),Z883,Z883⟩,⟨(R u64 Z1616 64),Z5437,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6953,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3756,Z7464,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3818,Z7504,(R u1 Z14 1)⟩,⟨Z926,(R (R Z5010 u78 78) u102 102),Z926,Z926⟩,⟨(R u65 Z1695 65),(R Z5473 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2655,Z6992,Z2655,Z2655⟩⟩,⟨⟨(R Z296 u102 102),(R Z4183 u84 84),Z7620,(R Z296 u102 102)⟩,⟨(R u7 Z1139 7),(R Z5115 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u116 Z1852 116),(R Z5611 u106 106),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u121 Z2961 121),Z7090,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R (R Z488 u76 76) u78 78) u106 106),Z4447,Z7771,(R (R (R Z488 u76 76) u78 78) u106 106)⟩,⟨Z1341,(R Z5225 u106 106),Z1341,Z1341⟩,⟨(R u121 Z2125 121),(R (R Z5724 u102 102) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3422,Z7207,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4908 u78 78) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5359,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2418,Z6894,Z2418,Z2418⟩,⟨Z3615,Z7332,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,Z7532,(R u65 Z31 65)⟩,⟨Z975,(R Z5045 u78 78),Z975,Z975⟩,⟨Z1754,Z5512,Z1754,Z1754⟩,⟨Z2719,Z7023,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z325 71),Z4256,Z7677,(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),(R Z5136 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z1923 u109 109),Z5641,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u121 Z3047 121),Z7123,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z544 u76 76),Z4508,Z7804,(R Z544 u76 76)⟩,⟨Z1377,(R Z5268 u106 106),Z1377,Z1377⟩,⟨Z2213,(R (R Z5760 u106 106) u127 127),Z2213,Z2213⟩,⟨Z3495,Z7234,Z3495,Z3495⟩⟩,⟨⟨Z761,(R Z4935 u78 78),Z761,Z761⟩,⟨Z1559,Z5385,Z1559,Z1559⟩,⟨(R u112 (R u110 Z2495 110) 112),Z6918,(R u112 (R u110 Z2495 110) 112),(R u112 (R u110 Z2495 110) 112)⟩,⟨Z3666,Z7384,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4076 u78 78),Z7569,(R u65 Z68 65)⟩,⟨Z1054,(R Z5069 u84 84),Z1054,Z1054⟩,⟨(R Z1788 u3 3),(R Z5540 u102 102),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7055,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z4322,Z7718,(R u7 (R u4 Z341 4) 7)⟩,⟨(R Z1229 u84 84),(R Z5163 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u7 Z1995 7),(R (R Z5664 u106 106) u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3231,Z7149,Z3231,Z3231⟩⟩,⟨⟨(R u12 (R u4 Z564 4) 12),(R (R Z4586 u106 106) u127 127),Z7841,(R u12 (R u4 Z564 4) 12)⟩,⟨Z1396,Z5308,Z1396,Z1396⟩,⟨Z2237,Z5805,Z2237,Z2237⟩,⟨Z3528,Z7265,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4955 u78 78) u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1591,(R Z5414 u127 127),Z1591,Z1591⟩,⟨(R u121 Z2550 121),Z6937,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3716,Z7440,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4128 u84 84),Z7594,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5089 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1819,(R Z5580 u127 127),Z1819,Z1819⟩,⟨(R Z2877 u127 127),Z7073,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4380 u102 102),Z7745,(R u65 Z418 65)⟩,⟨Z1290,Z5194,Z1290,Z1290⟩,⟨(R Z2053 u56 56),Z5694,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3351,Z7185,Z3351,Z3351⟩⟩,⟨⟨Z653,Z4688,Z653,Z653⟩,⟨Z1412,Z5340,Z1412,Z1412⟩,⟨(R u112 Z2273 112),(R Z5859 u127 127),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3572,Z7297,Z3572,Z3572⟩⟩,⟨⟨Z895,(R Z4985 u78 78),Z895,Z895⟩,⟨Z1638,(R Z5443 u102 102),Z1638,Z1638⟩,⟨Z2631,Z6959,Z2631,Z2631⟩,⟨Z3776,Z7473,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3824,Z7512,(R (R u1 Z18 1) u3 3)⟩,⟨(R Z943 u3 3),(R (R Z5015 u78 78) u106 106),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u65 Z1703 65),(R Z5482 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2659,Z6996,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4188 u84 84) u127 127),Z7639,(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),(R (R Z5119 u84 84) u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u116 Z1861 116),(R (R Z5616 u106 106) u127 127),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨Z3018,Z7096,Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u106 106),(R Z4466 u127 127),Z7777,(R (R (R Z492 u76 76) u78 78) u106 106)⟩,⟨Z1358,(R Z5237 u106 106),Z1358,Z1358⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5739 u102 102),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3430,Z7215,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4913 u78 78) u84 84) u109 109),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1473 u61 61),(R Z5368 u102 102),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2427,Z6898,Z2427,Z2427⟩,⟨Z3635,Z7342,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z35,Z3875,Z7539,Z35⟩,⟨(R u4 Z982 4),(R (R Z5050 u78 78) u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1762 u106 106),(R Z5520 u127 127),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7039,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4276 u106 106),Z7691,(R u71 Z329 71)⟩,⟨Z1194,(R (R Z5146 u84 84) u102 102),Z1194,Z1194⟩,⟨Z1937,(R Z5646 u127 127),Z1937,Z1937⟩,⟨(R u121 Z3060 121),Z7130,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u12 Z549 12),(R (R Z4524 u102 102) u109 109),Z7819,(R u12 Z549 12)⟩,⟨Z1384,(R Z5275 u106 106),Z1384,Z1384⟩,⟨Z2222,(R Z5775 u106 106),Z2222,Z2222⟩,⟨Z3503,Z7248,Z3503,Z3503⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R Z4940 u78 78),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1565,(R Z5391 u109 109),Z1565,Z1565⟩,⟨(R u57 Z2509 57),Z6922,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3677,Z7399,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4084 u78 78) u106 106),Z7574,(R Z87 u68 68)⟩,⟨Z1067,(R Z5075 u84 84),Z1067,Z1067⟩,⟨Z1793,(R Z5546 u106 106),Z1793,Z1793⟩,⟨Z2838,Z7060,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z362 71),(R Z4332 u106 106),Z7727,(R u71 Z362 71)⟩,⟨(R u57 Z1248 57),(R (R Z5170 u84 84) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2010 71),(R Z5670 u106 106),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7158,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z602,Z4608,Z602,Z602⟩,⟨(R u12 Z1400 12),Z5315,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2241,Z5812,Z2241,Z2241⟩,⟨Z3534,Z7272,Z3534,Z3534⟩⟩,⟨⟨Z864,(R Z4962 u78 78),Z864,Z864⟩,⟨(R Z1603 u127 127),Z5422,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6941,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3733,Z7447,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4136 u84 84),Z7601,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,(R (R Z5094 u84 84) u109 109),Z1105,Z1105⟩,⟨(R u4 Z1825 4),(R Z5588 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7077,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4392 u109 109),Z7750,(R u65 Z427 65)⟩,⟨(R Z1312 u58 58),(R Z5200 u109 109),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u120 Z2062 120),(R Z5701 u127 127),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3359,Z7193,Z3359,Z3359⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4702,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1424,(R Z5344 u109 109),Z1424,Z1424⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5868 u127 127),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3589,Z7301,Z3589,Z3589⟩⟩,⟨⟨Z908,(R (R Z4990 u78 78) u127 127),Z908,Z908⟩,⟨(R (R Z1655 u94 94) u128 128),Z5448,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2637 u52 52),Z6967,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3783,Z7478,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3835,Z7516,(R u65 Z22 65)⟩,⟨(R Z964 u84 84),(R (R Z5021 u78 78) u109 109),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1720,(R Z5498 u127 127),Z1720,Z1720⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7003,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4216 u106 106),Z7648,(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),(R (R Z5126 u84 84) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1888,Z5623,Z1888,Z1888⟩,⟨(R u57 Z3022 57),Z7102,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4474 u106 106),Z7783,(R u12 Z500 12)⟩,⟨Z1368,Z5249,Z1368,Z1368⟩,⟨Z2194,(R (R Z5746 u102 102) u127 127),Z2194,Z2194⟩,⟨Z3447,Z7220,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4920 u78 78) u84 84) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5373 u106 106),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u112 (R u110 Z2481 110) 112),Z6904,(R u112 (R u110 Z2481 110) 112),(R u112 (R u110 Z2481 110) 112)⟩,⟨Z3645,Z7356,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z3903 u84 84),Z7545,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1023,(R Z5058 u84 84),Z1023,Z1023⟩,⟨Z1766,(R Z5524 u109 109),Z1766,Z1766⟩,⟨(R Z2745 u61 61),Z7043,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4284 u109 109),Z7705,(R u71 Z333 71)⟩,⟨(R Z1207 u56 56),(R (R Z5151 u84 84) u106 106),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z1977,(R (R Z5653 u102 102) u106 106),Z1977,Z1977⟩,⟨(R (R Z3095 u52 52) u58 58),Z7134,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u12 Z553 12),(R Z4548 u102 102),Z7824,(R u12 Z553 12)⟩,⟨Z1388,(R Z5287 u109 109),Z1388,Z1388⟩,⟨Z2226,(R Z5781 u106 106),Z2226,Z2226⟩,⟨Z3512,Z7252,Z3512,Z3512⟩⟩,⟨⟨(R u1 Z823 1),(R Z4946 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1578,(R (R Z5396 u109 109) u127 127),Z1578,Z1578⟩,⟨(R u57 Z2522 57),Z6926,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3694,Z7407,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4100 u78 78),Z7582,(R u4 Z153 4)⟩,⟨Z1074,(R Z5079 u84 84),Z1074,Z1074⟩,⟨Z1805,Z5554,Z1805,Z1805⟩,⟨(R Z2849 u56 56),Z7064,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z369 71),Z4350,Z7735,(R u71 Z369 71)⟩,⟨(R u121 Z1271 121),(R Z5181 u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2018 71),Z5676,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3321,Z7163,Z3321,Z3321⟩⟩,⟨⟨Z620,(R Z4628 u109 109),Z620,Z620⟩,⟨(R u12 Z1404 12),Z5321,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u12 Z2246 12),(R Z5830 u109 109),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3548,Z7279,Z3548,Z3548⟩⟩,⟨⟨Z876,(R Z4967 u78 78),Z876,Z876⟩,⟨Z1611,Z5431,Z1611,Z1611⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6948,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3739,Z7457,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z261,(R (R Z4150 u84 84) u106 106),Z7607,Z261⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5101 u84 84) u127 127),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u4 Z1833 4),Z5593,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 Z2941 57),Z7082,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z436,Z4415,Z7756,Z436⟩,⟨Z1317,Z5206,Z1317,Z1317⟩,⟨(R u120 Z2075 120),(R (R Z5711 u102 102) u106 106),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3378,Z7197,Z3378,Z3378⟩⟩,⟨⟨Z705,Z4716,Z705,Z705⟩,⟨(R Z1442 u84 84),Z5350,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6886,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3596,Z7309,Z3596,Z3596⟩⟩,⟨⟨(R Z912 u84 84),(R (R Z4994 u78 78) u109 109),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1659,(R Z5458 u102 102),Z1659,Z1659⟩,⟨(R u116 Z2644 116),Z6974,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3789,Z7492,Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3806,Z7498,(R u1 Z7 1)⟩,⟨Z917,(R (R Z5001 u78 78) u127 127),Z917,Z917⟩,⟨(R u65 Z1689 65),(R Z5469 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2649 116),Z6986,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z285,(R Z4172 u84 84),Z7614,Z285⟩,⟨(R u7 Z1132 7),(R Z5111 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u116 Z1847 116),(R (R Z5607 u102 102) u127 127),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2955 121),Z7087,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4427 u102 102),Z7765,(R u12 Z456 12)⟩,⟨(R Z1338 u122 122),Z5220,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u57 Z2093 57),(R Z5719 u102 102),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3386,Z7204,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4904 u78 78) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1458,(R Z5355 u109 109),Z1458,Z1458⟩,⟨Z2413,Z6891,Z2413,Z2413⟩,⟨Z3611,Z7326,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3859,Z7526,(R u65 Z28 65)⟩,⟨Z971,(R (R (R Z5035 u78 78) u109 109) u127 127),Z971,Z971⟩,⟨Z1734,(R Z5508 u127 127),Z1734,Z1734⟩,⟨(R u116 Z2706 116),Z7016,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4248,Z7673,(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),(R Z5132 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z1919 u102 102) u109 109),(R (R Z5631 u109 109) u127 127),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u57 Z3033 57),Z7112,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z540 u76 76),Z4494,Z7798,(R Z540 u76 76)⟩,⟨Z1374,(R Z5257 u127 127),Z1374,Z1374⟩,⟨Z2207,(R Z5755 u106 106),Z2207,Z2207⟩,⟨Z3456,Z7227,Z3456,Z3456⟩⟩,⟨⟨Z754,(R Z4931 u78 78),Z754,Z754⟩,⟨Z1553,(R Z5380 u106 106),Z1553,Z1553⟩,⟨(R u112 Z2489 112),Z6912,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3661,Z7377,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4064 u78 78),Z7557,(R u1 Z45 1)⟩,⟨Z1049,(R Z5064 u84 84),Z1049,Z1049⟩,⟨Z1777,(R (R Z5532 u102 102) u106 106),Z1777,Z1777⟩,⟨(R (R Z2766 u118 118) u125 125),Z7048,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),Z4308,Z7713,(R u7 Z338 7)⟩,⟨(R u120 Z1223 120),(R (R Z5157 u84 84) u109 109),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u7 Z1990 7),(R Z5661 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u64 Z3219 64),Z7146,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u12 (R u4 Z560 4) 12),(R Z4582 u106 106),Z7834,(R u12 (R u4 Z560 4) 12)⟩,⟨Z1393,(R Z5302 u127 127),Z1393,Z1393⟩,⟨Z2234,(R Z5790 u109 109),Z2234,Z2234⟩,⟨Z3522,Z7261,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z847 65),(R Z4952 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1584,Z5410,Z1584,Z1584⟩,⟨(R u121 Z2544 121),Z6933,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3712,Z7419,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R (R Z4119 u78 78) u127 127),Z7591,(R u4 (R Z164 u3 3) 4)⟩,⟨Z1082,(R Z5086 u84 84),Z1082,Z1082⟩,⟨Z1816,Z5575,Z1816,Z1816⟩,⟨(R u120 Z2855 120),Z7070,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4366 u127 127),Z7742,(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),(R (R Z5189 u84 84) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2030,(R Z5685 u109 109),Z2030,Z2030⟩,⟨Z3333,Z7178,Z3333,Z3333⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4648 u109 109) u127 127),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1409,Z5336,Z1409,Z1409⟩,⟨(R u12 Z2257 12),Z5855,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3568,Z7294,Z3568,Z3568⟩⟩,⟨⟨Z884,(R (R Z4981 u78 78) u106 106),Z884,Z884⟩,⟨Z1623,Z5438,Z1623,Z1623⟩,⟨Z2613,Z6955,Z2613,Z2613⟩,⟨Z3757,Z7468,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3821,Z7506,(R u1 Z15 1)⟩,⟨(R Z938 u3 3),(R (R (R Z5011 u78 78) u102 102) u127 127),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u65 Z1698 65),Z5476,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2656,Z6993,Z2656,Z2656⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z4184 u84 84),Z7623,(R (R Z297 u78 78) u102 102)⟩,⟨(R u7 Z1141 7),(R (R Z5116 u84 84) u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1855,(R Z5612 u106 106),Z1855,Z1855⟩,⟨(R u121 Z2962 121),Z7091,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u106 106),Z4448,Z7772,(R (R (R Z489 u76 76) u78 78) u106 106)⟩,⟨Z1346,Z5233,Z1346,Z1346⟩,⟨(R (R Z2131 u106 106) u109 109),(R (R Z5726 u102 102) u109 109),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨Z3425,Z7209,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4909 u78 78) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5361,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2423 u48 48),Z6895,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3620,Z7333,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3863,Z7533,(R u65 Z32 65)⟩,⟨(R u4 Z976 4),(R (R Z5046 u78 78) u127 127),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R Z1759 u102 102) u106 106),Z5515,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2731,Z7024,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z326 71),Z4260,Z7688,(R u71 Z326 71)⟩,⟨Z1182,(R (R Z5137 u84 84) u127 127),Z1182,Z1182⟩,⟨Z1925,(R Z5642 u127 127),Z1925,Z1925⟩,⟨(R u121 Z3048 121),Z7124,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z545,(R Z4510 u127 127),Z7808,Z545⟩,⟨Z1378,(R (R Z5269 u106 106) u109 109),Z1378,Z1378⟩,⟨Z2217,(R (R Z5766 u106 106) u109 109),Z2217,Z2217⟩,⟨Z3498,Z7242,Z3498,Z3498⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z4936 u78 78) u127 127),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1560,Z5386,Z1560,Z1560⟩,⟨(R u112 Z2498 112),Z6919,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3670,Z7385,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4079 u78 78) u102 102),Z7570,(R u65 Z69 65)⟩,⟨Z1056,(R Z5071 u84 84),Z1056,Z1056⟩,⟨(R Z1789 u3 3),(R (R Z5541 u102 102) u127 127),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R Z2771 u125 125),Z7056,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4328 u102 102),Z7719,(R u7 Z342 7)⟩,⟨Z1235,(R (R Z5164 u84 84) u127 127),Z1235,Z1235⟩,⟨(R u7 Z1996 7),(R Z5666 u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3237 u61 61),Z7152,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u12 Z565 12),(R (R Z4587 u106 106) u127 127),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R u12 Z1397 12),(R Z5309 u127 127),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2238,(R Z5806 u127 127),Z2238,Z2238⟩,⟨Z3530,Z7266,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4956 u78 78) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1600,(R Z5417 u127 127),Z1600,Z1600⟩,⟨(R u121 Z2551 121),Z6938,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3718,Z7444,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4130 u84 84),Z7596,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5090 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1820,Z5582,Z1820,Z1820⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7074,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4383 u106 106),Z7747,(R u65 Z421 65)⟩,⟨Z1302,Z5196,Z1302,Z1302⟩,⟨(R (R Z2054 u48 48) u56 56),Z5696,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨Z3352,Z7189,Z3352,Z3352⟩⟩,⟨⟨Z654,(R Z4690 u127 127),Z654,Z654⟩,⟨(R u12 Z1413 12),(R Z5341 u102 102),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u112 Z2274 112),(R Z5862 u127 127),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3574,Z7298,Z3574,Z3574⟩⟩,⟨⟨Z897,(R Z4986 u78 78),Z897,Z897⟩,⟨Z1640,(R Z5444 u106 106),Z1640,Z1640⟩,⟨Z2632,Z6961,Z2632,Z2632⟩,⟨Z3778,Z7474,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3825,Z7513,(R u65 Z19 65)⟩,⟨Z956,(R (R Z5016 u78 78) u106 106),Z956,Z956⟩,⟨(R u65 Z1704 65),(R Z5486 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2665,Z6997,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z309 7),Z4196,Z7643,(R u7 Z309 7)⟩,⟨(R u7 Z1148 7),(R Z5121 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1866 u68 68),Z5619,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u57 Z3019 57),Z7097,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z493,(R Z4467 u127 127),Z7778,Z493⟩,⟨Z1363,Z5245,Z1363,Z1363⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5741 u102 102),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3443,Z7216,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4915 u78 78) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1484,(R Z5369 u102 102),Z1484,Z1484⟩,⟨(R u112 Z2432 112),Z6900,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3641,Z7347,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3880,Z7541,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z984 4),(R Z5052 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5521 u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7040,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z330 71),Z4278,Z7693,(R u71 Z330 71)⟩,⟨Z1203,(R (R (R Z5147 u84 84) u102 102) u127 127),Z1203,Z1203⟩,⟨(R (R Z1945 u46 46) u54 54),Z5648,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z3069 u127 127),Z7131,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u12 Z550 12),(R Z4540 u102 102),Z7820,(R u12 Z550 12)⟩,⟨Z1385,(R (R Z5276 u106 106) u127 127),Z1385,Z1385⟩,⟨Z2223,(R Z5777 u106 106),Z2223,Z2223⟩,⟨Z3505,Z7249,Z3505,Z3505⟩⟩,⟨⟨Z811,(R (R Z4941 u78 78) u102 102),Z811,Z811⟩,⟨Z1566,(R Z5392 u109 109),Z1566,Z1566⟩,⟨(R u57 Z2512 57),Z6923,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3689,Z7400,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4088 u78 78),Z7577,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1070,(R Z5076 u84 84),Z1070,Z1070⟩,⟨Z1796,(R Z5549 u106 106),Z1796,Z1796⟩,⟨Z2842,Z7061,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z363 71),Z4334,Z7729,(R u71 Z363 71)⟩,⟨(R u121 Z1265 121),(R (R (R Z5171 u84 84) u109 109) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2012 71),(R (R Z5671 u106 106) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3317,Z7159,Z3317,Z3317⟩⟩,⟨⟨Z605,Z4614,Z605,Z605⟩,⟨Z1401,(R Z5316 u102 102),Z1401,Z1401⟩,⟨Z2242,(R Z5816 u127 127),Z2242,Z2242⟩,⟨Z3545,Z7273,Z3545,Z3545⟩⟩,⟨⟨Z868,(R Z4964 u78 78),Z868,Z868⟩,⟨(R Z1604 u127 127),Z5425,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6942,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3735,Z7448,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4142 u84 84),Z7602,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,(R Z5096 u84 84),Z1108,Z1108⟩,⟨(R u4 Z1827 4),Z5589,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z7078,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4400,Z7753,(R u65 Z428 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5202,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u120 (R u112 Z2064 112) 120),Z5703,(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨Z3372,Z7194,Z3372,Z3372⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4704,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1427,Z5346,Z1427,Z1427⟩,⟨Z2308,(R Z5871 u127 127),Z2308,Z2308⟩,⟨Z3591,Z7302,Z3591,Z3591⟩⟩,⟨⟨Z909,(R (R Z4991 u78 78) u102 102),Z909,Z909⟩,⟨(R (R Z1656 u94 94) u128 128),Z5449,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u116 Z2640 116),Z6968,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3784,Z7489,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3837,Z7518,(R u65 Z23 65)⟩,⟨(R Z966 u84 84),(R Z5024 u78 78),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1723,Z5501,Z1723,Z1723⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7004,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z4220,Z7654,(R u7 (R Z317 u3 3) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5127 u84 84) u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1893,(R Z5624 u127 127),Z1893,Z1893⟩,⟨(R u57 Z3029 57),Z7103,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u12 Z503 12),Z4478,Z7784,(R u12 Z503 12)⟩,⟨Z1369,(R Z5250 u109 109),Z1369,Z1369⟩,⟨Z2196,(R Z5748 u102 102),Z2196,Z2196⟩,⟨Z3449,Z7221,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z746 71),(R Z4921 u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5374 u106 106) u109 109),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u112 (R u110 Z2482 110) 112),Z6905,(R u112 (R u110 Z2482 110) 112),(R u112 (R u110 Z2482 110) 112)⟩,⟨Z3647,Z7358,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4052 u78 78) u84 84),Z7547,(R u1 Z40 1)⟩,⟨Z1032,(R Z5059 u84 84),Z1032,Z1032⟩,⟨Z1768,Z5526,Z1768,Z1768⟩,⟨Z2757,Z7044,Z2757,Z2757⟩⟩,⟨⟨Z334,Z4292,Z7707,Z334⟩,⟨Z1210,(R (R Z5152 u84 84) u106 106),Z1210,Z1210⟩,⟨(R u7 Z1981 7),(R Z5654 u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u116 Z3105 116),Z7136,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u12 (R u4 Z554 4) 12),(R (R Z4552 u102 102) u127 127),Z7826,(R u12 (R u4 Z554 4) 12)⟩,⟨Z1389,(R Z5290 u109 109),Z1389,Z1389⟩,⟨Z2228,(R (R Z5782 u106 106) u127 127),Z2228,Z2228⟩,⟨Z3515,Z7253,Z3515,Z3515⟩⟩,⟨⟨(R u1 Z827 1),(R Z4947 u78 78),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1579,Z5403,Z1579,Z1579⟩,⟨(R u121 Z2535 121),Z6927,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3696,Z7411,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z155 4) 12),(R Z4108 u78 78),Z7584,(R u12 (R u4 Z155 4) 12)⟩,⟨Z1075,(R (R Z5080 u84 84) u109 109),Z1075,Z1075⟩,⟨Z1808,Z5557,Z1808,Z1808⟩,⟨(R Z2850 u56 56),Z7065,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z370 71),Z4356,Z7736,(R u71 Z370 71)⟩,⟨(R u121 Z1274 121),(R (R Z5182 u84 84) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2019 71),Z5678,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3322,Z7167,Z3322,Z3322⟩⟩,⟨⟨Z623,(R Z4636 u109 109),Z623,Z623⟩,⟨Z1405,Z5322,Z1405,Z1405⟩,⟨Z2250,(R (R Z5831 u109 109) u127 127),Z2250,Z2250⟩,⟨Z3550,Z7280,Z3550,Z3550⟩⟩,⟨⟨Z877,(R Z4977 u78 78),Z877,Z877⟩,⟨Z1612,(R Z5432 u102 102),Z1612,Z1612⟩,⟨(R u116 Z2589 116),Z6949,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3741,Z7458,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z267,(R Z4154 u84 84),Z7608,Z267⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5102 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u4 Z1836 4),Z5594,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 Z2945 57),Z7083,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z440,Z4416,Z7758,Z440⟩,⟨Z1322,(R Z5207 u127 127),Z1322,Z1322⟩,⟨(R u120 (R u112 Z2076 112) 120),(R (R Z5712 u102 102) u106 106),(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨Z3380,Z7198,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z707 7),(R Z4719 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5351 u127 127),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6887,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3606,Z7311,Z3606,Z3606⟩⟩,⟨⟨(R Z913 u84 84),(R Z4996 u78 78),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u1 Z1663 1),(R Z5462 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2645 116),Z6976,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3792,Z7493,Z3792,Z3792⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42610 ok42610)
