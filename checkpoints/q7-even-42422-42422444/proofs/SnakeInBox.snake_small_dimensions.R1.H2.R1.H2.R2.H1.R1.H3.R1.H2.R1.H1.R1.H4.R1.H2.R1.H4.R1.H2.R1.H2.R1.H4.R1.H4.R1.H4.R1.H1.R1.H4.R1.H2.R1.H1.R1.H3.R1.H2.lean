import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s13634 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 882786896731209748) (lf 155653) (lf 155653)) (lf 5033730115) (lf 3277079) (lf 94562832351276)) (node (node (lf 113260302041222) (lf 765699903489130528) (lf 113260302041222) (lf 113260302041222)) (lf 114912724082829) (lf 3342687) (lf 8265123232001670463546)) (node (lf 102814874558611) (lf 990909030104334484) (lf 102258876825611) (lf 119854284439642)) (node (lf 124256760709283) (lf 6913024067) (lf 102258876825624) (lf 6308954120))) (node (node (node (lf 873787397950718084) (lf 891795194289356822) (lf 873787397950718084) (lf 873787397950718084)) (lf 55531042054213) (lf 3244331) (lf 8043744281021662281772)) (node (node (lf 10134659219) (lf 108856349163556) (lf 10134659219) (lf 10134659219)) (lf 6375989323) (lf 3424627) (lf 981901273039798336)) (node (lf 88521223397525) (lf 53332287348761) (lf 9060614216) (lf 675621309442588680)) (node (lf 1417261) (lf 15772442827) (lf 7516782616) (lf 6272568601973985820684))) (node (node (node (lf 581639) (lf 82469681037334) (lf 581639) (lf 581639)) (lf 963883583311200390) (lf 3359035) (lf 116554944118836)) (node (node (lf 117108525670533) (lf 93464394334250) (lf 117108525670533) (lf 117108525670533)) (lf 123159329751244) (lf 9060286488) (lf 119854284357696)) (node (lf 1302559) (lf 15101305051) (lf 1053962166686400523) (lf 891795194289242120)) (node (lf 62126769446929) (lf 15168323762) (lf 7517011992) (lf 891789696731234316))) (node (node (node (lf 112710479126669) (lf 909811792090628122) (lf 112710479126669) (lf 112710479126669)) (lf 129207314784459) (lf 3342673) (lf 7516782646)) (node (node (lf 18143619768341) (lf 107758448476228) (lf 18143619768341) (lf 18143619768341)) (lf 14698602707) (lf 963864887317676076) (lf 7517028424)) (node (lf 53330676293657) (lf 1843297) (lf 85769423388696) (lf 108856349081608)) (node (lf 1396180759362289686) (lf 3227913) (lf 85768618377244) (lf 675621313871790100)))) (node (node (node (node (lf 286739) (lf 936830092259754004) (lf 286739) (lf 286739)) (lf 13624713411) (lf 3162395) (lf 981879282807078956)) (node (node (lf 3288473613) (lf 87967238848544) (lf 3288473613) (lf 3288473613)) (lf 114912724033677) (lf 3457381) (lf 117653516124224)) (node (lf 981871590655615122) (lf 52232775720983) (lf 116557292929088) (lf 123152819322976)) (node (lf 90067113590792198824411146) (lf 195719848542276) (lf 116553870213144) (lf 666609713080860684))) (node (node (node (lf 2483101701) (lf 765694403246637078) (lf 2483101701) (lf 2483101701)) (lf 116561924366530) (lf 3457325) (lf 1008900882047959084)) (node (node (lf 10403111059) (lf 936857579513495588) (lf 10403111059) (lf 10403111059)) (lf 1712335) (lf 3449251) (lf 1053958868151468096)) (node (lf 121506572230797) (lf 48933972287513) (lf 112157702848523) (lf 81366410756104)) (node (lf 26941055082509) (lf 15906726093) (lf 112157702848536) (lf 6272586616372495335436))) (node (node (node (lf 9739988966106397196292) (lf 7305631313796454940698) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 48933703852103) (lf 3522875) (lf 123152819290164)) (node (node (lf 116558232961156) (lf 936842186887659562) (lf 116558232961156) (lf 116558232961156)) (lf 123159329751184) (lf 123151744958475) (lf 123152819290176)) (node (lf 6375596059) (lf 15101305045) (lf 123152819290123) (lf 720660604922314760)) (node (lf 3691421747) (lf 1941725) (lf 774704902110019612) (lf 891789696731316236))) (node (node (node (lf 918820095555379332) (lf 891797394520850458) (lf 918820095555379332) (lf 918820095555379332)) (lf 1053962173398221003) (lf 3490133) (lf 119854284357686)) (node (node (lf 48930482233367) (lf 108857960104006) (lf 48930482233367) (lf 48930482233367)) (lf 8043744303020015894674) (lf 94567060602924) (lf 963886876006727764)) (node (lf 123705863938193) (lf 53332689952801) (lf 94562832187416) (lf 108856349163528)) (node (lf 12685107371) (lf 3178765) (lf 954848889621086236) (lf 693635712381304852)))) (node (node (node (node (lf 1335429) (lf 693636811892932630) (lf 1335429) (lf 1335429)) (lf 14161600707) (lf 3522845) (lf 94565516705836)) (node (node (lf 5436219409) (lf 7453376406470775062560) (lf 5436219409) (lf 5436219409)) (lf 8117504253868195217548) (lf 3359083) (lf 6845694016)) (node (lf 18143888236565) (lf 14430126278) (lf 123151745286155) (lf 693631310173929480)) (node (lf 129204227498147) (lf 1612353544697692230) (lf 6711410712) (lf 7231790286609372577804))) (node (node (node (lf 4630618117) (lf 7305793441184017317910) (lf 4630618117) (lf 4630618117)) (lf 116561924366468) (lf 3309873) (lf 4832362548)) (node (node (lf 14161240211) (lf 6308954148) (lf 14161240211) (lf 14161240211)) (lf 1712209) (lf 3383707) (lf 117654455763008)) (node (lf 103914654638221) (lf 52232909840411) (lf 1053958868151468043) (lf 936830091722391560)) (node (lf 130303739125901) (lf 1925327) (lf 1008923970718318616) (lf 7674539165976971395084))) (node (node (node (lf 221195) (lf 891797393312612378) (lf 221195) (lf 221195)) (lf 44535120437257) (lf 3162439) (lf 102262098051126)) (node (node (lf 47832447000599) (lf 108857557303344) (lf 47832447000599) (lf 47832447000599)) (lf 6107603027) (lf 85766202163211) (lf 112157702848584)) (node (lf 10671579287) (lf 14832803997) (lf 128650377510923) (lf 891800691847462920)) (node (lf 12550824083) (lf 925793) (lf 85766202359836) (lf 7453376395475658784780))) (node (node (node (lf 139275) (lf 882793492458536992) (lf 139275) (lf 139275)) (lf 44535388921869) (lf 3359067) (lf 128650377510966)) (node (lf 48929945329673) (lf 1531270608053633044) (lf 117656804573236) (lf 116555749556308)) (node (lf 1008894837821505680) (lf 15101296848) (lf 94564711235608) (lf 107758045659144)) (node (lf 12550758555) (lf 3162383) (lf 1008892085283848220) (lf 720657310145576980)))) (node (node (node (node (lf 1597575) (lf 7305631311597431685142) (lf 1597575) (lf 1597575)) (lf 1613893) (lf 3227943) (lf 94565516771372)) (node (node (lf 114359947894924) (lf 108856349081636) (lf 114359947894924) (lf 114359947894924)) (lf 5436465227) (lf 3539307) (lf 963882476215304256)) (node (lf 10477894764999764770828) (lf 53332287348821) (lf 116557292929096) (lf 76969035268104)) (node (lf 128654404575394) (lf 1630361895557480490) (lf 116553870278680) (lf 666609716570521612))) (node (node (node (lf 1105927) (lf 891795195497594902) (lf 1105927) (lf 1105927)) (lf 98530627489893313900199942) (lf 3473717) (lf 123151745286196)) (node (node (lf 46732801155093) (lf 108857557303334) (lf 46732801155093) (lf 46732801155093)) (lf 62128917192777) (lf 123154362793995) (lf 1008926169741606976)) (node (lf 8117414157133615939732) (lf 120960977617098) (lf 1008923973335646294) (lf 720658405899026440)) (node (lf 3288719403) (lf 679987) (lf 119854284357656) (lf 7674566187574735667212))) (node (node (node (lf 80999653353768227677749252) (lf 7453250302382673575962) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 58829979623499) (lf 3457357) (lf 119852807749686)) (node (node (lf 86871553228934) (lf 7674737355146901635140) (lf 86871553228934) (lf 86871553228934)) (lf 14430150867) (lf 94562295316491) (lf 1008926169741606984)) (node (lf 35736342749213) (lf 12913153249393756520526) (lf 963856087935844376) (lf 3221520392)) (node (lf 1387137825643986964) (lf 3195139) (lf 954848888547180572) (lf 936825694213242892))) (node (node (node (lf 1695889) (lf 87967238750240) (lf 1695889) (lf 1695889)) (lf 1495237412451287052) (lf 3539291) (lf 102262098100282)) (node (lf 50031738724379) (lf 121510330671253) (lf 9060286518) (lf 1008923971792142422)) (node (lf 2885984291) (lf 123709823778976) (lf 6711312408) (lf 108857959956488)) (node (lf 12684992669) (lf 3326223) (lf 94562295398444) (lf 891794094777827348))))) (node (node (node (node (node (lf 286725) (lf 7674737328758622568468) (lf 286725) (lf 286725)) (lf 5033746499) (lf 3293463) (lf 918828887084367916)) (node (node (lf 1187857) (lf 765699903891783712) (lf 1187857) (lf 1187857)) (lf 112713566560397) (lf 3514795) (lf 1008908578629353530)) (node (lf 120409073885339) (lf 120960574849172) (lf 102262098051083) (lf 119854284456026)) (node (lf 55528894341157) (lf 7181459523) (lf 1008908577555300376) (lf 5534689831825006821388))) (node (node (node (lf 1089541) (lf 82469277958166) (lf 1089541) (lf 1089541)) (lf 55531042086981) (lf 3309867) (lf 8265105209906579554348)) (node (node (lf 10403094675) (lf 5905973284) (lf 10403094675) (lf 10403094675)) (lf 6375989319) (lf 3473779) (lf 1008922871206674496)) (node (lf 88521223397517) (lf 48934106505241) (lf 954875276826345483) (lf 693635708220506120)) (node (lf 26941055131685) (lf 15772442795) (lf 954875276826345496) (lf 675616913140924428))) (node (node (node (lf 1237127) (lf 720660605190799386) (lf 1237127) (lf 1237127)) (lf 44535120453701) (lf 3440955) (lf 116555749425204)) (node (node (lf 85771907383428) (lf 7674737340853250474026) (lf 85771907383428) (lf 85771907383428)) (lf 1008921229322190992) (lf 116557292929048) (lf 123152013983808)) (node (lf 2214846487) (lf 14832853205) (lf 119854284357643) (lf 936831191234035720)) (node (lf 11215908654132681342992) (lf 7986798679) (lf 7517028376) (lf 7305676342096147333132))) (node (node (node (lf 95118293049477) (lf 7305793443383040573466) (lf 95118293049477) (lf 95118293049477)) (lf 129207314768067) (lf 3375445) (lf 112157702848566)) (node (node (lf 13745439023113) (lf 909835982286176326) (lf 13745439023113) (lf 13745439023113)) (lf 14430134467) (lf 1008900880973791243) (lf 128650377510984)) (node (lf 87046200935750735069642768) (lf 53332690018385) (lf 94561490010136) (lf 5905891336)) (node (lf 1531963) (lf 3260681) (lf 85768752594972) (lf 7231817312605183361044)))) (node (node (node (node (lf 77978150488493595035746308) (lf 81370169409556) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 14161584323) (lf 3440925) (lf 1008900880973955116)) (node (node (lf 2214731785) (lf 7305793446681575456800) (lf 2214731785) (lf 2214731785)) (lf 130306155323533) (lf 3506533) (lf 119852807815232)) (node (lf 981886983952629915) (lf 48934106488855) (lf 116553870213131) (lf 1053965465624068192)) (node (lf 90068884478223274941366282) (lf 195719848542244) (lf 117653516058648) (lf 666609713215078412))) (node (node (node (lf 4630585349) (lf 891795194289455126) (lf 4630585349) (lf 4630585349)) (lf 954875284410613892) (lf 3506477) (lf 94565517017132)) (node (node (lf 12013723795) (lf 108857557303332) (lf 12013723795) (lf 12013723795)) (lf 13893198023) (lf 3187075) (lf 116555749425216)) (node (lf 88521223348365) (lf 53332287234073) (lf 963886877550231636) (lf 81367081844744)) (node (lf 1351106279510458380) (lf 15906726061) (lf 1008922871206674456) (lf 7231817308207136849932))) (node (node (node (lf 9740205138888510980100) (lf 7453205266386399789082) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 44535120453641) (lf 3350935) (lf 128650377510964)) (node (node (lf 954848892909928580) (lf 891820483057057840) (lf 954848892909928580) (lf 954848892909928580)) (lf 123159329734800) (lf 9060532248) (lf 6845923392)) (node (lf 6375596055) (lf 15101305037) (lf 128649974808587) (lf 84668301131784)) (node (lf 3959857203) (lf 1941693) (lf 7822194192156302082076) (lf 76971719917580))) (node (node (node (lf 918828891648401540) (lf 909811793030365210) (lf 918828891648401540) (lf 918828891648401540)) (lf 1053962173398212802) (lf 3539285) (lf 123152148201526)) (node (node (lf 48929945346057) (lf 936859779073704010) (lf 48929945346057) (lf 48929945346057)) (lf 1744981) (lf 94565516541963) (lf 8265123246295321624660)) (node (lf 88521290514576) (lf 6510338081) (lf 954857684640038936) (lf 5905973256)) (node (lf 12685107355) (lf 3195149) (lf 8265105201110486532124) (lf 7231844334202947633172)))) (node (node (node (node (lf 1597573) (lf 720658406167543830) (lf 1597573) (lf 1597573)) (lf 15235342531) (lf 3244321) (lf 954857684640268332)) (node (node (lf 10805715085) (lf 7674737335355692335136) (lf 10805715085) (lf 10805715085)) (lf 8707854109071898132620) (lf 3441003) (lf 128649974579264)) (node (lf 18143888236557) (lf 14430126230) (lf 6711410699) (lf 720652908340805640)) (node (lf 129205167038635) (lf 1925227) (lf 6845628440) (lf 7305577262904345001996))) (node (node (node (lf 10000375941) (lf 882787996242837526) (lf 10000375941) (lf 10000375941)) (lf 1630279) (lf 3375413) (lf 116553870213172)) (node (node (lf 1220629) (lf 891820483057057830) (lf 1220629) (lf 1220629)) (lf 53331750395977) (lf 9059893259) (lf 117654589980736)) (node (lf 121506840682637) (lf 1558297154224275482) (lf 116557293158484) (lf 81369766199304)) (node (lf 129754989961386) (lf 1917134) (lf 1053959967663112216) (lf 693631314334793740))) (node (node (node (lf 352267) (lf 891797393312628762) (lf 352267) (lf 352267)) (lf 48933166948361) (lf 3227975) (lf 4832362550)) (node (node (lf 47832447049751) (lf 108857959956528) (lf 47832447049751) (lf 47832447049751)) (lf 5704933443) (lf 1053928081825431563) (lf 116555749425224)) (node (lf 1302683) (lf 14832738461) (lf 774704900767711256) (lf 936836688792256520)) (node (lf 102266595197074) (lf 925761) (lf 85768618278940) (lf 7674737324360576057356))) (node (node (node (lf 81605370723245044590002182) (lf 891800691847495712) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 42336231399437) (lf 3440987) (lf 102259413745722)) (node (lf 48930482233353) (lf 1531272257522401300) (lf 7516618763) (lf 116555749572692)) (node (lf 123156108132496) (lf 15101296800) (lf 94564845453336) (lf 107758448312328)) (node (lf 846779546229620890) (lf 3211535) (lf 1008892085954936860) (lf 81369766330388)))) (node (node (node (node (lf 1335443) (lf 720658409657204758) (lf 1335443) (lf 1335443)) (lf 46734143692867) (lf 3309863) (lf 8265060173910305767468)) (node (node (lf 1204243) (lf 891806189405683748) (lf 1204243) (lf 1204243)) (lf 5436465223) (lf 3285391) (lf 1008918473160097856)) (node (lf 1279039888305635348) (lf 48934106603593) (lf 117656804573256) (lf 882782497342062600)) (node (lf 128655344107691) (lf 15906726091) (lf 123151745351704) (lf 666609716973174796))) (node (node (node (lf 73735) (lf 891795195900248086) (lf 73735) (lf 73735)) (lf 113263053914246) (lf 3506485) (lf 128649974513716)) (node (node (lf 46732801187861) (lf 114355115524134) (lf 46732801187861) (lf 46732801187861)) (lf 101553310987325458780586000) (lf 94567060045848) (lf 119853479051328)) (node (lf 8117414157133615939724) (lf 120960977617050) (lf 117656804786262) (lf 82465788182536)) (node (lf 3288719399) (lf 1666396739890462770) (lf 123152013983768) (lf 720652912099065868))) (node (node (node (lf 81000833945388945089052676) (lf 7674611231267590848538) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 58829174300739) (lf 3490125) (lf 123151745286198)) (node (node (lf 963857191810515078) (lf 891820484265033796) (lf 963857191810515078) (lf 963857191810515078)) (lf 14698586323) (lf 94567060275244) (lf 119854284357704)) (node (lf 35736342732825) (lf 12913153249393756454942) (lf 1008892084880637976) (lf 107756703219720)) (node (lf 169328347742228) (lf 3318163) (lf 963856087936139292) (lf 76972122898444))) (node (node (node (lf 1302663) (lf 891800691847512096) (lf 1302663) (lf 1302663)) (lf 114912724082885) (lf 3162463) (lf 1008908577555415098)) (node (lf 85231410240267290920763402) (lf 120960574963908) (lf 123151745204235) (lf 117655261200470)) (node (lf 2886000675) (lf 1859683) (lf 7516618776) (lf 111056580591624)) (node (lf 1532063) (lf 3195157) (lf 981879282806997036) (lf 81369766428692))))) (node (node (node (node (node (lf 548869) (lf 891794095985967124) (lf 548869) (lf 548869)) (lf 97322144410151951708749891) (lf 3326231) (lf 954857684640202796)) (node (node (lf 1140957193) (lf 891800691847594016) (lf 1140957193) (lf 1140957193)) (lf 121510062301381) (lf 3375461) (lf 112155286896704)) (node (lf 120409073868947) (lf 1761367) (lf 9060286528) (lf 1053962167089184858)) (node (lf 10846928735012479320070) (lf 15772442787) (lf 102262098051096) (lf 5682263784414951669772))) (node (node (node (lf 872488965) (lf 891795194289373206) (lf 872488965) (lf 872488965)) (lf 117111747289283) (lf 3375405) (lf 963864885774172204)) (node (node (lf 12013707411) (lf 891820483057057828) (lf 12013707411) (lf 12013707411)) (lf 14027448523) (lf 3506547) (lf 116554944118848)) (node (lf 103914654638235) (lf 53332287332425) (lf 981896874993221643) (lf 720657306387382280)) (node (lf 26941055131661) (lf 15772246187) (lf 1008918473160097816) (lf 7305586270103599759372))) (node (node (node (lf 1630343) (lf 6272613645666841002010) (lf 1630343) (lf 1630343)) (lf 48933166964805) (lf 3473723) (lf 117655261069364)) (node (node (lf 954848892909928580) (lf 891806190613872682) (lf 954848892909928580) (lf 954848892909928580)) (lf 114912791199888) (lf 117656804573208) (lf 123152148201536)) (node (lf 6375612447) (lf 14832853197) (lf 123152013983755) (lf 82469277843464)) (node (lf 11216124826914795126800) (lf 7986798647) (lf 774704901304713244) (lf 7453250294686092181516))) (node (node (node (lf 112711552966797) (lf 7453376403172240179226) (lf 112711552966797) (lf 112711552966797)) (lf 981897982156300482) (lf 3424597) (lf 1008922871206674486)) (node (node (lf 48929945346069) (lf 936857580050448454) (lf 48929945346069) (lf 48929945346069)) (lf 14698569923) (lf 94567060504620) (lf 954875278705459276)) (node (lf 87046201075363972785569808) (lf 53332690018337) (lf 94561624227864) (lf 93461709930504)) (node (lf 172627285393434) (lf 3293449) (lf 85769423683612) (lf 7305604288900155785236)))) (node (node (node (node (lf 1106053) (lf 7305604289999667413014) (lf 1106053) (lf 1106053)) (lf 15235326147) (lf 3473693) (lf 94564845617196)) (node (node (lf 3288473609) (lf 7674728328156437577760) (lf 3288473609) (lf 3288473609)) (lf 130305886822541) (lf 3539301) (lf 123151745351744)) (node (lf 981886983952621714) (lf 52232641372183) (lf 117656804573248) (lf 666609712007053320)) (node (lf 90068884532267569981440010) (lf 1603336999258325028) (lf 119852807749656) (lf 6272559594774731063308))) (node (node (node (lf 1409392645) (lf 82469278056470) (lf 1409392645) (lf 1409392645)) (lf 112163408068740) (lf 3522861) (lf 1053936878321745964)) (node (node (lf 14161207443) (lf 111056983244836) (lf 14161207443) (lf 14161207443)) (lf 1695947) (lf 3219847) (lf 981902372551442496)) (node (lf 103914654638229) (lf 12691792317210438467608) (lf 1008922873824018516) (lf 882786895388639240)) (node (lf 1351104630041640972) (lf 15906480301) (lf 116554944118808) (lf 7305604284502109274124))) (node (node (node (lf 9740205143287027277830) (lf 7674566195271317061658) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 48933166964745) (lf 3547567) (lf 102258876825654)) (node (node (lf 116558702747780) (lf 107758045659184) (lf 116558702747780) (lf 116558702747780)) (lf 1728595) (lf 9060614168) (lf 7517012032)) (node (lf 10805829783) (lf 15101304989) (lf 7517011979) (lf 87963346403336)) (node (lf 3959873587) (lf 1810621) (lf 7895981168451274506268) (lf 7305793435686459179020))) (node (node (node (lf 918828892453732493) (lf 909811793433018394) (lf 918828892453732493) (lf 918828892453732493)) (lf 1679437) (lf 3359063) (lf 123152819290166)) (node (node (lf 18143619751945) (lf 111056983359562) (lf 18143619751945) (lf 18143619751945)) (lf 1531272257522516036) (lf 4295393291) (lf 981901274516242516)) (node (lf 1008894837821505680) (lf 53332287299617) (lf 963864884028997656) (lf 891820483057057800)) (node (lf 12550824107) (lf 3244301) (lf 8265123215508996046876) (lf 7305631310497920057364)))) (node (node (node (node (lf 1204359) (lf 6272613643467817746454) (lf 1204359) (lf 1204359)) (lf 14161633475) (lf 3277089) (lf 963864884029227052)) (node (node (lf 14026940557) (lf 891800693055733792) (lf 14026940557) (lf 14026940557)) (lf 8707854107422429315212) (lf 3457387) (lf 7516782656)) (node (lf 15944730714125) (lf 118211594469526) (lf 128651921014848) (lf 76968229961736)) (node (lf 129205167022243) (lf 199018786078794) (lf 7516717080) (lf 7453151215494289850380))) (node (node (node (lf 13221601413) (lf 7453376400973216923670) (lf 13221601413) (lf 13221601413)) (lf 56630151028807) (lf 3391797) (lf 117653516058676)) (node (node (lf 29139004497941) (lf 107758045659174) (lf 29139004497941) (lf 29139004497941)) (lf 62127843418185) (lf 112159246352395) (lf 1053959967663112256)) (node (lf 6936696433977169445004) (lf 1558297154224209946) (lf 116555749425163) (lf 81370168852488)) (node (lf 1062952877763674252) (lf 811091) (lf 117655261069336) (lf 7231844329804901122060))) (node (node (node (lf 614411) (lf 765696602269892634) (lf 614411) (lf 614411)) (lf 48933703852041) (lf 3342663) (lf 116553870213174)) (node (node (lf 84022336846697872777953286) (lf 114355115524144) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 6107619411) (lf 85769423388683) (lf 1053959967663112264)) (node (lf 1302679) (lf 53332690034775) (lf 85765531074584) (lf 87966836064264)) (node (lf 169328347856932) (lf 794689) (lf 8264979100320919928860) (lf 891789697939456012))) (node (node (node (lf 1187975) (lf 909815090625413152) (lf 1187975) (lf 1187975)) (lf 1495239061920104516) (lf 3473755) (lf 963872580610555962)) (node (lf 10330573015638421454868) (lf 121510330785989) (lf 9060220982) (lf 1053958868554301524)) (node (lf 123156108116112) (lf 123709823778976) (lf 94565516541976) (lf 936857579513495560)) (node (lf 12685107373) (lf 3244303) (lf 94562295382060) (lf 891794094777745428)))) (node (node (node (node (lf 1597587) (lf 765694402843934742) (lf 1597587) (lf 1597587)) (lf 46734412161093) (lf 3162411) (lf 7896161321232462676012)) (node (node (lf 1543675923) (lf 93464394285092) (lf 1543675923) (lf 1543675923)) (lf 6376005711) (lf 3482023) (lf 112157702848576)) (node (lf 1279039888305635340) (lf 48934106603545) (lf 123154362794056) (lf 891789696731021320)) (node (lf 1053944578930204834) (lf 15906726059) (lf 6711476248) (lf 5903633720499123699724))) (node (node (node (lf 188423) (lf 909809594007109654) (lf 188423) (lf 188423)) (lf 117661100425350) (lf 3522869) (lf 7516717108)) (node (node (lf 83418980732527781374738436) (lf 6308954150) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 123709085573325) (lf 9060220952) (lf 119853613269056)) (node (lf 8117414155484147122316) (lf 120960977551514) (lf 1008926169741606923) (lf 82466593488904)) (node (lf 3154468903) (lf 1859795) (lf 123152148201496) (lf 720652912501719052))) (node (node (node (lf 81000834017446539126980612) (lf 765696605356900378) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 99740291233317385788735498) (lf 3539277) (lf 6845628470)) (node (node (lf 117657878806662) (lf 891820484667686980) (lf 117657878806662) (lf 117657878806662)) (lf 14295916739) (lf 94562832187403) (lf 123152819290184)) (node (lf 53328528777241) (lf 12913153249393488019486) (lf 85768618082328) (lf 108856349065224)) (node (lf 30239992635415) (lf 3178761) (lf 981870486714056732) (lf 5903633724897170210836))) (node (node (node (lf 1695879) (lf 936836688792305696) (lf 1695879) (lf 1695879)) (lf 121510062301387) (lf 3277151) (lf 102262098165818)) (node (lf 85232590957989897410068490) (lf 120960574963860) (lf 9060614198) (lf 1008926170010091610)) (node (lf 12013887651) (lf 6913040483) (lf 123151745204248) (lf 114355115524104)) (node (lf 1523870) (lf 3162391) (lf 1008900880973873196) (lf 7305793440084505690132))))) (node (node (node (node (node (lf 155659) (lf 891794096388620308) (lf 155659) (lf 155659)) (lf 13356277955) (lf 3408153) (lf 963864884029161516)) (node (node (lf 2214731789) (lf 87966836195360) (lf 2214731789) (lf 2214731789)) (lf 130306155323589) (lf 3424613) (lf 116553870278720)) (node (lf 837756402579759250) (lf 52232775721031) (lf 112155286831115) (lf 123152148234336)) (node (lf 10847144907794593103878) (lf 128658095751330) (lf 4832362520) (lf 5903624713299868942348))) (node (node (node (lf 1409359877) (lf 936831191234166806) (lf 1409359877) (lf 1409359877)) (lf 117111747289221) (lf 3440941) (lf 981879284283686956)) (node (node (lf 14161191059) (lf 107758045659172) (lf 14161191059) (lf 14161191059)) (lf 14027448519) (lf 3252619) (lf 116555078336576)) (node (lf 103914386186381) (lf 53332287332377) (lf 112156897542155) (lf 81366276538376)) (node (lf 24741897609229) (lf 1062978719843958954) (lf 112156897542168) (lf 675616915825278988))) (node (node (node (lf 40133852209157) (lf 7231844337501482516506) (lf 40133852209157) (lf 40133852209157)) (lf 40136939708425) (lf 3506491) (lf 119854284357684)) (node (node (lf 116558702747794) (lf 7674755355251759988778) (lf 116558702747794) (lf 116558702747794)) (lf 1008921229322190992) (lf 123154362794008) (lf 1053965465221333056)) (node (lf 2080595991) (lf 14832853149) (lf 1053965465221333003) (lf 82469680496648)) (node (lf 1466419) (lf 7986667575) (lf 774704901438930972) (lf 765688908372852748))) (node (node (node (lf 774704907479523460) (lf 7674737332057157451802) (lf 774704907479523460) (lf 774704907479523460)) (lf 1053955576194228418) (lf 3473749) (lf 116555749425206)) (node (node (lf 18143619768329) (lf 936857580453101638) (lf 18143619768329) (lf 18143619768329)) (lf 14698569875) (lf 94564711235595) (lf 112157703045196)) (node (lf 123705863954589) (lf 6510338129) (lf 94562295316504) (lf 107756703318024)) (node (lf 1414162721943142426) (lf 3326217) (lf 85769423749148) (lf 7674539170375017906196)))) (node (node (node (node (lf 1204357) (lf 7453178242589612261398) (lf 1204357) (lf 1204357)) (lf 13624729795) (lf 3490077) (lf 1053936877918748716)) (node (node (lf 5435957257) (lf 882793493800976416) (lf 5435957257) (lf 5435957257)) (lf 8707854109071898132676) (lf 3359079) (lf 6711476288)) (node (lf 1286173) (lf 103367511405016791359471638) (lf 119852807749643) (lf 675616911396012040)) (node (lf 102815948431523) (lf 195719848296484) (lf 123151745286168) (lf 666609713886167052))) (node (node (node (lf 2483134469) (lf 82469680709654) (lf 2483134469) (lf 2483134469)) (lf 116561454579844) (lf 3178801) (lf 7516635188)) (node (node (lf 12013756563) (lf 114355115524132) (lf 12013756563) (lf 12013756563)) (lf 1695943) (lf 3416479) (lf 1008923970718318656)) (node (lf 121506840682645) (lf 1794139) (lf 1008922871206674443) (lf 891794094777597960)) (node (lf 103915460059277) (lf 130307833036972) (lf 116555749425176) (lf 7453178237092054122508))) (node (node (node (lf 106507) (lf 720660608680460314) (lf 106507) (lf 106507)) (lf 48933703852101) (lf 3457347) (lf 1008908577555300406)) (node (node (lf 47830836387863) (lf 936857579513495600) (lf 47830836387863) (lf 47830836387863)) (lf 5839167571) (lf 7516389387) (lf 128650377510976)) (node (lf 1319071) (lf 14832804045) (lf 128651921064042) (lf 87964151709704)) (node (lf 12550824099) (lf 15839494332) (lf 8264916049926136627228) (lf 882782498684698636))) (node (node (node (lf 918828892453707908) (lf 936833390794637338) (lf 918828892453707908) (lf 918828892453707908)) (lf 44535388921925) (lf 3342681) (lf 7517012022)) (node (node (lf 48930482233365) (lf 114355518242896) (lf 48930482233365) (lf 48930482233365)) (lf 1531272257522515988) (lf 9060286516) (lf 1008922872280514644)) (node (lf 123156108132508) (lf 123709890896033) (lf 1008900880973791256) (lf 936856480001851400)) (node (lf 12550824091) (lf 3293453) (lf 1008892085149630492) (lf 7674566191972782178324)))) (node (node (node (node (lf 1335431) (lf 720658406972850198) (lf 1335431) (lf 1335431)) (lf 15235375299) (lf 3162407) (lf 981879282807144492)) (node (node (lf 14027071633) (lf 936836689329520672) (lf 14027071633) (lf 14027071633)) (lf 1695823) (lf 3506539) (lf 954875276826345536)) (node (lf 18143888187405) (lf 14430027926) (lf 128649974513675) (lf 765688905285599240)) (node (lf 102266125508770) (lf 199018785882154) (lf 112155286896664) (lf 7674512144379207122956))) (node (node (node (lf 13221666949) (lf 7674737329858134196246) (lf 13221666949) (lf 13221666949)) (lf 56630687899719) (lf 3424565) (lf 119852807749684)) (node (node (lf 46731190542357) (lf 936857579513495590) (lf 46731190542357) (lf 46731190542357)) (lf 62128917192781) (lf 117656804573195) (lf 117655261069376)) (node (lf 8117288054694580748428) (lf 1558295504352788506) (lf 981902375571374166) (lf 693636807732150280)) (node (lf 129754989961356) (lf 811059) (lf 1008926169741606936) (lf 7305631306099873546252))) (node (node (node (lf 1155085) (lf 7305676349792728727578) (lf 1155085) (lf 1155085)) (lf 1663051) (lf 3342667) (lf 117653516058678)) (node (node (lf 84023517438318590189256710) (lf 6308954160) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 5839151171) (lf 94567060209708) (lf 117655261069384)) (node (lf 1318945) (lf 52232909938767) (lf 85766202163224) (lf 93461307228168)) (node (lf 169328347856916) (lf 3162371) (lf 85766739329052) (lf 891789698342109196))) (node (node (node (lf 1302673) (lf 87966836097056) (lf 1302673) (lf 1302673)) (lf 1495239061920104460) (lf 3490139) (lf 1008908577555349562)) (node (lf 1269787) (lf 117112149942421) (lf 4295409675) (lf 981902374027870294)) (node (lf 2617548835) (lf 15101198496) (lf 4295393304) (lf 108857557303304)) (node (lf 12685107357) (lf 3260687) (lf 954857684640104492) (lf 81369766346772)))) (node (node (node (node (lf 1597603) (lf 82466593603606) (lf 1597603) (lf 1597603)) (lf 55530505183301) (lf 3195179) (lf 954857686519414828)) (node (node (lf 1812127763) (lf 93464796938276) (lf 1812127763) (lf 1812127763)) (lf 5302214727) (lf 3359091) (lf 963886874261880896)) (node (lf 1279038238836817932) (lf 53332287348809) (lf 128651921014856) (lf 76971719622664)) (node (lf 128655344099490) (lf 130307900137643) (lf 128649974579224) (lf 675616912335618060))) (node (node (node (lf 319495) (lf 936831191771381782) (lf 319495) (lf 319495)) (lf 117661570228358) (lf 3359031) (lf 7516782644)) (node (node (lf 83418980840614172431630340) (lf 891806189405732906) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 123709085556881) (lf 4295163915) (lf 1053962166686400576)) (node (lf 8117414157133615890572) (lf 990912328639266970) (lf 119855827959898) (lf 882787994900283400)) (node (lf 62126769446957) (lf 1728691) (lf 123152819290136) (lf 76971719819276))) (node (node (node (lf 95118293082253) (lf 891797393312710682) (lf 95118293082253) (lf 95118293082253)) (lf 120410416455883) (lf 3244369) (lf 7516717110)) (node (node (lf 117658348609670) (lf 936856480538820676) (lf 117658348609670) (lf 117658348609670)) (lf 14295916691) (lf 954857688062918700) (lf 7517012040)) (node (lf 53330676293661) (lf 12913148743045081579550) (lf 85768752300056) (lf 5905874952)) (node (lf 65424633159703) (lf 3211529) (lf 1008892084880932892) (lf 7305586274501646270484))) (node (node (node (lf 1695903) (lf 7305676353091263610912) (lf 1695903) (lf 1695903)) (lf 130306155323595) (lf 3318163) (lf 8265096210403906191418)) (node (lf 102815008792731) (lf 117112082825364) (lf 7516635147) (lf 1008926170815397978)) (node (lf 15235113123) (lf 7181475939) (lf 7516635160) (lf 114355518177288)) (node (lf 4362477601) (lf 3227927) (lf 94565516623916) (lf 7674728321559367811092))))))
set_option maxRecDepth 524288 in
private def p13634 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x15e42e980b70c8125fe110897d86fe0e224bdc34d06e925e622d848a84630dfc118839480df00d4037497786fe25d61c58945928a12324b9c2d906250eee1dd897188d20bb24b7c489087125b60e480b503ad25ae0e481d692d30d2449f496786fe0e2a0f0c3c703c10bbe167831d05dd2596177896383ae1eee21e846a893712241c444138936104a3d8c11702221ec20bfc1150f7505f60be817f0781258603581f900d10f5e01f817707ad257e02a82a108050db61b2836d0efd25760a981f1020d255e157823e9233010c4ab4271829e05ac0b9834d06e20aa40408043123109be138826f0f21256e3cc80eb0f05256607180f1105924661b88317055224624abc045062d255612a8251106503ee0a3809f01f5108e24d83ec80b3108c02c4953813a027c3c240af815e04324a8c14f01010fc601e83f0929f06940c5c17b031105e60dc81790346062a107c2ab041d25360a981f103f9252e0f8819692930df41c540cd85c20cea063c0cd001e031a4a3c2db05f5124e04a82c6841f083c11d42318712113424942298452004c118406b812a01aa4a2c43d03a9250e1a182db05f9250616c82fe927f0b6417e493d85620dc249dc34708cb040c19d430180a2015422182d108e6119417740c181820c02222c1f5079d10a62148444924f02ec08f491d885a06b248bc1cb03cd120e02a804f09050e6602a80530731120e15b827688b30144027815f02390e661bf839888870b4419b440d88b21032210c03500d10fd604482730062114a1c0c2d311a2094c46542d3848e0934466415182a202a4083418d875a0a5205fc421037a05ec01d8053004e248404e83dd07be0f5c48b841d07f60fd448e818d078a07741c0892703ca02fc22182d309050fbe0de817b07dd24e61a883ce8427084c10883c0926f0a9c11d493585b20bea494c30901ad24660228080882f05dc06a841703092446021815501010e9e1d483a687ef010c1fb490b86fa0e32258c155008624b2102c205089d12b6494816289570a9c120449581261252254c01f04590ffe1b2830902c60ffc06b44a582f61074251c49d031912861a783ce884302340dc81a30841127e1ec8432893b078c0fe449b87c20122210c1790052062c210804887df01641f7818a838b07141e981c2826704c409983ce82e30d2c0b8420d841a082c1e044958592242c1624453809e114a243c1431231106e0a1841a8013050c0044239809e2442025c03b0095012601d804881f7014407d4185807e061202ec04f00b9062e029818a81fb014407e4059809e0162020c0410471035e01e80d680b7013c02d418d80a6063212ec05504b9120e25484a0889b12a424344038956100a1ebc4ab07ad11262268448887b113421e442d889a10b2208c44d082111de241847688d3120c234445b8906116a207c483081d081624e82048923127424a4459893a1162244c49d09110f6625883d8891f12c424844818962123a225c44b090111be225846e88c3112c230447d893611f220ac49b0829002e256800a877712941dd444f89460eea1ecc49f07750816227820480170f6400543d787ae002a1fac03f07e908ee022823a81b3010c06c40df8086037a06ec04301b9036e02180da847b011411e423f808a08fa499c043029a0362492c14d1227010c4894429893a10a2490c08d1249242e14588fc826f024c0b54135826e0f3409a4241808a0902253c0970589115e2258456881312ac20443f7829a02020c3c03f030d01ce1fb807288a7248402e443188a20f721fac1bd12150d6e1b3835a87e301cc21880d6800b01cc1f883f50956129c1ee8453047200140254911804a0172210c3e108410fe61fc807288ff01cc1f884ab07ba012a20dc03b01ce035a201c3f100e5035601d80d4809b00ec02640d580520122004c0e7011606ec01d80d508fe106c0c280090006244206ac03b07ca100c06a4915801601cc48a83d892630284495445588961152490c92100e50fce1f9807288470f841f6418980a606221ffc3ff08250fbe211847f07dd24be0e581d6925b0aa4040492b8086055406c49278396249a20ec4ab0839106625384189253104c1f0c4a707c1249601f8924924f075448381e4888312c42204925804e01221f5c4ad07d524361dd890d0909107e256841e923b00fc48e492380e6016c490c3f109560fa248fc3f500e524760bd818681ab012400080d492370a9404043ff894e0ffa218c3ff094e0fd21edc3db08610ff625583fc923300f4014808b01ce243e024890980e624241ee4417921e105a48bc4ab082d11462558450922b12b41f9491381420362488c0d500920ff4487c4ab07b90fee25683fa921b12c424f490b82f60612484c4ab07e1241e4838440895f03e408d4435895e10d221fc4b1087d241e2588432920b0b4417741e181a20782250c4a1077511962548464888f11dc241844688e312c4238446d896211b221bc40b059712a421b413b803600741c3406186a601840b4813a85830b0403c82ca92071f3c0d488cc91ff083c47f442f838a105c255842e8803126c200490180fa008223dc4ab08f505d603a807b02e105be0ba807702dd23fe155826491fb0dbc1e748f9841223e247dc045040e08ea47cc27b054a099247bc3ad06a607e41e748f586a60f3a479c39d033523c616e82df0041) (ReplayFast.packedGroup 6 0x34034834b05120a0418c8075021e0034033811101da022c013807b008a010c01c8015035e07d4083886510a2215c4318853101a080406a809d00160f7a1f6c045008e0fb425c877689770da4259400b80a605ec00544b9808a010c3a080e5095b0c5c262448780f60054092845383d6041a1fac019001a0d244d043ed808a010c3a0877906121dda1b6c30909650c661e7828b80fa01d414582c4850b039c11ac4ad009107060d4805c831b07e40b5416d82ee0612097c33d066214da062c40508960d72023c0470032005400680c506960d341a4822b02da032c097416d802a0034065804502da1cbc12987fc82db0934122872c825f01143998805048e2002062c973008e0a1448c80450a660314097816d06da063447288950a5a0da4263418d808a010c18c825304aa236441b82f9061214aa0b6c0c5025e24640b68319049a092418382450a560be43b7416d9232010c1f6824b117620fc44b80e7096e2352097c07b00ea04bc0b640c5802a00341a683490189011e1428047031a070411a837100f601d40b983ec846b24641b8898c8383011448c80430eea1ddc3a0836306120dc429c418d92320114021818d0382095441b80eb09790706022851d008623944688839053a06ec4548371131222541b484b9090d063648c8043049a092c45d883f11aa12dc1b88986808f0a1403e8075008600e40e08973031a091c12683f5008e1f8441688331132023428488fd10460b1440d802904da0a240a282350f4d011e142818d061a07044b98247049a0fd448c807b00ea011c3fd8801096e142407387f102d61fcc47e81f9026213840d48798808f052c1268247123201f403a803911320b14136845305a6023425b804701ce223c4538495046a1f3a1fac7f7133622d20c6c1c112e601140c688b90fea094c44c84531165063614281c112e601f403a8045008600e40c688390fbe20ac1298899011a06ec418850911fa0b14410881904f600a40798145106a01244af83dc831b07044b98045031a1fe44cd8380831b0a140a581c112e601f403a80450072005c0dd84bb01d6039c4028895113223f428488db092a2654162818d0faa238c1d482a103320fd4266c1a5118912ee1428973123212ec25ec309098912ee022880511320f3c25e807d00ea0b141d684bb099912de151803902960c3425b8001811a06ec20183f107ba000402441c192e60704142891900fa01d4022804311321ca43b587770e8a0c3439382c48e530a140e08899123201f403a804500860b1439487690e820c24393472980ea01f41628899060e0914229876712321c9e1e783ad1339114e28483ce83830a1448c807d00ea011402180390e561cbc39087290e660a8c0a5830d03760914396850d058a14ec1368289038206fc3868453005e1c9a299c0450a66202c4034533808a264439743ed9232010c3aa877d0e8a0da4186853886db246402280430ea21ddc1b68741061214e2142c73509660fb41428247049a14cc4d188e08a671cd425983ed050a14cc44cc9a506e51f064b7838e8a6714cc1268247079e14244704533849a091c12580430072006400688bb11be20fc46a83cf011a264c457822d131600a413683ad051a1f640d489a704690a1639a84b3050a0fb2284c07d00ea265a25dc1bf0975108e28481bf0a6508e6046804511321f0401481a9084608e2142c07d00ea0114474825304aa2374473828506e626944cc49a78976033c27049a5802a003409680c29347006400682f913430d2c115499f80ea01f41624773848a1da21f6c4b30ee61cd211ac1bb02ee06a4229805d046a0fb420c8186933b14ec28681bf09c11dce02287810ef20924122877f0ee62674142c019001a0a1417c822a933b01143bc8781048a1dcc124877f133701f403d807506e605ac0968999879e265e14382c4932b01f403a827f0589264e00c800d045d2236445824b1119147602288b90a3a22da454c8ab04aa22a2403c80304aa201239ac0450e6a201a405c24d0496202239ac735049a202a4c8c73304921cc24c3c043107e01ec03a80e702e6225a424c34f127d1eb63d68849022a1eda3d6c11702221eb23a4c3cf021e04c402d87d48e47039c3f04713808a010c40c80e30fd91c4638887250e1a044c39147118e221c4c08a87488e23045c08887108ec3060c1c744c386fa0e22260c0b905e512ce26184b3098201143c0824b11d114b60228043049620e407388948983130c03d80750086005400684c102e6261c27c881b0eaa0344071851b0fe2262c064451d808a092412a87608633147418c83250a35147628e831b0a71132e4a28948896701f403d8075008a010c0b982c909861df441f88bb11ca22bc44b88d501ce261c0dd84b3099608d424344c3898626344c5852c8987131c4c684c113160c94261498f878a24324c6c98d131e14e4195851a931f0c84191851c931b131c260831f0989262e022804305b20c52296c52d06520c9c28e452d8a5a0cac28c498980f601d40b949878a3a13040b08504930b0d1c1e749838f7624ba4c0c3d50a1925ce03e8075059125a61de83bf030124961a882fa9203004c00c801f11e20bfa47ac90104751906157823a8bd307dc47a45d3842e0f02248c96906e624944b94475892211d22bcc5790ba6157405c85e88ba702d405d85ac8af3)) (q (ReplayFast.packedGroup 6 0x1ec1d683d30a0d01d6029804f030606b4212848f07320f4c03a407b80f6137203ec0b905dd01ee03d83d309b20eb4283407b80a201540278053030606b4213842505961134238848f07160e3c1cc83b5076e088419b81d9016601ec1d485311286150203dc5251286148a03ac5170752141a036c4f307a613b2033c213126d016e04a806c80b30ab41d283b2807300e40bf884e808f0d2417e4025804a011a024c2070955011e0428059009100b601a80668017014404f8147122900260218009001600b4126824b107e25cc021800b0012011c016824d1082010c016824d048e20cc1fa8373005a0934021824b107e091c419850907ea2464416805b0f4e02cc083883d00f601d447e8823035205ac0fc812509c2204419e8237066214fa016c04300f601d43a28249048a1d0c39f850900b61c3c39e897307ea24643a3830706e60f3c39d81a9031a1382013c2d105d9002e023809d001200b4126824b01c6009c45d88d512420f741fe800b11dd00e608b81110f65009e0138919008e00b40718009048e093445a88e1096e0b4a013c047016600e41b08009005a038c04e810700b601f40048047004e093445e87db11da235c027820312420f741eb88b080fb052c151830d018a002a01cc009007212cc1868919130100e6259830d123214e2016c047005a0394004830b008a010c256402d801200b448c8781061a1312016c009008e02cc03d807501c21d54016877104861df40b9836f060624643c0830d0a5602e4278402d808e03843aa807b00ea05cc1fa8009008e02cc070875500fa1df414d876300f601d401c8019001a05ac08781af079e264c3b5893f045a06ec04888f704da0a344ce871f019e013c016892280fb01ec03a81070a121dec4c483f511fa24643c0830d02d60494097874a80b7142403e8075001a0a24161896107ea0f3a005c14b061a035a004c00907da011c03e8075008a010c00580bd12b2234412a88cf058a011405f87c9010a009c136805b07be012202dc085008a009c00a83eb00b6017408781151142217c0d38318817b002c004804707da009c00c800d01f6038c04e80fd017e147449083df07f608bc03d807505d602f4087816a820f0064006827b11f2250c11540fd81f6038c0468027008a03f428e892107be0fac08387d304aa1f52083c019001a041c136822c81fb01f403a82c504f609b4071808d004e01241ee83df07d608e40dd80fd020f011400b805b00ba04540e081a1034a21444a5889a81fb011401c87d70fa2052c4af40fb811a009c022804310720954078883700920f7c1f580bf0f4a267c136805d0352208205fc07d00ea003424a828912c1002e00483ed008e011405f8045016601f403a8017070225cc1b783031232002c14582c5075a0ea40cc899d01f6139426f82210636236a07dc04508460c6c26687d48017009c022807b008600e41c0808d01f620e445c80e3013a24840dd83dd07be0ff420483eb001623f424388e910d20524028840301ae0d5c0fe81e301f9002e022807d00ea0b0c0ba826d00161d2207dc08d004e011403e8075008603c412988311166027449083dd07be0ff41f580fb058605d4136800b021e0f3c02d81310f9903ee0228043106223f424388dd10c6052449440bf817e095412988d8817f236c12888e4801701ec03a835302e100260228009110a011c022800910f602cc1f6871300f6005449081bb07ba1074005810f017e1edc3d6895d020e21fc0f1894e817f011c1f68009008a002c08780b30e2621ec49083e507b606ec0468075001a019c0d081c4801701140218819013a02cc389887b12420f741ef83fb07d6023401380bd05d6002c44980bf1116087410d805b0f6e21cc1eb8055096a0a0444840bf808a0064006822b04da0a2402d87b68017011400c800d05620944117888c8013011c1f680450086022c0768163001202fc0a18825106e20ac005892107c610540ff8164817f0fb402380ed0116009c0228043017e22dc41b88cf013a24841ee828507fa0d8420d836d11c902fe1f6804701da022c013823500170d8425d400982c60fb402380ed00ea0114006810f022e044400487d310ce019c0d0801500f6041c0f18045116e233c1bc892107ba10744ae818b118500260238117021e0fb4076808b008a01d40218039001a09441008009104a1e94418806900ce0a0c0d0883510560de402a829912420f741f2840307b605640e1400982c614740a18047013a043c00a83ed04a20804088811701da022c0138045007203ec3e48379124200241ee83df03be07741fe895d08361f0c02980bf0016100c16b825b0706081207dc0fb00ea00340348067075a01ec00a8109068a0f3a1bcc045002a06ec0de831992ba22fa100c111021e03b4045804500ea010c01c800d0f5a214c406886300d2050c141886500aa0a6442f89210376242207dc163079a0de40b1820107da011c076808b004e01ec022804300920f742048319106e219c088849d01f50c661f6804701da12ec263420180f6005422981af80f607dc0fe4163808a010c0b18143028a20ea0b1c07d00ea0b241f6804701da022c013841306c20fb402380ed011601ec022801502c6043c0d787ad020e07ac03d810f002a011402383ed035e1eb40848341022e0f3c28487cd04a61f520d7c10f00ea) (q (ReplayFast.packedGroup 6 0x5f2023c7c103a9009e00484da803303141a6801903ee0f3c1d78017077e009c17d401783f603141a681f7092202fc00b819906e6048402382cd0436002411a84f90a36040c26d40bf869a02fa04ec2070479009e1438370803300640628169019e0efc49d8125013a0a44013862d07a6183a013c18302ae1b8c3388221035e1eec013415787a61a4c1108156819f070c1bf81c7077e24ec12b82d1019e085c1e986250c32097c2ff40cf86fe0c64168837f019e191431f862f04bf0f1c15840cf87a6033c318425786fe095c31085fb0c2e0b3c1e3890d12fd095e12b81830509095e12f86368387071c15e811d86fe0c6408e40198386006210bc6090c020b4406742159206229a0e1c0c502d30d341b9816904e1040e1e3837f0306072416140f781ee0f0205fc0bf06e1006600c80c503ee0d341d783ce80330184062810103ee05f409183c1042e095c00c80f702060f4c274853b0a9e081427e410389ae145427a82050a1903de07f8061018a08541c38011045e070a00cc2d100320f4c325863f019f088406740198782006407b863a8033005c00c838681ef0b441e0837b018a03fc07b810284af085c08e8257057b187c1e9860484af03140fb810100c205f409183c106f6060c12b83d30cce0b4c3744257818a07dc080806102fa048c1e0837b0caa1a7c1e381c905aa113c35384891291085e030821704ae0a4414281830c120f4c31342918d7e0f4c3824285850a0f4c37b82c70cd10a1632c82c70d59095e030825704bf0f4c323425780c218da10bc6a107a61bb2081c0cf050a086412b8102842b083410b81028387040c156826a824703fc1748019041a0854081c34d017e0a44091897a817f0afc15e808080c303140fb834d020606640fd80750386005c05f806104be02020e8c3bf03a10cf6238822a866f1eec17843358446088436841c183920702062c0c5066a1b0c1e98708866b03141e883d50d990b5e0c181ab087212243b0420583060b1a062c2d7018a0dfc102810703920cd41e983190c510cd616b8205020e0724062837f0c160c660c18974858f07241bf82cf058d0bb61e886aa85af0f541e88611018a197c0838183039225da080c1f700360402169c18303920b54163c3c7093e06aa161c3d9090a259a158c22107750a660e480b903ad0746060822503a10a360c18976851710d4203425f84be0cf2142c44308ea0e5213ac25904e905f60cc81f30036007c174817c82af009c0ab838e8507072413dc2d112c909e605c81e284ef02b406e425b80fe0b1a11cc3550b6904f601a813c846b002428f41c181720702115c2d10665086e00484ee84130ab4134413983ee08240a78138842707dc0e88021020304040cc41d1839e07440104209827204f40498172840b19b41e9865a833306640f942018412079e01b822c819f25f44b8848a817f0f2405f82ad019d078e4b182f28317062c24541df86fa0f140e4849f12d507760e483c507b107160048518838707dc1e741c192c601f20d7c1c9030607520d6c18306fa07244a2838c835707240ea40bd868e07dc05e419d842a174a0c6c09500d1062e23482f282ff054c0844175869e09ec15282fb05ba0b6c135417182be056c2dd4085810a1782060c34f044e03020b2c0a30185058e00485048193007400980c882af11a42454143855a067c00f826a826302ec05c8556825f0b2c23941258dea0f4c354411d8c660f4c321410781f603f61e983d50c9103ee31c83d10c79031606283d507a61c2a062c6c707a21b3a04ec63b07a6192a042c15d0b2101ee0a283fe805f00bc0e04075868e0312036c14d01b5003607d807b001a15340368075009e015402983ab09d6060c0d6842b08b609dc1c982b100aa02740428367115903ee03d839f001a153403683ab09d6060c1c98055009e01d402984eb035a10ac22d827705621094220809f0a06103c2388051013a021407d80bf0a860d9c19a40fb80a2013c02984d5023a0da444f40cf84d2099c00f821508ca0672062c103067901ee036800d00f502fe1e583c9017b040c19d83bf03e501ee2a8807500aa013c2a68399092e116c13b82b1013a152402a804f0a9a0e6424b845b04ee0d9c03d409f80a2014c48b409d87920dc203dc3c900a20154027854d0732125c22d847704f20cd410c82230a86251c29a400d80da027c006807b00a2014c1e985170a020eac0e5809d0852079a04fc07507920154027809f017a24f413b40bd817a0eac22e842d07a60276027805309b20274289409f80f6027a05ec07b00ea134c28b80bd010a120c2068458817b01d41e4805100aa013c1b883730562055c13b840d0239003603d807504da0f44042800d00f60f4c28b400d8792014402a804f00a60034158837507360e743e2812310b100361d5805100aa013c029839b073a0ec446387c510b201ac04a80ff001a020204fc3d1010902760c181ac810b01d41e48055009e014c2a383ab09c615140c181ad084a10ac238845b04f20864111852f05f6014402a82cd05b60cdc29e407b80aa014c1cb807507920154027849708b609dc15883d309060dc4288407580ea013c0298527075a0ea4273854d0a9601ec0d581bf0a2501ee02a8053084a123c1cb4075809e014c03a807b0a520ea42a884eb0732060c48e849880f70eb4294407580ea) (ReplayFast.packedGroup 6 0xaac040409b800a1e4c11d80050659012e3cd80050f260114024829d05421e5c48d87948087005402480d8800b001401f8796800b08cc3c7878b03761c341ab80490096092c14d80d50f1a02040218783011e001402a809a800b00ec201891f038a00141ee841900060134068818481ab08cc02580d5011e24443c140d58f1605ec029829b0e1a092c3c781bb06ae00ec00a80490806247c00283dd08320c14026818501a2036c3c1404b8f26012c3c440ab802a24ac4ad40a986ae005402483e1009a03644ad4041840e190201fc78b0f1e02a43c38357009200fc0dd870d0f1205dc3cc80f301aa0f7420e81890f361e34020809a81531e641ab82a9015204143c683dd01561e2a082c70d05520054082804d1266256a082c253049a1e4447d8792815701241d9839302ad02a638680970552012409283f7008a00243c187930f32256c185804d0862070c04dc0590f29022e162834b059101060a2895e802b022c3c983670f361e3c386835700821e1400e801b002a014c02a878d0f2a0ab41d2819f020a09aa00ac0150f0605540a5808b0f260c3404d895b07e1010600a8783028e01440458793007a05543c7835701520fe422a80ab055a0aa43ca879b0f2e080c1868355008102ae3c78357002a1e0c0a3815500a200f405483f908960fcc20f879b01561e343c5817b01161e4c00a8783061a051c0aa801d00920d7c19783310f2a09ac1c984a28157022c3c980150f061e3c3cd830d06ae051c0aa8051007a02a41fc844b003a0d7c19783310f2a0e9413540a981160d9c3c9408b803a08ec00a878302aa026c14b82ab054e1e6c3ca87970296015404580a906da0fc2054c0150f06068c3cd4073811e1e0a00ac015009206e404080830f1600fc054878500a202b40558155003a0f043cd814905461e54150833100e60fe423e845706be0c141d9839304ba08f4101879285470e84151432d855e1e4a0dcc32d0f2e1e2c0dc8297007e02a43c2805102aa0ab43cd879502920cc4039847d06b50cb603c84b0854709ac1338345067506e600a80490106022c04082a90f2d0556048878a82830e8c1e040d78e1a09541b1808b009a0a7404583dd07ce11ec23082bb04da23fc1978358811f052c3cd40498e1a023c024879704aa1e62047c0490f2e05040a7878702aa054c3c189530f360da404787990612035c202846f0659023e07487988117023c38640498e1a1e2c01f8141029e05540a981b90f0e1e0c3c289530f36022c02882a30f260dbc1ba840108360c14024878f0f2206ec015890e86eb06e40a7878701160f8c06a878886df0a8410787948547054c3c280510f3605543c181b90f160504151830d00021e3a1b6c95b0e190d5e046870c83731e644ad80f3029a1e1a0d1c3090f3106260dc81a3093a0622025c04b0e1902460dd878e80970d543c780910052012c1ee8451055a1e6c3ca835703850d9e151879a86af0c1c3cc435584921e62121c2430ee2092c46f42438486091c3be40f181d603c407987dc834f0d540d381a30f450d563cf81a5103d0d1e1a383550b9602e42e24355816a02dc2fb43478ad6154c05d8562863b00cc06542b18022007c117403980720ac2146c7ad05190c6e18d831d0e2a068c38c431d834a069c3ac431b8e2e1d5c0d4876482a30544189430f86fa0ba6486838885130a2421042d383f224e2166c01109510b1e1e9858e81430b6449f82fb006e0282140c03705f501ae140803300d50b0e153823e857f0ee418742bd86e2025c1b94117822e045408887b4822f1eac08b8846851b0a343c942b18f321fa408987f085231f8c08987ea851b1fb408987e4850f0a1c07980e710590a1e146873c82fb0a1c079817c851b03a43b542878ebe03a439d42858036030a052c0a5018509fe1a4837282130cbc084427184e21d2c073881081430284061427181e603a439b425f80ee01fc1624235801e08d20f2c1cd03c9095e02980510f5108d600e822c83a7007c00e81d30419029e0fc83ab014d086e2f8855f02c2178a10bc21702c2057c2ac42178b1605742ed421381420372102c15501bd075605d896a83a30efc18941c78502124a0e2c03b08fd070e14f8203008106f64448885061a205a0bec0e71045050e0e583d881130e940a1402f811200ba036c0a100d9059e1a4849082af06f42524135817624ba092c0971259048e2578437125d047601a80370269043608688c10f96069c451410d821a068c0d487c6821b1efc0d2889c8207054c08640e381c61fc4391873281c703843a280ed1035038607080e30ea9040610388f481ef01fc11d4001807e0002053c34d079d029605280a70781033e1d583ce818301e403f8172817f072c0e4864e80c302fc03083290636162a05fc69f0d0e0c8c2c440618b0e0c743444027927601d41728266803309fc1e7401780c2031400c834d02d2009c08180170c261874191856a80c3031400c816900c202fc09281010b660c6c2cf40bf818a08d41a68017802e0efc0e882fa80c303140b4834d01820184067837302ce02fa067c21b001213e4102851a818303141a68017077e071c0e780c105f60a34112821b042501860628169038a01840e3811c80c307dc03080cf01ee05f2081c1030ada0c6c2b4410386520c7430a410186520c7436a40cf80c204040fb80c50246)))) (q (q (ReplayFast.packedGroup 6 0x2160be8171010a1b0a0c2c23d04220bea07dc05101f500ee046803a82fb17842ae81610bdd05ee110821f0b4500ae015801482d3034415f81e0827f07dc09f4163839219420acc2d90621055e05d81e282ab086c0ad815f0b7901ce03980a481ab0084066c28105f902060ae8321009100560408631002a035434a8157019a1a2c0b3868905aa1a3c2eb85870d22194c1be896d03ba10ca064c3a90941020604080d5002a059c066819302aa0f4c2d086d70db60b5431f80b501921b820a6c01705f9037e0a680de81b705f406d887701d6204a06dc17d0e990356040801506a202fa050c1d3045902060ab81888013002406d407d80122542013c009010100860048020802f00244784015830a009c34a8157004e1a3c00a8631002e06342c3868f0d0a088c06a80a0802f161c1a680170d0a088c0b4868900fa0356233848909861a42050c5d7016e0bbc178868905a2028434540c983be1982013c0c9031a009c1e985e70c7e02ec36f809101aa1b5c05086610db60754168833681ab179c31f80bb059e0bc4235843d12d61982013c02701930f4c0bd4027802a0d340c9801707a6024431f8027014e186416b8660804f0d3400b86d10dc6010c01386da80eb088c2cb402780ea0ab401340938552035200bc0f50126005a00ac01501921a54054817a819300540ab80a9868202fa00ac185002a056406481630dbe186431f85a1030602e4054837d0dc1058e0b183d30c0218c40c18587017202a41be86908193061c47b818f0d2a18fc2f385a102b603220c7c157031b0d2c05f41898d2a05ee1ea86dc82af0f440d040158312061c0bd80150086061200ac0150dc60f4c349404384460964118401583120054343818d002b061c168817b02b2010c168817b0446055c0c7801483430f4c346418f831e0b4426183d309160f44234868d05e20d342eb80b70b0d064e1e986de831b0f4c369401587560f3c00a818c80871b841be8661008607344c7415782ae0f4c34886010c620df40e58318831b055c0c7818d07a6072c318418f87a61a420c6c37d05d20f4c1e1868883131b441e98684830f1b6c1e9868a830b1b4c1e9868682f71b7c0b1c3d30d1d056633e815787a619ca0aac3d30bcd05460fb89848297060c26540cd868602fe00480cc817b002405e893b031e02fa0a2c009063a0084478813d844a02aa09dc74f102e03ac443405786360434075805682570154028880e801300240958162826b0c34416412b87a6148208ac7670ee61daa089c19503e5044601b813c8083010418a40fd81fa045408987ee81fb000408887b881f7013c02a87ae81af0c2c18488d2817f0b9c172802081430d04170812b0625021e03b807f05910176111818b008500c6149802d051d005606b83d5010e04ec0fc83cd03ea028406b80fb034200c42f686eb0d021b642db8329002a1bf2018c3cd014200c42ea867f0176160c33d80bf065209ea018c14501f200c402e80b50b5501760a58664806303e418282d10176032409a8159086610ec238840f08d2110c199892705e20a84139803100ba0d7423d83e881af03ec09d808703f20f3407e86b90bbe1b1405086a305a202ec361837d0d1a088406b82f081fb021c0fc80fb079a03f42ee86bd01421a8435d868b06fa02ec192822101ae0bca07ec3d1079a07e407e80a10d5503f607d81f903ea0f4407e85e507a202ec482846308d611c4208867901f212bc1b5822a81fb0f4407d81f903ea179433c80f9019204d41b2833d086503ee09d80fb027603f2050c2d90141052e4b5890703c905261e986ee828f0bb435140a181420c4a0a2c3d30be503a6074872082570dcc0a6812a827724641e68373057a07e4095807f12a1032607c8135086e0322095c2bd02d60dca066c37101b60dca043c1f503f2033202ec08700b900561108014819b0f341708151019904962df859502be158206dc09701b5031604980c482370a940e3404b8256012a072c04f04ad00f604a8288801700f400540e181ca038203dc0e900f500ae0158243049a0924122876e805700ac08d8253049e1dd208dc8d904aa1db2015c02b11b504161a48370818b03141d685e881eb0eb422240db8552254206bc49b08cd00ae01588e481ab0af41628370819302ec08d40a9871625bc05440ab869e0bea02bc057034e1e82024c0d1009102a60e581d881370b6449f82fb006e08b4103831081270ea42f44091866a1b4c10f86e4811f02d405c85d880e700fc1c3813b0022030a023c1cb008d01a601b80c9045d015e02b81a7103a06a4414403b807606ec487404d80660632025c093006601a2024c0b501ea0a2c4b540458756064c0fa81b48087088c1c4403f803a004c061402b848609443bb40158176260c179400584c20e9a001c1f7127100063c580910002000c3ca8367041e1e4a001c2a10f3500063c580430e1a256c0218783002a023c3c780430f06001404180790e1a00ec201891f121e00041ee841900060c140268187046e08fc3c9401580a601443c6894d0f0900160158073000a005402480da800b0c1401f8797009600143c9878f06ae1c343cc879b015609541b180d701521e5422f82bb008209ba015c03f0f2e012c0028793008a1e3c3c581bb0e1a0d5c024809b0f2200ac12880d50389026e0028793040e026a06ac0550f2a) (q (ReplayFast.packedGroup 6 0x2f4129824703ba22aa05ec215049a22940d487cc804f009c05880be804f02fc1a5834d017a009c04a80de817b097c06f4027826e009c154837681630f240db40a982e202a40a7816b012e037a053c55905aa029a056c3d300c102a6054834b06e502a613f822880e315b42b885730aca0b5403840a78aaa15642ae855f039201c61e3830e80c31adc058863500c21a643588071014e181c0a58656814f02b433a858b0152081447b80430216176c05a80f904e2048a030c63507a21abc3588015056a087c054804300c21ad44be897904e901863588015043e01843038761091a10f40d7865680c3029c2ed806100c602ee1a480be81630f44357406181760bac054804300c20a0c32b404f90f2210c19888748087013c02186ba815f0cac00a409f856a005204dc221002900161c2801b032a0224002817e80cb0c8c0324089839e044a03ec3d300c501ee15484a680e31acc1e986fa80c7051c03186aa80cb0c1409e406382e21a942c483d1029218cc34385d90caa1a9c4b6837d087212241c4818d03bd00ee2b383d50add001e003803a80ab089c00b4053850e04ea028c46d087e0512027c3d30e02010e0278647002a010c37682210cd207242dc832904f1013e1e98043009e005435086370c1208840c18761091a10f40d58658809f1b040218637009e072432c404f802a1a84110858d065202e40ab85dd07a2062c35c80a70d7d010e02781610085013e020801500860f4c356865901ba1af2020c22301360102021c6c100860f5437f4043802a059c37b85b9064619a409e8702801b05d41334007801a12fc27680070086102c165896d09ed010e00684bf09da013c00380b500a2047a006c00d07a6133a006c1bd000e0144027815b016a0f4c08c840b059625b427f4007800e13441e984d4800f05c4021805300c6001c02183d509f607840068003029213240288055088604bc14c406387aa14f202fc0b90291014e02980068087001c021850f00a700340a840438a22001c276800d0006142c0c484be800f010c0288053000e0ab402f806310ba03a403e884501ca0144029811b10b621541b4851109c606fc2a44063874a066a02fc15303f9001e02f806300aa014402988590086065c00d805f021e01c400388f310da04cc425886b00f624ac0954063824e04a40e0405f809e015402987c5129a03ea021c055009e014c021805f00c601943e280fb020602bc00d80b10282067a032c2ad00be010c03280e511ee02bc0ce406580c6017c0444063818a010c02a804f00a6018c3e281f101f5018e02f8043055a0114134405f83f20572021c1f902ba010c0e1806503f2014402a805300be0d4416980cf0362082442c405f80a2015402f853d03a205240f08443088e027a02fc06300be0f54287405f80a2015402f844280c70f54285405f80be0f54276405f88f2112404f83d50a01010e0e1805f0086069a02fc0630179010e02f81c700ca014402a8053041221640d882d30266010a0e3c1fb03a9010e02880550412212c43081ff0a0e143c28580430a2d070e09481f9038300341e741bd87a613ca05bc0b70371062605c832706010576006898482b3079c17d40d5869e0352080c08d037610bc0ae40f7802a0c8c0e34081810207040a44041820225040ac8041046a0b3407b4101837a062207bc0f70201010616c8041128106f601f80c704760b640e140f7801e004c07b80d883130564063416187a616320afc1610aa6159c0af856e82c305840c485c8834b064c0de81a510fe220c186881484470d3c42482d9126a24c402041158702045210dc58107a61612108c03f03cd052e0e4814a815f054c05741e183c219220f7c0b900b907460e8868281bb08dc19180dc83a30f4c33b408f811e17420e2c1d303cd06e62bb83d30af502b61a580f4803b02b400e86410621019e18b81d100cd064e3de87b7061a1e7209ec23701b9035609e80d482ab0f540a4c1490d45049619788f8820b053c0b940f181e20492076c1550389037e082837106960ddc0c989570c82007417189330625037606880dd1072037c1098777112a03b440240dd813a08f4161801d01ba06e20c3c0110509026e1a8809a82e30d3405f416d81ae23420aec1bb02d9055610d815502ba1b12078c17102ba061c36440ef8306242a074c07703f902be0f780ae81c7035c46b401984fa006206bc0d7105e0c1c41540e181c603c407480e101de1ce2074c0f101d21c92107c60707a61892103c2170b6106760ce826481fb03f442680fd0f621f9a0fac03f120107ce0ad85ea83cb15841e8855a83c30f4c31c41df8442087c34b41638396058a0bdc5a70b5a08742ce407582f601d20b4c2fd019a0bec11a80c2827b0b7409e4145878e05a2019c033028906de1e681b683bb06a43ea41d980ee096a0eac3b1004d069e0d383d3039b0f5438441a78d860f44366411787a2163a000c11705220002085c1530215068e0d181a682c305840ad85ce80eb166403a859c838f0c7c2be41c582aa164a0e1c31300fe244a0dcc83f12aa1d120dac35106a608a20d3c5a10b2e0adc2cd41a1875206820d1c1a30b7e0ad42d241a385660ae42d441a1869e0a520c9c2290055063e01b822e831708840c5897e83130574305418782b605c2047c131011e16220bec0810be905c62f281610be5) (ReplayFast.packedGroup 6 0x2640b7810f03ee044401282c1008200ec0018005076607c41c98057001600c405780fb0c4500c63ec88bb07de2322012c2c1013a01340018041034601bc0f880b7021a0092016c00f05fa0b741818003005a00740628139045a03fc01a8173024500b600e800f05fa0b7c07780a1008200ec0b780e10372003c181821901de0274001803101ea00b40538711051a046401c4031837205bc10c81a30582108407e80a6803f007c34d809f0d91000e00180ba802f01a405e40038082255c018802b0432000c0208205002e23dc02281fd00fe053c1d98043009601640c180db008e086a02cc07101c202cc0eb84390912130c31583d30c19012e00e81a6808b07240e58044806300740184017803a005c018c08703f9005e0018017001e01044ab802b044e016c03981650252000c00b804112ae00ac11380a506f601cc059801d02de08141d0800700d2021404080ed01e20e241e182d5021612140a181d0802f003c00e830305fa07f411383bd077e01dc03f8087002e06041d9839d00b206440184003808208144ab801d0582012c10c81c503a608b4077803503fa053c0a980e100060474053404b803a00ac0ec81fc80130274004802a808b058c1e9864c8013002400e80a902de031407440098012003c02082f702d204b41e781e700da074c100804b0166001c00e80c1076601141ce81a300ae002a045c16d01c6035c09a40898e9a21dc08a887080c3130c1be848509020e441e980f900c102060308207042e07ca00fc10b01161a7200dc3d50e0d005605c83d503c60724335401187a6170a005c0810c360f54301400583fa01141d9400380720a3400a80fc800301e403b801f0036004411d80e90002001400183cb07520224058822d02120074028802a800703a40008003001500a60468097015a1daa005c01b0022030c014400580f20eca000c00100f2007c11d82b1005603a400e82c1018a00141d9400180f2007c11d82b100560254074800b00ee006c00881f703d6032c00080d9003a03840f240ad823e234204bc105022a1da2046c7671196046446640698256040c08d8894809b02fc0268779002a1e02026c103023623a2014c077001e0bf41e781fd03d225a2005c09700f201dc00f801100520104120802b045a0074005816e8053025c03c801f056208ec015400b818a07f2003c02b016a01a4020801d009a02dc3be88bb11d6235441f88af11ca06ec14f808d0052002c00380ad01a6105a05bc0b7015a039416340b781f602b2026c01d016e01342da80af0df102de00e877d117623ac46a883f115e239414f808d0052002c003857f01a616d2026c0fb01ca16fa005c029016a02dc0bb81bb001604640758836801702d4475883f11ca039c101829f112e002c026886e817b1d4c0978896804b1df401287d88177007408340b7917603cc075887d00da209a05ac8090e62046405a82af100502d6404811502321ffc47d88028163003c03d815901dd02ae08980af0291017e0a481e100be044c0f1409d801e010404e81848127255c07c8894811f018c00e815480030004146811f0e21017e02f81e08103022c04f862880df08e42df4051818a0b02026c12102dd012602483d107a6177a024c3d1058e004c0ad8061009a196c01d80d11059004e009815f037e033c024806107a2163c0f080b50cb625ac219805101f21b12026c3d100c2163c0f080810cb50126067804100c60f440f0865b0392024c04d81568077003c109827705f9004e0b78013008200ec02681bf00c2033c1e8865b00920782026c041009a172403085f902fa182a026c16f008201342e685c701a2081440d404d80820f5431181e1009217f201dc03b037e045a009c0c70fe20d1c0df8063011e04c405b400f86a2003c02081f506920d3c026400f85f20d3c11a800f06a201bc10c834902de02ec020801301c206e4160816f014e049c050c1530211004e0208204801f003c00982dd06920d3c020804d85820132007c2f5001e0d3c1e683c9045a028410681ed0365004e02082fb124a0bfc055801303ea013611e802a80270134058400f819a0d24008800f01aa004c020813305fe08f405e4133819a00d405840bf91ce23bc08c877e817b00dc033c2c10055010e06e807b00cd008605f8043017a0082097c119112504ae3aa8753002a1d42094c0dd0085049e01c8711020603f2067c3d10bbd02fe05f80cf008501d603a817a824706d409f40678176019a077c07b01760bf2013c02712de03ba00ac2490029047e12380148237092c00a4119849a005208ac2530029044e194801482170ae400a4105848a0052081c255002903ee191801481f308dc00a40e5863e005206fc3250029010e19f804281bb098402140cf84c6010a05fc2e5008502f6173804281770d0c021400d854a0032054c01d0209016e105805a8127031c0b780850af21fc2045c2b3002901ee16d804280cf0ce40214065843a005202dc2f7031d009e0c181da803b02a4013805b003a00544ab802b0552019405e8095011602fa032c62b0bfe1894032857480b7016c00ec0df00ce0074495405b831a016c1a68957012600aa02dc0bb004e031c067805b07a6255c00a8205017a01ec0708566819f255c01540bd822a02f4067875b03521c6a067c0cf03521c7c122871c819f1d74122875e817b))) (q (ReplayFast.packedGroup 4 0x26c0d6836102ae15d42b088f703460022003c0030176001c025400980020022003c001000e01f2004c229058201d446f40078136130c245846909820f4400340038006044c06f8005000f00741634005803a16fa001c001000616bc00e80aa800701f4000c09d0002007400280070012000c0518165021200dc043802a801308440334003800e0074002816f013a0104007800301ea00240058125002e020407880210091002e007800301ea01041368001000a00fc00e816f013a00ec0158029001a01ac00c839303d2004c040800b0111004e0b78021021a004c0af80930c55008607280fb01ee07842b785bb029616f2004c00f000603d40008005030e00241df82df00b600cc14a81a107960662004c00f0006000400280cd00e603240f4801d008200040028007001e000c07a80cd00e60bec1c9821904da05bc04e803b0012005c027803d001705bc005820f0116064c01783e9083a05e444088150612220a005c10d00ae069405b85b48013001400e8041010a020407880ed07860182003c001000a00fc0c3800f00f602c4066807302ca037401040058006027400e8051005600040628009002e080405980410076001c0d1801f03fe014a000c00f06060bf40168001029a015400e80ef00f2003c18180350046020c03b80030582) (q (ReplayFast.packedGroup 3 0x1403180030176164c32e809b0226072416b81570c1a23dc2f140078002018c00e80050006026c114801f0582237c06f86c4800b1b2c001c0010176000c0038005001219bc333837d0172026c02e80270cc617fc47b80c70ff61fcc39981010fed00260008005000e000c05d81c90012002c03186cd01360b5c0ab861111ee1792005c1c90016003c05c800c801f0004047400d8136078a005c01d0399002600080bb03920014003800300121bc437380b900ca078a004c001000a001c00180bb06fa002403181ef0d39002605d81c9003a00040038091000a0f5402f40058002001c00180bb0b5e15fc2e080050392) (ReplayFast.packedGroup 1 0x18005003a00041e88006800b0014001801d0036007400180bb013600440898014800300040a4400780021bca002c001000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13634 : (runProg 6 (evenMask 217) (s13634,get4 s13634 0) p13634).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h64 h69 h84 h92 h96 h108 h111 h120 h124 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u124 (R u92 (R u84 Z1429 84) 92) 124)
  have u90 := (R u124 (R u92 (R u84 Z1435 84) 92) 124)
  have u76 := (R u124 (R u92 (R u84 Z1440 84) 92) 124)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u124 (R u121 Z3045 121) 124) 127)
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u116 := (R (R u124 (R (R (R Z3118 u108 108) u122 122) u123 123) 124) u128 128)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u119 := (R (R u127 (R (R (R Z3258 u111 111) u123 123) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3260 u111 111) u123 123) u125 125) 127) u128 128)
  have u83 := (R u116 (R u92 (R u84 Z1005 84) 92) 116)
  have u82 := (R u116 (R u92 (R u84 Z1011 84) 92) 116)
  have u88 := (R u116 (R u92 (R u84 Z1014 84) 92) 116)
  have u68 := (R u116 (R u92 (R u84 Z1016 84) 92) 116)
  have u87 := (R u119 (R u95 (R u71 Z1175 71) 95) 119)
  have u31 := (R u95 Z1553 95)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u124 (R u116 (R u84 Z2701 84) 116) 124)
  have u114 := (R u124 (R u116 (R u84 Z2707 84) 116) 124)
  have u100 := (R u124 (R u116 (R u84 Z2712 84) 116) 124)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s13634 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7148 u108 108),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u1 Z1666 1),Z3427,(R (R Z5235 u96 96) u100 100)⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),(R Z7430 u108 108),(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,Z1954,Z3757,Z5559⟩,⟨Z631,(R Z2187 u122 122),(R Z4371 u96 96),(R (R Z5825 u114 114) u120 120)⟩,⟨(R (R Z859 u82 82) u83 83),(R u57 Z2521 57),(R (R Z4813 u76 76) u96 96),(R (R (R Z6878 u68 68) u108 108) u111 111)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z7208 u82 82),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1726,Z3521,Z5277⟩,⟨⟨(R u65 Z415 65),(R (R Z7515 u82 82) u88 88),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1992 7),Z3837,(R Z5609 u96 96)⟩,⟨Z679,Z2249,(R (R Z4502 u100 100) u120 120),(R Z6731 u68 68)⟩,⟨Z1076,(R u119 Z2757 119),(R (R (R Z4846 u76 76) u100 100) u120 120),Z6905⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z7287 u108 108) u111 111),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1817 u115 115),Z3589,(R (R Z5376 u90 90) u114 114)⟩,⟨⟨Z484,(R (R Z7639 u88 88) u108 108),Z484,Z484⟩,(R (R Z2077 u100 100) u120 120),(R (R Z4002 u76 76) u100 100),(R (R Z5629 u96 96) u120 120)⟩,⟨Z705,(R u126 Z2377 126),Z4635,(R Z6757 u68 68)⟩,⟨Z1202,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R Z4891 u76 76) u114 114) u120 120),(R Z6964 u83 83)⟩⟩,⟨⟨⟨Z288,(R Z7347 u88 88),Z288,Z288⟩,Z1905,Z3696,(R (R (R Z5451 u91 91) u100 100) u120 120)⟩,⟨⟨Z547,(R (R Z7812 u108 108) u111 111),Z547,Z547⟩,(R u121 Z2121 121),Z4218,(R (R (R Z5699 u100 100) u115 115) u120 120)⟩,⟨Z777,Z2454,(R (R Z4748 u76 76) u120 120),(R (R Z6811 u68 68) u83 83)⟩,⟨(R (R Z1364 u28 28) u31 31),Z3353,(R (R Z4985 u96 96) u114 114),(R Z7049 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z7163 u108 108),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u65 Z1692 65),Z3441,(R Z5239 u96 96)⟩,⟨⟨(R u7 Z337 7),(R (R Z7441 u88 88) u111 111),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1963,Z3780,(R (R Z5589 u96 96) u100 100)⟩,⟨(R Z647 u69 69),Z2196,(R Z4430 u96 96),(R (R Z5840 u114 114) u120 120)⟩,⟨Z1044,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z4828 u76 76) u96 96),(R Z6887 u82 82)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z7227 u88 88),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1759 u100 100) u114 114),Z3531,(R Z5295 u120 120)⟩,⟨⟨(R u65 Z424 65),(R Z7547 u82 82),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u119 (R u71 Z2013 71) 119),Z3861,(R Z5613 u96 96)⟩,⟨Z687,Z2257,(R Z4543 u120 120),(R (R Z6735 u68 68) u83 83)⟩,⟨Z1088,(R u126 Z2806 126),(R (R Z4856 u76 76) u120 120),Z6920⟩⟩,⟨⟨⟨(R Z162 u20 20),Z7300,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1823,Z3596,(R (R Z5400 u90 90) u120 120)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z7678 u108 108),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,(R (R Z2081 u100 100) u120 120),(R Z4023 u76 76),(R (R Z5635 u96 96) u120 120)⟩,⟨(R u7 Z720 7),(R u126 Z2386 126),(R Z4663 u120 120),(R Z6764 u68 68)⟩,⟨(R u57 Z1239 57),(R u126 Z3207 126),(R Z4924 u96 96),(R Z6985 u88 88)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z7379 u108 108),(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1921 u69 69),Z3713,(R (R Z5485 u91 91) u120 120)⟩,⟨⟨Z553,(R (R Z7827 u108 108) u111 111),Z553,Z553⟩,Z2131,(R Z4242 u120 120),(R Z5758 u120 120)⟩,⟨Z799,Z2463,(R (R Z4772 u76 76) u100 100),(R (R Z6832 u68 68) u88 88)⟩,⟨(R u95 Z1475 95),Z3372,(R Z5015 u114 114),(R Z7064 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7184 u108 108),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z1700 65),Z3458,(R (R Z5244 u96 96) u120 120)⟩,⟨⟨(R u7 Z344 7),Z7468,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1972,Z3801,(R (R (R Z5593 u96 96) u100 100) u115 115)⟩,⟨Z653,(R (R (R Z2236 u108 108) u111 111) u123 123),(R Z4443 u96 96),(R Z6715 u68 68)⟩,⟨Z1056,(R (R Z2634 u52 52) u55 55),(R (R (R Z4832 u76 76) u96 96) u114 114),Z6893⟩⟩,⟨⟨⟨(R u1 Z42 1),Z7265,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1764 u100 100) u114 114),Z3550,(R (R (R Z5340 u90 90) u96 96) u100 100)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z7561 u82 82) u108 108) u111 111),(R u65 Z431 65),(R u65 Z431 65)⟩,Z2030,Z3881,(R (R Z5619 u96 96) u114 114)⟩,⟨Z692,Z2310,Z4575,(R Z6743 u68 68)⟩,⟨Z1112,(R u127 (R u119 Z2865 119) 127),(R Z4869 u76 76),Z6927⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z7313 u82 82),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1831,Z3642,(R (R Z5428 u91 91) u120 120)⟩,⟨⟨Z503,(R (R Z7714 u88 88) u108 108),Z503,Z503⟩,(R u57 Z2089 57),(R Z4071 u96 96),(R (R Z5660 u100 100) u120 120)⟩,⟨(R u71 Z742 71),(R u126 Z2393 126),(R Z4711 u120 120),(R Z6786 u68 68)⟩,⟨(R u121 Z1280 121),(R u64 (R u62 Z3278 62) 64),(R (R Z4939 u90 90) u96 96),Z7016⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z7403 u82 82),(R u7 Z302 7),(R u7 Z302 7)⟩,Z1928,Z3733,(R (R Z5503 u91 91) u120 120)⟩,⟨Z561,(R (R Z2161 u46 46) u58 58),(R Z4278 u90 90),(R (R Z5776 u114 114) u120 120)⟩,⟨(R Z808 u96 96),(R (R (R Z2501 u108 108) u111 111) u128 128),(R (R Z4778 u76 76) u114 114),(R (R Z6859 u68 68) u108 108)⟩,⟨(R u95 Z1487 95),Z3382,(R Z5037 u115 115),(R Z7078 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z7195,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1712,Z3501,(R (R Z5255 u100 100) u120 120)⟩,⟨⟨(R (R Z386 u68 68) u88 88),(R (R Z7494 u82 82) u83 83),(R (R Z386 u68 68) u88 88),(R (R Z386 u68 68) u88 88)⟩,(R u7 Z1981 7),Z3809,(R Z5599 u96 96)⟩,⟨(R Z673 u30 30),Z2243,(R Z4474 u100 100),(R (R Z6720 u68 68) u88 88)⟩,⟨(R (R Z1072 u69 69) u87 87),(R (R Z2744 u54 54) u61 61),(R (R Z4839 u76 76) u100 100),(R Z6897 u108 108)⟩⟩,⟨⟨⟨Z88,(R Z7274 u108 108),Z88,Z88⟩,Z1787,Z3568,(R (R Z5345 u90 90) u96 96)⟩,⟨⟨Z456,(R (R Z7614 u83 83) u108 108),Z456,Z456⟩,Z2047,Z3947,(R Z5625 u96 96)⟩,⟨Z701,(R (R Z2342 u111 111) u125 125),Z4594,(R Z6749 u68 68)⟩,⟨(R u7 Z1132 7),(R u57 Z2947 57),(R (R Z4880 u76 76) u120 120),Z6941⟩⟩,⟨⟨⟨Z268,Z7337,Z268,Z268⟩,Z1879,Z3675,(R (R Z5435 u91 91) u96 96)⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z7798,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,(R u121 Z2112 121),(R Z4203 u96 96),(R Z5680 u100 100)⟩,⟨Z761,(R Z2422 u63 63),(R Z4742 u76 76),(R (R (R Z6795 u68 68) u82 82) u88 88)⟩,⟨(R (R Z1313 u30 30) u58 58),Z3319,(R Z4981 u96 96),(R Z7027 u108 108)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z7408 u82 82) u111 111),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1949 u46 46) u54 54),Z3741,(R (R Z5518 u96 96) u120 120)⟩,⟨Z609,Z2180,(R (R Z4322 u91 91) u100 100),(R Z5799 u120 120)⟩,⟨(R u1 Z817 1),(R (R Z2506 u108 108) u128 128),(R (R (R Z4793 u76 76) u90 90) u114 114),(R (R Z6866 u68 68) u111 111)⟩,⟨(R u126 Z1546 126),Z3390,(R (R Z5209 u91 91) u96 96),(R Z7121 u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z7153,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u1 Z1672 1),Z3428,(R Z5236 u96 96)⟩,⟨⟨Z334,(R Z7431 u111 111),Z334,Z334⟩,Z1957,Z3763,(R Z5569 u120 120)⟩,⟨Z635,(R (R Z2188 u108 108) u122 122),(R Z4411 u120 120),(R (R Z5829 u115 115) u120 120)⟩,⟨Z882,(R u57 Z2524 57),(R Z4819 u76 76),Z6884⟩⟩,⟨⟨⟨Z35,(R (R Z7211 u82 82) u108 108),Z35,Z35⟩,Z1729,Z3524,Z5278⟩,⟨⟨(R u65 Z418 65),(R (R (R Z7518 u82 82) u88 88) u108 108),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1995 7),Z3839,(R Z5610 u96 96)⟩,⟨Z680,Z2251,Z4515,(R Z6732 u68 68)⟩,⟨Z1077,(R u119 Z2758 119),(R Z4849 u76 76),(R Z6906 u88 88)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z7293 u82 82),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1819,Z3593,(R (R Z5379 u90 90) u120 120)⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z7668,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R Z2078 u100 100),(R Z4010 u76 76),(R (R Z5632 u96 96) u114 114)⟩,⟨(R u7 Z710 7),(R u126 Z2380 126),(R Z4639 u120 120),(R Z6759 u68 68)⟩,⟨(R Z1203 u20 20),(R u57 Z3032 57),(R (R (R Z4895 u76 76) u115 115) u120 120),Z6975⟩⟩,⟨⟨⟨Z290,Z7370,Z290,Z290⟩,Z1914,Z3707,(R (R Z5461 u91 91) u120 120)⟩,⟨⟨Z548,(R Z7819 u108 108),Z548,Z548⟩,(R u121 Z2123 121),Z4227,(R (R Z5702 u100 100) u120 120)⟩,⟨Z780,Z2459,(R (R Z4768 u76 76) u90 90),(R (R (R Z6814 u68 68) u83 83) u108 108)⟩,⟨Z1447,Z3355,(R (R Z4986 u96 96) u115 115),Z7060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7167 u108 108) u111 111),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u65 Z1694 65),Z3454,(R Z5240 u96 96)⟩,⟨⟨(R u7 Z339 7),Z7461,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1966,Z3782,(R (R Z5590 u96 96) u100 100)⟩,⟨(R Z649 u69 69),Z2198,(R Z4431 u96 96),(R Z5847 u120 120)⟩,⟨Z1046,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z4829 u76 76) u96 96),(R Z6888 u83 83)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z7241 u88 88),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1760 u100 100),Z3533,(R (R Z5304 u115 115) u120 120)⟩,⟨⟨(R u65 Z427 65),(R (R Z7548 u82 82) u108 108),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z2016 71),Z3866,(R (R Z5614 u96 96) u120 120)⟩,⟨Z689,Z2260,Z4554,(R (R Z6737 u68 68) u88 88)⟩,⟨(R (R Z1100 u30 30) u54 54),(R u126 Z2807 126),(R Z4861 u76 76),Z6924⟩⟩,⟨⟨⟨(R Z164 u20 20),Z7301,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1825,Z3613,(R (R Z5412 u90 90) u120 120)⟩,⟨⟨(R Z491 u90 90),(R Z7705 u88 88),(R Z491 u90 90),(R Z491 u90 90)⟩,(R (R Z2082 u100 100) u120 120),(R (R Z4030 u76 76) u115 115),(R (R (R Z5638 u96 96) u114 114) u115 115)⟩,⟨(R u7 Z723 7),(R u126 Z2388 126),(R Z4679 u114 114),(R (R Z6775 u68 68) u108 108)⟩,⟨(R u57 Z1242 57),(R u126 Z3208 126),Z4927,(R (R Z6988 u88 88) u108 108)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z7384 u108 108),(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1923 u69 69),Z3715,(R (R Z5489 u91 91) u115 115)⟩,⟨⟨Z555,(R Z7833 u108 108),Z555,Z555⟩,Z2136,(R Z4243 u120 120),Z5761⟩,⟨(R (R Z805 u76 76) u96 96),(R u64 Z2464 64),(R Z4774 u76 76),(R (R (R Z6835 u68 68) u88 88) u108 108)⟩,⟨(R u95 Z1476 95),Z3373,Z5022,Z7074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7188 u82 82),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z1701 65),Z3471,(R Z5248 u100 100)⟩,⟨⟨(R u71 Z362 71),Z7469,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1974,Z3805,(R (R Z5594 u96 96) u100 100)⟩,⟨Z654,(R (R (R Z2238 u108 108) u111 111) u123 123),(R (R Z4447 u96 96) u114 114),(R Z6716 u68 68)⟩,⟨Z1058,Z2719,(R (R (R Z4833 u76 76) u96 96) u115 115),Z6894⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7268 u108 108),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1765,Z3563,(R (R Z5342 u90 90) u96 96)⟩,⟨⟨Z440,(R Z7605 u83 83),Z440,Z440⟩,Z2041,(R Z3895 u76 76),(R (R Z5620 u96 96) u115 115)⟩,⟨Z693,(R (R Z2318 u46 46) u61 61),(R Z4578 u120 120),(R (R Z6744 u68 68) u108 108)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R u119 (R (R Z2874 u87 87) u115 115) 119) u120 120),(R Z4872 u76 76),(R Z6928 u108 108)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z7325 u83 83),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1833,Z3645,(R (R (R Z5431 u91 91) u96 96) u100 100)⟩,⟨⟨Z512,(R (R Z7715 u88 88) u111 111),Z512,Z512⟩,(R u57 Z2091 57),Z4107,(R (R Z5669 u100 100) u120 120)⟩,⟨(R u95 (R u71 Z745 71) 95),(R u126 Z2394 126),(R Z4734 u76 76),(R Z6788 u68 68)⟩,⟨(R (R Z1282 u90 90) u91 91),(R u64 (R u62 Z3279 62) 64),(R (R Z4946 u90 90) u114 114),Z7017⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z7404 u82 82),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1931,Z3737,(R (R Z5509 u96 96) u100 100)⟩,⟨Z564,(R (R Z2162 u46 46) u58 58),(R (R Z4303 u90 90) u120 120),(R (R Z5780 u115 115) u120 120)⟩,⟨(R (R Z809 u76 76) u96 96),(R (R (R Z2503 u108 108) u111 111) u128 128),(R (R Z4779 u76 76) u115 115),(R (R Z6860 u68 68) u111 111)⟩,⟨(R Z1498 u125 125),Z3384,(R Z5039 u120 120),(R (R Z7091 u82 82) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7198 u108 108),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1714,Z3505,Z5261⟩,⟨⟨Z387,(R Z7505 u82 82),Z387,Z387⟩,(R u7 Z1984 7),Z3823,(R Z5601 u96 96)⟩,⟨(R (R Z675 u30 30) u46 46),Z2244,(R Z4478 u100 100),(R Z6723 u68 68)⟩,⟨(R (R Z1073 u69 69) u87 87),(R u119 Z2748 119),(R (R Z4842 u76 76) u100 100),(R Z6898 u111 111)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z7275 u111 111),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1814 u100 100) u115 115),Z3569,(R (R Z5348 u90 90) u96 96)⟩,⟨⟨Z459,(R (R Z7623 u83 83) u108 108),Z459,Z459⟩,Z2052,(R Z3982 u76 76),(R (R Z5626 u96 96) u114 114)⟩,⟨Z702,(R (R Z2344 u111 111) u125 125),(R Z4610 u120 120),(R (R Z6750 u68 68) u82 82)⟩,⟨(R u7 Z1135 7),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4883 u76 76) u114 114),(R Z6942 u108 108)⟩⟩,⟨⟨⟨Z269,Z7338,Z269,Z269⟩,Z1883,Z3677,(R (R Z5436 u91 91) u96 96)⟩,⟨⟨(R Z541 u76 76),(R Z7799 u108 108),(R Z541 u76 76),(R Z541 u76 76)⟩,(R u121 Z2115 121),(R Z4206 u100 100),(R (R Z5684 u100 100) u120 120)⟩,⟨Z770,(R Z2425 u63 63),(R Z4744 u76 76),(R (R Z6798 u68 68) u82 82)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z3326,(R Z4982 u96 96),(R (R Z7031 u108 108) u111 111)⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z7416 u83 83),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1951,Z3750,(R Z5525 u100 100)⟩,⟨Z620,(R (R Z2183 u108 108) u122 122),(R Z4343 u91 91),(R (R Z5808 u115 115) u120 120)⟩,⟨(R u1 Z823 1),Z2507,(R (R (R Z4796 u76 76) u90 90) u120 120),(R (R Z6870 u68 68) u108 108)⟩,⟨(R u127 (R u95 Z1595 95) 127),Z3413,(R Z5214 u91 91),(R (R Z7124 u88 88) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z7154 u108 108),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1680,Z3430,(R Z5237 u96 96)⟩,⟨⟨(R u7 Z335 7),(R Z7437 u88 88),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1961,Z3775,(R (R Z5587 u96 96) u100 100)⟩,⟨Z644,Z2189,(R (R Z4422 u96 96) u100 100),(R Z5832 u120 120)⟩,⟨(R Z938 u20 20),(R u121 Z2551 121),(R (R Z4823 u76 76) u120 120),Z6885⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z7220 u83 83),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1743,Z3527,(R Z5282 u120 120)⟩,⟨⟨(R u65 Z421 65),(R Z7539 u82 82),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u71 Z2007 71),Z3840,(R (R Z5611 u96 96) u114 114)⟩,⟨Z681,Z2253,Z4523,(R Z6733 u68 68)⟩,⟨Z1079,(R u119 Z2761 119),(R Z4852 u76 76),Z6910⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z7295,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1820,Z3594,(R (R Z5387 u90 90) u120 120)⟩,⟨⟨(R Z488 u76 76),(R Z7669 u108 108),(R Z488 u76 76),(R Z488 u76 76)⟩,(R (R Z2079 u100 100) u120 120),(R Z4014 u76 76),(R (R Z5633 u96 96) u115 115)⟩,⟨(R u7 Z714 7),(R u126 Z2382 126),(R Z4651 u114 114),(R (R Z6760 u68 68) u108 108)⟩,⟨(R Z1205 u20 20),(R u57 Z3033 57),(R Z4921 u90 90),Z6976⟩⟩,⟨⟨⟨Z293,Z7377,Z293,Z293⟩,(R Z1919 u69 69),Z3710,(R Z5466 u91 91)⟩,⟨⟨Z550,(R Z7823 u108 108),Z550,Z550⟩,(R u121 Z2126 121),(R Z4230 u114 114),(R Z5714 u120 120)⟩,⟨Z784,Z2461,(R (R Z4769 u76 76) u91 91),(R (R Z6818 u68 68) u88 88)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z3357,(R (R Z4988 u96 96) u120 120),Z7061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z7181,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z1695 65),Z3455,(R (R Z5242 u96 96) u115 115)⟩,⟨⟨(R u7 Z340 7),Z7463,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1969,Z3783,(R (R Z5591 u96 96) u100 100)⟩,⟨(R Z651 u69 69),Z2207,(R Z4434 u96 96),(R Z6713 u68 68)⟩,⟨Z1049,(R (R Z2585 u54 54) u58 58),(R (R Z4830 u76 76) u96 96),Z6889⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z7244 u88 88) u108 108),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z1761 u100 100) u114 114),Z3534,(R Z5307 u120 120)⟩,⟨⟨(R u65 Z428 65),(R (R Z7554 u82 82) u111 111),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u119 (R u71 Z2019 71) 119),Z3868,(R Z5617 u96 96)⟩,⟨Z690,(R Z2267 u60 60),Z4562,(R Z6740 u68 68)⟩,⟨(R (R Z1101 u30 30) u54 54),(R u126 Z2818 126),(R (R Z4862 u76 76) u114 114),Z6925⟩⟩,⟨⟨⟨(R Z166 u20 20),Z7302,(R Z166 u20 20),(R Z166 u20 20)⟩,Z1827,Z3620,(R (R Z5418 u91 91) u96 96)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z7708 u88 88) u108 108),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,Z2083,(R (R Z4038 u76 76) u120 120),(R (R (R Z5640 u96 96) u114 114) u120 120)⟩,⟨(R u71 Z736 71),(R u126 Z2390 126),(R (R Z4683 u114 114) u120 120),(R (R Z6779 u68 68) u82 82)⟩,⟨(R u57 Z1248 57),(R u126 Z3209 126),Z4928,Z7009⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z7385 u111 111),(R Z297 u69 69),(R Z297 u69 69)⟩,Z1924,Z3716,(R (R Z5491 u91 91) u120 120)⟩,⟨⟨Z557,(R (R Z7837 u108 108) u111 111),Z557,Z557⟩,(R (R Z2157 u46 46) u58 58),(R (R Z4263 u90 90) u96 96),(R Z5765 u120 120)⟩,⟨(R Z806 u76 76),Z2472,(R Z4775 u76 76),(R Z6856 u68 68)⟩,⟨(R u95 Z1484 95),Z3375,Z5029,Z7075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7190,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z1703 65),Z3472,(R Z5249 u100 100)⟩,⟨⟨(R u71 Z364 71),(R Z7470 u108 108),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1975,Z3806,(R (R (R Z5595 u96 96) u100 100) u120 120)⟩,⟨Z657,(R (R Z2239 u108 108) u123 123),(R Z4454 u96 96),(R (R Z6717 u68 68) u82 82)⟩,⟨Z1067,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z4835 u76 76) u96 96) u120 120),Z6895⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7272,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1771,Z3564,(R (R Z5343 u90 90) u96 96)⟩,⟨⟨Z452,(R (R Z7608 u83 83) u108 108),Z452,Z452⟩,Z2042,Z3931,(R Z5621 u96 96)⟩,⟨Z699,(R (R Z2319 u46 46) u61 61),(R Z4579 u120 120),(R (R Z6745 u68 68) u111 111)⟩,⟨(R Z1127 u82 82),(R u57 Z2945 57),(R (R Z4873 u76 76) u120 120),Z6938⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z7332 u88 88),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1836,Z3651,(R (R Z5433 u91 91) u96 96)⟩,⟨⟨Z514,(R (R Z7723 u88 88) u108 108),Z514,Z514⟩,(R u57 Z2095 57),(R Z4111 u120 120),(R Z5676 u100 100)⟩,⟨(R u95 (R u71 Z748 71) 95),Z2402,(R (R Z4736 u76 76) u91 91),(R (R Z6789 u68 68) u108 108)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R u64 (R u62 Z3280 62) 64),Z4972,(R Z7018 u108 108)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z7405 u82 82),(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1945 u46 46) u54 54),Z3738,(R Z5512 u96 96)⟩,⟨(R Z569 u28 28),Z2167,(R (R Z4318 u91 91) u96 96),(R Z5783 u120 120)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R Z2504 u111 111) u128 128),(R (R Z4781 u76 76) u120 120),(R Z6864 u68 68)⟩,⟨(R u126 Z1535 126),Z3385,(R (R Z5195 u90 90) u96 96),(R Z7100 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7203 u82 82),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1723,Z3517,Z5268⟩,⟨⟨(R u1 Z389 1),(R (R Z7508 u82 82) u108 108),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1986 7),Z3830,(R (R Z5605 u96 96) u120 120)⟩,⟨(R (R Z676 u30 30) u46 46),Z2246,(R Z4486 u100 100),(R Z6724 u68 68)⟩,⟨(R Z1074 u69 69),(R u119 Z2749 119),(R (R (R Z4843 u76 76) u100 100) u114 114),Z6902⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z7279 u108 108),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1815 u100 100) u115 115),Z3570,(R (R (R Z5349 u90 90) u96 96) u120 120)⟩,⟨⟨Z462,(R (R (R Z7627 u83 83) u108 108) u111 111),Z462,Z462⟩,Z2058,(R (R Z3998 u76 76) u96 96),(R (R Z5627 u96 96) u115 115)⟩,⟨Z703,(R (R Z2345 u111 111) u125 125),Z4623,(R (R Z6753 u68 68) u88 88)⟩,⟨(R u7 Z1141 7),(R u121 Z2961 121),(R (R Z4884 u76 76) u115 115),(R Z6943 u111 111)⟩⟩,⟨⟨⟨Z270,(R Z7340 u111 111),Z270,Z270⟩,Z1897,Z3679,(R (R (R Z5438 u91 91) u96 96) u115 115)⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z7800 u111 111),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,(R u121 Z2117 121),(R Z4207 u100 100),(R (R Z5690 u100 100) u120 120)⟩,⟨Z771,(R Z2426 u63 63),(R (R Z4745 u76 76) u114 114),(R (R Z6799 u68 68) u82 82)⟩,⟨Z1355,Z3351,(R Z4983 u96 96),Z7038⟩⟩,⟨⟨⟨(R u71 Z329 71),(R Z7418 u83 83),(R u71 Z329 71),(R u71 Z329 71)⟩,Z1952,Z3754,(R (R Z5529 u100 100) u120 120)⟩,⟨Z625,(R (R Z2185 u108 108) u122 122),(R (R Z4358 u91 91) u120 120),(R Z5817 u114 114)⟩,⟨(R u65 Z854 65),(R u57 Z2509 57),(R (R Z4806 u76 76) u91 91),(R (R Z6874 u68 68) u108 108)⟩,⟨(R (R u95 (R (R Z1600 u87 87) u91 91) 95) u96 96),Z3422,(R Z5215 u91 91),Z7145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z7155 u111 111),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u65 Z1689 65),Z3433,(R Z5238 u96 96)⟩,⟨⟨(R u7 Z336 7),(R (R Z7440 u88 88) u108 108),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1962,Z3778,(R (R Z5588 u96 96) u100 100)⟩,⟨(R Z646 u69 69),Z2194,(R Z4427 u96 96),(R (R Z5838 u114 114) u115 115)⟩,⟨(R Z940 u20 20),(R (R Z2556 u114 114) u115 115),(R (R (R Z4826 u76 76) u96 96) u100 100),Z6886⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z7222 u83 83),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1756,Z3530,(R Z5289 u120 120)⟩,⟨⟨(R u65 Z422 65),(R (R Z7542 u82 82) u108 108),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z2010 71),Z3854,(R (R Z5612 u96 96) u115 115)⟩,⟨Z686,Z2255,(R Z4531 u114 114),(R (R Z6734 u68 68) u82 82)⟩,⟨Z1082,(R Z2770 u125 125),(R (R Z4853 u76 76) u114 114),(R Z6913 u108 108)⟩⟩,⟨⟨⟨Z156,Z7299,Z156,Z156⟩,Z1822,Z3595,(R (R Z5394 u90 90) u120 120)⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z7673,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,(R Z2080 u120 120),(R Z4022 u76 76),(R Z5634 u96 96)⟩,⟨(R u7 Z716 7),(R u126 Z2384 126),Z4659,(R (R Z6761 u68 68) u111 111)⟩,⟨Z1235,(R u57 Z3034 57),(R Z4922 u91 91),(R Z6978 u108 108)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z7378,(R Z294 u69 69),(R Z294 u69 69)⟩,(R Z1920 u69 69),Z3712,(R (R Z5470 u91 91) u120 120)⟩,⟨⟨Z551,(R Z7824 u111 111),Z551,Z551⟩,(R u121 Z2128 121),(R Z4231 u114 114),(R (R Z5740 u114 114) u120 120)⟩,⟨Z788,(R u64 Z2462 64),(R (R Z4771 u76 76) u96 96),(R (R Z6831 u68 68) u88 88)⟩,⟨(R (R Z1472 u30 30) u61 61),Z3359,(R (R Z4999 u100 100) u120 120),Z7063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z7182,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z1698 65),Z3456,(R Z5243 u96 96)⟩,⟨⟨(R u7 Z341 7),(R Z7464 u108 108),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1971,Z3784,(R (R (R Z5592 u96 96) u100 100) u114 114)⟩,⟨Z652,Z2213,(R Z4439 u96 96),(R Z6714 u68 68)⟩,⟨Z1054,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z4831 u76 76) u96 96),(R Z6890 u88 88)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z7245 u88 88) u111 111),(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1762 u100 100) u114 114),Z3545,(R (R (R Z5324 u90 90) u91 91) u120 120)⟩,⟨⟨(R u65 Z430 65),(R (R Z7557 u82 82) u108 108),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u119 (R u71 Z2022 71) 119),Z3875,(R Z5618 u96 96)⟩,⟨Z691,Z2295,Z4563,(R Z6741 u68 68)⟩,⟨Z1110,(R (R Z2821 u114 114) u120 120),(R (R Z4865 u76 76) u120 120),Z6926⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z7303 u108 108),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1829,Z3627,(R Z5424 u91 91)⟩,⟨⟨Z500,(R Z7713 u88 88),Z500,Z500⟩,(R u57 Z2086 57),(R (R Z4039 u76 76) u120 120),(R (R Z5647 u96 96) u120 120)⟩,⟨(R u95 (R u71 Z739 71) 95),(R u126 Z2391 126),(R Z4710 u120 120),(R (R Z6782 u68 68) u88 88)⟩,⟨(R u121 Z1279 121),(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128),Z4930,(R Z7012 u108 108)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z7388 u108 108),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1925,Z3732,(R (R (R Z5496 u91 91) u114 114) u120 120)⟩,⟨⟨Z559,(R (R Z7843 u108 108) u111 111),Z559,Z559⟩,(R (R Z2159 u46 46) u58 58),(R (R Z4266 u90 90) u100 100),(R Z5771 u120 120)⟩,⟨(R (R Z807 u76 76) u96 96),Z2495,(R Z4777 u76 76),(R Z6858 u68 68)⟩,⟨(R u95 Z1485 95),Z3378,(R Z5036 u114 114),Z7077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z7191 u88 88),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z1704 65),Z3498,(R Z5250 u100 100)⟩,⟨⟨(R u71 Z369 71),(R Z7479 u108 108),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1977,Z3808,(R Z5598 u96 96)⟩,⟨Z663,(R (R (R Z2240 u108 108) u111 111) u123 123),(R Z4455 u96 96),(R Z6719 u68 68)⟩,⟨(R (R Z1070 u69 69) u87 87),(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R Z4838 u76 76) u100 100),Z6896⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7273,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1773,Z3566,(R (R Z5344 u90 90) u96 96)⟩,⟨⟨Z453,(R Z7613 u83 83),Z453,Z453⟩,Z2044,Z3939,(R (R Z5622 u96 96) u120 120)⟩,⟨Z700,(R (R Z2320 u46 46) u61 61),Z4590,(R Z6748 u68 68)⟩,⟨(R (R Z1128 u82 82) u88 88),(R u57 Z2946 57),(R Z4876 u76 76),Z6939⟩⟩,⟨⟨⟨Z247,Z7336,Z247,Z247⟩,Z1871,Z3670,(R (R Z5434 u91 91) u96 96)⟩,⟨⟨Z515,(R (R (R Z7727 u88 88) u108 108) u111 111),Z515,Z515⟩,(R u57 Z2097 57),(R Z4202 u96 96),(R (R Z5677 u100 100) u120 120)⟩,⟨Z758,Z2412,(R (R Z4738 u76 76) u96 96),(R (R Z6794 u68 68) u82 82)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z3317,(R (R Z4979 u96 96) u100 100),(R Z7019 u111 111)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z7407 u82 82) u108 108),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1948 u46 46) u54 54),Z3739,(R Z5514 u96 96)⟩,⟨Z599,Z2171,(R (R Z4319 u91 91) u96 96),(R Z5793 u120 120)⟩,⟨(R u1 Z814 1),(R (R (R Z2505 u108 108) u111 111) u128 128),(R (R (R Z4786 u76 76) u90 90) u96 96),(R (R Z6865 u68 68) u108 108)⟩,⟨(R u126 Z1536 126),Z3386,(R Z5198 u90 90),(R (R Z7103 u83 83) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z7204 u82 82) u88 88),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1724,Z3519,(R Z5274 u120 120)⟩,⟨⟨(R u1 Z398 1),(R (R Z7509 u82 82) u111 111),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1990 7),Z3833,(R Z5608 u96 96)⟩,⟨(R (R Z677 u30 30) u46 46),Z2247,(R Z4498 u100 100),(R (R Z6727 u68 68) u108 108)⟩,⟨(R (R Z1075 u69 69) u87 87),Z2755,(R (R Z4845 u76 76) u100 100),(R Z6903 u82 82)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z7283 u108 108),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1816 u100 100) u115 115),Z3572,(R (R (R Z5360 u90 90) u100 100) u120 120)⟩,⟨⟨Z464,(R Z7636 u88 88),Z464,Z464⟩,Z2071,(R (R Z3999 u76 76) u96 96),(R Z5628 u96 96)⟩,⟨Z704,(R Z2346 u125 125),(R Z4630 u115 115),(R Z6756 u68 68)⟩,⟨Z1197,(R u121 Z2963 121),(R (R Z4886 u76 76) u120 120),(R (R Z6955 u82 82) u108 108)⟩⟩,⟨⟨⟨Z287,(R Z7346 u88 88),Z287,Z287⟩,Z1899,Z3691,(R (R (R Z5440 u91 91) u96 96) u120 120)⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z7808 u108 108),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,(R u121 Z2119 121),Z4214,(R (R (R Z5695 u100 100) u114 114) u120 120)⟩,⟨Z774,(R Z2427 u63 63),(R (R Z4746 u76 76) u115 115),(R (R (R Z6802 u68 68) u82 82) u108 108)⟩,⟨Z1361,Z3352,(R Z4984 u96 96),Z7046⟩⟩,⟨⟨⟨(R u71 Z331 71),Z7427,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1953,Z3756,Z5544⟩,⟨Z628,(R (R Z2186 u108 108) u122 122),(R (R Z4359 u91 91) u120 120),(R Z5820 u120 120)⟩,⟨(R u65 Z856 65),(R u57 Z2512 57),(R (R (R Z4810 u76 76) u91 91) u120 120),(R (R Z6875 u68 68) u111 111)⟩,⟨(R u64 Z1626 64),Z3425,(R (R Z5219 u91 91) u120 120),Z7147⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13634 ok13634)
