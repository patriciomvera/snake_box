import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s37331 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3277083) (lf 8781316786604770230280) (lf 155653)) (node (lf 106113677893777) (lf 109960223064122) (lf 12349292570) (lf 106113677893777)) (node (lf 97322144410151951708749891) (lf 1080990361923141672) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 123710025162959) (lf 918839882200645690) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 106507) (lf 3457357) (lf 7453367386077380771848) (lf 106507)) (node (lf 22542605918217) (lf 1117010364392734806) (lf 7305766427282834440228) (lf 22542605918217)) (node (lf 1646665) (lf 7896161321232462676012) (lf 1646665) (lf 1646665)) (node (lf 15504007367) (lf 1144039658134208570) (lf 15504007367) (lf 15504007367))) (node (node (lf 10134659219) (lf 3506553) (lf 6272568606372032331796) (lf 10134659219)) (node (lf 35737416605713) (lf 864776894657544220) (lf 107763951239216) (lf 35737416605713)) (node (lf 14430150867) (lf 1144019866924613684) (lf 14430150867) (lf 14430150867)) (node (lf 140203907735783) (lf 8855392028460266979400) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 85232590831888008332066826) (lf 100064618266676) (lf 8191093041535610290198) (lf 85232590831888008332066826)) (node (lf 16711688377) (lf 126450682724392) (lf 16711688377) (lf 16711688377)) (node (lf 53332287332425) (lf 1144046255204073524) (lf 53332287332425) (lf 53332287332425)) (node (lf 16712130745) (lf 9150566962934502342742) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1204363) (lf 3408169) (lf 7231817306008113594376) (lf 1204363)) (node (lf 87650737709102135901454371) (lf 128649974464523) (lf 90170691190816) (lf 87650737709102135901454371)) (node (lf 46734412161093) (lf 1035922479140732972) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843297) (lf 1026930672914726970) (lf 1843297) (lf 1843297))) (node (node (lf 112710479126669) (lf 3440987) (lf 5682263784414951669772) (lf 112710479126669)) (node (lf 1053937981793255562) (lf 1144040758250029158) (lf 7453250308979743342630) (lf 1053937981793255562)) (node (lf 14564270217) (lf 9150593961442522431532) (lf 14564270217) (lf 14564270217)) (node (lf 16175112393) (lf 9150485886046581620800) (lf 16175112393) (lf 16175112393))) (node (node (lf 14295408787) (lf 131950455947275) (lf 6051252713483388846100) (lf 14295408787)) (node (lf 1080969475564880044) (lf 8043645193033766928412) (lf 909835988728627270) (lf 1080969475564880044)) (node (lf 1531270608053633044) (lf 1035940071326974004) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 202317723713584) (lf 8412724213885960978504) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1946378253) (lf 117656804573236) (lf 7453277321781414592534) (lf 1946378253)) (node (lf 434221) (lf 119852807700520) (lf 434221) (lf 434221)) (node (lf 14564384969) (lf 7896071254737473241142) (lf 14564384969) (lf 14564384969)) (node (lf 1148553160883421374) (lf 8634085152666482901082) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 4630683653) (lf 3309873) (lf 6494001586253917896712) (lf 4630683653)) (node (lf 55528088969221) (lf 1008911878707740736) (lf 108862389141536) (lf 55528088969221)) (node (lf 125908377182341) (lf 981879282807029804) (lf 125908377182341) (lf 125908377182341)) (node (lf 7181492323) (lf 981901273039798330) (lf 7181492323) (lf 7181492323))) (node (node (lf 1302673) (lf 3359079) (lf 6051252709085342334988) (lf 1302673)) (node (lf 11611234445) (lf 7527046286976412385308) (lf 104464745218086) (lf 11611234445)) (node (lf 1679437) (lf 981884780365135924) (lf 1679437) (lf 1679437)) (node (lf 1630363545428901930) (lf 9371900858127027437632) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 10805764245) (lf 1116978478555529244) (lf 891813891221798932) (lf 10805764245)) (node (lf 3557072917) (lf 8634058096983858167836) (lf 7969885257028256448574) (lf 3557072917)) (node (lf 47834326425623) (lf 1026938369496236084) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023603) (lf 9372062992111659581512) (lf 2023603) (lf 2023603))) (node (node (lf 4228128799) (lf 128649974415367) (lf 8191246163922941165590) (lf 4228128799)) (node (lf 140200686117047) (lf 1053947873035026472) (lf 140200686117047) (lf 140200686117047)) (node (lf 1558297154224275482) (lf 8633995060882726027318) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3547567) (lf 9371972933313251541088) (lf 3547567) (lf 3547567)))) (node (node (node (lf 581639) (lf 3547567) (lf 7305703361494888349704) (lf 581639)) (node (lf 56628540153895) (lf 1144024265575612488) (lf 828755800930730020) (lf 56628540153895)) (node (lf 56630687883331) (lf 8633941012189639344172) (lf 56630687883331) (lf 56630687883331)) (node (lf 195719848296484) (lf 1026940568519524410) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 3288473613) (lf 3457393) (lf 972878683977744396) (lf 3288473613)) (node (lf 7449600047) (lf 963856087936040988) (lf 7453277332776530870314) (lf 7449600047)) (node (lf 7449731143) (lf 126450682773556) (lf 7449731143) (lf 7449731143)) (node (lf 1679533) (lf 9371954901322555981888) (lf 1679533) (lf 1679533))) (node (node (lf 12416458889) (lf 125353386082344) (lf 6125012669280108625942) (lf 12416458889)) (node (lf 135802505339063) (lf 1008900880973791272) (lf 130855037943876) (lf 135802505339063)) (node (lf 118211661586583) (lf 1080987063388209204) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114800375) (lf 8486484175180238897236) (lf 17114800375) (lf 17114800375))) (node (node (lf 14966579351) (lf 900819990092513334) (lf 7231871359099246788634) (lf 14966579351)) (node (lf 106115691389089) (lf 1026937269984591912) (lf 106115691389089) (lf 106115691389089)) (node (lf 69825498701915) (lf 8855419040162426601526) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293455) (lf 5682227753418909384712) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 548875) (lf 3244321) (lf 6493929528659879837704) (lf 548875)) (node (lf 15100813457) (lf 117656804573242) (lf 107762474844186) (lf 15100813457)) (node (lf 15235326147) (lf 1144042956669141032) (lf 15235326147) (lf 15235326147)) (node (lf 140202833862815) (lf 1008911876090232890) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 1155211) (lf 3424597) (lf 108860778528776) (lf 1155211)) (node (lf 1333088032240467976) (lf 1117012563415990362) (lf 7453367401470543560740) (lf 1333088032240467976)) (node (lf 48933166948361) (lf 9150539918246993887276) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781959) (lf 1144042956669141050) (lf 16577781959) (lf 16577781959))) (node (node (lf 10403111059) (lf 3416479) (lf 82473304375316) (lf 10403111059)) (node (lf 62125695639569) (lf 963856087936090140) (lf 8191246178216592326704) (lf 62125695639569)) (node (lf 14698602707) (lf 981894675969933364) (lf 14698602707) (lf 14698602707)) (node (lf 140203773485263) (lf 8412679177889687191624) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 120407060603027) (lf 9060171828) (lf 7231871356900223533078) (lf 120407060603027)) (node (lf 3959775259) (lf 139646432870440) (lf 3959775259) (lf 3959775259)) (node (lf 12691792317210438565960) (lf 918834384642457654) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 69826438225983) (lf 8855446079352376918102) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1597587) (lf 3162411) (lf 8781343808202534502408) (lf 1597587)) (node (lf 15235063971) (lf 136348502523962) (lf 7453232291282698944544) (lf 15235063971)) (node (lf 55531042086981) (lf 1144008871808237612) (lf 55531042086981) (lf 55531042086981)) (node (lf 193520556818464) (lf 1117002666804314170) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 6346382602072256233604) (lf 3375457) (lf 6124994649384040972300) (lf 6346382602072256233604)) (node (lf 26941055131661) (lf 1144050653854679160) (lf 7305703377987562766374) (lf 26941055131661)) (node (lf 58829979623499) (lf 9371972904725949218860) (lf 58829979623499) (lf 58829979623499)) (node (lf 136355549855972) (lf 8043699256020504772672) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 954848892909928580) (lf 774704900767711243) (lf 6493992585651732906004) (lf 954848892909928580)) (node (lf 1080969475564863632) (lf 8633941003393546321948) (lf 1071965575314260038) (lf 1080969475564863632)) (node (lf 119311307415701) (lf 1144026463994478644) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175194289) (lf 9150593976835685220424) (lf 16175194289) (lf 16175194289))) (node (node (lf 88521223397525) (lf 119852807651339) (lf 8781442895090918227990) (lf 88521223397525)) (node (lf 35738356244535) (lf 128649974464552) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101272277) (lf 8486367065097252634678) (lf 15101272277) (lf 15101272277)) (node (lf 3219847) (lf 8486529214475047567450) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074084997) (lf 3506485) (lf 7453232278088559411208) (lf 11074084997)) (node (lf 125905692565667) (lf 1116998269764829248) (lf 118757993938976) (lf 125905692565667)) (node (lf 8412670170696942895236) (lf 1053936877918699564) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369789635) (lf 1080980466318344250) (lf 15369789635) (lf 15369789635))) (node (node (lf 1433739) (lf 3539303) (lf 828752500785184780) (lf 1433739)) (node (lf 11611185293) (lf 8264916049926136627228) (lf 107763280150566) (lf 11611185293)) (node (lf 1495237412451287052) (lf 1053942375476805684) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15772246187) (lf 8855401031261475225664) (lf 15772246187) (lf 15772246187))) (node (node (lf 10805764233) (lf 9060122664) (lf 1071957876316946452) (lf 10805764233)) (node (lf 34638307581975) (lf 9371954881531346681884) (lf 8191264200311683235902) (lf 34638307581975)) (node (lf 103367511432038939215151126) (lf 1117010363385823284) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135255098540210) (lf 9371909871923351961676) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 6375596059) (lf 131950455947316) (lf 122055857782806) (lf 6375596059)) (node (lf 864796144030826654) (lf 963880277192015912) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122610245066955) (lf 9371900852629469298742) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227913) (lf 9150666047623862812768) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1630343) (lf 3227975) (lf 8781442887394336833544) (lf 1630343)) (node (lf 88859811084653856798556166) (lf 963886877550231636) (lf 828759099465662500) (lf 88859811084653856798556166)) (node (lf 98531217821735768159698950) (lf 7527172396562072010796) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876133) (lf 1117012562409111610) (lf 1876133) (lf 1876133))) (node (node (lf 9731940489) (lf 3359091) (lf 107761535320076) (lf 9731940489)) (node (lf 16040468655) (lf 1035913683047710748) (lf 107763548586026) (lf 16040468655)) (node (lf 16040714443) (lf 139646432919604) (lf 16040714443) (lf 16040714443)) (node (lf 69826572574827) (lf 9371981922920320254016) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 828750302433935496) (lf 139647037456424) (lf 7453178242589612261398) (lf 828750302433935496)) (node (lf 100617327796375) (lf 1080958476085461032) (lf 8191327255104513048646) (lf 100617327796375)) (node (lf 8191327264458147414166) (lf 1053967664244621364) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114783975) (lf 8855446078252865290324) (lf 17114783975) (lf 17114783975))) (node (node (lf 53330676293649) (lf 963870384875814966) (lf 7969741122048971030554) (lf 53330676293649)) (node (lf 106115624272048) (lf 1080981565829988392) (lf 106115624272048) (lf 106115624272048)) (node (lf 69825498701903) (lf 9150593966940080570422) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227925) (lf 7453115184498247565320) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 82472499068936) (lf 1106053)) (node (lf 1335331) (lf 123154362794042) (lf 7969903251635556663322) (lf 1335331)) (node (lf 14161633475) (lf 864785690750517292) (lf 14161633475) (lf 14161633475)) (node (lf 140202699579599) (lf 1080969471201902650) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 1155085) (lf 3408215) (lf 8191264170624869285896) (lf 1155085)) (node (lf 90067113590792198824411146) (lf 1080987064931844192) (lf 8191246171619522560036) (lf 90067113590792198824411146)) (node (lf 1477229061188648968) (lf 8486466138791496826924) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 9076870067985174806694) (lf 7822320312737077985344) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1220629) (lf 3441023) (lf 6125012668180596998164) (lf 1220629)) (node (lf 106114751783085) (lf 1035913683047759900) (lf 130853695766576) (lf 106114751783085)) (node (lf 14698569875) (lf 1080973869248479284) (lf 14698569875) (lf 14698569875)) (node (lf 9372026984762366017742) (lf 9371909869724328706120) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 981870491076804746) (lf 105562176487476) (lf 7969741119849947774998) (lf 981870491076804746)) (node (lf 11584834533905444192282) (lf 1026920777309929512) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 123709622509781) (lf 1008906378532044854) (lf 123709622509781) (lf 123709622509781)) (node (lf 140204310388959) (lf 8855464093750886432854) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 872488965) (lf 3309867) (lf 7453205256490795139080) (lf 872488965)) (node (lf 12013887651) (lf 900825487650652224) (lf 7453277327278972731424) (lf 12013887651)) (node (lf 117111747289283) (lf 8264961094718503436332) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709958062240) (lf 981896874993221690) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 253969) (lf 3490145) (lf 82472767504396) (lf 253969)) (node (lf 3288703013) (lf 864776894657396764) (lf 891813892429758502) (lf 3288703013)) (node (lf 129207314784459) (lf 9372026947921477763116) (lf 129207314784459) (lf 129207314784459)) (node (lf 136355549839560) (lf 8855355995265201438784) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 47832447049751) (lf 85765799510023) (lf 7305658332095684329492) (lf 47832447049751)) (node (lf 3959873587) (lf 7527172387765978988572) (lf 14497022040) (lf 3959873587)) (node (lf 117112082825364) (lf 1026937269984591924) (lf 117112082825364) (lf 117112082825364)) (node (lf 974931) (lf 9150611991234194735176) (lf 974931) (lf 974931))) (node (node (lf 720662262378037388) (lf 123154631229492) (lf 999900282413105174) (lf 720662262378037388)) (node (lf 34638576148527) (lf 900825483422728232) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101272265) (lf 8043681236124437119030) (lf 15101272265) (lf 15101272265)) (node (lf 3285391) (lf 8855491117547673960538) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221601413) (lf 3424567) (lf 8781397851398063046664) (lf 13221601413)) (node (lf 1026915284114751620) (lf 954873081494143048) (lf 8781623044573571514400) (lf 1026915284114751620)) (node (lf 43435608825923) (lf 7379562415175108132908) (lf 43435608825923) (lf 43435608825923)) (node (lf 15772442819) (lf 1008923970718318650) (lf 15772442819) (lf 15772442819))) (node (node (lf 1695879) (lf 3457387) (lf 91268860657676) (lf 1695879)) (node (lf 3288719399) (lf 8855211860285916020764) (lf 111061815083046) (lf 3288719399)) (node (lf 13758980237) (lf 105557411708980) (lf 13758980237) (lf 13758980237)) (node (lf 1925349) (lf 8486484164185122619456) (lf 1925349) (lf 1925349))) (node (node (lf 14563860617) (lf 9060171816) (lf 107762072190996) (lf 14563860617)) (node (lf 11437512784544503578662) (lf 819749693805658152) (lf 130854635290686) (lf 11437512784544503578662)) (node (lf 119311441748167) (lf 1035947767908483124) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147479) (lf 9150639015030982262860) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805829787) (lf 136347495333899) (lf 87971265249306) (lf 10805829787)) (node (lf 9371810785588483047582) (lf 954875276826345512) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 122060489244874) (lf 8486466144289054965814) (lf 122060489244874) (lf 122060489244874)) (node (lf 3178765) (lf 9371981942711529554020) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9740061023700435124228) (lf 3408201) (lf 12349145096) (lf 9740061023700435124228)) (node (lf 127005875298467) (lf 1144030862645379156) (lf 96768029491236) (lf 127005875298467)) (node (lf 127008023060679) (lf 8412616112101741101100) (lf 127008023060679) (lf 127008023060679)) (node (lf 61029808365607) (lf 1053965465221333050) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 11879456905) (lf 3506547) (lf 7969903243938975268876) (lf 11879456905)) (node (lf 12819226791) (lf 1144000075715215388) (lf 8781650071668893925418) (lf 12819226791)) (node (lf 1071978770998051014) (lf 963875879145439284) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129856897103) (lf 8043699260418551283784) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 972878685320429704) (lf 94561892663307) (lf 87970996813846) (lf 972878685320429704)) (node (lf 9076653869361651925158) (lf 105557411659816) (lf 122060286967896) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 1053968763756265524) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 9150639019429028773972) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805829789) (lf 1026920779927552054) (lf 93468823470106) (lf 10805829789)) (node (lf 1597507) (lf 1053962166686400552) (lf 1597507) (lf 1597507)) (node (lf 52232909938719) (lf 9371972910223507357750) (lf 52232909938719) (lf 52232909938719)) (node (lf 3211543) (lf 5682263782215928414216) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 6051225685288554807304) (lf 1597573)) (node (lf 3422871587) (lf 125353654517818) (lf 8191327230915257237530) (lf 3422871587)) (node (lf 42336097181763) (lf 963864884029063212) (lf 42336097181763) (lf 42336097181763)) (node (lf 9371954918371161194654) (lf 954873077803057210) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 81000834017446539126980612) (lf 3277145) (lf 130851011411976) (lf 81000834017446539126980612)) (node (lf 96218878664867) (lf 1035953267681312868) (lf 130852890460196) (lf 96218878664867)) (node (lf 119310502125705) (lf 8412697176895033917484) (lf 119310502125705) (lf 119310502125705)) (node (lf 16712081639) (lf 8412616123096857378880) (lf 16712081639) (lf 16712081639))) (node (node (lf 46732801122309) (lf 9060024331) (lf 7453178241490100633620) (lf 46732801122309)) (node (lf 132504104607917) (lf 1144000075715264540) (lf 891820490707484740) (lf 132504104607917)) (node (lf 46734814781461) (lf 963882476215304244) (lf 46734814781461) (lf 46734814781461)) (node (lf 9372026984762097385646) (lf 8634058121173113978952) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 18143888236557) (lf 112159246352436) (lf 7453250300183650320406) (lf 18143888236557)) (node (lf 483357) (lf 109955995090984) (lf 483357) (lf 483357)) (node (lf 123709622509769) (lf 1080963973643714614) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204243271902) (lf 9150639020528540401750) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 1409392645) (lf 3522861) (lf 7305649318299359805448) (lf 1409392645)) (node (lf 55528088969251) (lf 954868683179196480) (lf 7453340377673756033056) (lf 55528088969251)) (node (lf 125908377215173) (lf 900814488306401324) (lf 125908377215173) (lf 125908377215173)) (node (lf 1859683) (lf 1080976068271767610) (lf 1859683) (lf 1859683))) (node (node (lf 647215) (lf 3424613) (lf 6493947545257412608012) (lf 647215)) (node (lf 97318390292645) (lf 6715389547731715719196) (lf 999900283486847014) (lf 97318390292645)) (node (lf 8634004080183119200394) (lf 900819985864507444) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 61030076604459) (lf 8265096213702441074752) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 84023517546408279781031942) (lf 954848891969896476) (lf 93468420816916) (lf 84023517546408279781031942)) (node (lf 12282388627) (lf 8265105201110486532124) (lf 7453367415764194721854) (lf 12282388627)) (node (lf 52232775720983) (lf 1117009263874179124) (lf 52232775720983) (lf 52232775720983)) (node (lf 679987) (lf 9371981927318366765128) (lf 679987) (lf 679987))) (node (node (lf 87971467526284) (lf 125353654517812) (lf 7969849206241004863510) (lf 87971467526284)) (node (lf 96114251527134608856825886) (lf 981890277923356712) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1794139) (lf 9150485880549023481910) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 9372026973210245202010) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3244351) (lf 93467615510536) (lf 1105927)) (node (lf 1368103) (lf 1026930675263766600) (lf 7453232293481722200100) (lf 1368103)) (node (lf 56630151028807) (lf 8043645201829859950636) (lf 56630151028807) (lf 56630151028807)) (node (lf 195719848542276) (lf 1080981565829988410) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 7600842271574581133446) (lf 3342703) (lf 7453277316283856453644) (lf 7600842271574581133446)) (node (lf 4228243499) (lf 864776894657495068) (lf 130853024677926) (lf 4228243499)) (node (lf 5302214727) (lf 117653516009524) (lf 5302214727) (lf 5302214727)) (node (lf 1974477) (lf 8486511185782886891584) (lf 1974477) (lf 1974477))) (node (node (lf 14563942549) (lf 112155286634507) (lf 118757188632596) (lf 14563942549)) (node (lf 105015777091763) (lf 918828887084204072) (lf 111063828348996) (lf 105015777091763)) (node (lf 135804250415303) (lf 1144034160575987764) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800631) (lf 8412679184486756958292) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671579287) (lf 139646432870411) (lf 7453223280784909303834) (lf 10671579287)) (node (lf 4362592289) (lf 1080976068271767592) (lf 4362592289) (lf 4362592289)) (node (lf 999919527894007962) (lf 8265123229802647207990) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162383) (lf 9372026978707803340900) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9740205152083120300038) (lf 3162443) (lf 7231979435594699227144) (lf 9740205152083120300038)) (node (lf 1035927981061849222) (lf 1026938371845161046) (lf 891813892295540772) (lf 1035927981061849222)) (node (lf 8486430125394151096454) (lf 7822338316140471222316) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13208400242012121219110) (lf 1035953265466703930) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1543675923) (lf 3408249) (lf 8191327223218675843084) (lf 1543675923)) (node (lf 62126769446959) (lf 8264961085922410414108) (lf 104465416306736) (lf 62126769446959)) (node (lf 5704933443) (lf 1035933474257109044) (lf 5704933443) (lf 5704933443)) (node (lf 69826438291503) (lf 8043735289215570313288) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 50029725442067) (lf 1026915279751708679) (lf 7231862349700968775702) (lf 50029725442067)) (node (lf 9076653868811560468630) (lf 117653515960360) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882133) (lf 1080992560946430004) (lf 66526426882133) (lf 66526426882133)) (node (lf 25233924214) (lf 8412697199984778100822) (lf 25233924214) (lf 25233924214))) (node (node (lf 15100813471) (lf 1116992772206690358) (lf 7453277323980437848090) (lf 15100813471)) (node (lf 5033746499) (lf 1080989262411497512) (lf 5033746499) (lf 5033746499)) (node (lf 123710025195735) (lf 9371999931821271629878) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326231) (lf 6493920521460625080328) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 286725) (lf 3293467) (lf 6051207670890045292552) (lf 286725)) (node (lf 123705863938193) (lf 109960491499578) (lf 7453340374375221149722) (lf 123705863938193)) (node (lf 13356277955) (lf 1144040757645852712) (lf 13356277955) (lf 13356277955)) (node (lf 140202833862871) (lf 954868679756480570) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 221195) (lf 3490125) (lf 107761266884616) (lf 221195)) (node (lf 26940786663433) (lf 1144031962157006934) (lf 7453340379872779288612) (lf 26940786663433)) (node (lf 48933166964805) (lf 8265096202707324796972) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577847527) (lf 1117019159478976570) (lf 16577847527) (lf 16577847527))) (node (node (lf 10403094675) (lf 3539321) (lf 6493929535256949604372) (lf 10403094675)) (node (lf 62126769446957) (lf 900805692213379100) (lf 7453376415266868084784) (lf 62126769446957)) (node (lf 14698586323) (lf 918844280247222324) (lf 14698586323) (lf 14698586323)) (node (lf 140203907735759) (lf 9371900862525073948744) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 85232590957989897477251082) (lf 100059182432267) (lf 6494001593950499291158) (lf 85232590957989897477251082)) (node (lf 136352328261814) (lf 128649974415400) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526963769429) (lf 1144050653250650164) (lf 66526963769429) (lf 66526963769429)) (node (lf 16711884985) (lf 9371927891819419615318) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 1335435) (lf 3424553) (lf 7453178234893030866952) (lf 1335435)) (node (lf 11208532131) (lf 128652189450298) (lf 8191093047033168429088) (lf 11208532131)) (node (lf 55530505183301) (lf 1053936877918650412) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332690018337) (lf 1035937872303685690) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 95118293049477) (lf 3473755) (lf 6051198665889813790732) (lf 95118293049477)) (node (lf 1417261) (lf 1144040758518464614) (lf 93469628776486) (lf 1417261)) (node (lf 972888033719779464) (lf 9371954890327439704108) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16711983305) (lf 9371846814931498893376) (lf 16711983305) (lf 16711983305))) (node (node (lf 10537312389) (lf 136348502523915) (lf 7453205263087864905748) (lf 10537312389)) (node (lf 1080961229026328720) (lf 8265006121918684200988) (lf 13289062470) (lf 1080961229026328720)) (node (lf 1531272257522401300) (lf 1053954470104891444) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 202317723713584) (lf 8486511190180933402696) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 18143888187405) (lf 117653515960331) (lf 96767089967126) (lf 18143888187405)) (node (lf 434205) (lf 123151745237032) (lf 434205) (lf 434205)) (node (lf 16711885015) (lf 8043645207327418089526) (lf 16711885015) (lf 16711885015)) (node (lf 3162371) (lf 8855446081551400173658) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630814725) (lf 3375413) (lf 828753600028393480) (lf 4630814725)) (node (lf 55528894341157) (lf 1026926277217255488) (lf 111061412429856) (lf 55528894341157)) (node (lf 8412670172896167502018) (lf 1008900880973905964) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6913024067) (lf 1008922871206674490) (lf 6913024067) (lf 6913024067))) (node (node (lf 1433745) (lf 3408231) (lf 7453205258689818394636) (lf 1433745)) (node (lf 97318390243469) (lf 7822194192156302082076) (lf 7969849215037097885734) (lf 97318390243469)) (node (lf 42336231399437) (lf 1008906378532012084) (lf 42336231399437) (lf 42336231399437)) (node (lf 1630361895557480490) (lf 8043744292016778559552) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10134659209) (lf 94567060045864) (lf 909828289731313684) (lf 10134659209)) (node (lf 1387137825643986964) (lf 8412724189696705167388) (lf 8191246185913173721150) (lf 1387137825643986964)) (node (lf 52232641372183) (lf 1035945568885194804) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859795) (lf 8855392030659290234956) (lf 1859795) (lf 1859795))) (node (node (lf 6375612447) (lf 128651921014836) (lf 111060741341206) (lf 6375612447)) (node (lf 140200686117039) (lf 1144019866924613672) (lf 140200686117039) (lf 140200686117039)) (node (lf 1558297154224209946) (lf 9150503894947532996662) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3383707) (lf 9371981940512506298464) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122439) (lf 3457347) (lf 7453277314084833198088) (lf 1122439)) (node (lf 30239724199971) (lf 1144024265844047944) (lf 7010528450110397169700) (lf 30239724199971)) (node (lf 56630687948871) (lf 8855301941074556616748) (lf 56630687948871) (lf 56630687948871)) (node (lf 15369789637) (lf 1035947767908483130) (lf 15369789637) (lf 15369789637))) (node (node (lf 2214731785) (lf 3482023) (lf 7453340366678639755276) (lf 2214731785)) (node (lf 11879702699) (lf 981870486713958428) (lf 909828291207708714) (lf 11879702699)) (node (lf 7449862223) (lf 128649974464564) (lf 7449862223) (lf 7449862223)) (node (lf 1080992568731861164) (lf 8855464081656258527296) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 14563942537) (lf 126452897726504) (lf 6272586621870053474326) (lf 14563942537)) (node (lf 101717107859607) (lf 1026915279751708712) (lf 111063962566726) (lf 101717107859607)) (node (lf 135804653068487) (lf 1117015860944044084) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712130791) (lf 8855419056655101018196) (lf 16712130791) (lf 16712130791))) (node (node (lf 14966841503) (lf 918834388870463542) (lf 7305658335394219212826) (lf 14966841503)) (node (lf 106115691323553) (lf 1053958868151468072) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690001999) (lf 9371927874227233570870) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326223) (lf 6051162634893771505672) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 286739) (lf 3277089) (lf 7231799291609604079624) (lf 286739)) (node (lf 15101075617) (lf 117657073008698) (lf 8781532969282489057306) (lf 15101075617)) (node (lf 13624729795) (lf 1144046255204073512) (lf 13624729795) (lf 13624729795)) (node (lf 140202699612375) (lf 1026926274868150330) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 1269899) (lf 3473749) (lf 8191246156226359771144) (lf 1269899)) (node (lf 1333091880732508168) (lf 1144034161180262490) (lf 107763145932836) (lf 1333091880732508168)) (node (lf 1477229061188665412) (lf 9371900847131911159852) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 15503777959) (lf 1117024657037197370) (lf 15503777959) (lf 15503777959))) (node (node (lf 14161207443) (lf 3359103) (lf 8191029990041315360788) (lf 14161207443)) (node (lf 91880723694654925561987088) (lf 981870486714007580) (lf 111062486171696) (lf 91880723694654925561987088)) (node (lf 14430134467) (lf 1008916274136809524) (lf 14430134467) (lf 14430134467)) (node (lf 140203773485231) (lf 8634040106774604464200) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 711654513434574986) (lf 3892740107) (lf 7305658333195195957270) (lf 711654513434574986)) (node (lf 34638576115755) (lf 100059450884136) (lf 34638576115755) (lf 34638576115755)) (node (lf 12691900403601495457864) (lf 954863182198292534) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1720444884563640414) (lf 9150593984532266614870) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1597603) (lf 3195179) (lf 6051252706886319079432) (lf 1597603)) (node (lf 11476983971) (lf 136348770959418) (lf 91270202834976) (lf 11476983971)) (node (lf 55530505150469) (lf 819749694074175532) (lf 55530505150469) (lf 55530505150469)) (node (lf 193520556769312) (lf 1144024264971190330) (lf 193520556769312) (lf 193520556769312))) (node (node (lf 7526974222789667537028) (lf 3408225) (lf 6272568601973985820684) (lf 7526974222789667537028)) (node (lf 3020251173) (lf 774704900767809564) (lf 7453277330577507614758) (lf 3020251173)) (node (lf 99739700883462732043010058) (lf 8855473077860397006892) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131956832239816) (lf 8265060184905422045248) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 1237015) (lf 85765396856839) (lf 7453223277486374420500) (lf 1237015)) (node (lf 1466419) (lf 8855301932278463594524) (lf 13557497930) (lf 1466419)) (node (lf 118761551708356) (lf 963886874261880884) (lf 118761551708356) (lf 118761551708356)) (node (lf 16175194289) (lf 9371954905720602493000) (lf 16175194289) (lf 16175194289))) (node (node (lf 88521223397517) (lf 119856096297012) (lf 891813891356016662) (lf 88521223397517)) (node (lf 69823350956091) (lf 131948912001064) (lf 69823350956091) (lf 69823350956091)) (node (lf 136903762026697) (lf 8633941017687197483062) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227907) (lf 8855464095949909688410) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221568645) (lf 3522869) (lf 91268592222216) (lf 13221568645)) (node (lf 125905692565637) (lf 1144019867529101376) (lf 122056528871456) (lf 125905692565637)) (node (lf 8412670172895966150788) (lf 1080958476085575724) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772475619) (lf 1117009263874179130) (lf 15772475619) (lf 15772475619))) (node (node (lf 1695883) (lf 3359083) (lf 7453223273088327909388) (lf 1695883)) (node (lf 792728653582860428) (lf 8412490002516081475612) (lf 108862791794726) (lf 792728653582860428)) (node (lf 182524098150412) (lf 1080963973643681844) (lf 182524098150412) (lf 182524098150412)) (node (lf 131407411765419) (lf 9371909865326282195008) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 12416458903) (lf 3489988619) (lf 7453340371076686266388) (lf 12416458903)) (node (lf 65425170161703) (lf 8486529180390187106332) (lf 8781560010671462629438) (lf 65425170161703)) (node (lf 103367511405016791359471638) (lf 1144031961552699444) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023543) (lf 8265123241897275113548) (lf 2023543) (lf 2023543))) (node (node (lf 4228112407) (lf 131948911951883) (lf 8191327228716233981974) (lf 4228112407)) (node (lf 1144019871287656622) (lf 981894675969933352) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 122610245066907) (lf 8043744286519220420662) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260681) (lf 9372063005305799114848) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1122313) (lf 3260743) (lf 882806691161735176) (lf 1122313)) (node (lf 88859811120685952419553286) (lf 1008922873824018516) (lf 7010555471708161441828) (lf 88859811120685952419553286)) (node (lf 118210990497987) (lf 7822320301741961707564) (lf 118210990497987) (lf 118210990497987)) (node (lf 15369543845) (lf 1144034160575987770) (lf 15369543845) (lf 15369543845))) (node (node (lf 10805715085) (lf 3391859) (lf 7453376395475658784780) (lf 10805715085)) (node (lf 11745452199) (lf 1053928081825628188) (lf 111062083518506) (lf 11745452199)) (node (lf 14966972615) (lf 900825483422728244) (lf 14966972615) (lf 14966972615)) (node (lf 62129856929871) (lf 8855491103254022799424) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 972865490509791368) (lf 94567060111404) (lf 8191048005539336503318) (lf 972865490509791368)) (node (lf 105015642742935) (lf 1116987273641295912) (lf 118760812511306) (lf 105015642742935)) (node (lf 9076798002144061571222) (lf 1080989262411497524) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114783959) (lf 9371954912317672259668) (lf 17114783959) (lf 17114783959))) (node (node (lf 10625612834976808796176) (lf 981884783385329718) (lf 6494019610548032061466) (lf 10625612834976808796176)) (node (lf 106115624272032) (lf 1117010363385823272) (lf 106115624272032) (lf 106115624272032)) (node (lf 69825498701855) (lf 9371954895824997842998) (lf 69825498701855) (lf 69825498701855)) (node (lf 3277077) (lf 76974940848136) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138821) (lf 3227941) (lf 7969669054559328321544) (lf 1138821)) (node (lf 2617548835) (lf 123154631229498) (lf 8781559990880253329434) (lf 2617548835)) (node (lf 15235375299) (lf 900814488306352172) (lf 15235375299) (lf 15235375299)) (node (lf 140202699579551) (lf 1116998268757737530) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 42334217707533) (lf 3424599) (lf 8781559980984648679432) (lf 42334217707533)) (node (lf 90068884478223274941366282) (lf 1117015861950873696) (lf 111061680865316) (lf 90068884478223274941366282)) (node (lf 119310502125765) (lf 8855401020266358947884) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175128805) (lf 7896107289032050409536) (lf 16175128805) (lf 16175128805))) (node (node (lf 46732801122323) (lf 3473791) (lf 6272586620770541846548) (lf 46732801122323)) (node (lf 132503030849709) (lf 1053928081825677340) (lf 8191327243009885143088) (lf 132503030849709)) (node (lf 8043744303020015894674) (lf 1117002666804314164) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9372026984762366017710) (lf 8265123239698251857992) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 981871590588432522) (lf 105557411659787) (lf 8781397859094644441110) (lf 981871590588432522)) (node (lf 532539) (lf 1035927976698888232) (lf 532539) (lf 532539)) (node (lf 119311441764553) (lf 1026920777309962294) (lf 119311441764553) (lf 119311441764553)) (node (lf 140204310388927) (lf 9150611998930776129622) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1409359877) (lf 3326251) (lf 87970057289736) (lf 1409359877)) (node (lf 15235113123) (lf 900825483422728203) (lf 96767761055776) (lf 15235113123)) (node (lf 125908377182403) (lf 8412535047308448284716) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101313184) (lf 1008918473160097850) (lf 15101313184) (lf 15101313184))) (node (node (lf 385041) (lf 3514795) (lf 6051225687487578062860) (lf 385041)) (node (lf 26941055082509) (lf 1026906483658653724) (lf 909828290939273254) (lf 26941055082509)) (node (lf 129207314800843) (lf 9372062976718496792620) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925227) (lf 9371864829330008408128) (lf 1925227) (lf 1925227))) (node (node (lf 10256632915856606773254) (lf 85770967138332) (lf 7453232284685629177876) (lf 10256632915856606773254)) (node (lf 3691405347) (lf 8633977032190565351452) (lf 14899675230) (lf 3691405347)) (node (lf 118761551593620) (lf 1035944469373550644) (lf 118761551593620) (lf 118761551593620)) (node (lf 974899) (lf 9371972920119112007752) (lf 974899) (lf 974899))) (node (node (lf 87971467575444) (lf 125351036878855) (lf 7305766419586253045782) (lf 87971467575444)) (node (lf 69823216705591) (lf 918839882200645672) (lf 69823216705591) (lf 69823216705591)) (node (lf 16711950553) (lf 8265042165009354391606) (lf 16711950553) (lf 16711950553)) (node (lf 3293443) (lf 9150639022727563657306) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074183301) (lf 3522871) (lf 6494019600652427411464) (lf 11074183301)) (node (lf 125355399856260) (lf 963880280480464968) (lf 828753601907441700) (lf 125355399856260)) (node (lf 47833655337027) (lf 7527136367765052981292) (lf 47833655337027) (lf 47833655337027)) (node (lf 15772442787) (lf 1026938369496236090) (lf 15772442787) (lf 15772442787))) (node (node (lf 1433759) (lf 3506539) (lf 828755799320117260) (lf 1433759)) (node (lf 4228259887) (lf 9371720694350722990108) (lf 8191264187117543702566) (lf 4228259887)) (node (lf 13758931085) (lf 109955995090996) (lf 13758931085) (lf 13758931085)) (node (lf 1925325) (lf 8855419045659984740416) (lf 1925325) (lf 1925325))) (node (node (lf 14564139159) (lf 9328607272) (lf 108861583835156) (lf 14564139159)) (node (lf 11437512784544503578646) (lf 94561892663336) (lf 8191327250706466537534) (lf 11437512784544503578646)) (node (lf 119311441748119) (lf 1053962166686400564) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147447) (lf 9371999943915899535436) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805829783) (lf 136348770959412) (lf 6125057707475405668378) (lf 10805829783)) (node (lf 1144019320927797406) (lf 981896874993221672) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 122060489244826) (lf 8634040096878999814198) (lf 122060489244826) (lf 122060489244826)) (node (lf 3195149) (lf 8855491123045232099428) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9740205138888510980100) (lf 3424585) (lf 972878683709308936) (lf 9740205138888510980100)) (node (lf 127005875364007) (lf 981902375571374166) (lf 7969786163542802956324) (lf 127005875364007)) (node (lf 127008023044291) (lf 8633977040986658373676) (lf 127008023044291) (lf 127008023044291)) (node (lf 56631493189671) (lf 1080987063388209210) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 11879587985) (lf 3539315) (lf 118756651761676) (lf 11879587985)) (node (lf 16040452263) (lf 819740897981153308) (lf 909828291610361904) (lf 16040452263)) (node (lf 1728595) (lf 981890277923356724) (lf 1728595) (lf 1728595)) (node (lf 62129856897071) (lf 8265060189303468556360) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 972878685320413320) (lf 94567328596012) (lf 6125057705276382412822) (lf 972878685320413320)) (node (lf 9076653869361651925142) (lf 109955995041832) (lf 130856380121176) (lf 9076653869361651925142)) (node (lf 1777753) (lf 1080990361923141684) (lf 1777753) (lf 1777753)) (node (lf 16577650871) (lf 9371999948313946046548) (lf 16577650871) (lf 16577650871))) (node (node (lf 106113677910173) (lf 1035927978913873974) (lf 7969759136447480545306) (lf 106113677910173)) (node (lf 4765294659) (lf 1026943867054456872) (lf 4765294659) (lf 4765294659)) (node (lf 69825364451407) (lf 8855473083357955145782) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227927) (lf 6051198663690790535176) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1204359) (lf 3227943) (lf 6125012661583527231496) (lf 1204359)) (node (lf 6644097059) (lf 126452897726522) (lf 6125057710773940551712) (lf 6644097059)) (node (lf 46734412128323) (lf 981879282806980652) (lf 46734412128323) (lf 46734412128323)) (node (lf 9371954918371161129118) (lf 963880277192015930) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 81000834017453136196747268) (lf 3342681) (lf 8191327221019652587528) (lf 81000834017453136196747268)) (node (lf 129204361732267) (lf 1117018060974129252) (lf 8191327236412815376420) (lf 129204361732267)) (node (lf 13490512009) (lf 8634058105779951190060) (lf 13490512009) (lf 13490512009)) (node (lf 16175128777) (lf 8486403099391829803072) (lf 16175128777) (lf 16175128777))) (node (node (lf 10182836931262867980292) (lf 9060122635) (lf 84672327663636) (lf 10182836931262867980292)) (node (lf 132503030833297) (lf 7379562406379015110684) (lf 13154844740) (lf 132503030833297)) (node (lf 48933972254741) (lf 981896874993221684) (lf 48933972254741) (lf 48933972254741)) (node (lf 1974385) (lf 8855419050058031251528) (lf 1974385) (lf 1974385))) (node (node (lf 2214830107) (lf 112155286732811) (lf 93468555034646) (lf 2214830107)) (node (lf 532533) (lf 112155286781992) (lf 532533) (lf 532533)) (node (lf 136904298930391) (lf 1116992771199549494) (lf 136904298930391) (lf 136904298930391)) (node (lf 140204243271870) (lf 9371999949413457674326) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 2483134469) (lf 3178801) (lf 7453223270889304653832) (lf 2483134469)) (node (lf 29140078370853) (lf 963875882433953856) (lf 104464342564896) (lf 29140078370853)) (node (lf 117111478853765) (lf 918828887084318764) (lf 117111478853765) (lf 117111478853765)) (node (lf 6913040483) (lf 1117004865827602490) (lf 6913040483) (lf 6913040483))) (node (node (lf 81605370723245044590002182) (lf 3457381) (lf 7453178237092054122508) (lf 81605370723245044590002182)) (node (lf 97318390292621) (lf 774704901707366428) (lf 1071957877524906022) (lf 97318390292621)) (node (lf 8634058124478226456714) (lf 918834384642424884) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 58830516477995) (lf 8412670166292385923136) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 12282159251) (lf 963856091224653852) (lf 7453277320681902964756) (lf 12282159251)) (node (lf 100067571941522) (lf 8412679153700431380508) (lf 107764890763326) (lf 100067571941522)) (node (lf 48934106488855) (lf 1144030862041055284) (lf 48934106488855) (lf 48934106488855)) (node (lf 1666396739890462770) (lf 8855491107652069310536) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1302559) (lf 126452897726516) (lf 8191210135125922136086) (lf 1302559)) (node (lf 96114251522628260181950494) (lf 1008911876090232872) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 52232909905995) (lf 9371846809433940754486) (lf 52232909905995) (lf 52232909905995)) (node (lf 3449251) (lf 9372063002007264231514) (lf 3449251) (lf 3449251)))) (node (node (node (lf 73735) (lf 3277119) (lf 7969759126551875895304) (lf 73735)) (node (lf 30239321546787) (lf 1035937874518523976) (lf 91270471270436) (lf 30239321546787)) (node (lf 56630687899719) (lf 8265006130714777223212) (lf 56630687899719) (lf 56630687899719)) (node (lf 195719848542244) (lf 1117010363385823290) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1187857) (lf 3375473) (lf 96766418878476) (lf 1187857)) (node (lf 7449468971) (lf 900805692213329948) (lf 8191327237512327004198) (lf 7449468971)) (node (lf 6375989323) (lf 119852807700532) (lf 6375989323) (lf 6375989323)) (node (lf 1974445) (lf 8634085138372831739968) (lf 1974445) (lf 1974445))) (node (node (lf 12416360585) (lf 116557292929064) (lf 122055723565076) (lf 12416360585)) (node (lf 101717107957927) (lf 954857684640038952) (lf 7969903274725300846660) (lf 101717107957927)) (node (lf 135804250415255) (lf 1026943867054456884) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986798679) (lf 8634040113371674230868) (lf 7986798679) (lf 7986798679))) (node (node (lf 12819095707) (lf 100064618299446) (lf 90170288537626) (lf 12819095707)) (node (lf 35738356162593) (lf 963886874261880872) (lf 35738356162593) (lf 35738356162593)) (node (lf 1826911) (lf 8412697182392592056374) (lf 1826911) (lf 1826911)) (node (lf 3211535) (lf 9372063008604333998182) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13490004101) (lf 3195211) (lf 7453340364479616499720) (lf 13490004101)) (node (lf 1035927981531652230) (lf 1035945571099918422) (lf 909828290805055524) (lf 1035927981531652230)) (node (lf 8486466154191170060422) (lf 8265060173910305767468) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13208400238163494748198) (lf 1053967664244621370) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1812111379) (lf 3424633) (lf 5682272796012252938260) (lf 1812111379)) (node (lf 35737416605737) (lf 8412535038512355262492) (lf 7969849220534656024624) (lf 35737416605737)) (node (lf 5704933395) (lf 1053947873035026484) (lf 5704933395) (lf 5704933395)) (node (lf 110620845065368920025317422) (lf 8412670170690432434248) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 50031738724379) (lf 1026915282100977708) (lf 7305649325995941199894) (lf 50031738724379)) (node (lf 12953526455) (lf 119852807651368) (lf 12953526455) (lf 12953526455)) (node (lf 53332287348809) (lf 1117021358502264884) (lf 53332287348809) (lf 53332287348809)) (node (lf 206716307161176) (lf 8486484176279750525014) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10805813393) (lf 1144014369970962486) (lf 96767358402586) (lf 10805813393)) (node (lf 5570617411) (lf 1117018059967332392) (lf 5570617411) (lf 5570617411)) (node (lf 123710025195727) (lf 9372026953419035902006) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162395) (lf 7305577260705321746440) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 155659) (lf 3178785) (lf 6124994647185017716744) (lf 155659)) (node (lf 123708011454621) (lf 116557292929082) (lf 104463939911706) (lf 123708011454621)) (node (lf 13624713411) (lf 1080992560946429992) (lf 13624713411) (lf 13624713411)) (node (lf 123710025162911) (lf 963875879145439290) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 352267) (lf 3375445) (lf 8781532959386884407304) (lf 352267)) (node (lf 26940786647049) (lf 1144031962425442390) (lf 104464611000356) (lf 26940786647049)) (node (lf 40136939708425) (lf 8412670155297269645356) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 1144040757645852730) (lf 16040911047) (lf 16040911047))) (node (node (lf 12013707411) (lf 3187075) (lf 7231799298206673846292) (lf 12013707411)) (node (lf 35737416572945) (lf 918820090991296540) (lf 108863462883376) (lf 35737416572945)) (node (lf 14295916739) (lf 954873077803057204) (lf 14295916739) (lf 14295916739)) (node (lf 140203907735727) (lf 8043744296414825070664) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 85232590957989897410068490) (lf 100064886702132) (lf 828753600967917590) (lf 85232590957989897410068490)) (node (lf 4228341803) (lf 131948911951912) (lf 4228341803) (lf 4228341803)) (node (lf 66526426865737) (lf 864791188308705334) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905708208312) (lf 8412724221582542372950) (lf 136905708208312) (lf 136905708208312)))) (node (node (node (lf 1597579) (lf 3457321) (lf 84671522357256) (lf 1597579)) (node (lf 11476967587) (lf 131950724382778) (lf 6494001599448057430048) (lf 11476967587)) (node (lf 42336097181701) (lf 1080958476085526572) (lf 42336097181701) (lf 42336097181701)) (node (lf 193520556818520) (lf 1053952271081603130) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 112710479093893) (lf 3490139) (lf 7453151215494289850380) (lf 112710479093893)) (node (lf 26941055131685) (lf 1144042957541720170) (lf 8781415882289246978086) (lf 26941055131685)) (node (lf 1663051) (lf 8855464070661142249516) (lf 1663051) (lf 1663051)) (node (lf 16712081609) (lf 7822338327135587500096) (lf 16712081609) (lf 16712081609))) (node (node (lf 14295474325) (lf 85770966990876) (lf 87970862596116) (lf 14295474325)) (node (lf 8855301943827497320592) (lf 8412580074508629049372) (lf 972886383511928902) (lf 8855301943827497320592)) (node (lf 119311307530389) (lf 1080976068271767604) (lf 119311307530389) (lf 119311307530389)) (node (lf 24696987696) (lf 8634085142770878251080) (lf 24696987696) (lf 24696987696))) (node (node (lf 2214830101) (lf 119852807651335) (lf 7969786155846221561878) (lf 2214830101)) (node (lf 368669) (lf 125351036928040) (lf 368669) (lf 368669)) (node (lf 123709622493385) (lf 8265006136212335362102) (lf 123709622493385) (lf 123709622493385)) (node (lf 3187075) (lf 9150593986731289870426) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9463472261) (lf 3391797) (lf 7010510420318724866056) (lf 9463472261)) (node (lf 88253503491431971867082756) (lf 1035933476472012864) (lf 8191264183819008819232) (lf 88253503491431971867082756)) (node (lf 7822338331541218279556) (lf 1026915279751823404) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6913024035) (lf 1035944469373550650) (lf 6913024035) (lf 6913024035))) (node (node (lf 1695889) (lf 3424615) (lf 87970325725196) (lf 1695889)) (node (lf 11879686309) (lf 7895981168451274506268) (lf 8781505954281794551846) (lf 11879686309)) (node (lf 182524098199620) (lf 1026920777309929524) (lf 182524098199620) (lf 182524098199620)) (node (lf 16040943819) (lf 8265105220901695832128) (lf 16040943819) (lf 16040943819))) (node (node (lf 12416376981) (lf 94560953106443) (lf 12349243412) (lf 12416376981)) (node (lf 1499191) (lf 8634085118581622439964) (lf 111063425695806) (lf 1499191)) (node (lf 65426780905495) (lf 1053959967663112244) (lf 65426780905495) (lf 65426780905495)) (node (lf 1859763) (lf 8412679180088710447180) (lf 1859763) (lf 1859763))) (node (node (lf 2080595991) (lf 128649974415371) (lf 7969903249436533407766) (lf 2080595991)) (node (lf 140200686117023) (lf 918844280247222312) (lf 140200686117023) (lf 140200686117023)) (node (lf 1558295504352788506) (lf 8265096208204882935862) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178761) (lf 9150639026026098540640) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1237127) (lf 3162439) (lf 96766150443016) (lf 1237127)) (node (lf 56628540137507) (lf 1026932871938015243) (lf 7305676355290286866468) (lf 56628540137507)) (node (lf 98530627489893313900199942) (lf 9150449846254446313516) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15369789605) (lf 1053962166686400570) (lf 15369789605) (lf 15369789605))) (node (node (lf 3288473609) (lf 3506545) (lf 104463000387596) (lf 3288473609)) (node (lf 11879702695) (lf 1008892084880834588) (lf 12349423658) (lf 11879702695)) (node (lf 13893198023) (lf 131948912001076) (lf 13893198023) (lf 13893198023)) (node (lf 1957999) (lf 9371972915721065496640) (lf 1957999) (lf 1957999))) (node (node (lf 14564139169) (lf 131950455947304) (lf 6493947550754970746902) (lf 14564139169)) (node (lf 135802102669479) (lf 1035922479140667432) (lf 118760544075846) (lf 135802102669479)) (node (lf 122609976533143) (lf 1144037459110920244) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130775) (lf 8412724220483030745172) (lf 16712130775) (lf 16712130775))) (node (node (lf 1318945) (lf 954863185621057590) (lf 7453232287984164061210) (lf 1318945)) (node (lf 106115288670369) (lf 981902372551442472) (lf 106115288670369) (lf 106115288670369)) (node (lf 69825498701911) (lf 8412724203990356328502) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178773) (lf 6124949611188743929864) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 548883) (lf 3326241) (lf 7305586267904576503816) (lf 548883)) (node (lf 123708011454609) (lf 119855827861562) (lf 108861986488346) (lf 123708011454609)) (node (lf 14161600707) (lf 819749693805723692) (lf 14161600707) (lf 14161600707)) (node (lf 140202699612367) (lf 1035933474257109050) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1400971) (lf 3490133) (lf 111059801817096) (lf 1400971)) (node (lf 1400875) (lf 1026943869403299936) (lf 7453376408669798318116) (lf 1400875)) (node (lf 12101460469257547055112) (lf 8265105209906579554348) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 127008828350631) (lf 1144050653250650170) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 12013756563) (lf 3383707) (lf 8781325800401094754324) (lf 12013756563)) (node (lf 91882494582086001678942224) (lf 1008892084880883740) (lf 118759067680816) (lf 91882494582086001678942224)) (node (lf 14430134419) (lf 1026930672914726964) (lf 14430134419) (lf 14430134419)) (node (lf 140203773452495) (lf 8855401035659521736776) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 8043492070650799079562) (lf 9328607284) (lf 7453232285785140805654) (lf 8043492070650799079562)) (node (lf 34638576050203) (lf 864791188308672552) (lf 34638576050203) (lf 34638576050203)) (node (lf 12691900407449987498056) (lf 963870381587251254) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1720444884563640382) (lf 9371954913417183887446) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 7158066364012550996100) (lf 3244331) (lf 6125039683181291503624) (lf 7158066364012550996100)) (node (lf 12013854883) (lf 139647037456442) (lf 7969741125347505913888) (lf 12013854883)) (node (lf 55531042021381) (lf 7084369473998944649260) (lf 55531042021381) (lf 55531042021381)) (node (lf 123710025179297) (lf 954875276826345530) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 7527046280383705464964) (lf 3440993) (lf 6493929530858903093260) (lf 7527046280383705464964)) (node (lf 24741897609229) (lf 85765396955164) (lf 96768163708966) (lf 24741897609229)) (node (lf 99740291233317385788735498) (lf 9371981911925203976236) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136354878750920) (lf 8412634137495366893632) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 30238650327059) (lf 85770967089180) (lf 90169885884436) (lf 30238650327059)) (node (lf 3691421747) (lf 9150449837458353291292) (lf 972888582535184458) (lf 3691421747)) (node (lf 118761551708308) (lf 981901273039798324) (lf 118761551708308) (lf 118761551708308)) (node (lf 1974449) (lf 8486529204579442917448) (lf 1974449) (lf 1974449))) (node (node (lf 86322065875085) (lf 123154362794036) (lf 909828289865531414) (lf 86322065875085)) (node (lf 69823350956087) (lf 136347495383080) (lf 69823350956087) (lf 69823350956087)) (node (lf 14564368585) (lf 8855301946572114755638) (lf 14564368585) (lf 14564368585)) (node (lf 3252619) (lf 9371972930014716657754) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000375941) (lf 3359031) (lf 7969741112153366380552) (lf 10000375941)) (node (lf 94569074278532) (lf 918844284475113544) (lf 130852622024736) (lf 94569074278532)) (node (lf 8412670172896167501956) (lf 1116987273641410604) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504007363) (lf 1144030862041055290) (lf 15504007363) (lf 15504007363))) (node (node (lf 1302663) (lf 3391851) (lf 90169349013516) (lf 1302663)) (node (lf 1433647) (lf 8486276978811053899804) (lf 7969885243834116915238) (lf 1433647)) (node (lf 13758980293) (lf 1116992771199516724) (lf 13758980293) (lf 13758980293)) (node (lf 1071985919098699946) (lf 8265123235300205346880) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14563942551) (lf 9328558120) (lf 104463537258516) (lf 14563942551)) (node (lf 65424633159703) (lf 9371972895929856196636) (lf 118760007204926) (lf 65424633159703)) (node (lf 103367511432038939215052822) (lf 1008926169741606964) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8523817079) (lf 9150593979034708475980) (lf 8523817079) (lf 8523817079))) (node (node (lf 6375596055) (lf 131950724382772) (lf 6051252716781923729434) (lf 6375596055)) (node (lf 1144019871287656606) (lf 1026930672914726952) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 122610245001371) (lf 8265105215404137693238) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293449) (lf 8634112179761805312100) (lf 3293449) (lf 3293449)))) (node (node (node (lf 40134925950981) (lf 3293511) (lf 891813890416492552) (lf 40134925950981)) (node (lf 88859811120685952352403462) (lf 1035944471588290644) (lf 7305703376888051138596) (lf 88859811120685952352403462)) (node (lf 118211393167559) (lf 7896107278036934131756) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892455) (lf 1026943867054456890) (lf 1892455) (lf 1892455))) (node (node (lf 11879456909) (lf 3424627) (lf 108861046964236) (lf 11879456909)) (node (lf 12819226795) (lf 1080949679992504348) (lf 118758665027626) (lf 12819226795)) (node (lf 16040714439) (lf 918839882200645684) (lf 16040714439) (lf 16040714439)) (node (lf 62129856929839) (lf 9371999937318829768768) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 972878685320429716) (lf 94561490010123) (lf 8781343815899115896854) (lf 972878685320429716)) (node (lf 135802505322663) (lf 1144008871808172072) (lf 122059347443786) (lf 135802505322663)) (node (lf 9076770979996205891734) (lf 1117018059967332404) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783927) (lf 8855464092651374805076) (lf 17114783927) (lf 17114783927))) (node (node (lf 10625756950164884652048) (lf 981884783653765174) (lf 7231889373497756303386) (lf 10625756950164884652048)) (node (lf 106115624206496) (lf 1008926169741606952) (lf 106115624206496) (lf 106115624206496)) (node (lf 52232909938767) (lf 8486529194683838267446) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293461) (lf 8781280757807751200776) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 8191029983444245594120) (lf 1204357)) (node (lf 2885984291) (lf 125353386082362) (lf 122056126218266) (lf 2885984291)) (node (lf 8338874188302428700867) (lf 918828887084269612) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9371954918371161194702) (lf 1144019866924613690) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 80999653353768227677749252) (lf 3490135) (lf 118756383326216) (lf 80999653353768227677749252)) (node (lf 90068884532267570048622602) (lf 1144037459715145824) (lf 118758262374436) (lf 90068884532267570048622602)) (node (lf 13490512069) (lf 9371909854331165917228) (lf 13490512069) (lf 13490512069)) (node (lf 16711999717) (lf 8043681241621995257920) (lf 16711999717) (lf 16711999717))) (node (node (lf 46731190509573) (lf 3506559) (lf 6493947549655459119124) (lf 46731190509573)) (node (lf 132504104607919) (lf 1080949679992553500) (lf 909831590682116158) (lf 132504104607919)) (node (lf 1744981) (lf 1144024264971190324) (lf 1744981) (lf 1744981)) (node (lf 8855513644349823500462) (lf 8412697192288196706376) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1286173) (lf 109960223064116) (lf 6494019608349008805910) (lf 1286173)) (node (lf 483381) (lf 1144014369366392872) (lf 483381) (lf 483381)) (node (lf 136903762043093) (lf 1035927976698921014) (lf 136903762043093) (lf 136903762043093)) (node (lf 140204310257855) (lf 9371972927815693402198) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 2483101701) (lf 3391789) (lf 6493992579054663139336) (lf 2483101701)) (node (lf 8338730055520019054755) (lf 918839882200645639) (lf 909828290536620064) (lf 8338730055520019054755)) (node (lf 117111747322053) (lf 9371765739143089799212) (lf 117111747322053) (lf 117111747322053)) (node (lf 123709958062240) (lf 1026932871938015290) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 385055) (lf 3375461) (lf 6125012663782550487052) (lf 385055)) (node (lf 3288702989) (lf 1035913683047612444) (lf 12349390886) (lf 3288702989)) (node (lf 129207314768067) (lf 100059450884148) (lf 129207314768067) (lf 129207314768067)) (node (lf 61030076801099) (lf 7896161332227578953792) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 10256777031044682629126) (lf 85765799510027) (lf 91269397528596) (lf 10256777031044682629126)) (node (lf 3691405331) (lf 8412670146501176623132) (lf 15973417070) (lf 3691405331)) (node (lf 1761367) (lf 1053958868151468084) (lf 1761367) (lf 1761367)) (node (lf 811091) (lf 8634112164368642523208) (lf 811091) (lf 811091))) (node (node (lf 87971467575436) (lf 125353386082356) (lf 7453340372176197894166) (lf 87971467575436)) (node (lf 69823216672799) (lf 954868679756480552) (lf 69823216672799) (lf 69823216672799)) (node (lf 16711885001) (lf 8412616117599299239990) (lf 16711885001) (lf 16711885001)) (node (lf 3318163) (lf 9371999951612480929882) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221666949) (lf 3391803) (lf 7231889363602151653384) (lf 13221666949)) (node (lf 1026915284114751620) (lf 981894679258415176) (lf 7231871364596804927524) (lf 1026915284114751620)) (node (lf 56629748359235) (lf 7822284272944942678060) (lf 56629748359235) (lf 56629748359235)) (node (lf 8634112179769926238370) (lf 1035945568885194810) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1695903) (lf 3539307) (lf 7453250294686092181516) (lf 1695903)) (node (lf 7449485359) (lf 819740897712701468) (lf 118758396592166) (lf 7449485359)) (node (lf 112713499443340) (lf 112155286782004) (lf 112713499443340) (lf 112713499443340)) (node (lf 1925293) (lf 9371927879724791709760) (lf 1925293) (lf 1925293))) (node (node (lf 10805747849) (lf 105562176487464) (lf 8191246162823429537812) (lf 10805747849)) (node (lf 11437512780695877238806) (lf 864785690750451752) (lf 108864805060676) (lf 11437512780695877238806)) (node (lf 122610110881991) (lf 1080983764853276724) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523800679) (lf 9372062994310682837068) (lf 8523800679) (lf 8523800679))) (node (node (lf 12819112095) (lf 139646432870407) (lf 6493992588950267789338) (lf 12819112095)) (node (lf 1581121) (lf 1026932871938015272) (lf 1581121) (lf 1581121)) (node (lf 122060489179290) (lf 9150548930943806783542) (lf 122060489179290) (lf 122060489179290)) (node (lf 3244301) (lf 9150639028225121796196) (lf 3244301) (lf 3244301)))) (node (node (node (lf 79791760605864921497911300) (lf 3457353) (lf 999900281473581064) (lf 79791760605864921497911300)) (node (lf 819750800901554310) (lf 1008923973335646294) (lf 8191147092427720228900) (lf 819750800901554310)) (node (lf 127008023109831) (lf 9150485875051465343020) (lf 127008023109831) (lf 127008023109831)) (node (lf 61029808136231) (lf 1117015860944044090) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 792721505079361672) (lf 3252619) (lf 122055186694156) (lf 792721505079361672)) (node (lf 16040583343) (lf 7084369465202851627036) (lf 12349472816) (lf 16040583343)) (node (lf 5839167571) (lf 1008911876090232884) (lf 5839167571) (lf 5839167571)) (node (lf 69826572574767) (lf 8855355999663247949896) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1269787) (lf 900814492534374444) (lf 6493992586751244533782) (lf 1269787)) (node (lf 9076626847213796245654) (lf 112155286732840) (lf 130856782774366) (lf 9076626847213796245654)) (node (lf 53332287348821) (lf 1117019159478976564) (lf 53332287348821) (lf 53332287348821)) (node (lf 2039929) (lf 9372062998708729348180) (lf 2039929) (lf 2039929))) (node (node (lf 123705863954589) (lf 1053942377691824182) (lf 7010555466210603302938) (lf 123705863954589)) (node (lf 5033730115) (lf 1117015860944044072) (lf 5033730115) (lf 5033730115)) (node (lf 69825364418639) (lf 9371981917422762115126) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277079) (lf 6124985639985762959368) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1335431) (lf 3260711) (lf 6272586614173472079880) (lf 1335431)) (node (lf 3422904355) (lf 126450682773515) (lf 6493992592248802672672) (lf 3422904355)) (node (lf 55530505150531) (lf 1008900880973856812) (lf 55530505150531) (lf 55530505150531)) (node (lf 9371954918370892693662) (lf 981894675969933370) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 86321394720901) (lf 3359067) (lf 8781623031379431981064) (lf 86321394720901)) (node (lf 783720904639398026) (lf 1080990363466727526) (lf 8781623046772594769956) (lf 783720904639398026)) (node (lf 14564270277) (lf 8855419034664868462636) (lf 14564270277) (lf 14564270277)) (node (lf 16711999689) (lf 8633977051981774651456) (lf 16711999689) (lf 16711999689))) (node (node (lf 10182981046450943836164) (lf 9060171787) (lf 7969687075554907602964) (lf 10182981046450943836164)) (node (lf 132504104607889) (lf 7527136358968959959068) (lf 999906881764573252) (lf 132504104607889)) (node (lf 1531272257522516036) (lf 1008918473160097844) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 24696987758) (lf 9150566955237920948296) (lf 24696987758) (lf 24696987758))) (node (node (lf 15944730714125) (lf 116557292929076) (lf 7969759134248457289750) (lf 15944730714125)) (node (lf 532525) (lf 116553870164008) (lf 532525) (lf 532525)) (node (lf 15101272279) (lf 7379562420672666271798) (lf 15101272279) (lf 15101272279)) (node (lf 140204243140798) (lf 8412724223781565628506) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 4630618117) (lf 3211569) (lf 90169080578056) (lf 4630618117)) (node (lf 55528357437477) (lf 981890280943468608) (lf 107762877497376) (lf 55528357437477)) (node (lf 125908377247941) (lf 954857684640153644) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181475939) (lf 1144026463994478650) (lf 7181475939) (lf 7181475939))) (node (node (lf 1187979) (lf 3506533) (lf 84671790792716) (lf 1187979)) (node (lf 11879686315) (lf 7084324429206577840156) (lf 7305766428382346068006) (lf 11879686315)) (node (lf 8634058123378647646346) (lf 954863182198259764) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1630363545429098570) (lf 8855392024062220468288) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 14429905047) (lf 1008892087498440732) (lf 96766955749396) (lf 14429905047)) (node (lf 3557187605) (lf 8634040082585348653084) (lf 7453376422963449479230) (lf 3557187605)) (node (lf 52232641470535) (lf 981902372551442484) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023651) (lf 9150639012831959007304) (lf 2023651) (lf 2023651))) (node (node (lf 2214846491) (lf 126450682724363) (lf 107762206408726) (lf 2214846491)) (node (lf 106115691372719) (lf 1026926274868150312) (lf 106115691372719) (lf 106115691372719)) (node (lf 52232909840411) (lf 7896125297933001785398) (lf 52232909840411) (lf 52232909840411)) (node (lf 3482023) (lf 8486529217773582450784) (lf 3482023) (lf 3482023)))) (node (node (node (lf 188423) (lf 3309887) (lf 828759097586614280) (lf 188423)) (node (lf 56627600613411) (lf 1080973870792310856) (lf 7969741127546529169444) (lf 56627600613411)) (node (lf 47834057990211) (lf 8412580083304722071596) (lf 47834057990211) (lf 47834057990211)) (node (lf 1603336999258325028) (lf 1144031961552699450) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1140957193) (lf 3408241) (lf 909828289194442764) (lf 1140957193)) (node (lf 4228243495) (lf 918820090991247388) (lf 8781650069469870669862) (lf 4228243495)) (node (lf 7449731147) (lf 123151745237044) (lf 7449731147) (lf 7449731147)) (node (lf 1876173) (lf 8855446067257749012544) (lf 1876173) (lf 1876173))) (node (node (lf 14563844233) (lf 117656804573224) (lf 130851816718356) (lf 14563844233)) (node (lf 105015777091751) (lf 963864884028997672) (lf 118760409858116) (lf 105015777091751)) (node (lf 122609976631495) (lf 1035951066443415604) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986798647) (lf 8855401042256591503444) (lf 7986798647) (lf 7986798647))) (node (node (lf 14966579355) (lf 100064886734902) (lf 7969732114849716273178) (lf 14966579355)) (node (lf 4362477601) (lf 981901273039798312) (lf 4362477601) (lf 4362477601)) (node (lf 53332690034775) (lf 8486484158687564480566) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244303) (lf 9372063010803357253738) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13490069641) (lf 3375437) (lf 104462731952136) (lf 13490069641)) (node (lf 8486322024707295297670) (lf 1053959969877868630) (lf 12349374500) (lf 8486322024707295297670)) (node (lf 8486466157489772093574) (lf 8412634126500250615852) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13208400242012120989734) (lf 1080989262411497530) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1812127763) (lf 3449251) (lf 6051207677487115059220) (lf 1812127763)) (node (lf 26941055115281) (lf 8633895967397272535068) (lf 8191210149419573297200) (lf 26941055115281)) (node (lf 6107619411) (lf 1080969471201902644) (lf 6107619411) (lf 6107619411)) (node (lf 110621361574202983892762670) (lf 8486457146985404858440) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 32437673615379) (lf 1026915279751708683) (lf 7453223278585886048278) (lf 32437673615379)) (node (lf 136902151184567) (lf 123151745187880) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526963769431) (lf 1144042956669141044) (lf 66526963769431) (lf 66526963769431)) (node (lf 25233924184) (lf 8634058128869695373398) (lf 25233924184) (lf 25233924184))) (node (node (lf 12953329821) (lf 105562176487482) (lf 7969786158045244817434) (lf 12953329821)) (node (lf 6644359235) (lf 1144039658134208552) (lf 6644359235) (lf 6644359235)) (node (lf 140202833862875) (lf 9372062982216054931510) (lf 140202833862875) (lf 140202833862875)) (node (lf 3195163) (lf 7453151213295266594824) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 286731) (lf 3211553) (lf 6272568599774962565128) (lf 286731)) (node (lf 12953329809) (lf 116557561364538) (lf 8191210137324945391642) (lf 12953329809)) (node (lf 14161584323) (lf 1117021358502264872) (lf 14161584323) (lf 14161584323)) (node (lf 140202833862863) (lf 981890277923356730) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 614411) (lf 3391829) (lf 7453376393276635529224) (lf 614411)) (node (lf 1333091880732508196) (lf 1008926172627337306) (lf 7969849213937586257956) (lf 1333091880732508196)) (node (lf 48933166964745) (lf 8486457131592242069548) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911015) (lf 1117021358502264890) (lf 16040911015) (lf 16040911015))) (node (node (lf 14161191059) (lf 3219847) (lf 7453160227091591118868) (lf 14161191059)) (node (lf 62126769446953) (lf 954848888547131420) (lf 7969885249331675054128) (lf 62126769446953)) (node (lf 14295916691) (lf 963880277192015924) (lf 14295916691) (lf 14295916691)) (node (lf 140203773485287) (lf 8265105225299742343240) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 120407194837147) (lf 3892740103) (lf 7010510428015306260502) (lf 120407194837147)) (node (lf 4228341787) (lf 136347495333928) (lf 4228341787) (lf 4228341787)) (node (lf 66526963769417) (lf 900819985864540214) (lf 66526963769417) (lf 66526963769417)) (node (lf 2089087) (lf 8634085150467459645526) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335443) (lf 3522857) (lf 7969687068957837836296) (lf 1335443)) (node (lf 12013838499) (lf 136347495383047) (lf 7305658338692754096160) (lf 12013838499)) (node (lf 55531042054213) (lf 1116987273641361452) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401457315872) (lf 1080973869248479290) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 112711552966797) (lf 3318163) (lf 81373255860236) (lf 112711552966797)) (node (lf 3288703019) (lf 1144046255808168048) (lf 828759099599880230) (lf 3288703019)) (node (lf 50033081294923) (lf 9150611975841031946284) (lf 50033081294923) (lf 50033081294923)) (node (lf 1117024664420122824) (lf 7896125303430559924288) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 14295408773) (lf 774704900767711239) (lf 6125057704176870785044) (lf 14295408773)) (node (lf 1080969475564880016) (lf 8486367050803601473564) (lf 999907981276201030) (lf 1080969475564880016)) (node (lf 117112149942421) (lf 1117004865827602484) (lf 117112149942421) (lf 117112149942421)) (node (lf 1974511) (lf 8855446071655795523656) (lf 1974511) (lf 1974511))) (node (node (lf 2214830093) (lf 119855827861556) (lf 8191147084731138834454) (lf 2214830093)) (node (lf 1564735) (lf 126450682773544) (lf 1564735) (lf 1564735)) (node (lf 136904298930389) (lf 8412580088802280210486) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195139) (lf 9371954915616207143002) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000343173) (lf 3473717) (lf 7305658325498614562824) (lf 10000343173)) (node (lf 88255274378863047984037892) (lf 1080969472745799744) (lf 8781559994178788212768) (lf 88255274378863047984037892)) (node (lf 8412634141899923931268) (lf 1035922479140782124) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504023779) (lf 1053958868151468090) (lf 15504023779) (lf 15504023779))) (node (node (lf 1302667) (lf 3457383) (lf 6493992581253686394892) (lf 1302667)) (node (lf 11879686285) (lf 8043555121041219354652) (lf 7453367402570055188518) (lf 11879686285)) (node (lf 182524098199564) (lf 1035927976698888244) (lf 182524098199564) (lf 182524098199564)) (node (lf 16040943787) (lf 8412679173491640680512) (lf 16040943787) (lf 16040943787))) (node (node (lf 14563860629) (lf 94567328481320) (lf 999900282278887444) (lf 14563860629)) (node (lf 34638307680279) (lf 8855446047466539712540) (lf 7969903271426765963326) (lf 34638307680279)) (node (lf 103367511432038939215151174) (lf 1080981565829988404) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1728691) (lf 9150548943038434689100) (lf 1728691) (lf 1728691))) (node (node (lf 4228112411) (lf 128652189450292) (lf 118757322850326) (lf 4228112411)) (node (lf 140200551833759) (lf 954873077803057192) (lf 140200551833759) (lf 140200551833759)) (node (lf 12765570287405265141786) (lf 8634031089679745056822) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211529) (lf 9371999954911015813216) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1368199) (lf 3211591) (lf 7969786148149640167432) (lf 1368199)) (node (lf 88858040197222780681601030) (lf 1053954470104891403) (lf 93469494558756) (lf 88858040197222780681601030)) (node (lf 98531217785703672605851654) (lf 9371810775139363586092) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876165) (lf 1080983764853276730) (lf 1876165) (lf 1876165))) (node (node (lf 3288604689) (lf 3539313) (lf 7453367388276404027404) (lf 3288604689)) (node (lf 12819243183) (lf 1026906483658752028) (lf 7453340383171314171946) (lf 12819243183)) (node (lf 14966972619) (lf 136347495383092) (lf 14966972619) (lf 14966972619)) (node (lf 62129856929895) (lf 8855473088855513284672) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14564139145) (lf 136348502523944) (lf 7010456384819777716246) (lf 14564139145)) (node (lf 105015642841255) (lf 1053936877918584872) (lf 122059079008326) (lf 105015642841255)) (node (lf 9076798002144061571270) (lf 1035953265466703924) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130743) (lf 8634085149367948017748) (lf 16712130743) (lf 16712130743))) (node (node (lf 53330676293661) (lf 954863185889493046) (lf 91269800181786) (lf 53330676293661)) (node (lf 869299194036617376) (lf 1008923970718318632) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 53332690001951) (lf 8634085132875273601078) (lf 53332690001951) (lf 53332690001951)) (node (lf 3195157) (lf 6493884492663606050824) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359011) (lf 7453160220494521352200) (lf 77978150488493595035746308)) (node (lf 8265006124671624773776) (lf 119856096297018) (lf 111061009776666) (lf 8265006124671624773776)) (node (lf 15235342531) (lf 94561892728876) (lf 15235342531) (lf 15235342531)) (node (lf 140202699612319) (lf 1053947873035026490) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1663115) (lf 3359063) (lf 7969903241739952013320) (lf 1663115)) (node (lf 58827831877675) (lf 1035951068658057312) (lf 108862657576996) (lf 58827831877675)) (node (lf 1477229061188665352) (lf 8412679162496524402732) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 131407143297191) (lf 7527172407557188288576) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161240211) (lf 3408255) (lf 6051225691885624573972) (lf 14161240211)) (node (lf 91882494649641645491159056) (lf 1026906483658801180) (lf 122057602613296) (lf 91882494649641645491159056)) (node (lf 14698569923) (lf 1053952271081603124) (lf 14698569923) (lf 14698569923)) (node (lf 140203773452463) (lf 9150548940839411433544) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 981871590655615114) (lf 105557411659783) (lf 91269531746326) (lf 981871590655615114)) (node (lf 32439015923739) (lf 963870381587218472) (lf 32439015923739) (lf 32439015923739)) (node (lf 12691900407449987481672) (lf 981884780365168694) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 1720444884563509310) (lf 8634103164865969160278) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 1089541) (lf 3260715) (lf 6493974564656153624584) (lf 1089541)) (node (lf 15235080355) (lf 900825483422728199) (lf 7453250305681208459296) (lf 15235080355)) (node (lf 117111478853827) (lf 7896026213243641315372) (lf 117111478853827) (lf 117111478853827)) (node (lf 15101313240) (lf 963882476215304250) (lf 15101313240) (lf 15101313240))) (node (node (lf 7527046286980775231620) (lf 3473761) (lf 7453160222693544607756) (lf 7527046286980775231620)) (node (lf 3020251149) (lf 85765799608348) (lf 7969786164642314584102) (lf 3020251149)) (node (lf 120410282221763) (lf 8855491092258906521644) (lf 120410282221763) (lf 120410282221763)) (node (lf 136355549855944) (lf 8633995066380284166208) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 47832446984211) (lf 85771235524636) (lf 6494001592850987663380) (lf 47832446984211)) (node (lf 3959857203) (lf 9371810766343270563868) (lf 999910180299456586) (lf 3959857203)) (node (lf 972894631594852500) (lf 1008922871206674484) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 974947) (lf 8634103157169387765832) (lf 974947) (lf 974947))) (node (node (lf 88521223348365) (lf 123151745187851) (lf 12349259798) (lf 88521223348365)) (node (lf 69823350956079) (lf 139646432919592) (lf 69823350956079) (lf 69823350956079)) (node (lf 16711885013) (lf 7822320307239519846454) (lf 16711885013) (lf 16711885013)) (node (lf 3260675) (lf 8855473103149164445786) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074117765) (lf 3408183) (lf 8191102041038283653128) (lf 11074117765)) (node (lf 125355869642914) (lf 954873081225707592) (lf 8191327234213792120864) (lf 125355869642914)) (node (lf 1630279) (lf 1144008871808286764) (lf 1630279) (lf 1630279)) (node (lf 15504007331) (lf 981902372551442490) (lf 15504007331) (lf 15504007331))) (node (node (lf 1433735) (lf 3441003) (lf 7453232280287582666764) (lf 1433735)) (node (lf 3288719403) (lf 8633850931400998748188) (lf 8191246172719034187814) (lf 3288719403)) (node (lf 112713566560397) (lf 1144014369366392884) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974507) (lf 8412697187890150195264) (lf 1974507) (lf 1974507))) (node (node (lf 12416376969) (lf 100064618266664) (lf 7453367392674450538516) (lf 12416376969)) (node (lf 11437260579116744491030) (lf 94561490010152) (lf 122058542137406) (lf 11437260579116744491030)) (node (lf 122610110882003) (lf 1026940568519524404) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121147495) (lf 8855464088253328293964) (lf 8121147495) (lf 8121147495))) (node (node (lf 6375858207) (lf 136348502523956) (lf 7453205266386399789082) (lf 6375858207)) (node (lf 1144019871287591070) (lf 1053952271081603112) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 120410684874907) (lf 8412679167994082541622) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326217) (lf 8855473108646722584676) (lf 3326217) (lf 3326217)))) (node (node (node (lf 40134926016521) (lf 3342663) (lf 909828288926007304) (lf 40134926016521)) (node (lf 100617059360931) (lf 1117009264881107028) (lf 7453277329477995986980) (lf 100617059360931)) (node (lf 127007486189767) (lf 8043681230626878980140) (lf 127007486189767) (lf 127007486189767)) (node (lf 61029808365639) (lf 1035951066443415610) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 10805715081) (lf 3473779) (lf 111060070252556) (lf 10805715081)) (node (lf 16040452267) (lf 1116978477548339228) (lf 122057199960106) (lf 16040452267)) (node (lf 16040845519) (lf 954868679756480564) (lf 16040845519) (lf 16040845519)) (node (lf 69826572574823) (lf 9372026958916594040896) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 972878684649324680) (lf 94567328546860) (lf 7453205264187376533526) (lf 972878684649324680)) (node (lf 7010591510958326464662) (lf 3892740136) (lf 130855440597066) (lf 7010591510958326464662)) (node (lf 9076798002144061472918) (lf 1144039658134208564) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781975) (lf 9371981933915436531796) (lf 16577781975) (lf 16577781975))) (node (node (lf 10625756967207516225552) (lf 1008906381149601846) (lf 7453250302382673575962) (lf 10625756967207516225552)) (node (lf 106115221553312) (lf 1026940568519524392) (lf 106115221553312) (lf 106115221553312)) (node (lf 69825364451415) (lf 8634103147273783115830) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162391) (lf 5534689829625983565832) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 8781325793804024987656) (lf 1335429)) (node (lf 2886000675) (lf 125351036928011) (lf 130852219371546) (lf 2886000675)) (node (lf 1613893) (lf 954857684640104492) (lf 1613893) (lf 1613893)) (node (lf 8265145767599913156766) (lf 918844280247222330) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 81000833945388945089052676) (lf 3178841) (lf 122054918258696) (lf 81000833945388945089052676)) (node (lf 90068884532267569981440010) (lf 1144037459983581280) (lf 122056797306916) (lf 90068884532267569981440010)) (node (lf 14564270279) (lf 8265123224305089069100) (lf 14564270279) (lf 14564270279)) (node (lf 15504023753) (lf 8265042170506912530496) (lf 15504023753) (lf 15504023753))) (node (node (lf 46732801187861) (lf 3539327) (lf 7231817312605183361044) (lf 46732801187861)) (node (lf 106114751766673) (lf 1116978477548388380) (lf 12752191550) (lf 106114751766673)) (node (lf 48933972369429) (lf 954875276826345524) (lf 48933972369429) (lf 48933972369429)) (node (lf 9372026984762365821102) (lf 8486484168583169130568) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 18143888236565) (lf 109955995041803) (lf 7231889371298733047830) (lf 18143888236565)) (node (lf 483373) (lf 105557411708968) (lf 483373) (lf 483373)) (node (lf 14564384981) (lf 1053942375476838454) (lf 14564384981) (lf 14564384981)) (node (lf 140203773386943) (lf 9371981935014948159574) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 4630585349) (lf 3440941) (lf 828752500516749320) (lf 4630585349)) (node (lf 1351717) (lf 918839882200645643) (lf 12349341728) (lf 1351717)) (node (lf 112713432342661) (lf 864785690750566444) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101264032) (lf 1053954470104891450) (lf 15101264032) (lf 15101264032))) (node (node (lf 647199) (lf 3391845) (lf 6272586616372495335436) (lf 647199)) (node (lf 11068262641749675245580) (lf 774704901304713244) (lf 972878685722574886) (lf 11068262641749675245580)) (node (lf 8043708269824413548682) (lf 864791188308672564) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61030076801067) (lf 8043735284817523802176) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 10256777044239291965446) (lf 85771235573788) (lf 7453250299084138692628) (lf 10256777044239291965446)) (node (lf 12282388643) (lf 8634031075386093895708) (lf 999917876880851032) (lf 12282388643)) (node (lf 52232775721031) (lf 1080980466318344244) (lf 52232775721031) (lf 52232775721031)) (node (lf 811059) (lf 8855473093253559795784) (lf 811059) (lf 811059))) (node (node (lf 86321998758028) (lf 125351036878859) (lf 104463671476246) (lf 86321998758028)) (node (lf 96111964126363120197550110) (lf 963875879145439272) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9150593986187843240136) (lf 8633977046484216512566) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3326211) (lf 9150666044325327929434) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221798021) (lf 3211583) (lf 7453250292487068925960) (lf 13221798021)) (node (lf 125355869642884) (lf 1008916276754251848) (lf 7305658340891777351716) (lf 125355869642884)) (node (lf 47834058006599) (lf 7896071249239915102252) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876069) (lf 1053959967663112250) (lf 1876069) (lf 1876069))) (node (node (lf 1695919) (lf 3285391) (lf 828759097855049740) (lf 1695919)) (node (lf 3154468903) (lf 85765799706652) (lf 122056931524646) (lf 3154468903)) (node (lf 1695823) (lf 116553870164020) (lf 1695823) (lf 1695823)) (node (lf 1974501) (lf 8412724209487914467392) (lf 1974501) (lf 1974501))) (node (node (lf 12416458901) (lf 109960223064104) (lf 111060607123476) (lf 12416458901)) (node (lf 11437512784544503480342) (lf 900814488306286632) (lf 7969885260326791331908) (lf 11437512784544503480342)) (node (lf 135804653084887) (lf 1117012562409111604) (lf 135804653084887) (lf 135804653084887)) (node (lf 8523800663) (lf 8043744303011894837332) (lf 8523800663) (lf 8523800663))) (node (node (lf 14966595743) (lf 139647037456436) (lf 7010501423015074758682) (lf 14966595743)) (node (lf 4362592305) (lf 1053954470104891432) (lf 4362592305) (lf 4362592305)) (node (lf 120410617757850) (lf 9371909859828724056118) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293453) (lf 9371999957110039068772) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9740205152082650513412) (lf 3490121) (lf 1071957875511640072) (lf 9740205152082650513412)) (node (lf 1035923583015338118) (lf 1008923973604081750) (lf 882806693040783396) (lf 1035923583015338118)) (node (lf 7896134315035445444742) (lf 9371846803936382615596) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13208400242012121219142) (lf 1144037459110920250) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1204243) (lf 3375481) (lf 130851279847436) (lf 1204243)) (node (lf 1450033) (lf 7896026204447548293148) (lf 7453340386469849055280) (lf 1450033)) (node (lf 6107603027) (lf 1026926274868150324) (lf 6107603027) (lf 6107603027)) (node (lf 69826438324327) (lf 9371864833728054919240) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 32437673631771) (lf 918828887084204043) (lf 7010501420816051503126) (lf 32437673631771)) (node (lf 9076653869361651826838) (lf 116553870114856) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603593) (lf 1144040757645852724) (lf 48934106603593) (lf 48934106603593)) (node (lf 206716307161176) (lf 8265123247394833252438) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12953329823) (lf 1080963975187660854) (lf 7231916395095520575514) (lf 12953329823)) (node (lf 5570601027) (lf 1035953265466703912) (lf 5570601027) (lf 5570601027)) (node (lf 69825364418591) (lf 8855491097756464660534) (lf 69825364418591) (lf 69825364418591)) (node (lf 3293463) (lf 6272559592575707807752) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1597575) (lf 3309863) (lf 6493947543058389352456) (lf 1597575)) (node (lf 6644129827) (lf 126453166161978) (lf 7453223284083444187168) (lf 6644129827)) (node (lf 55531042021443) (lf 1026915279751774252) (lf 55531042021443) (lf 55531042021443)) (node (lf 9371950412022486253726) (lf 1008916274136809530) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 95118293082253) (lf 3391835) (lf 5534689831825006821388) (lf 95118293082253)) (node (lf 1053937981860438154) (lf 1117019160485757030) (lf 7231889380094826070054) (lf 1053937981860438154)) (node (lf 13490495625) (lf 8412724198492798189612) (lf 13490495625) (lf 13490495625)) (node (lf 16712081637) (lf 8855337980866691924032) (lf 16712081637) (lf 16712081637))) (node (node (lf 10537312403) (lf 117656804573195) (lf 8781343814799604269076) (lf 10537312403)) (node (lf 864788446912544912) (lf 7822284264148849655836) (lf 1071964475802632260) (lf 864788446912544912)) (node (lf 1531272257522515988) (lf 1026932871938015284) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 202317723713584) (lf 9371927884122838220872) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1946378261) (lf 116553870114827) (lf 7305703369191469744150) (lf 1946378261)) (node (lf 532509) (lf 117653516009512) (lf 532509) (lf 532509)) (node (lf 136903762043081) (lf 7822284278442500816950) (lf 136903762043081) (lf 136903762043081)) (node (lf 140203706269886) (lf 8486511200076538052698) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 2483200005) (lf 3244337) (lf 7969732104954111623176) (lf 2483200005)) (node (lf 55528894308389) (lf 981890281211904064) (lf 7453376406470775062560) (lf 55528894308389)) (node (lf 117111747289221) (lf 963864884029112364) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778806307) (lf 963886874261880890) (lf 6778806307) (lf 6778806307))) (node (node (lf 1187975) (lf 3539301) (lf 8781343810401557757964) (lf 1187975)) (node (lf 95119232770189) (lf 7379472334386467536924) (lf 7453340380972290916390) (lf 95119232770189)) (node (lf 8634058124478159274122) (lf 963870381587218484) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1630363545429098538) (lf 9150539929242110165056) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 7896026205551422750854) (lf 1053928084040663068) (lf 855785094202769428) (lf 7896026205551422750854)) (node (lf 29140480991253) (lf 8265123215508996046876) (lf 108864402407486) (lf 29140480991253)) (node (lf 52232641470487) (lf 1008923970718318644) (lf 52232641470487) (lf 52232641470487)) (node (lf 2023635) (lf 9371999941716876279880) (lf 2023635) (lf 2023635))) (node (node (lf 2214846487) (lf 126453166161972) (lf 108861718052886) (lf 2214846487)) (node (lf 106115691372703) (lf 1035933474257109032) (lf 106115691372703) (lf 106115691372703)) (node (lf 1558297154224275530) (lf 8265060179407863906358) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3514795) (lf 9150612004428334268512) (lf 3514795) (lf 3514795)))) (node (node (node (lf 319495) (lf 3350935) (lf 7010555456314998652936) (lf 319495)) (node (lf 30239724216359) (lf 1117002667811340360) (lf 6494019616045590200356) (lf 30239724216359)) (node (lf 56630151012419) (lf 8486367059599694495788) (lf 56630151012419) (lf 56630151012419)) (node (lf 1603336999258325028) (lf 1008926169741606970) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 2214731789) (lf 3441009) (lf 12349177868) (lf 2214731789)) (node (lf 7449468967) (lf 954848888547082268) (lf 828759099868315690) (lf 7449468967)) (node (lf 6375989319) (lf 125351036928052) (lf 6375989319) (lf 6375989319)) (node (lf 1876141) (lf 9150593972437638709312) (lf 1876141) (lf 1876141))) (node (node (lf 14564139157) (lf 123154362794024) (lf 8191327227616722354196) (lf 14564139157)) (node (lf 105015777091735) (lf 981879282806915112) (lf 122058944790596) (lf 105015777091735)) (node (lf 122609976631447) (lf 1053965465221333044) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986667575) (lf 8412697198885266473044) (lf 7986667575) (lf 7986667575))) (node (node (lf 12819095703) (lf 864791193073483830) (lf 6494001596149522546714) (lf 12819095703)) (node (lf 106115691389105) (lf 1008922871206674472) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332690034767) (lf 8634058111277509328950) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260687) (lf 5534653800828964536328) (lf 3260687) (lf 3260687)))) (node (node (node (lf 900799099506311300) (lf 3391821) (lf 7969849198544423469064) (lf 900799099506311300)) (node (lf 26940786663461) (lf 1080981567373705302) (lf 972878685588357156) (lf 26940786663461)) (node (lf 8486466157489704943750) (lf 9371864818334892130348) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911075) (lf 1117018059967332410) (lf 16040911075) (lf 16040911075))) (node (node (lf 5570256915) (lf 3473785) (lf 6124994653782087483412) (lf 5570256915)) (node (lf 62125695672361) (lf 9371765730346996776988) (lf 8781505959779352690736) (lf 62125695672361)) (node (lf 6107586579) (lf 1116998268757737524) (lf 6107586579) (lf 6107586579)) (node (lf 140203907735787) (lf 8634031099575349706824) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 85231410240267290920763402) (lf 1053936877918584843) (lf 90170020102166) (lf 85231410240267290920763402)) (node (lf 16711622839) (lf 125351036878888) (lf 16711622839) (lf 16711622839)) (node (lf 66526426882121) (lf 1117024657037197364) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712130777) (lf 8855419057754612645974) (lf 16712130777) (lf 16712130777))) (node (node (lf 15100813469) (lf 105562444922938) (lf 909828290133966874) (lf 15100813469)) (node (lf 5570650179) (lf 1053968763756265512) (lf 5570650179) (lf 5570650179)) (node (lf 123710025195679) (lf 900825483422728250) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244315) (lf 81372987424776) (lf 3244315) (lf 3244315)))))))
set_option maxRecDepth 524288 in
private def p37331 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20ca7d5501848a53fe1cd830aa9fb0d24a1a54fb81fa0d24a3b54f9852e002c0bf54f7818a0c9aa7ac031013153ce1eb83b8a9e351e441654ef84460b0ca2854ed80b604d23ecc7d9017523ae48488eb0e752e2e1d58b8aa9d723d43f994c6a9d3016c140803500e1539e1c683b6a9cb100c23b545981c60a0c1689434861f0f6c187543580b61fdc453881f04ce002c00194348fef016c3e687f728b1216e46b885aa9c70f54151831ea84b0b9ca1254e181fa0714042838d069205fca6394dfa8a61ffaa1fc00f017650fc3d354dd914e20c2437c85f10dd536e395832690bb2174a6cc8a71005535e1ca8b02a8c7518c05d54d5809e0afc112824ca9a71f6c05d5441871a02eca20817ea9a351ec0f554cf8446512aa66c3951cf9532e02d80dd012a01cca64d4790fa9531e07e813285230e3414854c59a960e5472e54c39cd653061ca8d58a97f13f42ee85c0a83f019ca0f54bd85ce0f3aa5dc4f70a3952e60428290a96f0e6c66954b587263a72a59c39b0726338a412d40f11fe238c41282869d130e5474454ada95a338aa58c39719c552be1ca8c48a95b0e4c67d4e0f872a0e6c7074eed87263bb242ac90910a952ae02d80e3037e07ac09994a9a8a62022a53c8d7105d529672b83951a89528e41888a70fad528607682c3063d2c4e1ca8b12a93f1d342f09406a93b022407682c328e1526e1728274a933238c412541f85ca507aa4bd3bd0c4d52560ff8636913f242444f5493a8a620b2a48c627277a1dea47dc8fd11f51f863f080ba910f24244434ba997520e545c1546d842e51b4a14548f840a0fb2a46c7570bca1e3aa12c1db07a54ff607594249217243448593fc8fcf1f9c48387c6a91703a4a305489872a2aeaa43c399189d52161bf83caa90731241ca8c22a9030a4c05d943f105520a64828828a8ff0e54614547d91ea206aa3dc80928f323d43e4547580be0a0ca3a547780ba02ec4208138a8eb00cc03847d3920e1f4a41dc83b061951ce32d942d8e7650b445a5471809e02a2a37c08500be085ca2e946d852651ae40c9469920e20aaa33c20507dd519602f945ca8c71f6448287d0a8c3022402280a88fc71ba465547b990de02ec3dc87e28fbb1f7405d486991ea21a240bc81728b9517e40f88a710d9517610b8268a8b703f43d8545980e200040995457812a0c2c3e989071079515642080ba8f631ec405d545391ea1fca420c7f311ea1f723d8c7b10fbd1ed63da8840a8a3013c1265425811206bca1247ef920a1fba3d2c05d0f49513e02e803501c6513603894278176509c3e2544b85e2019c1ae8274a893235c40047f587aa07aa3d8c7b10fea04caa18d431102d511e0e28132a88b241440b5443920e1ff2432c90510c951063fe943f920e1f6aa1ec0e7287150ee1ea84d7287307ac05d94271009063e045818e8f5b0f4c17383ee8f53030418f47a581fa02ec3ec87db0fba1e943d487ad100a1ff43f981ed0302177409a54378fea235c40e5435826601c4a19c7ef286324143e2542f920e1f9aa16c90d11d150ae3da881e919b243c12bc9091199093e127801704ad064e0458192a853085c13341938212064a41dc0bb1076509e48287d8a84b013405454238182030c1e9542180ce0bc4a0fc22304e9507603382f1044609da470c9130e3e1ef63de88e0a83715cca0cc7770f7723ec3dd88df0e39505e3a693f90f19505600c802b0499504e0788322a823022c0c953898e9a4e22a07c74d0ef10f362b9877a87970f3406983ca8f87242c3e188f70ef1503606a83cea8171c043cd54098ee60dec09e833706e5501e2c393c090a710d429547c18f82214aa02c5950f09500e116822f0e911efe446877b0f7e24029fcd3f91215500609e8374a7ff1d3c3bb53fd8e9a1e3a9fdc8f9108b242442253f98f8623dc3bd53f781ae18729fac76706fa1e129f9cc45072a307a9f8c74d0ef54fbe183871ea7db4e9c01653eb860e32929f4c7590f1d2136486884ca7cf04940d953e589fa17029f1c5010b2e4f86092852ca7bf31749eec39b183d4f6e27b851ea7b32b2c1d18c1ea7af0cb4130835091db23b439d488991fa22229eac7610f354f4e0298250a7a3221444ec90d11394f3e44e890d11ed4f363dd885106a54f2e2a38885111f24344474315863a0c5406c53c9804e00a432a53c7840202840da53c585da0a729e1c78b0e3a242c48688daa7831ddc9dfc625277b23ec47e88aca7771d641d68350a77315dc9dbc4f50a394ed600a8029088915be205856ea767023c272840b097d4ec627581e10aca185a9d7c86b275b235c3fa53ab88f21a2634086890e914ea606580d100594e9e11382290e914e9603484e508ed4e8e27780d8a2bf041c28951558e7a1d0c2b5510ba2be442c29d9154a7431d843c2539f8d621aac9cec7630f094e6e03180f100fd4e66031849f00fd4e5e07983e5064d4e563b087690d4d186617487188adf023c27284b68ad315bc39f85688c2b186406a8614a72708ac14e53918ef2196c9c7c8f9116f242445b538d8e8e1cfc0ec81db06e54e2e25485c4a7131de43c688f7270f24344855385821e06327aecf5d1ed215e47c44f5d8afa160c7ae53838b0e1df29c0c7530ef54dfe59583991c214df6282850700594dee2ee84fd0b7d4de69bc857d0afe3a5a9bcce930b0e3b129bbc45b0915) (ReplayFast.packedGroup 6 0x3940e3838d07b654d48998145256554de1698085042e0e3414b882b120e1f6c41688f510361f243d581c700be03ec3fe819720620394141803301765174007807509ae19b41f88455090211e491f5535832e54c614a81eaa8c3021416987f3030a518410b814b028254c447a882d052e0e348ff55318f9241bc8a1952d81ca51d2a30c18502964aca3f9c1850fe6053c97947f3830a1fcca3094fb829e4b8aa30c14928c153e607082a9033253aaa79d4f30332065c85254f3a186067489154eb810a0e3414b8831114e1f5c3fe800101292176169885ca8c35184a73c14f23fd518610b82d328c21ff407d94e5829e050c8a15461829e050ca28d235032e450a42ec0e707b60c2a3fec085038e0e3442e817e8fe7053c9594295810a202c40388d7120e20bc3fe94f8830b061414a92bf25ee480c97391b505a2020c10b92d32472039c3f990e3055206641498831114e1f5c04a80392296056c98a47f3a62a0114074920325a6085c07e81c501060b4402f806328a20a4c41688f50fe601fc0b3849b026a4d1c29d933ca8a303a4151951328c14b4e0b09314852b0a548fc92ab25c24684041838d05ba085ca284295902e0a5496991ef233243540709303245e0f6c0cc9471838e2004a5481eaa5a70b4c042821725a645a485781c7071a038415482971062229c3eb8803235a05848b78199012a00040bf52d3842e021416981cb069251c485d82a905264b4c41654c7903e51c610b808505a60e34a28c297285320b4867c8f50fe6200214ac2d3254247948c690cf010a071c1c680fd05520a5441888a7100605fc0cc819d245205548994817a5a2205c975530382c24b8a40bc81722d2207c98180e7239d4c0e1a481cb042e0b4c40f91cf07b64c0c969c8f525a647fa981c08501d2202441681eb052606541519460a5a7017c3f9952524b3056c88c481f82c247fa40bc217010a017c16981c7071a0a5c416882b11ea241c3f9881b100e215c40b80e7103e0d24a14830529cd207e8d6816122dd205e0e38801235a05848b783db03d6065c0ad91069003071c02f8349298d06160c293448ff703f40e280830f8a24143fd838902fd11fe02f861f08fe1f143368905102d187e0388079006e1204a7293388bdb055c8a54185903e4c0c95592a1209247948c68085071a071c07e8801030a05fc2f6819b245117b60ca85b901ca016c04282d301d64964416882b11ea241c3f987db10ae17b405d92d309ae075c09a85350c3e1e1ca7945ed81ca016c16985eca4b302140448297052a0854151947124b117b6416882b11ea241c3f987db0bda04d2400c38d010a0b4c40088d7105e0a5c14a8211042a0a8ca289258a6074c0c1a491c2a9b303ec883530385ba4c0c81191f922d20394141952ca6070b7402f8083038e4c0c1c68217052e20b4415883111ea241c45387f310361f6c42b88032852539c1dd946d29b2531c8d054d98b721e1c0e3808305ba017c141830507b654eaa36c1c701060614a9a80fd23414c0e0e382dd29f64b8240fd345103e54c498192ab254241248f290cf05a602141c680e500620aa414a8831114e1f5c04a8199033a48a40ab9132a6070d24a6c9168903f4d14a369345103e020c0e3930325564a84824918d219e0b4c1c6805b05520a54a75882ca607071c041805f05ba54dc83192e1234243641c6821701fa03740188297105a20ac47a89070f561fcc40d87db001e04e413680bb07e2117c29a866d09ae4c0ca9fc06908fd54de16e805f038e020c2dc9537071a085c14b882d105623d448387f310361f6c42b942929ce0eec141830507b61e1ca9dd00f017640c407e81390be6135ca9cc5352122075c30f553785ba071ca7dd19920ae0a0ca9f45ed8bda02ea2f9c2dd0be617bca7d481faa72207ca36d1e5204647e485d91ef00be0b741418081055251b240fd5390106071ca9b81c701060b7440f92e123420e3410b80fd030a2176a538296903f0b740e3881f07aa54ec0e3808320ae403c1c694e701fa21740c2481f85ba071c40f95412a770a0c07294352a75550682b838d1b09207e16e81c72a6a54ec07e881f20ae54fe0729434aa7b186c30e85090bad207e16e805f038e020c1c6881eaa770b7402f8083233242bc1c69429055251ac14a553585ba071c041828305f6415c807838d01fa54d2a9cd53923ca0d248b455398106071ca6c9537a5564a848c690cf05a60e3407e82a92a6b061414a94a7a94e2002a6cc08300be0b741a491a1201e4664857828301ca0e3410b8031052e20b447a87c900e1216616e805f038e539c42c9428903f50a40c294d9103d216640d88f510b154ce979828320dd54c6959952f869246b2a96c1cb286954ae3749388aa5324143fd552781020384159803b0129549607c8132aa471cac1915521847e4e42a84c2f300ce5422a8fc22304a55476238856caa37018c024807eaa3313ac348551180c654423efc7df0175545e2ce8636a9c3017ca7055158b6218daa89c15b0365544624d807ea8c7518c04c550f95e60eb458054db85d2536a3f5c8d70fd554360fe83eeaa170f6c0f555098d0e09daa83c8650f89541602d828300e13df67da8fa10bca3df2602c2d7285121ee433890710f512ee04784ba908302ec4208134897f023c25f4c019802301437b8c0aaa07082c1f654fb838e)) (q (ReplayFast.packedGroup 6 0x483c96880bb068a085c16881ef056a20b4a3e8267050620bc42d813907ae187c0a7923507764c521ebd2d101760d1410b82d103de0ad4416947d04ce0a0c417885b28a604e41b783d70c3f206c9a243d787ae187c95991b48c3f038415488f502b653ca1ebd0c321c60eee1ed9384856b0a4c30f82a9217504e69688139056a0a0c971816120ad0ad6968813923de07bc86a92e72606415c97183bb07ae0ad22f9c4f70842147215ac03101c20b4415a88f287770674182c157226d04e696882d103de02ec1a2821702720c1485d82a9052620b4a3e8267050647fc0b09022860b085c168861f105a20bca3e885b04ce0a0c182814920f50c161418217270a0bec18281491fd254cc47a81570fe504e6968821705a207bc05d834506de04e490190bb22d20aa4a638293204620b4141947d180904e610b82d10c3e20b4417946928a651f4a24885b04ce0a0c09c92d320f504e6141808505a2017c1c681c7270a0eec182878729a6135c0b0900f28da03f409c85b90be654e230fc29705260e3415490e283df4b4405d834503de4bdc8fc92e105b20e3410b8297105a20bca29944925e6187c91887db22764acc0a291a08c3f0d1497b91f925e6052c970838d05b2085c14b882d28a64acc8d041ef902e4b4405d83450c3e47bc973905703de48bc1ed88d7257e19448cc41ef81ca0a0c16881ef0fed215e1ca811a8fef4b9c0e38345286a466230fd2d105a2205c02f80bb068a02143fb885720f6480c91c828301ca235c0de830f180a46d48a5942b00ca1f343f084d7027a051c03c861f268e121c99e4857842e0b441a28907050640c481183db071a4e1414b946910ad241e10b82d1068a301440c9469052e0e3490747f7842e0b441a287f720f60a0c6028819285651a43e6829305464ff4a96914a8fef0d143fb8907029654ca483c21705a2301440c942b28d21f3414b8293071a0a8c81193fd2a5a44623fbc21705a21fdc1419023201e0e3414b882d28a64aca3fbc21705a2301440c942b28d20a5c1c6902322d203940e587f6902f4b44483881725ee48c48fc92e105b20e3410b8297105e51243ed913b02b64bca40bc90725a2205ca7d94e7042e050c0a79143246a4c540cb890d81f61ff240bc81726892426602881d275a4aca483c0bb02c205241b7c36f0e820dda482d45f08cd23f6417885b076d1e960e487a491eb0b64a7548f38102515a478c08128c523be03493aa91db06fca2747fd85b21ff2148c085052123a604094ca91c706fca9248d9837e53b246bc1bf28b1234604094f4918b0b5ca37407580b601d2038c05b00e101de02d807680e7016c039407980b601e20bfc08302fd099e02f82668133020404c409b8102026a149c08505250606041818088cf0184233409581020252232c06108c911a603084688307020c0c1426d80be09b2134c05f04d109ae02f826a8273017409c413580ba04d209bc05d026d04ce02e81328957021c25540978102025a14bc085052d12b604384ac917323f447648b391fa2312449c8fd112521ce47e887290a323f4428482391fa208a43fc8fd117121e6484887e906b242441a47ab91ea1eaa409c8f510251fa647a87e88fb324143ec47a3920a1e8a430c90510f1212e430884a9073218441c482790c2209a458c8b31161229645988a4912b22cc44a488d91662232441c8b3110521de45988768803238c20048cb91c62342463c8e3118d2206471888090eb238c43a48bb91c622ea3dbc90d0f6d088648682209183243446548a7921a230242fc85f11b1226e42f889a902b229c40a489991ae2262405c8d710151e9e48387a69023241c408473b91e61cea431c8f10e75203e477873a8f6f23a439d440190c61002110c80f0441003e3db800e8f671ecc00747af8f5e003a3d5c7ab001d1e9e3d3800e8f471e8c007482b81c6016c4155385871a071c16c83b6a57f016c0de80e5050600cc0cb882a980b017c60252b381fa0174a2347db837a1f6a955c06729354a863b29404a45302349e244b7811e12da057c089015d02b604480ac84eb019c13a44b9811e12e225ec08f097909f6033827c84f3019c13c427780ce09da13dc06704f50a8604682a0853b023414e429f811a0a7a891c08d272511e60348478827f019409f40ab811202aa054c089015101fe031807ea093022c9c2418d811606320c5c08b03150646045819088f701a423d447d80d211f223bc06908ed20c620593a4830b01249cd40bb830a02ec95f92f7106248e4901883d20f60c3c8a5814526290c3e0de83dd061d20f60a793149063052c98a482ba9a201c240dc2d3206253e47f44803854609323e4c82d11ea1f24a9647f39ffa06747f440bb830a02ec8fc92ab25c2020c0e3838d05ba085c14b8831114e200c979814b24621f6c0a2913a8fb7020c07d819702fd02ee3f98185017647bc9509057038e07bc91783db061e194689b814525c50d2e328802c861f03940cb94d128e907be0a592e281771fcc0c294612092483c10b805f010a0b4c03281c7071a54dc14b882d105623d4483881b0fb6201c41e88572246051c0a2932d246a41bca9980e307b607bc187885928ba02ec1dc862306961bc49e15123871a071c02f808505a63ff489180e505060f6c0f7830f01762164a2e83b906961bc42f493c2a0930b4c82491e52452) (q (ReplayFast.packedGroup 6 0x1b64056545d83c648baa2cc5930a02214a86cc1eb21b24aca9d5c1bd2a614e8e080813ea72707b404b88078fa6201a973c031033220aa40bc4ef102d4966275945c88031004407522f85ea4e8a8f7c11b21ab1fa43ea50cba8f607b240dc4eb08ed205e3cb94c6807f00fc9954463828646b201fc03f26150ede15781a0861f14d4a9f4305855a205a0d0c03101ba1fda05dc19d01f600c406e821705ae4e4c038403f807e02ec96882d1060a039c0d091ef2176085c1548293105a51e491782d123de42ec10b925901ce068c01c92e68343068418790d50062066414181bd10350c3e1688217061e00c4a53430f850606f404180e705a20c3c8528145215e03f41db90cb08c600dc873866b049e0a8c9d54463842e017c03887c50fde51143ec87a311b2519426b83f10a6a118ca2c41a183424baaa37c145214906860d094ed28de3fa48078039028a3ff2a37c15b22ae00e4a3754ed8342085c16894a71fd251be0a790ae8343085c168805f28de53b407e808301ce3fa4154819903420a4aa76c15b22ae00e4877546f842e0b44a538fe902b651baa53c0e703324b9aa37c21701ce079416894f321de4b9e15487f6860b4b44168803f060a47bc85d91cf042e0aa40708293105a51e40b0922fa0460a0c8ccc03100e10c16968803f25ce4354917816120ae0a0c070830502964662182c03100e21f1ca1787d301fa0c140ce811b0742025201fc03f261550de07d9436a88f00ac1295437832e0e261c49446a74b1a14a9f5385a74e094a970c13523b350dc13647fb826a1ebe9d687ae807f00fc97541a1905a529ca298345256500fe968946f274a483c8ec80eb0342036c968803f270a05149d582a3009a0edc94991c3049e19ac9709359032a00dc3fd8070a9d700ac22341a18342473a8ecd2d128de47649d2c2832119476690791d925a200fca75804d009e4e92a75d385028a4eac15180ad289e0edc94953ab837a039c10b805f059e021414988c5105a51a433691c328f2514ca6980fd00f2236426b8459090214d423e9362a70b0c3c8ab51d9a5a2085c167946f0342408c8e783b702ae052c8ec911922d24eac02780332a5a03e415187c50f8e02a4414942f032a4e12a68c217059e54b43e2882929970a9c14953a5876e4e940cb912aa953188c29c81ed295204d2a37d30b25d6483c1678085008a03a405d92d125ce017c10b81e501ce056c0a7946f293706f4a4d54c785ea1c62a51c51b023900fe05d92d125ce00fca3ac15b211900fe01f80e9211900fe07381e5042e017c167808529463ff4a3a819701f600fc81d804f28de529e0de882d105e51a4a2994491016534c0c081ed03d6135c2dc85df0c420f5484883cb03c61e5c30b90930a6a138409a90870aca403aa51c1e5042e0b3c022814f294651be14982a328dd528e07381bd00be0b3c042949b905a20bca3494532892202ca6981bd22ae065c07d81ed030216e42ef949b03c64db2a4dc62109ae470c9b681350a6a185aa3ac34506be24248075347a68e0f22a38c11d0fd71fac3d7546f836602a2a36c79707954b9e96892e70341518e201953ea5cf490c995828302c24232878c3e103aa0f223e4c2a3015906869688217059e4b9c07287c921e2430c1548031052653743eb81a101295186038803121b9517e10b944504ce515e1a283c8a1e31f2497380e525a2085c16790f102ae43740f7c2a9006207ba878c7c925ce4b448789456a8bb1594a9f50f181ca085c02f82cf010a052c0b293ab0552429485790f101f600cca9681c50f8a1f643f794450f46135c09a946507e214d429d94598cda54fc87553ab842e0b3c149882d28f24eaaa2bc217059e43748a182a92a5a53c4149544f8dba093aa23c17f294e0a5a3e4d24325ce1f24968542ba74e0952a02c40308f11f2699587c9009e055c0758217059e4eac3e287c7105250bc1498297054602a40ca915701f64f160198856a75754b48ab47c9876e49ec1db80eb01ca085c02f82cf010a055c0a593a50f9244ac8be8195054603eca968033038a02a43e287a30fb2006402887ef288a135c944813528ca0fcc29a866d2a7e4a329d2c217059e1f24152912b01f654b401993938f8a1f1c414942f270b215c14b47c981ca085c16788f305261f24895534785ea1e62973d24325ce4232981c0d707914bce3b58798a5cf058499552e38072067404a403f842e0b3c15288c5007e0a4a3d9c403092a112219fc79705ea0f4201fc217059e20b4a3e82670eba204c3f494dd00be021401f87b3048a091c08e8643067e107c32c84f928594b8636e80aea57f19ac2245231913a16fa89bc09500060a4a86cc34507aa0f2209cc09502721f52483c1bd032e00cc41548f3842a00d40f7481b87ba20aa40bc03b042a1fde04a94a30525102620484070e911f6e02782c909a602b2328c2a30151187e3b583bb8c061e621dbc0e5059e00d4152821503df0a4c4168139a8f201c205dc0bb068a4b440f7813925ee47e497090d905b20e340e38217052e20bc42d83b707760f6491843bba5ee085c15a913b05b20e341a28297105a51f4133815502ae54ca15ac19d121904e60f792d102720ad497383bb25c50f5e45886248777435491783db23de06640e383bb20ae0a0c018882a8777435491791ef0776053c8cc43bb833203841ed9470856b) (ReplayFast.packedGroup 6 0xe26a509292817702ec90742958ed6180c3ce40bba5a200fc05d80ed01e64d1416b8217071a0a5c416882f28a651244008388817702ec9a2417783320eda05dc03f25a2060c05d828102ee0b5c10b838d052e20b441794532892200414a83898712470c0a2932a871353cca7a80fb22ad0a5696882d7042e0e3414b882d28a6200401f818301760a040bb829502820ad60ab91ac852b0ad40a5829521b90ad685782b5220d05de0bb9283035f0b0c027944f015905de16b8217071a0a5c416882f28a6512440091c302ee06bca7a80fb22ae01341c483d525260b0c3d24389871a4eac0a29234835f0654a4e927b243e065c0a2912a82ef05dc0ca94f501f606bc8ab4177a93a052c93d40bb83064b4416b8217010a017c01f80bb02560e240e39535071e438c01880710f8a1f1c41487d3285e0a5c149817702fa0ab40a080970f464a0c8a584c107e2047428a841b2672015c335844a871f071ca9a82d7042e021402f849927fa452c07d803300e21f143e3944510521e8ca178c0528ca0a5c321875d071e05dc08e84f90e761f041a94389a5a2060c16b82170712117414b838d2689117616b808500be20b4a34947928fa534c038807928ca135c01b80310902116433690e7280a43aa1c4c03f25a2060c05d8389262a0e2416b849908ba48e422f81452295117e16b8217286d1176044806505ae085c042805f03a64ff48a580fb006601c43e294450fb21e8ca3284d707e2117c06c933d05d211fc9a5856509c64d221c4c2d7042e021402f838d29f60a5c0ca882d28d25274a3c947d29a653a4038807928ca135c01b848108b219b4944940525190a5615a914281770b5c10b80bb236a0e34a7d8297032a20b4a3c94e900e245f40188708817754dc16b8217286a0d2405d9239052a438c0cc92e7073a068214ac2d72a6e50d41a480fd08ba4a0c10b949d032a0e2205dc2d72a6e50d41a4931501fa117494182950fae438c05d85ec8faf0b0c02787a5a94e0ca222ec2d7286a0d2410b808500be00d4a7487c50fde51143ec87a3026a519426b83f10a6a1174336953f26790a561ea82d7042e0a548da838d29f6216414b81952a5e20b41f2947922de53a4973917d0e135274857429587aa0b5ca1a8349262a0f9491c890722964b9c871829509330a8c16188f325050a5602680a9015a0654415803709a64ce20c1d2d1007e060c14a920e855f1c243cc4295852a423417382af01221f8424c81df029e1e940a181b10fae06f491a47d785ae0c14031821700be49ec91a87d7100a07ac1ea87f5858a0c7a3ebc08510521f6414984d70546036419186cf127d1e960a7883c89331f8416b8217214a1f5c41e83050fea078c8d680fd24f6061491a8499265a52a4997449985ae021424c932f2642137c3d247f58fc2085c16b90a50fae20f418280630fea46b4009802305ce0b5c10b927b246a09341518293105a20bca29880b21b11fd685282e705ae085c042805f01b2135c3ec94d3100a51a414982a3226e0c7c3fa916e907b066491a47d781220b9c1ef815b063e53cc151829329ba1f5c04a803922ad1f860b083e305ce0b5c10b8155063e0a8c14994dd0fae4b8c8a142af907a23d415790dd06bf077c17383df06be0f22157c1df00c60b9c16b8217010a017c044814f01b2135c91a81bd055e1f843ef819529ba202c0f594e3052523d647a932aa26f0b5c042805f01b2135c3ee945325660d1491a80d928760f2247ac2e705ae085c02f83df02b60c7c15188f5052542960de81c522dd23d6042949b248520f60a4881f02c246b240fc1d507c60b9c16b821707920d1495987f1063e51a41518292855f018c04280892916036415184d72901060e01f8183052b03c48464183a5a2060c901902311ea20f485d881f239e0b5c02f8349052a44640d188e30fe21f4ca3482af226d20f640f91cf107a544c8ff483d85ae085ca4582a3052620b4a29883d11eb539c8b4483d80be0d244719119052b056c8ff4183a5a2085c0c18295212620f483d82af11e920f6852883d05ae54d410b91b501fa0e22852c217056a5384a72509381220b5c10b819929e640c491c838d052e20b4a298801028645ba14ac217210e0a5483d82b529c254e214ac29525a542461749522852b085c15a94e10529421e04882d7042e06742ef907b0fe60e3414b882d28a620040a0900e8bbf4b4c16b8217071a0a5c416945310020a560a48155220d060e96882d7042e021402f803f2a664294a9a954120f63fa4818838d29c2022414a8297201e07b4417946900ca1884a2494d30306135c2dc85df212207849d880d9210e0ba42709092aa834b44aa09344894312840b65541842e1ff4a7080fb29c94296a9992d1042e429483d87fd29c203eca9cd00f02823ff2852d53325a2085ca9c90e30ffa538407d90af02864292a9cd53325a20584a9c81af2a774c5410b87fd01f6450aa9cd2d105ae085ca9c90e3071a0a5c416945310020524857553985ae085ca4582a3052620b4a29814902c24c5440091acaa6f071c0e291b4aa670654a995535838e06f491c54e5a9ca470aa99c03f21de0b1c846948b21dd54c616d87dca9db013ca76552583c60f22a7dd4fb0f8a01c400080030ff953ee1c682d92a5220a4a7a800b052d53e61f182e7294153d61c681c702fd53b61618323294f)))) (q (q (ReplayFast.packedGroup 6 0x30a296ec2f705ce0e9c3b387650ec21d8c3a58319298e09ec96e8d4b2692351a96ec74b26964cf496e534b9aca35849a4c6ef11c21e3299ec88925c6360444593398f7a1c9296ecd3b1a5e34dc5bb85e525b94cbe1ca8399072604443b387650ec232dc56c8d0119e20ecc0928cef111233d4996c5b329294c8644485750bca4b8c1d3888707d622ac98ac1e50c4d4bae44492e31d02222c45d92e78c76196a971c4f50aea147a96ec2610dde4b72969c679251b229c45a488989ea2222944c63b250722dc32d52458c7651ca903c7670eca1d843b19245240d49662ba85e5291a189c923c8b1122949161ca83990726044467c8d771a862ba4663838103fa04941d983eb07de34cc17384f507a6078c91a8d5d111315d4a46851f1112244291ac5b30c61481e3b18ce107460e6c5888e0d0702481c3b187651caa1d8474281110e9607f409283eb1c8a0e9c27a851f110a4e1c91a878ea40f1d8c2b9920719c239bc1d1839b16223834921c1fd0c6d48fe3b3876119c20e8c1d0839b1622311c706923983fa0e041f583ef05ce0c5c1e981db03be06c40b68169014616d403f52358eca39543b08e850e7e176c2f785e51cc639bc2e983890c65481e91a8e830b0615f47228e5527c6481a91ac5730eca39542ba8e45246a049490352358e7e14b2903cce107462c42901c103031547fe374878ca39f140c29551c389de1c628dac3810f0946b62058478a2fb1b6c355444d8cb221fc467444388860064226516f8bc2189a8b5c5030a59459e47c93f0a297221c45b86590e6a14728a1c4f5110e147289bc5030a6144ae3b98372a20f10e4877c5010a5d43ae21c8532a1cf176c3c550e38a0214b286ec773027a0dca86cc6e90d81433e10283ea896312c42e850c3910e1794857c8ab0c4942963b9813d0b2e15aa849c9010ef5421e47c877aa0f7140c2e842038e0a03620fac20303ea0362837c6c50e2940c618c83ec943b057c0d949bd937a0e5450e500f9102228a7f4c087010a242249fc8fb119d2436a5f88a111f61dea484c63d0d85241e3ee800704d123d604384dd0fb123ce04480eb01b1216619d8015049920f69e380d9011206d2249c403092611da403c1eb100e0252417c05304a5072641781c5039120be4179167039a481a417c1cb038e073c8b541c98392071c8dd481f81ba039486d47fd8072017406f87f511c61fde3f787d08feb068c04a47e1806e121423387d7aa0e01ca3d2c5090ba11c263b5879a8ca716c431a45ed85ce1b6419145df812a201c0f6449981e211fe025939888c70f6c0e0882a88bf072c1a4813283df039414182d7042e07ba20dc5090bf217421c4c10303a206a40c5435f85ae085c3fb434b8316063c08785d082fb194c1a54149a6da137c9b140bb8c0618ba059c40f081a1d22058c08505b2510201fd2eb241e02ec05880dd21de02ec05880e325a200fc0598149050211fc0be921e8293038c921814926550ad620484448293052c0ea83e305ce470ca2b8908816702ec05880e3248602ec05992d1042e4d141c68297105a514c40091c302964caa058d20f01764b4401f82b501b602c40a48fe901be0d7c81841498712052486e80df246905261c4814901b6207c8d6438982c2490c06f90ee816302c4846435fa0de052c40f900e864b22e445085be81634cac02282e7042e02c405980db07be053c18f816705460a4c416945323864dac07e81350a7654449b142b5864a0ad496880bb01660d7c837814508350d7e0ad931529c2118a192d2d101760ad4a3a906f016604441929093032a050c1c443258bbe117c83742b5a5a2085c05d80b3056a0c94a9d814f268a085ca7094d90ff90c9683d890d1ff90ad610b8499056a0e3414b882d28a62004192835f029e514224cc195210e117c1c4814920dd0e2610b83890835117e0a581610837085c83d900f071a2004a49829687134374a4582a3052620b498a90cf23590d7e7fe819720610c968b78197220d0ad68a58197247106be3818798834313dc2df4183872a05fa0bec0ed035d05de10994e92862099a05dd2eb25a200fc0c180bb241e0b9c0bb81bd02fa0a040d0927b246a03cc1f187f4834305dc0d0835f214906861ef8177037a07140be8281064a0b9c079831f0546052c10b82d7215e0ad40d0819d220d0c96192927b29f248d20bec177039206f40dd82e705ae085c042805f08360e2485290c3248a00c403887c5288a20a46029465052e0d14336817d07a61e8c3cb83f1248e19d492c923e876f13aca9f438988360edc0bb81bb05ce0b5c1f1838888370edc0bb841b08be11fea7c929288bf06f4921441b837a06ec17382d729d21f14a2f83e324690ede0bb81c5037a06ec17382d707be517c3e294e900e200c4019832528de42ba192c3df05ce52848be814b243d05de16b8217064a05dc995438f892a11e20bbc38f21de05dc0799242871f0f7c173831f054643bc0d0819d071e0664921438f82ae455a1c4d45f0f8a5182192c38f05ae0e243e2821710520a4c15187cb1016106c91a832508be450a192c2e701da0134054819503d60f541db832488bb01940ef80d888370e243e282d7042e20a414982a301da0b9c1ef831e876f0134a53438981da0b9ca74838907be53b493d438f85ce0b5c1f181d5071e1f14a2f828107110e3e1f182e729d2) (ReplayFast.packedGroup 6 0x3e401987e69fc301747f89023203a409c80d902101f2021c10b80410fcf146c1fa9470880313442b7412d81ca01742009117223a447c8899119222200dc24483f5010a085c03987c511ea04b43d1440181ca03e401984012a5a1f1ca1787e723da047428d91f28fcf039407c84012a5a1f14019805d010a085ca68834d0f46484c1fa920a880300cc8f491e107ef122428d83f700e50d36042803301f2017435b86b923ca4844a96834d042e1f143e387a3285e047428d851708011f6e85b90b921423f8485f90b521765342338c10d2822182c1e540ff868a07541f0814b01fe19c4856873b85ce0f22338c7410e8e05940a5856d00d215ac27581d511e60b9c8d143f78fce047207fc34503aa0f843a381650e82052c2b594050ada055c0b090f1059a0bc4176873b21fe427c8808fef0506039407f83f18776083a07fc34503aa0f8419f910d09d60cac1d381ab21f60fc403880ff0f8d0fc601a803721fa1f6c88240ff810a085c02f80710f8a5114a32866d0eba19c41a9884f11d603fc3d383f107ee11e424a91048e770d140a5874702ca1d042b5940521e20bb417882cd03aa0f8419f8161074e0f2c1dd860b041e4f8c39d8fdf821a504239dc1950e821d1c2b6832b0e763f7c85583ff21511cee0ca87410e8e15b439d919d200e458c019943101f61f1ca17811d0a36465c8c4c40300a2134c05686df08951cee3a087470ada0cac808803307fe45848c9919101f650c43e3873b0d661ae49d9918c8e7751a4a1793ab023a45cc28d87db23110ffe019805b050654b410b87c50f8e20a4a22942f28ca1d741a987c12996021435986412766471435c916d0e7603ec1ff87a2a38b45a48e2873b01f6145c08e5431aa5a463aa12c7a70f8d50161f081d5068a030c1e450bb8d661ae49d990ba9083017442053fd81f206740bfc1c502fe537c09a53b180ae19ac12943bb87920f2c17a83ba815f1b7436f80aea7570b3c10a82a505254cbe06b80c504ee005c03f410983b2042409f52eb8aaa4b76275847ca35b13948d65259837e515409b523f914a245445188cb0dd21af4397878aa4730b1c194c0ed01590c8619480c30641481e05381b8910b1d843b38885240e0e4c1cc8395072e48fc92c92dd27562b9491c8c1ca5bb0e5c1ca839907261d9c3b287630e961cfc67c8cf115b232dc6088cf507660cc42d981ff0c6214b42ed8cef0daa4fa427a8cfb121e190447552598ec21d9c442920707260e641ca8397247e1d943b1874b0e7e496467c8cf11822179436d932f19f949661cb839507320e0492c92dd156d49661c0839307320e541cb923f24722ba45708ad50bca0ecca468913122a1ef445892eb07de079492c862715be15cc29652eb85ee0c649a58aeca47f3404614923915e1481e44287670ec2481c9d883a307424bac91f8b192472313a9d8c7610ece221490393ab19d248fc66e53ab870216cc105816d07d60fbc0ef936385ce0f4a975d207110a1d9c3b083a325d648e49d58b0ca5d70e841d1934915764aee2d99242a47f481c1c088850ece1d8497583a3074248fc96e8abaa47f4bac1d1920707021d8c442923f0ece1d943b092391612179495d83ef07d207941d3948d122a22c4313857b27622c0a95dcaf306320c4458a8aaf04f61bbc13092b9257613bc30c534b8dde1c7a975c8850eca33642f2920707021d8c91f87670ec21d2c9a58c0f074a2b5c96ec1fd07d60fbca1281b2a40f1d8c442923f0eca1d843a593fd240e0e741cd8c0f19b24d8c903839b073e4cb456b52078ec222149fe8cd125ba481c70452dd874230dc3b28e050ec648fc3a585e50db64cbc7085207a86a3342442c7650ec21d2c088920725ba4bac9fe940528620e8c1cd8b011c0a384409286ef1c062214a1b8e08910b4b8c2f28885270e1e2aa1bd2dd25d650c41cd943587464cb45805431a80a1d8496e92eb27fa481c08887670eca1d2c66c8cb519ca33441d686ef073a0e7c3c68c0f15ae243c092888719ae13d429086e10dbe33542148cdea80b4b74975940519a20e7436d8c0ea80b4b7497583a107361b6c61b53fd9c2a0e6c674539999d20e84627534999ba4c861d08c42a5d74e640fe838107d61d9c3b083ef05ce0f4c0f1923503be030417b83a7024a048c96e920702221d943a5877f02e201fc35286a32642397473b8e4d19d22ebc740823f25d54c869a48e591c924c847395399a5ba481c3b287610e964e641d183a116122c6455d93ab161a179499786db16294ec63b28b090ec22c642f2874b0d4a4cbc58a53ab87021d9c3b093aaa7330e0496e81110ece1d943b08ce919b22b5c1d28c0f2732335c9908cdd2757082c1f583ef05ce0f4c0f1820b0efe18d29ccd2dd0eca33643b08ce9240e1d2c2d7933d26c733742f2934b8db63394997c6ef27854b7690387670eca1d841cc8395072e4cbc96e81250b5e2adc5788ae115aa0ecc99e8ae5291a243c45b873f0a561b5436f841715d62b9c3208658a67b082c31b52dda65e0e041ca839902221d9c3b2876125ba2bc45708ad515be0ecc4448ae50b66082c1f583ef05ce0f4c0f18634a5bb481c9978381072e0e5408887670eca1d843a581fd07d60fbc1d382e705ee0f4c06a81e3246a4cf418c934b25ba32f46678889197d4b763b08765072a0e5c1d392dd267b307460c8c171112)) (q (ReplayFast.packedGroup 6 0x218e4319117911a1472888c4a926f5274e2d0856a92070e044e991111206445c4b7c39512dd445e4c2901d216e0bdc3a991158ef24ce447f50b78db60e544e6501d8112023416586df2159240e1c089d313ba44444b98903203a24da481d0b7046e444c088898d065a0d0c42589032205444e044808b036d44461cb9104a21b02240458125036d42fe044808b217d44161d0898ca2071d4c3bc51018ede547287fc59121c5428e8908199214543f611e90fb8c7a196a878c08f011617f42ea50bf840a06d285ec6df04a542ee25485bea173023c04590b893a7274c51550b98a06175a85bc089011a022c16583e503692a9633f874893eb27d41d98aa4a16b032405e8326a15b004c011825286a70d4c855d0570ef1427e3a9909ea1534f3448850a1a0ae0d4a84fc3530ef6415e3e0890293ff180c318492fa0ae27fc1cc8395125d26161ca8984a0d307f41f550578112022c0da8141036d274e1ca89d293ff407449b89ff0282414e044808b036927fe80e89370112022c0d881fd13fe0e6c4c650418eca1e12813c1a3032e42f2811c0c9017a0c8a810c7650b461e1280ec3a31319401e175822b04ed3ff6172887a97c301440564bc797c22f442118bc69fef1cbc39a8546846708c411987489fe313bc3cb871890f7088c13b44ad89b20fe4234887b09593f86203850108961a5c222490b8c5a187242cc05f04261e8a1c7c403071d215e07e88408ff3021c26d87d8848b0a0410982448fe703b415d80ac8fcf076c0c547d78eaa1e323e7c0f30ce3075406c458981e6129e0eb80d8881f13b423e4401a5da0b8c98643ff83aa0b9c1f183c887e3242c47b43bb8c7a4e421afc4f70b810d5e330834fa71e1de21a6c50b0ac6103c3a441ef80ca07ba182c71f06031ef447f42fd87f2136424387d708c90a5e36686d3096d0a3e44d87ce83df01a42b4412d89da1e6207fc34f0e660d5a04dc85f1065024e3a0874707c207541a2816102ca052c2b58671025a40940b0816502ae052c3a387410ad615b4a02834503aa0f8419f867101fe024414b84eb00d23fbc7f0812d202214d40e280fd026a1fc4a2182fd012600e40f78ffc8127071407e81350fe21f4c04881d509d601a47f7834507c20cfc04983011ffa415c3f993fd01360a3c1e482f1007d0c060e280fd026a1fc4a17834503de4ff40ce885683df071407e80811fee400416d84dd1082038439d8ff88127075427580691fde3ffc07e81c5010206741e482cd05e20b9c049905320ae03842538840812704d43f887d328d20204049809510820aa425390628127024c0709063208212a410b8292825b0d14a0280ff025a07bc0ea83e10e8e05943a0814b0ad615b40ab867101220a5c1e480dd00620d140ea83e1067e13ac0348fef1fc2052c0ab81650e820cac3a383a7059a0bc41738301220646a48d09183232a067435c830506be0fc48ba4301a212466c8c7819d07fd07be3a0874702ca052c2b681d507c215ac19f84eb00d23fbc0ab867101220a5c7f0916922da458c35c83c905e20b9c8b081ef22c904b61a2816502ae1d1c3a0814b0ad615b4a0280ff025a07541f0833f09d601a47f7867101220a5c7f0844f06560c040ca83c905e20b9c8f883bb2232484c01f834d23f10fc69d382a310b10eee90b91e723f61ae40f7430183aa0cfc1078603241e47c490b83d10d720bc417391e703de47ea14bc1d5080104b606e805b0102075427580691fde0f8419f87410a6a071407e81350fe24eb4a2182fd0b723f8409683c9059a0b9c3ef930b09ba4c42096c03101ba03f40e28135275a1f2c038828505061fc43e9812d033a02541e482a905e24a8a096d135299e44b207fc1d50e821d1c0b2814b0ada15ac2758069280a0d141f0833f02ae058429a80ff025a020c0e280fd0fce23cc166852d052e0c041dd83f101ca210426e915c87e301a40ea84eb11e60b9c89e43bb80d2075427588f305ce04d49d687cb0ff2226c3f8942f07e254b48c4930d07764c021f8c06903aa13ac47982e705e20b3419f92ad01ca210426e92d8877700cc28d8489023a16240ca8621041d0c0614b87410e8e05940a5856d068a07541f0856b09d601a4a02812d01fe071407e8535026a1fc4a2182fd0b723f840ab81610fce14b447982e705e24eb43e5942f0776083c0ca817f23124f1489d914f2266039401b9504852f0d140ea83e10e8e05943a0814b0ad60cfc2b684eb00d250147f78745025a03fc0e280fd0a6a04d43f8944305fa16e47f086cd02ae05843f3852d285e51a4a2982971ffa423c0ea87410776083c0ca91891fe2420217ec1d5030206541f8429780d2075427588f305ce0bc416681c5010601747f7834507c20cfc0b082fd2082414c83482170d720a4c1cb829685fb01a40ea84eb11e60bc41668fef07c20cfc0b090070fba412c82c9099042e1ae414982fd06022f02803c1d5067e137484c4ff18082528a7f7c08d05da03623f3c53501fa07140ea83c905e20b9c3f390da9fc34ecc369856e8fcf04d49d687cb1fd6429ca9690d0825b03fc1f0874702ca1d040a5856b280a15b40ab816102591f6e1788274880317e40db820e825b01741a281d50ce20cfc227874106560f241e583bb059a0bc417382ed0c16083c0ca93e30fb646242008fe1025a47ac8ef911523fa47dc8fc8085042e) (q (ReplayFast.packedGroup 6 0x293a4efc06900ce0194031904b231e4b14965496580ce018c825925b050a4ab2497d19324f201a40328965125e15b44ef86a5152215d453f49df93be15d42c08a5293bf295c2bb8a74925f49e48c98965129e291c4ef89f70d3228c44f7892f151d28c693c919312ca277c4fb8699129e291c2c089e1125e296a4fbca5d0b022a424efd279232625944a78a470d4a1a744fb892f153925964a78a47019e02fc03480650e360c9c4ef8965060e29042ba8581147628c42b6869d14862912523c0cf017e01a403380630d461a7c82592cb064e121c9568a5d060e28c2497c011003a094c5218a47125e1a941cd89c8925f1454033801f002211244978581135a2a3411f842724a9291e5208a470b021a945184a438eba13cc06780bf0e360c9c4ef83071322290c196823f2489277e03392ac92c315ec2c0895d263e256a4a7c96113be253c98c857b0b024af498f8a6c929f1a6434a894e93bf19b413093190af6160495e931f13c925864ef894f0d321a944b0494f8022007412980cf017e0c9c4a78281050649c24efc6950d4625824a7c0bf019e0c9c0318011003a094c4a7903c92cb277c18389f6929f018c13f9064928746c41bf908b06ee4bb406780bf00c6004400e89430d4a1a8c1938253129e464c4b1d29504fe0a04833494f8022007412980bf019e0c9c0338063209a497495782852325250e03392d5002200744a1869f04a61a64031894f252a0a0484a494f929e258c4aac0cd00d201948e39365069219d49a6833f26e5250e06780cd017e01a4033806500c6007c0088327212a471c96a9365261a0a0c4aa894f12ae25941a4848506064d349ae8943067e4dcc33a920f0dc2111a952c0d1019a01a4032861d254a186a994c63b25ce1d74a16531f80d20194280856ca63327bc1308a8ea4f30344066876524f1472633a827f12c5422e1bb937100ca422c8e452ed870246c2845c06925da14ec9b3501580d20194031909b202a14ec84552eda3620e04032837700d215a493dca3b073626828d8c37724f646c2962c4870a76294a8d8c06500d215a40339337264e46c495c853b0f0a1d8c3b392bd94f627a4130895ca54b14242b6527b81a203343c2904124f31d8430e52778da212e21bbc78306ee034406685a30c3a4cca91fc78f242f0f5c48a42558022007436e86e104a9464e4aa839b129141b630b879c940b0e54502496ba32625ac4bdc23b047e25ea835ca11072a26b24fec39513f92a66141828124d125864f0826114b50dde2b985b50b5e168c3c18377266524be1cd899486ef01a400f8011242e0ddc991892f12c21124907895d08b6255a4b0c06320e201a4991931b090a255a497c06320e2033c05f828305024bd493e82c506450dde90b87610d321a7c4b09213003e00442248063125e0ddc52d8a6d1532109c835828124ed0dde00f8011089209841bb923e925f01a4031906d050249e21bbc67500d2019c0328063125e116c3cb837713d1258600f8011089201a44ae895712b6258c4b0845b084e4c6291fc06700ca294c5278a5714b629643ad84f504c218ec4f08375065623ac857521780ce4ad2909c011003a094a908ca25215d483e34a8962a417019c03283c106dd47f6a198136a3f70fcc241846496772cec2be8b42a3f3084c8fbc2df04d147ce2768478a3e3192c36651ed8d1621ea8f5c76d0f3547a62e59410a3cb500c13a51e388261d228f0c2d704d9477e0d69202831f16e40ca817b031e40928e2c34506920f4c83e51a981d201fa8d0c39b19c946760da81b902065042899c59121fe27fc0a09132a33707d43194e599d920e4c72c51979196228a8cac06500c6082c0b55193a326258411d89b4a327090c11e8948a31b23e445b8658a3131c048c3c7690f3145a628091618ee61d2285bc505088d214e2d58852a0ef1cdc1a14fef884e29f631e865893a704f43b989d314f92a163b683c10f3929f628485d1235a15c2515c4230cb11cce39988bb0cb61cbc39b877927f60d0a399c84711fe0d0c399877893eb07547f748cd8bc227d439a87310d7a23343c549f58bc248fc4fa4a258b02288e213914a943f06d40d9804d0159286644188bc94171dcc2b3444d8c7a113435e49f58bc216fa4c2c63d116a230435e49738dce190435e49538b5245aa1c6c38d12e6254a1c6c38d1309277617b871e930b26144a9492fa63e41dc2429328871b254c1c68395137d0e364b786df04c2240c4b789dd0daa282c4b786db0196032438a890312a6277485b802304ea24bc0638025011a1d943b0953f07a61dfc50c89f5071a1b9c9524a19a30e4b1495e92c30dce14ec53e438d81160ecc1c692b7150a458429d91e294171b6c501c7850b6a1aaa4eec96f0db61b7c354498d90fe237a4b9c3951299254e4b786db144a240c0478089011a26344b982cb05ee1b5436f89531446286431e823f0cb649ec93088b70d721c8646e872092e727744c6832d046e280c51587530ef20e8c47c8937108a25cc08883429407240c8b48a19019600948108a0b0d461a545018477143e45b622d9322a2d3004c011865704a544162d7878492e7022404581fd036125be4b7910512e545964478548a2c71da4a0550d38566434a8a7c23d0cc144ee2cf904092df0e5c4b751338a02180c3b5856aa23f082c1f7511da70e1e3288cc6e50f3d) (ReplayFast.packedGroup 6 0x7c00d8011279a11148bd851521be0474a30819525d94f36066801b0982133c86f8097032a0674976c18b24010956128909300ca46bc07c8067256a1f140198481003e0044995808707f2216493e866b04aa111a876c1cd0a8604d2849c0692646424c034893d260a1204976825128a200cc9fd80f921da4f34a9692658f8e50bc269917b817e007c00880ab088a0654a0250ed81ca00cc2408069279a0a0ca9687c50f8e1fbc3e98811153a4a3c8768213003e00448bd82b30982091c32b8446a2f701a400e809928660a8c154917b245249929fdc06900ca46fa940c2b3012945ee034806522f64a0407c845ea5db424ca28806902ca4bb29abc4270aee4d5a49ec0cf12794bb69b2848926a948360e592eca127424c0349240a12701a4032909327f648340df91bea41b514412880e300661204034806700ca4b2c8df930501f254b414182d10f8a40043f7862111b250ec9b289192419501628a811ca7f7424ca28825100d2019c0329323259646fc07c940507aa0f7c9fd94aaa9330c7c36d8326a92f1e0c8d8520d837e03e4071803300b21f143e387cb0fde1f64a17880b11b204740f685350a2a18842f183770b6d424e12880cd00d2006c0ca81970316483244ac547112a424aa49d4c92a5951d6140926ca8e3068ca3842bf817e004415f80a8a8e7021410b87a6a8e3037c04b546f8ae601a4032916b14d215a42ed85f906ee5196535858714dd518601c819d0239517e37080a8a727068c9c954558072295e06f8a56a87714e42bd857f06ee2a4a8e2c063206524f6396939684a309440319071127a09440af91c4a1970194031901091af0d2446b5001a19601c2128d00104a251540349152a8670acc04c508b91fe1df2128c25122e540062428251127a01a4845915084a31204008801f04a2199c22345579fea19d48004251a87624f40af855728be137ca1d893d00ca471488481cd04a2134c853425189021e0c2608251236244f2128c0dd0062019c89a80590022007414182d1286623c489682a30cd60942a2fc06922a650eca2ac15f127951263778676a57f4afc245543b927a27dc294914493ef12044fb52558e8e1d042b8520f8ea21dea49ec55724aa24f4a24920f278a51442ed81ef00c614dc3178a7502ae50eaa28c06900c64222907c5db03de01a40329455279a483c8df93050a725142a2ac5db03de019c032848725aa471ca2a930ca8af039414182d10fb221043e2800100e151562a1945185062572a27c301281d512603491c522a6121c8ac543b8c4640ca92ad255127b01a449e9323090e4cc2a1ac3a31275495692a94058e5a50129e2c0632129495624083812361155ea1d9449278a155c92a8487286a4cc2a24d3c50aae49540349435264551061408176a87749542ab93c5286a24f2a1bc3f1281d50d60ab863690770acc41d543385a2084c15988f1013211643ea947d04d150c6383879aa80b033c05f8326a4ab501492a4a29872a28a2a02d3c52862105ca0254318aae4f14240815f0b5227dc98d5255a4aa4f1249ec06320e1155e2ab93c5127a50c40319071278a057c49e54318902019ca02815f0a5243544af92b528170a0493e540580d2422e0af8a90927b24f42ab83771526018c5358585212a155c1bb8a9314d616148458481280a26b603390d513595016242935ca117155c1bb8a93278a01a449e8a6b0b0a4d940af908a935b4aa44af493d8aae4f14092893d074626b29fdc349267d4f36034806725954f160349153238a155c9e2848522a24f3454e912ca79b019c89a828112bd4f1624091c5090a121c8a89159043716a44fb4219843608643db53b38eee4ce63db88f6a38b018c7ff455780c618842ab91c51ffd4ca64358869275a1f740028134a38b18848e24289908e526414453198e861cf42b651c58aae471295fc877120147161bb80cf019a019c03280632096404492a90950b0e16042bd8a6f1502296c98f8773238a27e292ac06302be41c28d8c0cf017e1cb435886df0645155e2ab91b102be49542439193257d4bb616e94fca57f4954243848523620ddc033801d26ba4afc962c66b105d4afe4b392a9a52a0a0496a52578cea4b5292ad1b106ee483c2c3858114de04944e7921387462502907c06926c946c60349153090a121c8a8920f2362484c89651b180ce44d414083772361483e033913506ee19ac89682812363259c8c9d3bf0ef9155e8a2855702b24cc403484872645155e032806302e2155c24083770b6e14a48b9c06915234c8c331c4852635155e240806700ca007c00d8011003a14d42cb908b090a4ccc95a91af246e4c6c2ab854f01c606fc22490d50cc649f45488748a1ab007c00892bea11701a49914a91a9d21f143f78a91026d2a76335921294af068c52b4a91868a0cea547c74d0f152a3631c86588f731ee42344a5da92e1df2523c0d1003e291a42bc1c510ad296e3b5931e94af025c527d0d50239291e36c86cf0971291631d865893c30c641f7495793c209844ab4a43837e1f62520c995072a2802518ca7f0d324af24fbc01f0022199c22449ef865a4ca24efc53b22e51f861f987e0928701a40338063208e24be92b828525510dde06780bf00d2019c0318011003a0ddc8d8908b24f24bb41bf89432326253c5238253125e412c9658965090e0c9c35289df263e))))) (q (q (q (ReplayFast.packedGroup 6 0x2b219fc011090202bc00f833f088e034493b433f899a02ba05cc7d50fa6514c19f81350172114c40a43618ae216da15fc1bf01ce2102057d093016a115403187ed20ca0b440bb825502ca471407381bf04a203e402c80af21060fcc02083610cfe201c19f81eb28e61e9c0ca81a320b2084c7f582bf207919fe0318087148e42321b0c45505a2039c06780cd00c6006c00e83d507b641f433f8085010e020c82c908d204a0a84a0883c9079e173437f83610f3119fe031908300820fcc0df845501f2016419f87d3285e51cc3d3905904261f9c81e811d084251c4a6a8fea867f1fc440194d2815f424c05a80630fda41940bb825504a20cfc7f5867f08aa0b440b291c501ce1e0c0b291c5037e03e424080590d6202bc0f5880712360e5448e40af80220654057467f80c602d43f6909320ca05dc12a8165238a034406783db0cfe138426f84d9213241f484b908d0f2e1b1438b467f80c602d43f6909320ca05dc12a825102ca47141ed845505a2039c3c181bf01f212040318059210641f4020867f100e1f9c0f68621031d1f9e031801b032a065c3f390248cff24841838918831f03e442087d90a6a1f940c7433fa12602d422a80630fda4194168817704aa05948e280e7037e094407c8059010200e40d1880703da07ac31083d507b6420c83e83f3067e1f6440a87e50842047219fc06301a2033c06684e109be426484b8ff1067e1e5c341867f06b218742a78748900f202440294530fb2200e22b81348fdb05dc12a8481292d151601c81a301be201a22ac06700c6412a0c7c94f023902d6849848504a200cc0bb825502ca1204033818f08aa038c05a854525921e0c3f6807123622a744b247ed890a019c964803301f2120406880cd0f8a1f1c3f78861285e43b446c917b25ae14d422984570982133c30b92d10b7212aa2a2c0e30902121402c88030a8a1e0c3f6890723624c023f6d4e90fd9241e240803301f24992401c1bf01c603e4a96828305a21f14a3c87ef288a236422d8457120d15160df80e30902121407c80590f062a748d893012a5a0a0c16887c528f224643ee87ef08ae236205ac485016a151454e90e88a8b12140338545153a4b222a2c1a30102038c0198059002200742a28071127a1fc43e98803012924f60df80e3006603e447188d904be096c2298457287d02d607c80b501c60344066806721a2433414094e90f8a1fbca2290ed11b2117c87a853508b6439430e91f90f2e43da05ac78301c6120401980f9034602d449e80710f8a1f1c3f7942f11b2047429a894f8a2a16da49ed1b112c902d63c180e3090200cc07c8059016a1514a9687eda36249c22a2c1a3037e038c01987c70f961f4c4058095073a07aa05ac081016911562408485006603e40338059247a48ac22a90c50102037454e9221016b084c05a94e908a6509222ac455153a488222ac067245600cc140821309a61fb205ac2130502020406e94e90f8a1fbca228859026a115405a8268831f16cc2d48621090212140b2818f23621512492c9a108b626ea328c95b124a045c4a44545806602fc033801f002248cc98092ad01c606fc22490d50cae49c414094e9042640043e381950346204486d8651048d063e2d484850902063c17b80670506259486a92c8831f039401980710f8a16742d4848502ca019c02c818f153a24644ae92c9247a115c1688a42831f039401980710f8a51143f780f900ce27dc24292c9247a4a2c16888d90426116c134417784a203e412a90930222019c0328063031e121c242854525aa4d740b59195127a4c34072952d05060b443e287ef288a2a7494a817704260d1413490ed12aa4dc22a2d09304aa15144a785db0a8607bc540838124f5253e84985450902063c2438251006603e412a8111019a02fc033806500c60ddc0b592d5129e2924107819523624c34a968a910f8d253e03392d507ca4c3414189668a8b09440c79093090a121c088848100d201949ae85450ad2176c4a791931359253e03280690ad2034406689608a8b424c0c78487090a4d7403392d504a2044424080d1019a253c2a1854526e21ddc30b890122d622c486a9295050218944af494f84a2063c8498487022201940318a750efa05ac48081e5116218aa0c7d09304a204440338063278a14ec825818f22e629d42c3894e92c345ac52d861a929f095453a8a8107020dfc3c0894f12c1063e84993c50906018c84180672096094429d825502221204067818f147218dc31791c9232a0dfc51d8a3112ba1c6c183939720c94726033806320960344067801f002243fc30190d5089240f434f8695272e1c6483291c9213128e6031811100ca2a040b581ff21fe25045378117139d063e84993c500c6094429d811100ca1614a37818f21fe05ac8ca81ff14720e7c49c418f8222033405f806500c6006c0088a7302d607fc49d818d031e40949fe8feb015302a437080aaa2e701a4032856921c6176c1bb94650b0216145494a91a85e0e6c08d425580c6095483848158072020407c81bf28e2037c3ea87d128a61eac3ec82630265095612a80e525ea1cb412a80dd1522437a3f6c0bf003e004422380ad22f6195c15187ed102a091a548c0cf017e0b1c191425580d2019c12a8a91256a53a454e927c84ab1f1c8b9825504a201948d780f9090250bc3e98033019a) (ReplayFast.packedGroup 6 0x2ca62c085751d252c4e2c085751a0d2c1e11582eb05412c06672839915d92a763b0879c94d7040c0944939874624e2532ca6514cf0e8c1ca8b0c94cb33741cc8ae494b7288452bc39507462c1a510cadf0732335a50bc3a31625274e1cd83a3072a2c024e8c39b07462ca238bc2ef0e2d272e3a68753199d26f666f839915cd26be4d189929353160c2ba8d4893470e7c1c98ad6933f16042c18d129337338c4cbc39915d5264e56c839919a1260e675839319a525fe56d839919a5177e0719000838f037c2ef40b1838e02c208ec0df023925de3aa944892e314244e9496d81c607b24a7c751129d241e044890692b3017ca3948cd8dd223324a5c1ff2469091601a82448f9f0b9c3e7490b83ae242a0bfc0fd02fd1fd601c87f485230b6414848e9806223a21adc22d06b51f260ee87c8928b00e4a38491987024412473c3ad27d12356078951091a3037446848d383ba2462452c045235121fe1c0902090fb0bac8914837906e40ec141926e906f09fc1409062856f04942984087856e021c1ca88370daa288241bc395074225c2361c2f707d9021e1ca83a1010e1b7c4b845c591f61de2043c3950b8a021c0408085106e1b0c4698883098d20e61028632906f18f450b45c7844609d22e2c5c50dbe1b742e345c58b8a299437083a112f9171e1d089768b8b0e842e286d50dc2299c7f4863d119e21fc26489588b8b25dc369897f1fd218f4467887f128a132611f865a856f13244e582b70b8e266c37085c48b8f171c4db84c913960adc0438081098e21f44608fe9138a1b542e246c190fe196a2e3c4c913960adc36f85c592da0bfc4a544c98106021c04086cf0db21b5c4e2899b136e3fa44698883114a132420b84230852265c4cf86c1135e171c4d485c526f613cc4d188358b2614aa2e3c6cf138a1b5c4db8fe911a6220c04380810db2266c2648423132e10a44cf8417119e23ec281852b0ae616ac2c989d1241e268a15bc081010a171c4e586db0d9e1b5c4b689c5136e3fa446a8839056e08f44a5472191062392360c083010e105c214899f0b4a260c29545c79296171c4e886c1138a1b5436886d30e4225b44db899b106e08f443f92e70cc2239c4de46c18d82235441c8993106a26f24c9c6c104ae2374373871e930713cc28185c5135120d636088cf10fe171c4e8883512da1b7c37089b7133618f432c88e788461a744cb48358b8e27444a58081010a0adc11e8a5a8d83171c53589d08b8f252c0418087010a171c4c986c10dca239c4c187530ef223e441a88550e42271437486e70d8627644de87370ed21e6c1d3839113151c86040808515391b060438081010a1c8438f86c112da23744e288350da2295a473c993010e02040428a7513b243644e286d50da225b44db823d056e20e44738724953b1b54368896d14af26dc11e82b69327233c47d8a9d0ef21d4c4c145c78106021c4c98a57138a2f1446788d304ae23ec45288dd0ef2503c38f87310e961d444ec86e513461e6430585db0b8e26a25e2cfe9136e1b7c1ce896c953b233c12b88fb11ba503c38f89d915231b9453ac3c123d529ae04389731fd226f452dc695136d295e4a58087010a1b3c36a86d1064225b44db824f047a497c364926e8e431b7c36d86d5136e272c4e28fe904ae1c82524c5a10ad1290e11e92e694730b9413d4a31804e0054129435b86b609e24fbc22304f10c0639283010ef926b63a3837492cb4e8c0b9496189d20bbc365871492bf13bc0f187970c35256e10b91e092ab1dac284860b0acd253e2bc84f50a9524f63ad87510eae3f6a497c0f1064d24862148427178904e60188138923b263438f4919821e47a2483c06301d248ba471cac1159610a456148d98a06174a40ac7490812201e327802c900735b41ca8e7e82ef1d340bb47ed8d0a47ca09cc0dd0271173e08785cf28211f9e497828328e91f2627385cd0c351c4e38987c9156e08fc56547c9847608f4573471395562acc1218aac8e231c4406b87128d8b1bbc3c6891110a222cc1a887370cf119fe31d92e70dde4b4a19fc2e504ed098e04180fd038a50fa12ac74f0c7646343bc425184a229ac2be8a6884a3160c2bc8a7484374ce43bc418f8cea47da057c065212602bc0c790cb090e471a0c7c0af04aa063c032816522e1063e03280af04aa424c128848100ce098c019821b0982063c8c790b10f0646c4a3894932345063e10d84d3031d086e24080e30066019405f8067003e00440c7918f088e1e0c32b866b236245fc8d18281042653a43e387d31022086c12387c92161098e03180af00ca404210dc1a32501063e03290cb090a46f2055c1ab015505de9fc878a823b00e49c940b9903209a205ac0d1003e00442669277088d02be0bb825104aa424c05a80af067e12040b28063003e004408e84470172134c7f540b98022120400f84470982112428a80f900ce018c01c80b914ae40b205cc0110902007c22384c100c6016405c9032823b059407c848100ce018c02c801f0022086c0408039211a412c81984d907f206fc0d180df0172130422285150b5216bc08e818f0fca1fbc3d1826311c502e601c808101f206fc06f80b928e111562dc8616843712040b2806320663fac10d949720c9086e2408063211a13640438067209603e416882bf0a6a150c10d80bf00220ddc2db843d0dbe)) (q (ReplayFast.packedGroup 6 0x31be1d08c6eab2357f4ac85537895213129eed3dd2a6e33daac8d59119d557f61cd95fcac2b109c681561398b2558a9eec39d27b9314e62983a119d95846059953eac1f10a4a5d960da7fa1982b05c56b0ada13ac30d5609818a1872b03c4a512e524363a8890cac0b1b942ed953286030c1c18055f9abf21892b01c7690f3512ee27384baac030bfc38f55ff85fe0c02861c58121864ee2afec39d182557ee2f29280abf322c447255f7abc257d602881b6abe7176c35e86e52a6557c6374943a943b059450e55efabda316c1838b60abdb0c0c17f8bba951f1ba43ac878a8f871d343e18a8eabd7139c25c55e988424ee2af3c6e50f31326e0ba8c9a8fd70cd419987eb0235579610a87ab105a52e286ec37b21b91efe3a987bf2975578e80784c4abc306cc0db80eb0159577e27b938aaad3005c0158444aacf55a4ab355d9a9fa57627b5cf6b0b0e3c0aaeec2ff2b4d1b163ac86c4abaf575c75c55db8e9e35daaeccc17073a33ba4cfc99f1a26358c2c08d38933f57644cf85871a09576668585851a5d575e2c38e90abab22940b455d38e9a1d4c3a78df4aba315f468350afa97e177485755cf8976573627384e92a65555eaab8c14997f1d4c3a88cbeab9730641ce8cf0ab931d649e15123a24622b2ae3c4a926d957165b8839d169d570e612839d19f957060ea81b2ab7f0b8cadec0ed064556ee9a78623247556e60fd81b901d205aaadbc0d7018a0c8aadac7510ea63732ad9c4ef0f352a3e3748a8e919b12a4466545b80ba516aad8c6e90e3956be09285ad0a6556b610083ecab570494abc4c9d87423272ad4c17527151c86390871c8b8b171446f55a7860a503aad2c6ef0e39568e2768476a9f70e841cd8c5a95d716bc5754c9b83ca06ca40ac769102922861d08c9a9127151c44988a095d704942994acf959e53ec57555a188464d7aacfc3ad29195676121823f16c1559eab38cfeab371dc43278748ab33090c11f8b6aab2f17bc2f08f8aab2b0e945785593a56a0a0c838559187423142ac7c24316bd563611e8b88ab174e3c3bb5589884655eaac3c23b17e556162d6852cab07140c02b80530a61560631e9521176955fe9df93f0aafb105cabdc34f14f953e62138fef222f445c45e4abd957a53e2a97c243047e2d52a7cd4f92a5d2af61cd83a315792b2e1d18aca959f0e841d18aceaaf307f40dc5569873655a2abbc05708911ffe3ff87e9023555d61d08ac6aacb559467a5573865a4ecaab8c3a1192d55be214914aaadb08f49c8556b885254b6a96888b0a3955a61d08c6498b30e6c1d08c58aacf0e746135565873a3072ab1ccf3073a306aab0d56107360e84633556198520e74680555f87363b32aaecc17074a2b7aaadc23f16d955661d28ad4aaaf0e7467655558bca1e2aaa9c3a515d155461d28ae6aa9f19f41308b82aa9b229c47b554b8c761d3c9c85549865a1d743db55478e9e331aaa2c5831ab9550e2f28624aa831dc41ba553b8a12282aa9cc39b15cd54de1d08c5caa6b1dbc2388566aa671d843cc4abd87422af2a97cab7073a2b62a96c8bb14f9548e3cc86e50d79544e3a78778a3c710448f155118d321a9479655078af2160c7c254f9873e53e2a82c3a1158553f61cd83a118a92b2e1d08acaa9f70e9461154f9874a3042a7ac39b15c953ce1d18cf4a2cf452c8b354ed87362c9aa74cadd073e33b259ac3a31669539e11f8ab0a9cb10a49db54e38b42159aa70c40b09ca12e249ac3a3072a24d2a6fc76b0e9153663b18690a9af1dbc348497f92fe0e8ca6b539387322b6a596cb2d2725534606a83d09307260c1cd83951bfd533e1ca8e24a99702bc52f4e41872a3902a63c3951c2152ae102919ca15f227c85754a98ae646d2a53c39319b5528e1c98ce0a9433374a4ec39319e9526e1ca8e4aa92f0e6ca49c3951c11384e1ca8e129c2b0e5470a5475873651ce1ca8e06a8e30e54735546f99b60e4c679546583fa0fb2a30c39b1da551461968342a89304f4524543b8eb20eb43c6543383e20362a17c72f0eed50961cc8ae2a80b1dbc2b3421b8c821d3c10d53ff8ed2191c34853fd911a22f29fcc7690d214f3e574839f19f14f3609e8568a78b160c2c28f249e4f160c2c28f26a77b4f3c9c04b2d87460e6c596539395de0e7c67f533991f21de292cc8f90ef924fe49f8972a1ab496486a4b4987462d22976c25725a7237438e52818eaa1bbc3c5527b87462d3293bc63d099149be973871f04fe19e25e2c7650b3e159a4e8c9d1178949961d1839b164149661d1839b165d48d637486f71ae548be3b081aea3ef452c47c51f387462c928f5c63d2a4147a600c8252a3c31da435451c988e225528e2c5830a4546c611f873292cb25940b851a9872a3a1a8c9d193232b0e541cd8e02a327335c8c6c39319dd45ee31593bd0ef945ce1c98ce887e30fc43bd514988b619da89fc6e902ed448e4498546942f109c9dc499b942e266a87bc6910d3a11da87ac0cf005943b63749416a1d318f447550d995da0e7c67e48cb9196244c3c650d595e20e7c68050cda27e45243c491468faf1bbc3eb50cb80ba4962849c0af132924fe49f93fe8d831b0446750638b02160c798503b8e9a4e42800c2e3064d26be4e989ae9fe30e6456c4fdb99ee39fe1cf8ae6963f39fc1d1839b163d39fe56f839f19dd2f16575839f19f5) (q (ReplayFast.packedGroup 6 0x4ac603480672562150c95c51ab80d2019c03291ab06de19d4b65518b8a6e462a8a1d3f1228623e2937c63b121e244448988b711661ef493756f9882e128a549c53504a229bc2ba8a92adef1a3cb53467f8eaa19fab5fc5db2d7d241e0f1890693470e6c4d147f581be1fd2b7ac76706fe5b823d8c05d0f614ca602e9328920b19d4482818e903b06fcb604003903a1f2c038800304d1215e0418856ade701249f656f1862e0c4406c56ef8ec21e6417a8a9caddb22dc33056eb8ed21c3c3cd56e9860e4452b73c59d13fd1b0e3618724adcb229416556e38dca1c72b70c5b30f09111602a8444adbf182431956dd841a5b62101c70304055b6eb6c879b0f3a0fac1f4858985d21622b6cc3c5078603629e2c20d07d93d9e2fe86329dff4f1477f85871ecd13c62f093e886eb13c4a6b8614827704ec1ba56d781d202b287ac0c921e95a3610281b8879f078c1e755d78a06141ca08559783a2504295bd5972bae3e9293fc3951a1141ce1c983ad196904e6839927f02720a0495b493d927a5a32b6ac24d04463dd2b69c393181d59d6b3a85790b0a3a4a96fc07f02d549862fc86309c7b0e5471e44338866141429850d3a5be434c93056c5811e5b12b68c3ad075630aa644cc89186d5b3e1ca8e04ad1f0ea4667418983125a3a8b0c50922c15b36a9e85d4ad93035cb6456cb874e4e223d4c0d30f515b26062831ead8f076ca0856679f02599c7cc56c5880a00b2b57d6af1c3e161472156af8b065aba82ec3a120b951fe1cb947ead87355c1ca8e68a49b188c3c4924cad8303e409a56bf89b60522b5ec0e303d55aee1ca839718395ae635c8292ad6f104425b4e159c2a0e6c8b954958ae65252b5ac13d1eea44acb59c2f104ed06ae0d581ad02e5494e2758478a143150c42b5037a0ca4c042429304975f14440c48baf2bd6175a5d7c5d10ba612e40c493a8972f1d3485093f0972b0eac6c34b8d9cea179472d4b8b972a2ebc1d48bc295332e5c5c58b8c952b2a5481b8a9924a55ac667783951c055abe2c38e18ad5b34bc1ca8e429943030c06083ce99130e546084c75866e5ab22adcc751942160464445538ab6154c3a4505d872a310a54aca9520b95ab619c802cad5735341ca8e5ead530e6c6a54b97875a0ecc5cb56a785e609dab52ce3b072a349ab42c7310a39524ea498cf4abaf17947c04dab9b561bdc6d450439cee0e546b24a95850a09fc8214a8b952a2a2c2ee8a82a93729c42ba8a8296272c4c695857b1a093dae7b5839307362dbaa00c395175d3daeb428b709a2738a41ca8d12836f06e40db81f128213d067a096a51ed54386a4d8d389eeb1dcca004edf827a0dba09cd073027243821b8c74706e136361d583ad1b193afe7ba8ea11d7e160476f4f75abae16142c18e969e833d047ba85811f955a962c285831e555a8e0ff8634a54f1e043b2877f027e05ba82ed2a715324172709c33b081133fe67f839b0726339a67fce1319fd367e70183b31b3d385670a8d00ad4321444884107820a041c3a44dd58e9a3752b4fc52d02ca06e2a19c1d70c3907ee0fd9432ad3b34041838d80ad370cbc1968d9092a30e544a85699872a286a508ca110bca2822b4bc3951c715a563c1931aad270e5473b5691813e06d28cec1f501b2027c8ce568f8a22174ab46c74f1f2d576e3bc940f2bb55a2e1ca8e8aad1333941c98cfcad0f0e545d65685872a2e5ab41ccb707663342b40c6730f6d59fe1308cb4acfb10842c0935cacf7004400f806300d2112c25156798dd24f0ab3bd3e31a953d6e7ad85850af23c2a7adceff0afe3d6ab3ace910afe3ad2b39cceb2ce318f45154975874225d2b37c0c301820f42b36c62f0c6e181c0fa566b880611eab34c63d0d79599e2548f46accb0e845bd56218ea655eaae1d5c32c410c16374830527e1515e3019188a5f7180c4a551498dce4522969c8b725a54b0e97d91b920fe4b0c02e81cd28ad598e1d08d289bab1d5c3ac8dd4acc316cc8da565f8846453a778c4291de15976303879e9de3109c7784f598afa3d62403c31507dd19363268806acb71d4cab64b5587360e845aa56598736315a153c6e9054d55b631e956c87e31d341f8508ba116196ab2bc57d0b0632028b2d16511ed24362be890cacab1d443a98dcaaca7164c871565180ae50aab27c4172b5d59365c483a116d9592e1d08d3aa11722ec84556498e1a13c2b23c6110f3159161529624854f0a9c46e88b704ae43ec155c2ab2c4953f6a7e8c16a71f4e3c3be5643874230baab9c7532ae5590611e963cac7f13d4ab5563d8eee4e3e9c790faac771c1418a9639ab5a036277ac429084e3bd2918d2311169447664f83a11ab5236e88e88da923b0c1c48e90faaae355c46a6563787423592b1ac5ab1a1553eea7d8cf4814b02940dc5565a9f65592ac7c23f2b1d58ce0ba81b2a4231604908433589fe0cd4475563199520e846b7558d916e43eaaadd55b07425632aadd55b185158be2ba94e4993b0e0483446c1993a3552153c63d0e3e0a9c15886c12c49570e1cd95c2ac43588467e562d8bc217947bf562b873635bab14c1250b5e14b2b13c3a118e5232e46596258c7a1afa3f1c6f70fc5588e37293d4ac430e84631561f931a1c92512ca2525a55876320875d0dce586e1308678ac334f542778a9cac2f10d4ad75197a32e1af2289c02b0a25) (ReplayFast.packedGroup 6 0x4b6c8e5933702ae02bc92780e303060ff416e88d728824c4c94d824d05460b0c47490f8830717941f8888914dd05ee0bd8347134105ee2a5897501a2033430e817b03060ddc4fc418382f60e8c3ab906b0afa019c96d8065239601a49b4854112f605ec066801b024a063490c81c501fa4acc3f89443030505ee1bb906b139e15f40bd8125125905ee4d380cd003606540c6921902f626222a5c0d1019a187428185d3019a006c9f0818a88cf119c4d0400180020cce19989fd13210cce1cd83328a935be49db4333872626220f7ca3b075a27a205ac39b1475000605a8333000207bc835857d0e7e15cc12893e128690ff6033806525b60d248e5432f83fa04940b440b5816a41ac19781ee87730e541d18932865f1d2c9e040b5866641ac0f78001065e0ee41fe87692d321d2c3b6857d0ef623e42a181cd0bb6152c2a48a050e7e03340328063003617442e9818b03fa04940b585310b5a02d22a4c3950a91194609295848a97221c2be92e30a960e544ed454b8a2a02bc1ea806900ce152c4a8826110a64b322a5c11100ca018c958816904c207f432843fd8eda1da43a58a7b13d20cb4337877b11f223fc47b8887118e21342a58a69015e27a453d81cd0bb64af41a883a70f3e1b9433e867909be1cd41fe851f08ca4ebcb60454b815e294c2a595af286919be0578a5300d2018c2b982510946152e0578a53082e10e412a8a788a9328242ee8a0c88cf0e5450443b9866600041dc846715050ee683585e50a460cca197c33320d60cbc1dc85e50a470e5451643b9800207bc199832f077227a43b88a7b15060dec033806523564612233c39514210ee6541832d0772427c1d98a10877325d42b9825122d60d1e0929434865f0ccc0f780010e961da43b6832f13d20cb495e90ab06a90cbe3b687690f0e0ccc83581ef0e9615f42f385e3065e27cc196920f213e23dc4268355068e0f5416e888f015e152c3db83fd08ce21ac42d839507710cbe83581ef0afa0ccc3a583470ef623dc426888f0a960cbc19683550ce655ca197c74b0afa1dec47b888f0a960cbc291874b2d01148e0338065231d0cbe3b6832f13b50d1e29e93fa866700044d0906b066628040f785db0afa1d2c3bd88ff11ee231c426834714361db44c0876913761d2c1aa80ff0e6e0e9c3cf86e50cf10d1e3a5876913761db44c085db0a8628542be877b11ee213447f88c7068e0e9c4c4846186620d421a3c79f0dca19f2199ca0103de41ac00089a10afa1d2c034806714360ccc9669093241e16b447b899d111e13d42a34333a0d600040f78a0114361db44c08769137626842be874b00ce018c3bd88f7109a223c23085490666413c3c8879520a2411433783470f6d118639c854106a90cce3a581ef20d600044d0857d14021da44dd876d130224944ca877b11ee223c230891b00b21524097852306662672291c001134207bc835857d14021da44dd8a1b01a2033403385ad25b6185c8e784170a450cce2be88f911ee240444388b1276e189c01b80e300e61f143d183330c8a1eda50dc76d13021da44dd8a1584c22522500c1ef20d600044d0857d01a2033430e89d70bca28040338069259e01948e083f1264e0d241bd8980940341ac00089a113ae179406880cd0c3a07bc2be8a0100ce4b5a500c74b13f626ec3b8898112f613d42a0899d00ca472c2d6909293f719d40bb497b87e20d248b2920e83df000483581ef139e26841bb87610bca275a429c06900c6019c823815f02ca44c4913811702321dfe07181eb28f601ca0f7c1ef145200043bf885292eb41ac54585e50bc229ca4aec0af13f5214e3b380cd00c6006c008838112ca5a8495341ef80021cfc835806900ce0194057897506ee1d843b3876324f207bc4fd88530b5625742f28a01154225a4130918b2321257639f80d1003e2a0c53d895d257a178453985d1239e12e421c8a470daa29e453f897b0cfd280603480670bca150c29c8aa112d2098496649fb94a61794530497592ea02bc52f806500c616b40b789f9824a484a4bac001015e297c4b3897513f22a0403480670b5a4b2c29d92d493f300040578a5f12ce27ec1bd89f893f741ac06880cd002200741308a9f0ed21a5c30e89391536094c11f929692eb01a4033806500c6004400e85ad094640448c784390502094c8bf49399552179454041ef93d217944fd40018eca0004b7d89ce800300043b5876f12725a64000876f0ed624e439f81ef0b2e14aa0f7c0af03de28044ba801f00221b7c2234a01882e02bc21e825514b107be3b580d1019a164c0f7861b239e105c21c825512af0e5450a493981a203344dd859703de186c8e784172126148e21c8255136900063b587730eca41ac50081ef0bb600044c089cf13ae26742c183f107662622000c76b140207bc2ed876f0ee641acb7d8001154227cc536858307e20ecc50d4001815e24e43b9853507aa1d2c034806500c6006c008816b022204a40ca8a050b061dec00088f9110e148c20b84a312ad24e60f781e50bb61d2ca4881fd127152462c19490adf71d94514400180ce01940319191209a48b407181bf03d62024a3c945300e6000409a4a01940216848494a01815e0e542d08a00ad4307f409453bb8ed601a4032850927754c7e2c9931ea777182c2b849dd8f7a27722e2c5c50e3d4ae6a1d96a12775)))) (q (q (ReplayFast.packedGroup 6 0x364a2acca11075a0eac6ca45518ab215443a44c2da88230b461b83b318cd5106b688c350752313aa1ac55d0ac6500a347c68f12b950b66d283b31c114fee31d867a996732cc651858319154f2e60a8c65872a30ea62acc5518b6160c63253bf89fa465a935c39b07420e5461b5263a2ae130c853525fa4d6497c1699262a4d70b3c16c926aa75f06fc29d8136a6df006423c5121810a44820d7c607035d4da602b844a809b0134094533780aa04a25d3cb81072a2e9a976c8412652003423241f983f218c23c5c51d270e1cc43c552cf87560eb46c8410d821a062a5cac3ad17294b366e48e4d07523b02961ce5d1bae0ea476552bf96e254bc5de52bd81e24ace025807ea563005c0158448a54f07fca8a529189ea15e428f51f1887220d28cbc4a9232e16fa045c0cb018e023c04596cca2430b643d8510f811e02348f850a3a146443a860d0c1239a067489052798196031c85c85a70b2a185a927c19903d90a261448342a4631ba4aee5227805600a419d52198ea247ea909c0290a1e26462eb89910ba147eeac58a7ca3b307f40929206a397182c97951c1885229f28d5d4c911a146168c28d38a317166405d51858852349a8c0cb7d1ab608f460e516780ae511c2245165ab3a561c64f4a1989962864330514381c601ca898d6f12c71442e1a0954aa1f3081431850aba85a196244dc21304d30b44134480d91362032854c63b2a9142960e596c0a12718440d750578c761d3ca905051841218da1bcc77106f1413ea6b84710d6141163ae961aa02b1b9c38e4ee983c6185a709c2f123c912fe20885c9097d36a6b4a935c9adb452c8434aa98e921a4454dd4031535230631e84a914fa292c45a85db1182548a553c6b3095212f49ac4aa18f0649f254fc01729d52a6e178836704e92a4e015827495171c1c53a458989de1622544c7072a652a0e3b586130f392a061d9875308c2415ca074a7f8842459a53dc5092d6d1186130846094e7016c5394a7981ca039c8194a7380ba01848064a71a51e138494c4a6f81c648ca536c223105d29a62808a618ee604f42b64a5f8ea217749e04045808a5b5a52ccc45181e08fc5a94a538a024292525c4f70c7a10a432c84a92461291e7f785852b1528ee02a852a945b4edc27a93ca945313f485d4a1b903251f4408883f2a0120d62808834942b1bbc3aa93c286e31cfc1b84a119dd238341d98da8941b1c4438a84ef0f392826b6c879c920b13841f98483120928065fd8b8704862daa4fec23b047a35b24ddc03513750d9613d827706ca500a012c025088d27ee07e813493f34e9c41749f384660a724edc1bf0efd06362dc818c93af1dd435849bb850a01c2085c10b027d260600a8980934f00a400a86d30da2111a4d0cc25132b0e54625499183ba062a1b5c36b06c60f9a4c6c5a90c6d02e616b80b8930300a4223497b805600a47094975ab764d32175c22b05d609d24b6c0f105ca0c9a470c4e5081654fa3ebc6ef0fae0c1c470496985d253dc30c495989c6189205cc95901711ebe1aa891f00ba1eba4b3c5fd0ba52576179827a928f17ec317493b85ee1c9249cc20b13fd24ce09e8170924b177431349238bb6174248fc35106aa072c09a491b8ed61e64305891389ce12da47ec7470e8215aa474c6e925a643ea46bc42311131c744c6865890b7231c4894853a57e1dda25ac4b50ba12006286856c87170dec0fe83e6843b0e2c10e88fd29711e4637496cb07da0bdcad34717a5da1af2365c60b0f4919f62bc914289b7136c271936e8ce722dc443866106821482337c75921524fa22a5c1d1031515262b1855d04651506a0182788a47023404482cb128d0ff61ad953f2c2200ac1b2827887ef073429c96c087a3137c8fd437781f606f40c043478c46070c4b6432f80660fda0f7c6cb0e2d060e1bd920a82670194031832e80b341ac02c813308ce07bc0c189d68433483c2f293be830715cc0c1920e83df016409984670ae641ac9078523030717942b993be826704cc1bb817b9452273a099c05920d624e42da895c80b30194031817b02de05ec06880cd0c3a41ac034806700ca060c02c874d068e4fc447b938703de1794a46936925b6472c88583fd05ba15044fd80f9039604cc10c91d883df05ec4d0806500c607ba1a3c05920d605ec03280630afa26840f7c16b016b0e6c1d18a3b03fa24ea02cd06b03060344066861d00b202d42f283772996273c2ba8a6f00d201940318011003a128c21c8a9b12ce094c11f92910a76460205ac001134202d45404059830605ec06880cd0c3a0004835805915020ddc2f480af14a61a9448f80cf019a02fc033806500c646d41bf832707a207bc96140b5a36a02d202cd06b00d2019c032806300b217943ab8377202a4da496d91cb2216248c019854101f205ac0f2834714de45ac5448627115622a444f938704324deca5f948d07f21ebc40043478a821d5c2f28627115622a4443938704324edca4683f30f5e117a0c1c0af02f6000483580cf017e01a40328063150629840b581e503062aa41bb91b50d4a25d4525832712d22a9c8b58307293646942a19306830702bc5308a8320d601a4031857d241e23e448088871162189c4ba916b0a9229c20bdc17b0a46275a0bdc11101a2033430e906b00ce019400d8011003a05ec094819508ce179480a83771526) (ReplayFast.packedGroup 6 0x129a644c761123130be5e3879c8cff1404871852b00aa111c20181450ad9156e2ad867f2abe51c42ba8c2f191231b43518c8e991330bc43f93df19121a8cafe4c2f8aea15cca7e93f5070241043c28b5d183230bc3b1952904c23242a7ec5752ae215cca7e9040aae3596460c54fdab1215d4ab894fd0736304c614869d06fe308460683ad0fad56262ba857327420e04ab8839b2da555c66448c56aabf557c2c19470aa5308fca948821050d505609e94150b3231d4b6a467f8ab651c433f85832abf309c626c395189954a6b76851b0c65547619888ea8cff15cc33f87630d3a46d4628830716ad19fe2ba85732a3a31b464886a3191e2d741838c5727ea0e0461793a104c2325433f823f18315476644830729f912c628484b0a9fb0e6c5a7549b91be51ee4599044991321fc6445471982e50a61ca8c3c9903113c2b6455b8b0218842c384810ab615ec640887f29f93dc67cc85971ee1505e1bf9020a79b15f4b1e4f438afa483a77acef51e02108c7a14bab872a2eaa9a3d68b1afd48c671383951a2107b60df81ec905706fc4155225adb22a0c101521b8d0e257288ec7690c0e2f563868798978f0fac1f485890f3524864908bc717a90aa604882a921a541de05984768bbf06fc2ef502f9a1a40b66818bcd885234125e3cbc7124210845e6492192422f1a815c6e92c493f2e1bd90689f731bfc53a4f7b8ed21e726eed3470f3937161d483b31d45118e14284629b4312241a3947b22850cbe07d832e9ab3016c14182d1289930c610b942905212e5e05e80c7041d2cfe1418724950f02cc23d4a3f8b5e3f2a51ec5a12a3927ae6c68da091134adc7e54815902a2224817828124492226142827f2059205690e902b0506486a31ac6db293518ce45b884520ee196a253c4290cb1117621f8530852b1d4c3198dd9094e0a5453a845d1d9911ce28090e314d214ac093812108e631d440a4633894e0a543a887530e96187c3cd8dcb0782393c1c98ec28b33014c024816e852b0a54253c74d1ab21d34a384295894e0a542cc87531bb2397c1e083931d991666253870f052a1c346a6955f0ea23ddc5419571150e41ac8988b3f0746353222ec39b1a990a56386870f0ea618cc31a89ed2caa36c4301829508e216642b48b9708b918d6387870d0c6618d4444860313d60e4c70e49eb88e216649e648898e1e1c3431986350ea20e4c727463591121d4c3018635150a28fc51e919b13d518d614a86030c692e5e104865293d70a543018b970c6b27b44f58db11b461664b6e8634972f2a145cb8e068d6f0f0414a46338e1a1c3c3a986b71112180c14a8c3113da27ac6d196dd0c6530c63018a85147e28f4703919b172f0e6459048898ea2393c1ca8d3c8d6f1c34387875107261adc14a8e4e8d6f1e5c057839f141e466c58544a78ea21d3c3a98ddd1f3e3dec3018a851da20e4c731408f811e139c253467d9f4658b47dc43738e7e1d1c1b945f586320fa229fc63b11110fc625495e31451087e281874d22d614c42b9841723f506062cb90e281371dbc04d812fab12394204dc09b025e5a4c39f93e1056e15cc20b93f111fe1ef40c08e71243239b436b95b11ce5060666e83a102631b54621409b825e30c4b49873f0766026c9f0857307e217bc1ca8d4c813730c4b4983b3025e1cfc04d818107e1026e097873f030204bc2ed88d902ea1cfcb4985f5186204c41d983310e9619b49f8909f282e23e429f885511d60e5c1c8821f0d6e026c38d86510ec61ac2098c3b306621d2c39f818127e2427ca0b83f111f214fc2ed885511d623640ba8395026106062b993e082630e4435b86d11abd04be0978ba3072e06045b0412f825e060488e86972d2604c40c0940f0d265aec47c88871886387c7398e432bd248c471986d31ce118fe1a492d6830304bc0c086df072a356a0c0c12f0dbe39b2098c76f2d823942097c74b267230c4b4981950e9621544438db32d5a371419883b32d9615e427a93f1172e0fc4a0b88eb11ee04c409785ef0c7a18fc426835105be0e54948867d085a046c3f288292a520a4c0c08390ad973714b60c76f2b130e5469f4dc58ede36ccb568e511886221c6df86e11c6536ce1d096b898631dc46d98c309b7f15e4a724db38ee25b046f29693281e23e4443876f1b9a36cc6e2857929ca1b846df4db38e7e19443b896c11bca1d2c6d986d50dc2379cac48dbead831b7c3b88c3198620e8466156b9872e3372b50c06b09215a4e3b48d650ed25a4a338c2f50ce15a661c1878302d55a5636a8b06ad03030c13a4eb58afa160c75a5639880611da9b7c2cf26dd586ea018276a6df0a94186532f80fe4cbc9b755a789c2120c1f9958aa9d7100ca7547f983861fe2850c4df2141567616d96b8ab174ca4232423384660a824ddc0e5137551de3458276897f172414b84bea5c313b4a9f426d83be04fa003c0b308f100160e5805d069200143ee947728fa002c1364005800a001c970558789361a2c9978478ab0b018c07880d8aa47021416c87dc8df7002c133409b85b60a4c04d86faaa03139c25f4aa5872a52e2341c683154953ae24a87eca9af027c0dc54cb8a5a4f84901549b8db2287aa23d35d090a4252a21ced70b063aeaa20d26b072e0e746684a1194223a141d48df49be337c477283a91d0130de61b8da70766382a61bc3ad0756)) (q (ReplayFast.packedGroup 6 0x41ec06b95a31e9655fc7d98fb70dd24dd24e1cf831f763e9c3a894068f4301a42cb85ad08ee032c090883109d641ecad185af0b521d042278d790f4235ec4e1874721261d443a68f82a12715cc7d6c8531f03105c2984f4b8e8a1d043a38da18daa27cc3664d7ba56e3eea6bcc0690b2e16b423b80cb0242568c41887451af21b5491486cc9af301a42cb85ad106211dc275907b0b5e16a42b98747024e35ec6bc85309afb3e742118f4a9af3105c2208d789af7035406b80cb18ea0f4a6bccf7d1af235ec7c18f811ef21d348fd41278b2e16b423b84eb08f6568c8c341218242049c0164d7b8bca3eb490c8fba9af33e744448f7724323e82294c529024e0494a2f84d4935b06f44d64d6d8c96562251ec7552bc51dbe3b78a3c9ad300dc6d04d5f8eae55526a9c4af242535160df96bc93f7009c4fd4d358b5a49ba15dc2bb2b7d348e151944094df03945374a698b2e29a20f7c4e903dd0f4629b83d086ef065c1bb4d0f8b26441a49ec7751279338e3b59092832707640c94cc980c65bca5d7c76321ed098e02e826293f700545d749c7824a5a7a49ec74d1279271619b959a93873c1478f85e51e2502ae07580aa9383014c9f649ad81be493a37dc1c513f5117ea29947d0df6117a202c051080a133c223483b81c220ea492c73f1359248e4919447090e120c8414923a6ca4d542449088922b0bc413d48fb8c7615e449248ad8852160c6b648738b0e189445588ad116e23ec402d42f145519fe2d690ea8bff0f748bd45e3a3ee1df20f5c1eb295910962ca867f25410f5e2f2923e870f21441a842198ebe116c31d82610cf507ae1c38d5f084a35140f5857d07ae35ea0f5c1eb1afa0f5c6bd83871abe109410c8d4487af10946a281eb1afa1d5c1c38d5f0bca560c6bc83d71a1e1a7448a41eb870e357c2128d450bfe348c40285dd1aa607ac6bd87610bb62a748da85b51336178c6874805870e357c40281eb1af61d842128d450c4a22ac4438c89236a34d42da95e91a1d20160f58d7b0ec252a22f1c1eb1af60e1c6af95831af217fc6918761084a35144e189c70af652c436f8d690846178c38e87250dca0bdc3cc85db0c1a1894b6c88ad013e080443996a101e9178e21183871abe23744728879144622c42628d350c4a1294281892283d70e1c6af95831af210946a2857d0ea21ddc48088b10c4a178c2f3862b11fe1ef41ea89c1138a1c7439282d501ce1f644028ce3073207aa5e2c2f70b891096b2c8425070e357c2c18cc8884b52c437084248deb08041f744618eba1182212cd2319920e1c6af95831af24f044e089c50efa23e447f890110f21ef445886250c56176c0e1941b1afa52c42f085e90546354c38e87250f4a2f1437a80e7094a343ca6984c5098e1f4c2128094a837560c6bc876b2dc61e626b8c70114e9332643f8d7a978b13043d294e119c614245e28d7b283635c43a785a112aa54ec6be8cc90766526e37788daa8371dbca7153c1832a266a67dc1530ae12496b4993b6833752fc0cd892497071d442c193c0922b1a8c6b88b8319f635a21ebc3871abe0f5c48a95fb1ae25b2c34a85af1ad2484469a43d7870e357c2bd83d6a7cb140c328526f824e10ec29749d18f7a1c721e6c27104690e1e1e6926f070e35ecb3089d0879b0e1c6bd83cd0bb6560c6bc874b0ece1d843b28763199235f46a28d7125021bbc48888b327ca343c22d954ea7cb560c6bc83cd0bb60e1c6bd87611afa1d8c6b8874b170633ec3518d68a7471d84b30526f870e4cb46bd50cf86fa433a84fc75519f71bbc937928098475bd409f4a8d916e2a324cbc10b274614b2302c42f0a5518062d493e0870f266c1e685db070e35f42fe8d530c06351427e875129621de447c889f0b8205d430386091386271ca5696f1040a0fb40da809f2db117fe37094b0870f0f342ed89c3138e503ca1b88f9074e227c67183ab19f6265c10283ed072e0e1c61186012de218142ff909e8c030f342ed86010bf6427e6a293e51aa52cfe27b93db0b82252e08896328d8718ec247d49b0e390f361e68d450b3a595431843cd891e0f344a58d7a879b560c6bc848f19f60f3447f87bd2d161c92247d6cd1992506c6be87572b0635e410586312a2a15cc2d98d0f1af61ddc47f87bd17061b0c3ab95831af21ddc47b884d270e23fc3de8875074e1e3c6718331213e0d442a18b3f091d5b36ac18d792dea35ec1e688ff0f7a5b3467d820b06f624ee49d83eead9b5bd46bd941b1afa1d5cac196cd17050f36a0d8d7d0eae0f3431756cdadd235e22f9c5850be55b2e3b191b4ac5b18ec822541bac5a506c2d98d7aa837506c6648a852959506eb1696cb0dca1d4cac1941b1af15b2eac187752c5a461c357c5b10d5d58b6318962d041633eab16c63107aa58b24a5c94b13a15b062ce8568ad7710a4a729693a7fa1962b45c3071705596669a93e313355956105962d83fe274253fc58514fd560e36d94b1a962308aa15d583285558962fe95328ccb08a4332882e943709fc10982b301c200ec50d55e38c821bdc33c434b86961752ac4c7070d9a1b5443e485b8c764a0442d8976aae31ba4969d2d314f9557e177871891b7236c38e55298dde14faa40c085290153f620b8f47087a29f47c953dfa44e02ca5e3c37d178d02e610b80b8a1c7199c3554bc7950a0f045e34c918c76) (q (ReplayFast.packedGroup 6 0x5ada437c86f07a132c665882fb1ddd368607c8da09cd7130425c4e57872a34aa727cfd31f223eac5148f4e852b1d4414a45a58b4a14ca716d37d0a6137f61d98e109be314ec29c93089bd3020c8504de39bc6150c29c93409bc74d0c29d935298131b9c6044ddf8446012485e824c9bab1d449e645118a22143c0164dc38ad2142430d4dbd8af2160c5f34da183964482577c52722bd197632086e7232d123645d8875118e197424682810cf521761bf876722091afe3bc88f904ae171415286be88bb53a41cd845c907f0e641ca8aee88bf0d2442e82d308be20fa6c7c21705ae0a4a35dc49b2b0e1a2c015932f018609da294c6bb0a522c626becb6316b6109c5ab4d7b8c7608fc32e4c758e9e47ea3c7c78f22a930deb40807e980f0e8c1d0948897eb08f411f8c2897d714242b54bc98bfa461a3d4c1df03a60fac3d445898f3616243ce4b2f810a0b3c3ee4b1d8a6e14e48d94b018c7628aa57ac76d0bfa1e72553c16b00fe03c498647b38a02165c3d94a3f8ed6100c09684788f6714ac5348a3f14a504162d0813d02da1ecc013850d020a1dbcb5a4a3f8806494a0c0c5010302165c5348121080614aa4e1cb951c5522562c193da91271b440f5402580260092429c6412089203e1c1816c900b00a400c81288f6704f40b68933008e04a23c7d253263109ce1398ede8d271a4c40446fb80ae19ac3d946bb8a52543a349d4530df514a62948b2f07662bd233ec0dd233118fe280852a80eb120403a454dad1e33a204cc0df0131151e19382ca8a530eac1d48afe89e338b42c18e3288bb0e8c58e42a18e8215b2118cc371be108b6580839507462c52096c6110259049e2d485970b5a20c423b84eb024e0cdc3a295a304621b3411682a10a52117482185730b52165c2d6883108ee13ac83d8127066e1d14ad182310d9a08b4150852908ba04bcada844f27e223dc44796ab09fa17bc2a3445d88f620c423b84eb20f615cc227845d0dba1a4c2a682950eee23dc9c384f11b96374c6eb8d7b1b7913c683d94c509e20ecc7278e570bc2571c71744f18f1e13c43c6867d0dd23df22a6c751112a1ddc47b8901270e223c45886bb29861794a46863f0a991aeeaa18de288bb20c423b84eb20f6113c22e8751112a1ddc47b93870d7620146c78395198120164028e6b19b617941d0913f18821b6c7334805a70e53043d0c3b329191aee7be8fb51bbe39941d993e888bb0a5422e94a48a531d043cc445d8e8e11746a083951ca511768fd8417056e0cae19583f199b20e64570432b87460e5458442a18b2e16b4418847709d641ec3a295a3024e08c4366822d066e089c00b80c50b5e15cc195844f054211741f88f3d1e1e1aec6dc43f18b2e16b441895a308ee0314275812704620cdc3a2822d20f6005c11386cd0542113c2b985af07e2117419585150a52111c3d088051e8e370c35dc75f0d752016ae38aa70bba108c7c947a19ee23d447ea85dd2b4114a62cb85ad1062568c23b80c509d6049c11883370e8a08b483d8017044e1b34150844f0ae616bc22e8747098214a42988417091621c443a88b7115e18942ee94fd1f3111762d7907b2d850fc683d86dd00fe5b0cb52845d0bba599c1f88bea88bb571c94b909725ae0a0460342a18b5e165c2d685a91f4a3f147c58de909fa1d7c1508fbf0dba3d345fa807f09520fc6968929305024232150c5a90b5a16bc794832b0e8e18f440788bb0cb228ac20b8f4d0a5214c2093c5970b5a20c423b80d72b461d143a087471b42049a14ac7530e9a375a093c127052a01a42cb85ad08ee032c09084eb01ae568c2d785a90ae60cac22783f1100a11743a884fd0f420a8479588530bde1b742a38f2121d222423d0c2950b5216b42cb85af00d211dc0658121024e0fc422e87510f41222631e90aa8f431d1c227909288bb15cc4028747089e11747c68f070e9a424a22ec477019615cc3a3844f00d222243a9874d1bae3c4463a853108ba110420b8f490f423e52444c47b0ae61d1c22788890bc23eb478848899112501c7884889a80e222489f8f0c91131a4c36d8f0918da59045e44805900a3e1c785949f1f352016227875109fa22544498fc687e315cc28a844f07e23dc47e28fdd09fa17744e143f1906211dc275907b0ae60cac2278dd509fa0fc44448a3f0eae20142a38f4d11221b748748fbe87e301a423b80cb09d6375406b95a30ae60a843a387571afa31d4298845d082e0fc47aa42a18656113c15086ba9bab396c1ca8d489afb37543af8dfc8d7713f42ee85471122227c475937b0d6a1aec9784d7b8bc2571a6bcc5e12afd22563a884fd0bba22524e1c6250eae448a449c5ef1129201627e880490a73ca47838f2b1e4a3bcc3a684fd0bde20164498a288f43122c4388875116e23fc40243f18bba0fc214ac1270f42165c2d68477106213ac83d80d708f6568c2d78573052a3c7c7828f1d0ea2214c3678f190d263c54b1e8bcb047e3422429d07b1e963c6c89f8f18852b1e8403485970b5a11dc0658121106213ac83d847b0b5e16a42b9844f138635e47bb8fa5052a35ec36986d11afa214a6bdd07b0e8e3e846bd8693227e3e8a6bdcf9d1f0248626bcc5970b5a20c423b84eb20f615cc2d485af2b461e844e18d790d9e35ec2b9957e9af741ec06b8fb326ea4db435c82a125dd35e6418847709d6) (ReplayFast.packedGroup 6 0x583c639823d179d1efe79e863d09ee10a453e8549116a1d2c3b687b7066236e23bfc63b06621d7485545bf9e2a3bec79884f70d9e3cbc25487bf1e5a1c048c48a750efe176c6da93bd0b7d1efe27b8f310c821d3c3df86e514ea1dfc6da951d210d1efe25491970d7a176c4678a8511720cc46da44b588261b1c20980110f7e230425a88fb2312176c1c98a4b1d3923ee21483931d423a7474d8c751d7e59d4157844d89521132460c6cf00211efe23384128eff3cc483185791e42187c78444138022388470c8e1d1c5210a427b89830efe389425487bf1c461c048c484130bb652ec9e885be8f7f10a447d8e1b0ed615223bfce190dfe3ee420987bf1b0d004600883b885db000461783c505da5b6a37ac0010ec230bc1e295330e1a2824176d6f10de9004600882ed0efe49fc17688c112ae15ac008887d0efd255e00882ed0efe25461ca81ea9183004417683330eff38947108e191c3a15ae21484a91496581422642ed87720bb44964549895210a42a442ed80220bb493f80110d4e0bb4199839508521da446081ea8a93292c00e844c85db38947108e1d1c5212a421484f7089a55ac3728412855f1b9430f401185da1cfc3a187470d620abc3558a890e0e35b42b5877f00221b5491480b30a9213ac5d74513804e144a4a4d56f24b1104e70c96af0af2187c70d42af8e7e5adc2e482ae85db0bb42b786b12b9a12dc20986ab12871d843a4870729b22a6c9ea49419c4238a46c38e1f0ea622b2496ce1910fb0e5468242ed85da1dfc35547e1872e0e4c628477f8c961c1c36645118a22385a363c3931d291b1625a8e188cab119c71042ed85da195436393d48d070e5c634465585da1a9c2b5c769286114461c98e8e896b0e4c748446787263a621dcce1707630e546814333872a3432176c2ed0daa4e544f942a18002144425a802c82fb00040be42518bfa18ba09cc5fd0f3104ce2148e9081e70f0483440d18bfa15cc31740cf8c1615aa066c707230d02feacb81b8815f03cc80040118c961b54366887d29b100061998011070200447dd8001015e1e142da8a40816f121496440b58c824522033c17514390046008894900222542032c7470541018e2ed90f8802300447d040598c4a1c7400ec5db2bcd006e0f2862a80233edc835833300ce01940318011003a02dc00d80cd0002094c98f8f9b00b20bdc2d68133241605c41f180bf0f361cb415182c70dca0ec41d180b5027215f44a040cd8d42006c36f8fc880d315f452f401fa536426c14092da803702dc7db801f003a000498f8059019e16b434d86a100d2006c367865480d30ccc06880cd00ca018c1dc401b866600041bd85ad00d2018c00d801d06761d2429384a2819f3edc00080b706660344066806500c601642d680cf087210d43548251077305ac8b583e120d9094600f80d100b23e5425c833306f60004066801b024a149c12889910c2d0ec64e78cbf0b8a2722128c01b003a1e6419d8682819f02dc2d6806900c6128a05fc0cf017e1cb419141838dc212e205bc0b713120ee205bc33303fa02da0bdc2610d8902de0bd8fb71f56000406680bf00d20194031801b002202dc2d093bb0ada50440da86350946199c2698fe10d5102de7db8fab13ca0ec40c1819513d20944233815f03721dfc05386df058e004400f844b00ce018c40a892d0db63edc83584810d5219b405b87e1133a266445689b48fc308fc4ab40b780c602dc4a1477f866606e44f28fb70002065424080bf00ce018c00880ad140a0f7c40a8943125a127436c86dd0d5225ac33680b7a07a0ccc1ea806501c600cc3bf89db016e1f848bc4a05866602fc3cd909107d9119e19981950902033c05f8467074e3e941f683230dbe1b84b3d49e5802200747ea824c88cf0ccc1ea806700ca2794233925d232248b401a89da93cb0ccc031907f207e0f7c7d6906688cf0a04141928707be49ca1d8cfb7030641ac03280631f4605c40b48573022205ec3be846711f2279444383b088cf4e0447c8887076228144ce43b1a5c6119a12fc33104be0ec41a841839f6e0ccc0c18faa925b019c0318fc5125a3fd413f8ff8925b0a04142912e87730ee44964fd58022007485e4fc9819e02fc033806300220074191824d152926261cc83a313113f160338063224e3fcc14191289f7f0bfc88a494380d2019c03187e71286418413f90389f7716cc199806500c6082c0b84fb786663ed610595149f4b1b647d24fb38502460a7d6c06700c60a1413f904c9bc7378c8dd4fab800201a403280590b424a945244fa78a8646927d2c6a12cf53e8e03280630b4205c27d0c0af14813e762da93a09f37019c0318a949f3313d49d94f9580d2019c325870727f13e4e142904c9f23378c8dc4f8b84025a427c3c0552be93e0e5659551183d3e06281904895a32b441d18c2493d31d443a989e89efb108c265410f821e5782246c63b09193dc6375871c9ed3041c29389c09eab4894b6c87089907595c646857919053d462c18c169e9b5a541654f4ba2ca460278fcf1f21453d267a4819d033244927a4d0a7032e43127a3d0f303464922794d02f1a62108468f4f1fa182068c0cb90b29e37437c07092f494f7139453d88309e1f3f247938f689e17138c26e936c854b0a948644009a5da0024ac54ef3837e072c91d40838106516a2e4c5c909ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15cc09280be96630ecc876892d8daa07aa25ac6c71652018c0088e2119a638ac25a8573166202fe05f80a7149912d6a07890111621d4c25a8e1d1662140c2988417125a0d5a598c111125a1cca25ac4b513d2387a25ac5e10c49018e689801113062cc425a83951a2a34146868d1119721d341d98063117243b46818b958da607aa031c57300c6267a598c6c7130600447108e191b0e334c71587590746503c58188f9172a387459885730af25abc70d85f921f12cc645c8b30972b13dc339842916631b8470b406380c650da4e1c9c31b3a270c6e28dfe9387270c1d48b951b750c9627e832493b726044ed4011966215ac36d80109663004436d851083f318240fc4b2999720e546c34b1b80221b6cac84011802225fa54dc76d06f626d2548ca0d0f352a2682880d894bf13f48544a558caa14b2308c61101b129368b5852d0a0e06da504c3e30b1105f607a894282cb437c99584c3263500464c1801102ca04940be49a792de250a14ec6090f3905f614e817c8d9b1dac3088bd4853b1cfc281850703fa29340d9417d8a62134cabc41658022260c0b286e3024a07f40dc817d0e7e1cf42988a9f00a210145f0923901860fb414e87930d9905f60fe81b302fa140c2838a4c82fb07f40dc91130a622a7c4d3805102fa48e43a483ed07820cea05fd16b0a5a14cc2838505088e282402880be82cb00440928164949b5b1c469879c94975b1c541941082cb260c00881650e7e14c40fe81b30372028c1638405088e0fb4014879520f65b1a0b2c98300220594281853103fa06e405182c7088e0fb41e0897a82cb260c00881fd036606e416383ed07de0f14b6395d700520592467c3c3119d29064bd844694133e1c2234a05a62a481a4e3d5d11a1505969f08165024a14c490389c700a2111a362c6c5173127d6076832693e7489c83b49ef83b657024f4c601024a16a40ff863111a606ca4f2c609063a4f14101431d863a27924cccce31331279618a82032cb927764ee83a3074a304a4eecadb07422afa000c0011ed1276e0008e2c939f0004b6d4181800206024e0c0011381162600085888243000409049c9800250524dac001185d11ce0008472811f0004047499d8002466a326c0010c9926660008f548ce300043384989800244c24b5c0011411255e00096f092870004b6c494180025b72101c001040507ee00081fa91e70004b6248cf80024672448c0012c75201e000880690fb00044fa47cf80021f3a41ec00111e507d600081f48fc3000441e46838002517218ac0010629036600080d8805b0004016465580024df22e4c4a926b5119e12b88c288270ee458d83a319d50ee61cd839f15b50346000966c802303442b586db00210ec62fe883884a33a3c6df8e9280230044370856b01a10046068887d08ce0ee435880d100220944305860d06660e049d0857307621954526876105da1a0a1d8c5db085255bc44884131e1a13d4a72956b11163cec45d84a7148a18e47fb8f37089e1c1ca6c83b11285104eab788ab112210a42ed8761119e2504783888b09ea22ecab584a7148a3c9431c8ff71e461c1c22793d529b22aa41d8c5c91ad9094635883b910fe09441dc86b108ce1d8406891b50ae6104c1d8465587322cc2209c4131e1a233c7834413885213d4a72956b111622ec2098a45119e3c8c5448f2488cf0ee49d186b0877303441dc8466882755ac522841287730ee435880d1002219542fe860b0fc12506a7286251e0d1f861c98e911d1e3a5c59488ce8cab0ee435880d12a661b941c987e11d223a3c21486d525a63a72233c3931d3d0ee623380d084a30ccc068c3b90db20ee406889831732004470c8e211c2e334c11f82511c3e10a45cc8661116a22f4453888d2c5e386c3058a850caa361a496c23f173123ee39a84a68cab54cc8c486e52c5a388a128d62504a21bfc2b9859b1c4a58fc70d43b981a2386471080111c4e260c32a83b91c2d19563b086551c3e52a4467c429229622ac46e86252c0a1c7232ac4290bfa19541288e1b0ae613d49db888b117629147118a892ad63892460c429115a1cbc39891170cb103461dc80d08eff23fc4ee83ec81a31dfc7148e191c4200442218e170852034454285fd0c165abc2db935c81a338a471089411b0e1d4c06888b9aade421a3dfc23f13dd1dfea5b8dfe8d8f15ac28846c5872a2dca32ac59b017516fe1ca8cb88ad70e5c1ca8c128a2330e41d08cd2896b0e549c944139e762a2479b401180220ee41ca839700221b8460943b999a60e843708c3880230ee449680010826004428886cf2b9e1d8422185bf096a15ac52a8bc7000212d42b58f190c7a1d845e58a55085236c434c8f170efe098452284f309ea22d42a08f05114e4b1c6718f55208a030c35c8233253d15ae214856b179e19546db837d27ea0f042b985f52c1e08f4639465589ee1dfc34c8f348b7f3c547108f2f09ee12a432a85db2a2219042df9197152236d232ad189150a3cb46da85bf8c821952288c5110b7e1b1232ac3310eba22e419288cf2be516fe20980110caa1b3c25a86c70ad652d225ace1d0ad63892209c3b90022104c25a85bf0d5a1c0453a86cf0f7e3c6477c8f1d1de236c431e83310ea622b48558f1309ea515c78247bf8f7e0e5c36d8c6a8f7f1efc3808a750ed215246db8753115a3c94a2b8f5b0db6) (ReplayFast.packedGroup 6 0x26eb0b8e9b1d5a3b5c76391111d9d019e2d68753043e3b14202809b0dae019c76e94190dd23b8204dc6e12ac9019e2d68e970eee23fc46386d71dba02d476c809b024a10cc47c889f221a3aaca0c86e5024e3b3425e84fd09524e2c033932a824f191c09284330a0627ec89b8c750882049c016940327fd101674b91051dad087e51784050ea61ddc48088b1024a087c03191051d8e4f7477285e51409087e3a98777120222c447c889f024a087c8828ec72a863b9210fce931d323a3c75185e5043e28a474a4405880a28be36b85e70d6b1b8479b45e78ea61ddc48088b111fe1ef447c8879032a28bc35a8a371d4e28d47588f71280e1c74392862b0bce441a35ac1250ea618ac0f281b90122132c263841709520adc89b8cf309e63b4cab986b5283128be5178a331d3e18ac38e86250e4a070c4ac91078dda50f2202c7530eee240445881250022441476394070c5601a42ed81e51d9e06e489b840520f544163a9877711f222dc31e957b2ce2105c15b84f31e6e55cc3708cec99e3105c088853298af33c41d08c56889b10a422650f98b22105c53e90c8a1ef0e7ca7a4b23a9e62c8a668c32d19a143b617d8c92a1d70bfc62b49d3873e54e24c9c9d3132543a61308cf8a1930e6c7ed50c199ae22e466a50bd873e1c4a67ac3a329cd2ece53e84170c7a1d4c85e88351766548467a8ced115a33ba5d9cbb511722eca85ec63d217a5484b398ceca17b2eccb388bb0a17754bc95f823d182142ce6788ced1b7e33ba854c23f06822ed49488bb6a1474f24a6f50a19cf622e471b5093942233e2668c33119a1184eb38845c8c23184c3085091a3e633da781c0111e05103623d840d0a55421e2d492428c93191c324468d8e7a1a321b4c74106d123062c188c0947f28fcb3544bf89ce12fa577c40715dd04b63b5812c93f700a44fd4f3380223cca1bad3f906e9286e1688a1aa0ff016ca2644258eca10926acc0e51ab1118e01a846285530bdc15444bf882212fa002c2dd000941b6aeb94ca843b0b6410e49398b3a24e205ac75b0169018e3ba8062a0d70eec0f54731948e1cc4a7c483b8812015422544458e92102429384448103020441d4ea18eea3a82833d58d11b9418e05081b8a0a334dc1ca8e48a09b0e5c1d08ce49f8b16c40ff8fc496ab2d54ae2410f8e92041c087502fa05e40fe60b839719ad40be1d09428a00335041cd8ec69ff3585c9f28d1f2222353a7fbcff5298e33f27fac39323413fce76b839b1ab53f867128e0b072a33da7eec4f52a3a23e27eacec725223aea0c3c0c1030d3f2617395bc9f8b203c08481b286530b0c1944fbb805212e2080c171020209b27d5c753171d3cd679a8fab156d3ede5be858316ed3eb6661858319793eae1cb8ad69f4b0e8ca824f2d8b0615e469f4ab987463cb455c4afb87462bea6e7c7510ea6373a7d1c6e91fa12e669e783a329d904060b9810102e12c965cc953916493e862c990ee8c0b16b429685ad0c0a04820efc1e103be1e727cdcd5b0b0634c26f6d4a319f128461ca839b1c191ca63a9874f1bd918d673085dd1ca515662ac8a1083bb03041e281f30c6a0fb40ee87290f3d31cea838c7293cb1d4caa349418f2e27920d7c9b5035e0f144a088069ba31d3c6e84f9587420e5c66f4f8789ee42ea7b7cf6f0b063f0a555c3a307422aaa7b4d5451a653d967b28aab07422ab27b2c3a3074a2d3a7adc3a5189d3d6673d8f559c6a394c5148e609e7b51fc9cc4c2b98560e5c1ca8c0c985730ac1d08cb49b9337ac2c18dc89e773c5c60fccdf072e307a79bd26b1a465b4c6084f35874a0e646074f318b5a473a797c4291d653cb61d095589ba31d443a98dd09e4b12a42634eb99d723be2791cccb072a366277ccc25072e3392576c5db2d452b465688ef9074a2bb278ccebb0b0a3a6278bc3950742311278acb6307422dfa0acc15902be0faa789c1e10f393c3e30380d89e1b4b841db87989e0f255c9e24f0583f606e20fcc1f90c0e18ba77dc13d2d813be61d08ad09de330841cb8ce09d7f0e841ca8c469d730e844ca4eb581a636f6060832297572eac5c24bdf9b7a2f7a750c5871e1d3a760f1861a9d3710e4ad74e8599e20e4c66c4e81872a34ca716ce3f0afa390a714d6cf19e137fe75a8ec50af23ae23c7c5dd1f851926324878e86cb0b941b24ab59bfe2ad2107c0c501aa083a14ec76d078e0a72712c3930736337a711cbbf07362e026ffc39f177d371600a80ac9b7332b41cb8e849b6f0dccb0d418783e6061c50f4db583e60faa6d8c5a9267936766ce839507422d4a6cecb6f072e2d3a686d58f16f533ae06080c50c35338e0609608997301440dc4c758a061d22639cf591ec92f7e5ed857d17bd314670781ea86d31d1c1b48570985f0e6c5bc443f97120e6c5e14431887e14b42958431024110fe2828655024210fc2994be1814606e2346c7430d1a15c251dca3b0a592f56281942a97072a142778a74951317945c140f386f603ca338c2090ce107e62d881f915112f3e6b78bcb872a3a0209dc33902752f1e2d89242975f16c406845fb8bf620e2387c70f0e1a036254dc3c115352e661cf83a319ed2cc61df80d8965311c4534497f885255ea2c8c5910c7d018e03186db0d8d12d61cb83950db6304a05fc0a70369018e689897f1652018c00886c7096a0e5468a8d111662)) (q (ReplayFast.packedGroup 6 0x57c0a280cf8a121dac06742af916e221c32c82518e6a1482033c06718a1087e47d867284371c7431586250e4a256416a81c3287905e62bc88b880cf019c79b41338b2e18fa033c6e100cd02ee1d18b2080cf02ec55e806702f202ec09981ff2dce16743a995612b860cd43bc413381762af40bc80bb00ce16743a981ff2dce18c42ed81330ef223dc9c388e72ac104ce95386d727c61d4c629813327b907a632086f7208902ee36f806702f207a43a9877911f2087c36d859d01760e0c1cd87530ef223dc9c3821b1a5257c4692421b8ea61de447b938711f222dc8e0821b2be235aa10fc8b727c643e210dc7530ef223e445b91c12c5507a610f81e900ce05e43a98b1f08ba0944848821b082616143bb88ff0f7a1b5c9bf95b128320abc86a421b8d2e1a843a9877911fe231c10d4251963e1d4c4bf421f82f207a40338753043e4a9c36b87790b3a07fc4ff88f9110e095c12883b9066a3acc7608ed50be63a8a1dccebd1d3e3ac42f98ed2866b23dc9c38aed151d094620d85f90a120944a70940484a3106c7fb96072125087e0bc81e90ea6087c7568ea5148e4a9c747421f82f207fc0f480670b3a1d4c953844302663aec78c8e99084218c42fc84bb0b923b3a099d57b084604ca0f4c17900ce164420b93e32c42087a0bcc179157a05e40f4806727c657642c1956482f3094415181e900ce1d4c22e8179073e0e6c1c990f70ef2161c2c188ff07722c7c463833515ce1a5c5cc86a1155a587486c43358ea61de447c8257116e24ac32b863d2af643ec219842b083a0cd20bcc25102f2087e36f909082f309440f48b230b062c7c2b987530ef223e410f957b082e473c0bc421f872a3fc20bcc45d083a22dc87d8043054633d412b889f15b2263c67984a9043e13fc0bc938a84a307a403393e304a20e6c22086df0809110668b85831a3910163a9877911f222dc1c1858323823fca1c1c3930736335a128c1e900ce4f8c36f875328861de431e88f9116e09442c184a71d550946ac08cee83d33cdc22084052702240445888f9110e21e4033875304a20a8c3ba839f073643dc22e85ff21b21a841c184130c5607a49988597163e10848e284cb0a3a00e404a84fb23dd094622082a3080a094403344338b2e1d4c8e78417073655ec7ed4251a70223e412b88b70ea60e7c1cd839308ba2c94128892b0c7a10cc8fd963d0b42105c021841d239e0cd657184a9066a087a220c67f080a0e6c220467f8dae1014033873107260e6c33f8cd48fd71684356473187260e6c9f18cd68cff1d4c45c8e24880b101479b46478d9653844aa44058dbe101231ad47319e51016202806688672c7c45c845c880b3f843a9877711f222dc5d942db9c6a394c73086351451087e7f4966912120b6caf240678c8e10cc2028067043e1cc433f839f163e15e4570467f843e19fc2bc8585254e341a10fc6130fd6271c74d821e8fd7161c2bf8d3e8867101436e8405101e10cc3f5875300ce1de447c88870c8e264c4d195cb2bfa5764af4955693471d4c3ba8fc502221de447c88872b964a44aec49938dbe10124a9cd2b1a0a116c699480f8dbe2af23f5c067080a10cc398c09b134510ce3238067086611063a983931fea17fc66e44338dae1016033840508660e6c2208d410af234c2220c7530ef223e445b863d088215e42538d190dc2572a220c7530c7a4e44abd80430ef223e412b8fe9088219fe695857f1a0a4a9c309cf2d1a5615f469744418ea61de447c888711ee0e7c58f892b08822b82219c4331fc1110627a841f25221fac3db4433880a1d4c033839b07263cdc37090c0880b019c3098441080a15cc3a9877911ee4e1c47c889f024a14cc20b957b08660e6c8008ff91fe5184e33f93dd0cfe184c0338775219204947e281268cff184c2d4875300ce47ec20b8533024a268a309c5e700ce184c3238d5b1a8239fc3a9877911f2227c7fc89d68c8f0e6c03346138c26268a2ffc5ff2229184e3a991fb082e1806ad789d68bcf1b6c79b444193d2268a219c4331f0a161c78444338afe3c84acf8f32880b0e6c10fc39f21ee15f4570421b843e0e8c10d8cfc80cf019c4c942518826184c592421f95622cacb0e8b2684372dc4b0e8cf8824f07fc0dc80a3240e18042d490b70a65019e03386df1e6d026e0ff81250b5219fc0d9853302121104adc92de80cf1d4c3bc88f9113e22dc03381ff0136086c1288405024e481c79b4127acea221c093821e880b019c0ff87530ef223e445b889f0136086c12881b302121dd42d8880e84a31d4c3bc88f9110e22dc0888fd5252229f42148ea70dc2315a10dc0670ea61de447c88b7113e026c75d87530ef223e445b90fb110e42a4677409b83fe180409285a912a613cc0d9853302ea105c53e8ecf15da1702033c0671bfe026c3ba85b70eea0e0c998409b8136019cb588e2909ea1a5c12884f519f2334410d42518d2e0cb41ca821b1c19087e75d8ec71d3257a47564127910e22dc093873104a1049e75296711d21026e35a80671bfe3f843a9877711f2221c45b90fb21660d041ca8e030eee23e444388b925223a9a033c75300ce4de499c95af082e4f9445b889f14fa026a033c1250ea61ddc47c889f00ce45ac299841723f6026c09386d7087a179ca4941278ea61ddc47c889f024a019c8b58533082e47ec04d821f1dad) (q (ReplayFast.packedGroup 6 0x24a475c8a350ae6320c32386d112521b5c3a98eb90ef231d4a574a358ea652bc51a877711fe24043de88b119ea417475f8d898ed2016267ac7530eee31d66cf88fe932b24a41d0819b0da2019c1d88929132a019c1ca8f3d157631224cac6d7132a24a2623c3a1295d2ba63a9877711fe231c5748f3c92531b7c6c486d70ea6066c6e08c751d36311c7df892898eb1d4c36886d71b1237046de81eb1d7228d43bb8901116223fc3de8c752bfe01643b48cf49b83026c0cd4d898dbe1b440f586d70ea636246de8ef9146a3bc43b48cd10ef223fc48091150f7a22c417f8f5100b136f60f5877911fe3ae46cfcf3d1b1b1ef4ad84d898dae1b440f5819b00ce1d4c6c48d8d1b2f15cc9214d8d8eee23e444f8887033608141d88d8d1b2b30541cb8cd49b1b362c4a5903e9b17306c1cb8cda9b13019c0f58f3d15763be24a5d5df12964f6a6a9c1eb2bb623fc79e8ef1118e07a2668d6b918392ba60f48ebe83371b5c116819b0dbe334255dc20b0f21066e0cd839507420e8c36f8aba95b70e54588419b83361b440f587530ef223fc3de88f9110e21e45568a351aa62b74574869715b610842c29419277256c4a9b86e515c22bc48e58ae29aa70e941cc86df181d33d636f8c208337066c36f8c5099df0e8c663c39515e531e656a839919692ab6556839916dd315e26f83fa964727742c28c5095f3306c1d28ae283371b7c6778c57033610e436886a118f21a5c2b991cf16462be42be88352c852c8e6658cbb198e07ac5918cc098f333d40cd86970da21a8463c86df159e2b4451a8ebe98f31a5c36886a10dbe31e267ac6df1ec933be36f819b08721a843688cd11eca1a5c63c85ad0a5613ccab98ebf0c822b3a668cab92ab2303263cc1eb15a228d4778419b8dbe066a57cc3a315f1249e17b9114834f0e54557419b98ae2b9436b8c57033626bc1ea89268337315c7b286d70336069a560cbe31581249e1d08ad10efa240445888ff0f7a249c63c49299826161c60e41a78efa23fc4808ad10f7a22c463a8725252a57fc3158285156e069c84a948b21e5249e1d189271252086a63cc3a31591066e2b9877d120222c447c889f10f22b4463a862b0c4a57fc2ed8ab7182a069c26384a50b2e41ec60c819b183531d66b095ff18390c76b6f831c98af36c44d74c538dbe301e6038f3498a33e94aae4c479ac2161c6884ae593ba161c5f88ac907422b925f8c3a5074630725f1c3a5074630525edd1ab0cf9270e3c689c308b615625e9c8a509320b2a5e8c16315290d860a9836097672ecc7ad8b1897670e5c1cc8ad2945322dc443889f14512e962c18c848a27144ca014547974a1d22046c08d011202f40648546951f2a3c35843c78eda034c1e38a90974b08d432a4b9da8d6363a5ccc59721dd2b1e3f3904704fe4182562cac9158e01a4562496b96a21da45cc870d17363dec4b583e120c52e6e30785cb278e03625ccc7990f3618342e593c7134d2dae73a8e4b0aea396a15dcb6b15da0e5c15d4b6b973a2e945d188c117352c865908b6b146a57fc6234b6babfe312259fc8ab11ba0162194c04f06512a3e3b48707019a1e6c5478ee8945328a459f8bf117a647045f742bb96c62d645ad817916b90a5e303873d0f2a523c15d923900320a5a5b3c7bb220528a65ed8be317a228a45ee4b238c822c8a5a9cb9d174622b45cd4b5187865baa595c64b0e0e35b482743538ea60cc41a94b279ce638e473e88c11c912c8e37384a90e2d119e25484669643365c80a8d949277079449d4b1f9c7e25247174aed8ea23eaa547c7070c9611bc2738d6d27f1291e6f78dc71bce23046e04a37a142391a233c97308ce587229ec6410a7a118251ad1032a9a5872519c4f50aea55aa192c4a90bba0c920bec17d07d902b60db80ad2bed28be09f826d1e252896b77871483f316c40fc450d8a1a428a502cfbb0a9527fe25186a6869713a41a549fb8c7619e24acce2d0af2160c72840ad80a202b20bbc9590bd205da1d4c3a9259e50b213ec0d704f9074e0e9899693d75784056c1b7015a0304a0849c781ae53421d4ce771dc20ea46f549a38186031438c478d93464b0a1c3c7590f1a0e1c48849a393d60ecc6c68e048e8b4b346cf83ab075a362a20ac7450e8e20c420a847a8117354c045802c93271d54a4d498f8dce3e8a119c2cb0daa08ca023c04727352616211842718f125fe8d7931706924ad22b8c571028e159a4b2c2e523c9258e931915092ab00a422443d383aa0f4a495c631002124264b192af1f26497247dc8fb16ce19045b248fb96d62d745a98b5116b637447ee877691cf015422448db888618c205bc0b720951ea6a0f942107d1040608083e702e21ea44b2480f930a43ea05bc0b725951ee60198031214d1cc682d909d0d72423a33fd055210a1ae48404415882a1762331c4eb2c7118fe37488da8c634c8c33190708bff4cd499586b925c917ce96e840f2a651726afc87248b230ba438a453d874e446482244ff884e583450b4415a5d6105200eca25003a4842249c3ef07d64d8c1738dbc88bb124c26a44419e4e3a8478044338eda04e2093c125024d10ae3a8874d2ced106e0088d1487f701841fd853d0f71104e142907e87731ba437b8df281374f8c04d406780ce0ee465b83951b0910166c58d911b2623046c443b987360e0e1c98cb4866b) (ReplayFast.packedGroup 6 0x8fc31986610746044420b84230b4a2afa1fdc2af02ee503c47c88b70e9a12b404d83fb0a3a1e445ba90fd03d61b3c7df8d248f23301ca078901116223fc43a88f910f222dc3c88b7d04b205cc5b94791980e503c47c88b721fa07ac367817313ad147647182ae87f7503c48088b111fe21d447c8879116e30544718c1d04b2304c60381738b5a05ca12ccb0104b10abe0bb940f11f212b404d82af074229fc1d0940f11f222dc1ca823f0cc230f42148c3a855f503c47c88b70e9a1474157879116ea0fec5bb4791a81e23e41cb88b7229e335c2148d94855f1474157940f11f22b4411e8bc713b9194e69084291a651476157940f11f222dc3a68c15182e2d3c3c88bc707f50abea0788f9116e3d9428e83a107460aba28ed40f11f2194c60a8c17156e14744608bf08ca722dc329451da81e23e444388b7182a305c6df8791020a3062256c09b27e6026c7ca41779b3a05dc79e41e987420e5c6744177813605dc3a68f3b281e0e84ab681eb11fe1ef435686cf209905de9e5809b02ee3ceca0788f910f207a460342598b0e189421196710bc2179426284ad091507a69f181252b5607f40488045036604240b585ad1efa018a0cfc23f184905de0cf809b02ee5934a078f1511f229fc1d08b7516fa23045bb4177833e026c0bb963103d2592cb3188c12c6d07a66518c7f1182322a0bbc09b033e07a43ba874d281e23e40bb851d074208f49c889dd0c7222b468e8d170d36349417f95dd104a1b9412c904f15123462456c3a10e9a503c47c823d13ba23fc3de88b707f61a6c69b86ad85fe1c9228ec09b281e23e445b874d28e24f2c1fdc8ad08523d2c33041779f2a1ab40ca940f120222c447b884d11fe1ef443a88f9110e1d3433683d5132a327c6428c3312fa31f44bc8177043632941fd869b18e10fee4be88b10842189424584910a3a17ac03783fb04be3112356c6ad27b1067e0cf809b11c65934568d40f11f23d9478a8a7f07422ddc5ba8d972add29fe45b8b59169e2d6c10fc429043d19ce39a8672833f067c56885a9248629fc1d0959494ff16a49218a7e95a3067c04d963117ea2c8c568914f2c9610a4b314b23986a31fc645875308520d5a568c8bb11fe2b3e3bc83a113952b3621484231e05277645b83a113ba198253fd48715a5067e0cf88e3a10e301a0cfc09b281e23e445b819f11c63e541d0914f178e27764ee96151a2d2776b2f8bcc91c7067c9f9940f11f22f1c471498588521982471c8b711c61e4463485851445238e60b8c6b047e26143304791885229fc330823f1825067e356820b033d1ab6a0788f9116e3e0c1d08653a29e0e94628842915b9067ea0788f9110e22dc9ec86ad18a216c415783a317c6067c6df926118310abe38988e30cc1067ea0788f9113e0e8c5f18af9085213dc157819f0b82176c32946ada81e23e45918c51144627720f4cd9d013607a4b188bf52a9636e21a7c97b0f22111a0f4c34f01361dd465c86ad281e23fc46388f9108a07a455c83a1047e0e8ca28910b159907a645b8c8718423034b1681e90dde2b3c3678ad09973026c3ba8f830d5b4f8c09295ab03fa06cc022810902d616b43564c879486554a574c15b0a652b964f48c06869f32e4ae9809b15d20d3c5728c871b8b3d2c6e285831f6e0e845ad4c878cc24b9c7b48f6f281e23e41d086330a36321a6e2cf4b047a08fc7a84ae99b3a1dd404d8ae90d51354e3ba86ac95d31b3c6158d5307422ba4a574b4d969a0e8c6b743e984f60bc41f44dc185ea0fb26ded22723c5367e04d87750d5132e63ba809b174b3ed43564ae59f360e844cacba5193d24a69f18abc86d31a2c1b446038c06187c3428efa81371b7c04d4791824632e204dc09b1e6d11061cd8ae0867f035ca06409b88821a5c04d430586f6543204dc44101363a6c629409b8dbe1e4404d8c5308822f1c3688305077a0cfc5908928867f07f41bd85a1126601f419183ee860b03cc1c5833f05ee2c8418247918d42110219fc37b1dbe502419f410586f6082c0824441813611040798ae488831b7c4ca857315ca1b5c92186d1013605cc3ba84411dfe3d040fe879095cb1b7c4ca8ae51b62367a0b9c37b024a07f4ad5804502e515fe2bf857d0b0e3c422bfc57f1e55367e5918995813626540798c5299eb3714a5549958dbe2652636ce8903d5265636b86d1132a0bdc182ceb91e7a0c14623cc4703d5287e1028a1e808f082c09e8c6d0b3a011c0b84995932a314a1e6c337079924f628085970ee604f4b05492981e624f43bb88ff0f7a24a475c4995932a543263ac3c1152131b6105859d16cf04f40b6457f8afe3e32590c959072e320a499c1fd06f624ca4dac71f04591db61e0876d136926561bd809a9297513cad8409b81361b7c615492992520e541d08ebf202a3122494c1eb202a3bc204dc6df013636720cdcd551a4a34dc4a581ea8137066c494899501362c8436f8e9b074241742be858727c631b2590c6d101361b5c49486df0ea61ddc48088b111fe1ef41d08eb9072a31246218b2116ce1894ad886e50bb6461c627409b8336026c4cac6df132928d61ca8958932b24a4368899518ea0e541d0905d187a160c51a4c758dae3ae24cac99503361b440338929074208146cb87530eee23e4443889f295e50a4632894b18830e54620499592520e844ca86d70da2)))) (q (q (ReplayFast.packedGroup 6 0x25f405b410f8d96142432394e119f50346022809b04821b3c06884ad021e0c941d0839520ba312452c81ae864b32fc0f5863d185636546688d9d2ada303c60c8c1b06620c92087d3e3021e0ec61d0839520ba30ec4608c3c821f07ac49a8c2b2cb63672068c1730136090402286cf239603448c485db1e76043c12c8d9c869f140c9f2834f056d096611f83a1072a417462481af9baa30fa087c1eb1b3a32fc08740d182e6026c12080450d9e12b4068897d1b3903468e58dd103d6367406885db021f3654668956d10e624d49f2801081a336748e58dd1016f07ac6158ef10ef255b447f88f7181e231c426853c808b05cc12090bf008a0f0453a8b83053a2242022c09b02e6090485f820507621dd436d86cf016e187c4988ba5008a0f141e18769223a462457694ab01b2201c06885db013a3ed42b9815f143a421c490877713d63f7c47c810f151a096205bd0bf128220e2022d0bf0db60ec430f8931078a0f0ca558045174a1da488e9189035e034418a8fb5143a421c00884431fbe234c83b8e13206e02dc13f8283207909666e78c1f0eee23e444f83951eb109060b9824104b2069c4a68a9a84b305cc1208a751366096420e823f0dca0e54aa583a3045a2c44383871d20ce266a20ec09b02e626cc1208a75083a1b941e086ed14ca1eec3be8f432a264e0c2b9801107e20dec54d813d137e0dcc88046ed939a2a6a20ec25902e6090453a86e517060f044d98c07053a1adc20e823f072a552c1d18b11126e2d4453f441d93a21d441f8425982e6090404d831904b1098e38e8e7c84b326e454d4241936e09046778c0713b2090411f8753124d090663c8173136609644ec8aad03d618f404d87530ef255ec9c888f911fe23dc4568417045a090411c88b7113e0fec3de884d14421c743929671083a1bb4375830904fe004455583a706a203fc39c833104c64e2c7988cda955705cc4d98aaa955b1b546034aab8eea026c3bc88ff0f7a08b438e89dd8dca22e68f0879a915b22b41fd460991723492215c957085501662c1805884b326dc60389d904b208fc30489278ef223e445b90fb0daa266a304c75319dd09660b989b313b21824372809b124e07ac12c9133197e27463bc88ff13a208b212cc2590ea631e212cc77911f222dc5108fef04b200448c583f0924f1dd40b989b30c12026c4ee460982e6301c30f8cbf136608b449387750c120f0c04d901d03f21ac212cc63d2382096465d833119a92a2604d86a88c13580c1c6860894ff3c1c06c49dd8e0e1aa24ecc09b137b0c644de46098f3e181c30489572a0526de0d38aac93671b6c60341a78746069a4bec23f2a963afa486cc1d1832243460d4935983a30544608c1692631e7c3038609062a540a3c8cc0d181e308460c8c17066218ec12c442b840e0fb212cc5791f3105ce0b9809b04b226cc49a879108562f2ca00823f072a31b473b8dd527c63972215c93504b205cc498842a92f33f1c4608f72926b25f43c849319c7a0e5473b88c11c991e4612c817307460e5458c442b84b205cc04d8bca84b305cc04d940f11f222dc2158979126226cc3c8893504b226dca0788ff0f7a23e445b88e32b622ea41ca823f0cc218cc20b81110a6644dc2b98d791cc9096649a940f11f222dc5d5825911c6276249ad40f11f222dc1ca8ba324ee39c23c8d4cd281e23fc3de83950f210966b4b940f120222c447f887511f221e445b8259072a2eac713823f2c9e1982498c97d0855238ea0788f90e9a087c1ca8b5323d6391a2f1c3951c6110aea078901116223fc3de88f9116e05cc1ea809b11c610ac2f1831907460e54532822d126a2abc11f86610c66105c0888931043615f45cc8b088857238c0b9842b281e240445888ff10ea23e443c88b707460e545328aaf160a096411f8b032a961a6c588442b885605ca4dbc9b713b30e5411f89d5a1f638da4dbd40f11fe1ef45ec95b117ad265620b842302221694599421f916e087a471c173013636c42f1c3190bc619ce1ca83a31609178ea07851d91f222dc1d1839514ae2abc26484290ce510ae04d8319872a0e8c5874173863205cc04d8d6f1a5214742f18d65118234ec0ca89d513b20f549f1842b1a961de42be88ff12021ef445886db043636022f1c51d0632026c6948d6f13d234ec2148d970bc5147618c8af1073233a218cc31902e6503c47f87bd0a3a25e44ca89b303d6238c4db940f11f222dc53e841711fe1ef4b3895b12b5e3442471d40f11fe1ef447189b7ab6234924d9c6d502e526560b9851d12fb25e404d87a18eea1e824bcc6db02e51476a0788ff0f7a1b5436d851d03d5238ead888b99ac2230469b48ad9182299228ed5b104590fee56e839919a90c660b9851d0136503c47f87bd07f60c646b58825ab6224b218cc31906091e865e386b08f2356c473d451d8a3a503c47b9387013633146ad879107f64f8c66f87a11a811e4604d851d1ab605cc4db89b3281e240445888ff0f7a0f547cd83fb032a1b6c10d8d6a8a3b05cc04d86db1ad62aec49643fb813626f20b9c1731e790abe1d08395189d05de2149685117105ce2568177055e0fec1d08c65180e14741d0940f120222c447f887511f221e445b879116c209640b98b568f23301c1d0940f11f222dc1ca823f0cc2108c0b98c388a3b421c1d08ac115560e84a0788f9116e) (ReplayFast.packedGroup 6 0x2921abca350c250c960fe8062852b0c940bbc6d900d3018c32b8045077601a416495aa80d30f3432b8045046e12cc034847302ee0a541ca84f1098e195c202875327220d5c31e84291c8d0a562b987750cae3eb44cf86132a961d4c7b4939123921b3431e84b7165607aa0bbc657008a08dc1dd938f095a0e540bb86d51c6d05de03483cd0efa23e40228237095a22dc9738395120222c447f87bd110e11cc0bb841d1c8a36247214069808a08dc25d85730a2601a41eb806327224f8c14a43d78e5e1de447c863319e25bb2034c513097611cc1ca84c709e2011411b80690c7a238c1eb4069a07601a2289c045046e272c9c8863d03d6131e32b84bf8daa0eea25dc045046e0f343be88f9116e198425d841700c6195c30044bb808a08dc32b83bb0efa23e4256908b0e5e0e5445b90fb0daa28da259c02b23d112b602282370cae0eec3be88f9116e43ec496447380c6195c1e687a0883b195c1ca8b2687f7287c67a941087af25e47a943cd8db6195c1ddc24f00890ec66f58dc90b0e15f46dd94591bad0e6666e858319ad0e463708c0686eb0e6466d4063980e1b8403143258cae0c921a9d40f11f222dc1d081eb0c7a43ec77c874d0dd21afa1a7caf9074655d457c43259f6a275a031c65700c501a69c8908b0ea63722031c06900c619ca034c3fb00c7018c1d1806304be08dc1cc8069272218f419281ea80d31d4c65a406386a6097c11b8cef0ea6018c9c8863d1335018e12f823706a601a41ba834f19de1d4c1d0877911f218ccb768111082e108c89b80631f421b54562434f84be08dc1c88753069e1de49c888f90c7a18cc4ca96ec872308dc57f913315ee1d441c883bb15f90e4636a8ab886eb331c3a9851d0ef10d4e56a875304be08dc556906a80d31d3412f8237069e503c9c888f90c7a22dc42281eb15fa1984a28821f082e108c0888b37166644dc7d085a516822cf40348b44869f097c192c6d5049d0c5621d8532862309846b342bb8bde4efa150cb1b1d450a5e214852084bf01144d742418b7215ba11acae31e622b7a119cd2f1e623532082cb430746356a023c105008e447a101c657159906be82e8cd08337193c1e641878e8612fa0b9c0bd1e0d05668898f04821f165c23940d18e062242041c1c5010502763ab83d6808b05cc12080f302e6090404e80d1008a043c18b83ff030e1c340ac410f81a205cc0228793013a090480e81870e1a250c1768201013e06e40ad817c808b090404e80d1021e01141ff8193858e05e20c4c76b2c8d011604d817304820274068810f078a01140d7950c808b026c0b98241013a4074068810f0312250c0c386cd223a064c022950c83271d4c65f83950809011606883e1013605cc120809d030e0f0c80e810f0312250c3b491870daa447436681930bb61de402288f917be28a20c9c51304e9011604d8173008a090404e901d01a2043c0c48943030e1b3488e877911f2227c44386d507c205e40518091230e13ac25d85db0ed2135c1ba86390c9a047c04381b302ea064c0cd823503d6097c1018cc1095232ea101c09b0ef223e444f823511ee21341f0823302ce080a11ac39512b208d2101c855116e026c0b983a703d6080c19883510722097c35c85c504fe43ec639929c84bf227c43c85c3098e346a119c09b02e61de447b884d11f2227c42a83a7048206541ea8a73102a05ac2b9823503d608cc10185c504be0d4c18481bf287108d61ca95211eaa28da119c3a703d6080c198835107221ae441b420399b6335c66f854919a9066e5938f5d072a066a0d7c3e12b5604949f380a32d8e41b4aeb80290b5a111c29841898402027c0bcc1b50372040cb63410f82e6034404e8045013609043ba810f062e0ffc35491870c1a05668298942821f05cc12080d10786027480e81870ed2461c30689431f16027c469823281a30274022809b02e609043ba946505ee0c5c188817901a21b9408781af04061da47bd818902b21d4c2028a47046a18441ca8cbe846b27b44f389f10a92278a101c17902e61dd404d8241008a0274a32831101a2043c37282f7141a06243a58158835f06bc7bd870d0c1e26244819068835f1c5450684e909de1cfc2e8410fa8ca0c4485f810e83130b1cad541798daa02720acc5c5164e0e543048d6a813b011404d809d0dc502de92181592d1902760b9809d008a1c1c6cf409d808a026c371877502e6026c1208045013a02dc0bc8189151e1aa20c4c77502e6026c1208045013a02dc0c483c30d52192c595904f1526244a0c4c173019a061e3ba8045151105e64b783c3021f2ebc35840b7a8ca1e6c384879f1d6a56dc30b829729550276022809b0dc6026c0b98241008a02dc0688f3b239606541ea81fd013a1e541a7810f07420aec641823f072a422c58f8c3d18761cbc0bc410f997e1de447f89010f7a22c43048935072e262c4c389590436337204ec96f078603343cc8189122a1cfc3a0873d0ba21b242598235134e0a8404e81231e0903463ba81730136011445c40b7a17e17f43cf83c30bf62672022c173048203cc36d804502e6090406886e50dfe1c0425680b71ba230ac6ce877912fa23fc0f58ef1118e214a05bc6ff021e1c041c68703133203049f188910762257c6ce89e5016d043e37f8701071a1c0c0c3820311220c5410087930f2e0fbc0878dd11b3a)) (q (ReplayFast.packedGroup 6 0x26664cc8d24935b43ec5ca499d845a26746b589a18dbe3ae24cec999133a35844d093e31a8e195c022824f0daa08dc6ea81ea934326849f18d469343266469289a1082e108cad7923093431d444cf86d52b85267eabd81ea933b36c4b4449998dc23ae24cac26125690bce179836e931737ec6fa86e71bf126264b78c008abf081c387410b8abe042a4c3c30305fe2dc24bec30716a908f65bc823d183125e680c91d3050647524b7c6ef0dd22ffa4aac4870a7601cc4aa87c492d7089c19d495980b61224071942712b1257e073950a92b300dc8a146938d2626b24aac8650fde11940068134879b42b41e6494d8ec254cca92879a84a3253474141dd8cbe223412840d183ba03424a6c3951ae9250634f801092774b549868283212924d633584429263193448446ed8dda3e42435c53710d5249e2f292171abd21ae24183d110d622642c64085810a54c230ac5b90c29080610080d8921b280448689fd2b32309a486cbfb13fa329a47dd4cf03d523be1be876c91c708dc02248ad9a0e0e5470d48918d2a0042439c5af149a26ba431c5fb1dc62ef417f8c5c90ab44345cb485381de11fa2d4cfe31fce09fc7f2424b8b5218ba124c24b049200b2422d687170d20de384930684cf084c13f8a1b05a2099a40ac213143609fc134480788de4afc67b823b18b91f9e2b685690a1233aa3edc2e3125d1ece36c86db0cae093c0228f36815b45ac29685330a0e02b23d6c39b047e2f023d0c06900cd1e56127819a8f271574477479189ea49123bfc9f308ed158e2b1855d274d1d0654f93b0881f1a1420745658aca042239ec5b52ba91cee98987099be2469c29b919e8c9b1934384873b04fe2b1c29d90048e7740e429d90028e131f9c142828313bd1c060ea81d715391b2606986c88dff02cc786464d8c9a14ec8ba8fb320111bb658e8de28dc7128c31784eb2c211b2e39d82e70d93030419346bf858a0c82339ca99171518e631c8b5d176e0c0c5f446398c7243ac764465b81ae53da101c0111e66080c77b42eb85d628e41654015802a255228ec51d1779193e17393d48c9b2b1c9364639860e43b230fc91512ba4f52309c7670f09182696e840f0f3114962928aef0945180627795188bf717ec17d93ea8bf72d8c1818bf88bdb16ac9fa45cd944a54ca2cecf4923a23d24813911a89435accb5393d482d312840b4446b94d211ac09040478b3a490c02345c58dba026a2e1d41d10f60bcc9ea45b78bca189492392808ae31bbc7eb40479b62011a2b7d38d2bad154e11f823d1825152611f84fe8a7b237449d862a8a430c1c17d8c248a3b2ed42138bb08a2714044e28180833f144c0cf8b688a2708f41218b848a1b3434ac7823d183513c63b38db706dd134e5c18617150913461df8db4898f109c68b44bb907e339c1d18b16872f12ec613839719cd12ee1d08c4c814b07f405244b789ea1d6c43144ad848613fa24bca7d03d511ce09e8a750782502476f83732dee2982237c6572175117691a81ea883b1b84162825e880b1cbc94143b18a1600b21ccd4590f650d4e2d6812514990cd60258448852b28446f641778dc205da0bec17d04b3160ca4b949d073105f68ca918d073105de0348f36819f1eb41f5406980c601a406791d900c607f4067806313d201a436980690db201a40be83b102ee311c79e835313421ba43bf417780c601a4067812513de05da0bec06303fa018c067806902fa0fb436c8eb502ed05f603180cf00d20f140bbc1252b5606cc26995d70a61033e03486e100c607f4067410181ca41c2067c06302ee04041f7825912de0f1414a80690da60cd40dc81b5028a047c0ad815f2822033c590840502fa0f7e306870d230d0cd603486d90da6018c0bb825912de0f141e186570142134c26889a707be0cd420e81b287bf05dc12c806300d202844d384d109a61b64369810107de25bc14a83df035a2c8422e860d080a25ac2e8445d852a05dc12c80690db2018c050810107de029426989a707be04240d684d108de05ac03f81752d8e009c3ed8b210eea195c354849b0e1a4fe431c877d11f222dc22e446f87be15cc3be88f9116e1dd42db81750cae1aa424b87690e1a592430688d3155218e422ec65b1b3a08f411f890c87bf1dd40318657036628740ad83258d621aa423784a2820305dc12c806300d217b49e383c5014206e408194110db256dc36981010ed6182c28491cb0ae21a142c8410180c601a4052817704b217b49e383c5014206e40819411022203c436c95b70da60f7c17b896f07860a540808325080a1df43b4864d11fe3ae43de871f0dca461c5cd85cd08ba2aa220ec7750ed61844366812d0ae21d0c3a3841d0286154c4ff441d9492275a19ac6cb0d9a292c7ef850c84b305dc14a806300d20fb419a80a10da61b641918b5105d21c242028bdf04b2184a202c40507420f5c9c781ea880b37443ba88fb04b21e421ebc23d1b390cd603180690eea05dc1f58657052a0fb417b81b9036a044408f86d91d6a504419a83250efa23fc3de8eb913ba1c7a1d8d40f0efa1de43a983b0879b12cc4e0432597be46c4309417780d21b8419283cd02ee311c75c83d7074e54ac79e43d7852a0f340bb8eb9188e1dd41eb840511f2503c5678cb2880b195c45b8dc521f50f5e31e877d21161dfc374955a879b1b4c03440a58246) (q (ReplayFast.packedGroup 6 0x15f419546af8d5e04944d746af9e6e1c0c36f86ae8e071c0c7428705872a0e6c70247038ae615f43a880d107363b6cabe85328d5f3fcc2be90008d4f25e480f827f20351a46342881b2a6519c617f830718c1193e174864e8bfb502c83845f5952a17b631886c4800f04b400345d58af616da2d8d0fb03d515be40f80e11fd500560138021086200522a5c3a316e106ae0d981b9114a06ac39e85a3021115260e0895e85d727dc175451f8842430a246c6a5128111864cc8d7e821707840854413806a104a219c49f17a505ce060817286670ccc710441586fa4a821f4c39b17750f9e1ca80d0877f03441b5c39503e903460d780d10db6358210cc0d11ac21a94a50887f01a2358434c8d5d16fa342c34f8d5b1a7e086436c8d1c81a306bc068892c85770e9c23041318cda1aaa068d4a113620aec0688d6306fa1db46b28d8d1362528415d80d11ac60df43b68d650dd24fd42b981311ab618f444583e91a3a235c68585ed22765ab4a728d3e81a304c46ad82bb035e52843ba86e101a10aee0d782bb0dbe356a15dccc3294201a46b183e71a7e0dac15d8c891ac90aee1f48d1d0c7a1ba446b82bb1a16353434e83bf2a5235721b5cd3f06d634741f4c6e1035d0daeb56863d29424704b5d88b50ae6229cb65836b16f90f9ea50806910fe358a1c5c39303e9086631d8a2b116a229c4f182192d5a21746614255ab6207aa068cd6301a209546b2874d071509560798a64846756b41f681d70e1d034668e8d6313621b3c0f583e7078229d46b886e51aba095420b84230852342c068825f046e203c254823287cf1b3c0f5863d1ac63594471903a87170e2c1f381ea871735841c586e50dd229d46b243e78daa06ba12ac2551ac50efe20b84232c6a473a1c5c7bb0ef10daeb0e8d5c8697023c6b68600860b32c460542f585fe0c0c5e141f99802262460441f583ea0efc73a41f599ba02d41f38e6c816b0d2c66e80b502d21a9473a869b0d4239bc5d190571cd905a620a8cdd03ea29940b480b506f61944092817783fa15bc0d941699ce6337405a8a132d5a05dc1bd81f9022e2c343b681fd1cee0bd437786e91cde39c40b4864b0ee21b9405a81fd053a3944509876d1cee503c47b888f025606e44a7844f0da61a4402294ef06d50bd63a69389074e2f141c5429d8b422d9a0fcc37b228905de1bd8e7302ee284c738876d129639da0bbc11119ba1b4473683050e6504c636f81ae821b45143c19158816b4d2436f8e6d19ba043405a8e7506962994098811103ea07f4903932082630e6c70480f31cee503c47c83050c6502d608681f9026202d41c0939e826339b40bb8767053904365d18cdd08660bd473b83e91cea387c7368e33084608fcb7688dd02620434739443387d2105673a8cdd0ece1052098c7252b620bfc0988e7085eb0fa473a876105e910561cd829d1c110fa6736834b07d233745098a9b03e90fa67368e1f1c66108c66e8e77281e23e445b83050cc10f9e1d086df18850efe0fc888505390d2e66e806903e905de66e8ba302ee39d4086c10d0d3239ba182c23f17450bd60fc829d816a46d20fcccdd03eb0e6c704410d9b221d74130969b047e552c73a81f5109e230c1a889fb074e588c08641f5847e4a22086c3a7075206bc1c085f4816b21fc72885730b6a16bc70f96ad03ea0434737888b0eb6116c4638ba303f239b434f8e73016a1b4473841f9884e1232086c5732d5a13d428f8111021907d666e8e1f2d5a0a745d1410d97460e0443f81f503f239442da85af1c3e5ab466e829d1cde04346c889151329043643f8e5103ea16d470f8ba30b5e5ab466e829d1cde116c3ad8573021a176c5168421084e38cc36e8e6c821b07e41e08e77077a0efc3b3887f1ca207d42da8e1f17460e042d796ad19ba0a7408681fd060a06e4163872d2b7904367288e1f1cde116c58681172282451cb358a870bde043420a8e5e83f321fc72881f50b6a387c5d183810b5e5ab466e829d1cde116c0fc8fcb161a045c8a085f3081e4b748668e76853b1a542a48e6c83f32e8c0fa8cdd1b2216bcb56887f070239bc13092b50c3e257451c827b1cee0f9c06b890b03fa433408b8b0c83eb0e045d193f52d96364473781d584c24ad40e8ca3907d104e62fe81391ef644745e490f10ce23d9a09ccf6702722bd421985fd053a43c40ff834b0ce104e60e881f5027207d40e890f10e0619c209cc1d513d61b3c2fe81390e7e17444b383c901ae1b640ff8a0483eb074436790f10bfa1e743cf873f0e061c142e8896703ea152c01486d9097107460e885fd03f22a7435441f983a243c42fe85b105ea18bc0fc89ec8b6317f4a9981d10c5e16c435341d193d617f435785d50ba2074439f8ddc8d5f1b5c87885fd0e1654cc09c879f0e7e07544b386d1041227c406c86af128d27c60ff80d70a9600a436e84b88e171b5c274906f0dbe17f4b77870b13d6019cab349ed8b661a9a4f5c20b1ecd279e374892693cb238c87d49e3942e4ff458049df849e097a4eed62d251a29124ecd1a903d52746b5f9366939b19d499149cba1be48040ce9144937f556c5fe8ca9047635ba4d0c7131e96079c403436d86da586a4cecccb04c22e124ccc9a1133a34dc4df8d470af235ac90788f9110e53944cc49bf9ad626fc6b08ff700d2011e1bd8046937f267469b8d6b1182) (ReplayFast.packedGroup 6 0x1d94285856c892f37f477743019dca3cbc76042bb94061aa2106d02d024f108c26340bb8b5e1c0a00ec01d01763cda003c761000e17ca00ec787003a049c38083c527aa1cac1f641278f0e0074396838107de1c0c05d8787003a049c106862d0af1049e3b082bb0176195c1278703024e187c1c08163071a282454a966516bd0aee3c386990039049e43f84d281771e1c36d801d803a0e6ca53801d824e02ec24b8635127a0024a618761003a0aecb308301095a325a24bc6c10177049c00480bb1aaa3d8c7698bab047e21fc27f8f7e817702ec5dc812717ba530c3b08009003a59845f6448d88864c6a05dc009024e195c24094c30576390411f84ff060202ec76186e125f6168c75484432cfa3b32180d4c30ec2002400e966110fe3dda15dd4c30ec200246968cf3003a598406841278cae530c3b0800909020aec1808919091a049c932448d85760e6c18086e10012530c3b089190602164c7618ecd0af60aec5dc823f0b5e195c2408ea908464d743a0929486030aeca6187611232316215dc2bb29861d8448c956329861d8448c8cf316f60c1c1cf872515c6237457586d5116e105c24b42bb8b5e12346aa400980120aec180448d8e06518215dd4c300120aec24680110d4a5b0a2bcd22f134e2a72246c6a1091a3c7215dc30105761b6c6378d0885770c0411a86a105750d3e1568d8a8577004415d86db069d0aee07981fd00d22fbc6ed91031a9e23dc42683a119321a6c8188fa9057639821bac6db049d0c066aa83951ccd08d6a3a946e8013530c18080090af208d41ba839b1c0d15e611a86df072a283c7308a9b00d10026a6180091cd20dd61ca82348603530c11a82ad8742310211ac0091a12355c5bd823519e60c0406892a705590c0667983012ac6160c2be8d2d0b2634f211acd570af214544d58a9b00d2353c21c8e9b06ea08d22bcc9ab1aae34b42bc8a9b198115e604383d5134a440c47f89010f7a22c43c88d3d0af224e40688375043524e65e3837515c51e463b580591272034202cc901116223fc3de80588013251c00494a7122633ca156c39f15c500261cd894712260ab44a38bb91d6e16d435193a10d3a3b3c1bf8ed1047e368c196875d0f2200224a3cd09072a3872156c2ad0022342436f8c6e855b16ac381946f0b561c0ca3a42a9a1a60aa4156926892833ef45f982611bc924f67208d2c922716d4381490b9b7a12e246bc88d29c9231e1ee830a88e716cc38143a599da0ac61c98cd485570e541cd8e00854f01a43d086d51e6d07a60f48d23054e01141518657049d0a9e1d086d90da6266415381ea83d307a46918db3074a01a41d082ab1e861df42b980f306f611cc57042ab8eea01a41d082ab08c229d437288f911fe22dc12b87bd2c021c7c4638a8b0562552c5c042b180d229d437283a10eea0aac23088ff0f7a0ac438f48c783d659142d842ab80d20e8453a86e51f7207ac31e88550efa422c47c8257055521567dc857300ce20d61bd84728edf19d440a4715877a2cc21e6c0c727c60f3231fc7590c7d19269ef847888d30f7455843f987f2136423444258dc204cc36f84248b27165c370876b0266031c28086df1476290429543cd965a06060318b2482830eb44ba4133906a1b549f1859328b204cc12f81410e0612ea0a0d3e3135d04ce21c85011a6a4e143b293e3018e10e425d87a11379031e5348133092a1b840638a9f004a0602063c0c722d247c409e85970c91031e0998337018e060405e80c9008e526480e40c782820cdc19c80c711ae00b2063c6df0db61b8401290b90192031c05e86d50ee6140409e893d0ede407463a832682830504370805500ae01441e685950372231a1e6c5011475050619b81810dbe0f3442a86db082a1b5435885932172032c06480c70a02594c41a8141092a282a0a0c5930a02186c53a8715028244021e6d0ff0dbe1b6c10583390ee614041e6808c91d30dec4d748e38e0626ba46bc40314d1231e12f84ba8bc7178c68d48bb85024a2a0b4c39502d111ae9d3846a88db015c02484a2876311b440083b10ad9223e0f983ec90bb14cc0258a54909308fc4744847a12e4b5c141930e9037188c94b475f8ebe206a407c49510350ff613d80d707f91d7e34e83b68eb71d6c3af8b928f770e545cf470387021c0a39ac4a70e6a0a5a3cfc6e108851dc611f823b18f91abeb3f8ce08cf326746b945698a1241221a1c66922fa093a0eec23f08520d0c423884911760772264c50914f6244c2b44309872a395211ec309047a3502184c23f0d5d0b86196875d109a229caa483550cf613cc0958c8080130984196875d0c7608fc26488b5117e2134453882706a20d5433c93fb050e072c17086f10612002239ec3b319a5005600a89808e674d9492b937284fb11ec23e802b04f91c2e1d18ada8e0722143c245898f9e16221d5c3ab1b3105de03381771b620d5e033817713d226ba124d6a91d9505de0bb832b02ee15e452d4177a92a019e1ab80670afa0efa033c1770f4215cc03380d11f0a29dc1d083a3191a2ce412493e080cf161c45680671d361c0a033c587115a05dc3d080670ae63e3c6e78d410ef20e841d188f9191e2cec44f93e1024a4f940fe91d909e63de40d995a91e891abe11d8c8e8493141c28282490b8905de2b986af06f61c2c381817727c11c2e092870394ca))))) (q (q (q (ReplayFast.packedGroup 6 0x127439386aa80271c045a880132a662a1454e870d07fe081c066401396a21d843818013004209d407a879b0d2a0f8434e868b02c6224454f863081eb2d44009802104ea008c3b08a090b8e019c58387010e1a1e5c119883d0596301a010c68714e9004e381801306fa0f040a6836e80271c0407a93d50abe1d8438180230026008493c890306761a7434a82b50d0a058c49540f596a21c043b083ff07c2081c06686010d021a5434e80110e0603660b18c8911b5033606c901d134d019e03382070ed21c1c3cd83e1221e03343258b510696273a003c703000e155423c8a85244d029e86982a9054a435a033c6d10d9e131a02cc0590dba019a050c6d11521019e033805982e601a402c86e11e75016609c80a703e60f140b980691506373c44782f7014201641dd9031040656ac639877b11f223fc44f87bd0daa131c3b48f7b0f36176c372871f1c9d029e0b980691e7604e40fe80a702721dd482983ed2062255c8f080b7ab661e72053c13903fa02840b980690272016482980b701ea024405386db0daa0b6c36681890e521b943bc88f911fe21e43de8205072a098a16dcdcf02ee1dec47c8879113e08141ca81f505b639ea102cd4f03d63c9468f42038586011207ac13900b205e205bc13912ae250c04f80f502720fbc0ad81b8814304e402c90bf040a028405b88390c0e255c46783ec816f0814b6f40a1827242fc02c83bb040602dc1e194ab1072028478740b78eea04e41dd8203016e081485f948f063a22e2101c205217e0f14447831d1d6902de10282e9217e20e4303879701b2028405b417381e604e609c86d306c2080a09cc20313660f7c0b9813900b20f1c26985a110690f7e7da813882e70f7c0b98a8302ee3dec0eb87690f361b948b183ed0efa0bdc47f87bd136905ce3b4879b180e0bb40b9870e85db107480e41738ed21e6c3868f7b16a2016405e817305da185a1efc3c104050ba61748dc085db2a0c21586108273080c6a987751ae21ac202cc1390dc20bb402c809b06c3097c8568a9a85db026c03480591379080e03489bc8273301c02cc0590c1e183404d81fd01e601a409c8f3b20a6255a09cc059013603cc03481fd0c1a0fb41f7890312863ceca6b809f02b603d202cc0590da6026c25f805980b2171404d8a8500d204e439f874b0ed61da40bb877711f2095c2e886db094a0e542c3413980b2171454287990dca01a404d83951b261d4c3bc88ff0f7a1c7436d8e7c80b317143708a8500d2026c66f8cc506621d4c0f589b9027203442e28775137a0f7c69885830eee01646a0876b239614243d2864709d253842d0836105d9016647c88871a62160c68f8787276e13d4af488eb040619046b3869b0ed201644cc43df83d61714542806901361b6c83d8593133212940bb893f1ace1da41ef890a8b8b026c54280691e75161e73e8e7912e639ea2bfc35716e111ae36a845c86e72e744ad43098612350a1abd0e9196d05f60e082d30a92202c354409b8dba019e334809a808f05f43bc8751008e1df40bb80670e9e350c5458e8482fb019c3be804702ee1de43a8817d15161c120bec0470ef21d3c3a8830880cf011ca0787790ea2352c1d08c950efa1b540bb4047808e019c89980c7281e4f8c5d94067808e031c0d7817d00ce011c063877d281e161c1ab8b2912310d5e0be8047018e1a5c363417d80ce011c06385010efa1de43a7874b281e2a8c6568fc303d2161c7e88f390b8a11ac687406780ce1df42b9883480cf011c0638928808f1df4033804702f90c962c1919280cf0c943018066864b011c3bc874f05290a862c396ac80cf0d5c023c13d06f6011c033877d0ae61de43a7874b281e1dd441a8f411ede11c4880869728922004284850b06e6249474e8271275201ec499816f266e0c92033c2a100ce1fec3be42a185420d5ea078e148543019c3be87790e9e0a841ab945705290a867dc86b702ed019e3be82a110aa019c150877d0ae6503c36b88ed018e15fc42c88408aff019c47687790e9e503c240869b0d41019e15087790e9e1d443be940f00ce3ee42bf42a18efa0a841ab457f8afe1a6c7cb42a18efa0a8436b80c71272161cab24939854223b43bc874f281e1a8415086d711da031c34b95908d431a8479c48ed8dae031c3be87790e9e503c476858712321a6c65681e91fa1246619981e918ed23b67e081e91945216654b858714c51b5e3be87790e9e503c3ba8f410d363dba150c2a110b20e2c36b877d0ef21d3ca0785830b0e3c0c34d839b1ed1216636b877d0ae61de43a58501018e14bc42c858711da004242cc38b05431b5c3be85730ef21d2ca0788590a02031c29794fb0b0e0a84476d45927c6097a42cc6d70efa1dd4a2181e90db631521abc6cf06ad21061bd89c90b891fee2b9933c8a5f4e9cb2893d30a5d1cf639e8d14810f021c3fd47df810e2562209c0870825086e043821a8fbb021c62b47d9810e35623d7c0870f5d1ec6043943e857f021c15f47ab810e1ec23d3c08710b11e8e04390ca8f23021c420400f810e003a3a0c0870f4d1cae04387a28d53021c3ef465f810e534a316c0870fb1172604387dc8afb021c3d54579810e23b2182d31b0cd649f217ac30505ea319c1838b6c852f43d413b41dd885208fc0ee87370e72197c9fe829689ff172417b83ee898f1aa448986aa895b) (ReplayFast.packedGroup 6 0x276a136c52711cd098e26e83491b4109561bf8278848758a455e42358486261a119c671195d08662ab8ffa83a3248c2518010835730bc71441938b664cb447141798b82326c31340bfa44647342de921e814310d4ad7839080cf0444a28401b854e3f84033801b00d23c5a04ec0690209019e3ba801d8db61ac200dc06913ae1b6c60f4009846a02fc12a87030ae608cc00480bb10fe3274b568f57074e019c04e801d298500260c9817904aa21fc5f2823304aa32741c0887f0142002400884210a2a02fc26087030ae6006caf4888b110e21d445593772636110c9da869504da3e7cb3591af0c4a150c9914193817e028412a8233003600240088dd910fe07f41c08dcb07de57a428f82f71116530c3de801d0e4a09d20bcc1790326095400d887f0702032434a830883270284004801108421454260825508860e0498d41798142002400884210a2a130412a82332bd2222c0fe83810f7a0fbc17b848d04aa006c34f869503a24ad413087251f5d02fe12a92bb0465028605085e30dba0aa412a82330036002400e81fd070232740d58179092606b405f41698c620042050c255046607f41c089e10db20ab468d401b8466095411a819306fa134400d86dd28ce52ac36f82c48037006c12a81930d3e05a412a81930036195c15580a104c62394ad28218814309540c982ab0cda08d405094c284c722c412a82350e0615cc315823504aa0df40f283eb074e064c00d86570556264c10cc39504c5006e1198255046a064c34f82ab0e0615cc1be89ab1aaa23bca6189932b4a0e9c47290cf07d622c400d8218855709540c986950575064e1548233046a07f41198255046a0aac1be83eb03260fba155c24f0a1a0aaa162c0ed07f50aae12a823506fa49f2004c2f30dc2095416d859f0e060aac3528ed3058a3b3c7548481001208cc9f19193085254a417442f384aa0b6c2cf87032c250b6e12a86a304aa08cc99682da85d31a7476842db85b6120400482ab04aa244c3528ec31d9a1a745dc8ed30bca427c76842db855609544898ece858b1a8c12a42b58dd207aa12ac2ab04aa18d2155c3930736336a12ac2ab0daa0954b6182b500d2011c47c88b7058a011411b90fb0f663ec2162c6e105570954b6182b500d20b6c36786c084ab0aacb6182b500d2095416282db808e23e445b850d21f622842d842c5ad860ad432b86d30775095616286d504a90b16b6182b500d2011c47c88b724ee0e5436a8e64857735441ca8e62856b0aa436f834e84ab5b0c02c94c3281e23fc3de825485572dec1ca8ba0855339841ca8d4e854b15d404e42a1884e004213acddb0d3e3782131ce610d3e399a033c913002202ec03396ac84b34c7483a8485264d019e43f80bb1ebe3d5c34f86951ec63d8403385d5298508ce1198395284908ce58583a319b508161a281808407018c4e941ed903a1fdc4a24073890201ca0eac3a303d9062627693a480ef120403b41739d1a3a2c3748e8682730f941f1912a81b3036437b86e71fb1049e7e6898f1f9d03662b88fd2819319b40ea40a18d3e1d8447783c101920282008c98301b2049c36f833300221b5409c86c503d608fc1c0870324fa0b143d492f507de058cac941278d8a0044093817306661b44b1341738cae093c093823f01b22a8438141278ad6334a008c127002212d49184011824e05cc00886df0ad505ce09381390b7e049c1ca8d150e7a18fa093c0d9024e48c434c80d9024e48c434f86db0272093c3628703070207443968bd107dd049e09386df0a21049e09380111c55049e09381391b0e1b140b986e90dc2154c87d88b711ba580461c41738d8a05cc1968cd282e71d64424818902e6176cb3c41898c7a1ba438b41739a0612942548d090ba241ec279820d111104e636286c70dbe0ccc00886db0dc204e40b988fb24620364381857303120e5468a80d12ae2279c1068415115906269188cd3109238aa0b9c0d90e0615cc2cd85a7115a23ec31e817324ee0e5445e8e1911ae385a0b9c0d90e0615cc68196bb1a0904e636a86c681b3344c06c86cf0da2275a06cc1391a26049c3d0804711f222dc32b801108363cfc06c90fa8273049c68987a1008e23ec47f87bd0d8e56c436d9230824f1b1c36f833281b308fc362406781b2019c1ca8a0680cf03641d094290702019c38d8761057603641c096ad0e0615cc52b81fd0dea176c27f40d99226019c00883811a6240bc37081270919019e4898695070203643628a511dfa23bc03340d981b221fc34a8e811cae21fc3b089130d2a18241c0916c81b321fc3b089130d2a18241c08e191c7e45b472240678c3e26546d7402180421b7c033402180ce008402c80d881eb161415040d9a326096406c40b59fc203d41f380b481eb3f848c988c1019903668c98fe112921b84066c2ab0749008601092a700ce1b7c06687750022120436f86b0819b1b6c033c0591e6d008602c89ae80270e4c66f400780421a8c381816300261c0c1c0814d000e0f0453a82f309e1001e0098703000e0e0497580210d3e19a487185ed0ec2187c1c68a09152900864898011000e1c0c00992eb07020362003c0130042019c4898a9d07c21c0c0b186ab002248bc31880070be5019ea99801300ce1a7c2e684ed153a0f8435180210e06058cb778a8504f60ffc33485f480431c0c00995330cce)) (q (ReplayFast.packedGroup 6 0xaee84684d92111001e2f386d9000d0ade4bd8448800f1cb41538381000e0fba15ac6a5054d0ab63058008854f1b6c0fb42738db61a640fb42718daa02a212fc395018d006e00d90e084b3006c4014173803605ca128c01b1719087e00d9346843b006c422420b80360942103c01b1219081600d886a8407006c67f41f780360e5a0f4c01b0975079600d918483af006c5b541cf803620fa0dbc01b0b15060600d858c82fb006c2c741798036396a0bbc01b1a9104f600d8d268277006c673413980363332093c01b1a71045e00d8e8c821f006c71d410580363a2a07ac01b1b35036600d8e4a819b006c51340cb8036360a063c01b175902d600d8b868153006c4ec40a78036360c15a846081370364093408f8a060022034c0e702f9016602c8cab060e317a02cc2fb05fe3b9a00dc09b00363cec36a805880cb3d1c8ac40598136006c02c81eb072a39ea02cc06500b2503c47f87bd003601a41ca95b11cf901a6a0788ff0f7a1dd4ad8846080b3006c02c8bce80cb1b6c00d8f3a80b3026c02c801b1fc1011e36d8d9c808b12c4004401b80ca1b54153804711f222dc047801b04be08dc053401b854e011c47c88b700360114281850700ca1b5403485b10c66044405482c9036d01a611b80cb00d2019436a81eb00ca1b547074069854e011c47c88b700d2006cb388a7d2c9e0042054c0450036140403286d502ee0a9c0238901116223e444f88b70a060024279806921f619842d88417084618cc1cd8011022216940658e291db617740bc4045854e023c05a825f0036049406380a90036011402388f9116e14c420b8a7d0f5a07aa05ac045008e23e445b801b046e198420b82b7135d02a602388f9116e198420b80a90035011602388f9116e006c0478045046e198420b80c7015314c42d881110c6501a606380cd00d2011c47c88b7011e011411b90fb0151008689b800880370a9c0478657008e23e445b8887016a008407a81050e6a36fc4c2834100363362082c0f5019b023c06640f5816a011c47c8887116e031c07a87350852129c4c2872f0682267a07ac08f008a023c02388f9116e031c010823713a9032e0478044818f1b54032402180ca1b5405a87b3008e23dc9c388f904ae023c06380210e9a032c07a83931d6247fc1c2902a81eb0e4c75740cb808e23e4214821f133d008606380211dda031c0478021008e23e445b865714fa0e4c18040c792a2011c47c88b7011e279205ac7b3008e23fc3de802100ca414405a88251a7502d602388ff0f7a1ecc828806500420e5472695b10daa391a054c9511c6d029e87d899a813b42b4046408f8dc201963d98f3700d2011c47b938711f2095c45b834500b20f54032808f013a18f487d955b0e9a1ba43e1902b23fe59a42ed81cf043a12943db84f30b76022a04ec6571e6e0eec03286d32905023e0328c4b072a2662045c5d10011019679b8069008e23e41d088b70cae0eec1eb89ac80c72364004401b80361dd479b83cd0169006ea8b82ad0036082c4d7401b821e022c031801b027a1dcc15680a9040e07dc06380a700ca0274aa0813b124a23f4b05808f132102760fb808b013a006c998827106ce04f43b980f5058a00440658475076201ec251816f086e20ea032c0c7027a4374a0480651dbd031e1de8272814f16840b18573015207dc103810f01160274031801b027a0ab40f28105074e029c2ed8a5d286e2d2406840a7802215cc0f280a72a821a342a8811704b21e7c0634117a2c2002400881e5022e1e7c3184117808e240445883bf022e45bc5a640a787c60d9c92a84750e2a20f443e90ad014e2a5429141058b4200442b9808b013a006c15681e521ba3b7c08285db06d1041602388f914ba5ab4511810480cb51dc032410f80360ab4474408b811602a615689ae8117043c00d813d055a0dec103808b002e0cdc7ba81392a3e02a47a6408b80360dec087813d055a1dd404581810fd616620c0c6e104bd022e00d837b01160ce4b5a408b83ee006c0c08063027a1dcc1568775005a142c129825f01161facb054181821e0ab4176410f813a018c00d82ad021e176c4b880091f06045e02388f9110e07a40c085e115a630a46458117112906060f48bf11591043e04e801b008e240445882ad03ca3e0c0f4818117e2043c628418195862b24087c5830c4d031e07a8a5d01a20e8c08281e915910276031801b027a1dcc1568597018e294c28081d72c1642e42898bd50732097a031c01b0ee60ab402c80210b2e031c28091330a5e2e5c12f810f0731006e156801b0416060200dc2ad00c6006c09980a113bd018e00d85a1055a018c0f280210406081404e82bb1a6233146b787532922176c2f080090a1254d46b380211ade2dfc5408cde85770ab40318afb055a018c1018205013a006c2d081e5166a008493d874d29220e8c2ed85e115660024284953516962a04587420580c608146d342ad83fa0ab41538fe0855b07f49f182bb064a0ab2162c0210ae603d4008910108e2370a15dc1ff077d0ab69f181fd23263f840fe93e30042011c47c81e514ba176c09e8773144600442d08beb0012178470a416782ce093c81a4167802222940ad8167029e058412790c7225249cc8ba921d03da03e42bb9454855710840084149829213644e8401d8dbe2f1c95d801c855315dc0084275804e) (q (ReplayFast.packedGroup 6 0x1b4c239829f014a21fc0d995b706463ad481187e103e6047c36e8385049e033c3b686ab0c3a066c016836d06c1033e00d86e107de06cc75a83eb05ce1b74adb90232b0a02ec052887f019e1d843bf82b702d106ce0fe872d07dd05de00d8913003611cc0688381036605dc3818573039e1a7c34a81dd03d2075c1558d251a420e942db93230be634a20ebc01b03ba07a40e784730d3e03441c08695017605dc38185731a6634dc0eb85b7264617cc69d41e9836605dc05d8d2b055634620eec01b0702073c333931a83af05dc05d8952839f006c1c081b30176110c98d81b30176083479441b3803606cc23980d103420e0405d86e10dba40bc0bc8f3a83671b8436c8ef88343244c00d417980361c0c2b982a1229622ac29e417790fe006a0bac2a107be452c438417381ba01d205dc0bb003504f600386aa827710648124139a6b216f4904413388fa05a2093c47b02d104868c98e290aea2eea08cc6950035045e34a92b082270c246e68f891f1a05ec5f3410fa13e0eac6d6410583ca07e460140f58d3a006a079c623040902de6ee80b72606115206cc01b27421c0c4ba878d13860e6499240cd999e35dc5c48d8108ce34a205fc0bf10364dac94d85bd23b9031e9b39371077a425a053cbab047e39f200dc01b0405028e418808a803b21a4597401b803a07dc20280a3054e0874103821f014e096400d8243072a045c12881f702661b540b940b58b5a141432a81210629029e05381f68043023c4e0802081530e9499140a38dbe07da045c08f0115024606993f6803707dc00d80a70dc2028a00dc1e90036007605186e103ed006e1ca80910036044410181f7003a0c040fa811701b2075c0bc825103fa481c08786250b6e22ac1058887276e5394155869704b1024612f801b0222080c0fb839501b207f4903810f015209641038429143202440dc40a9872a07dc101801d0036044406c81fd240e043c08c8113019a045c0fa825f067a0d0405480f50eb214d418080b50d2e082c37782610e3a123c46f86430c8a21443d740b5840607f40ca830107aa0e5c15581b90122132c4408883115e239410d40a984060dec14e82ab0609006e12f81f7072a006c36f825903ba1b8408740458bb6178402240a383ee09c408280a90a6a028c079813d024e26a436f963f04b102a618081f7018e04ec063839504e2080c0548a8502724bcc37280a3024e04f40ba820b0c82123c05a41758d66080c97986e502ea113436f825882eb2a141a783e28153028c093813d0bb60ab427b86d501523e1c0d0865d1146082c4408697082654da051c0c70486028c09dc39502ed028e09d812501460084333813b0146023c3288406814704ec092820303fa06cc82995ab020a05d436f80a3058e51944f795d7070a194413a4175824a07f40d98175015a16b4100413b839e031a082c20303ee03cc20280d081e70e54063c1f70406101436a8007020a02a40f4813b041619043738007020a03cc07a848f018d04ee08781e90836090c06c86cd16a21b7c063813b04b210a411f81dd14320444048815888371da436a80a9021e07a4003810503ea04ec0bc86df04b2106c06c80c724ee22dc46e8b3f0e3a0e6437287990ca207f446993e6883728cc12c40b788aa02dc30a41f3818a030c05e81f320c50df618485ef0f1d00261be95eb0011068625481a084874f8c12181e88283034456c814115a9090e2128242883342342de9096882b4d34399855884871654381850104850d861b0808a882710a412c44118aba153c0e84201873242ba0f9c1f30401101e00386b083430aac0d0900f2a6d0fb61f6932a880b00740f440e181c244f21ffc72b0fa10fee1fd847303d10fee996801d03ed0fb699985bd24010f9e54e96190672034c22a420784b208fc053820687cb023c29643478c460d1c406818087c71da43cc808b0e1a242a03cc48100f106de24081b6830312040c0417d890205f21f0c48108c90046245801087bf124400843d788a600421e6c45700210f1e22c8010878b114400843c3883200421e0c48500210ef6243801080db01b4008406f80de00421ddc48900210ec62418010874b116c00843998af600421cbc58100210e462dc861a871b16e425e43858b7250420c8c5b9032100262e9800886fb175c004436f8bb200221b6c4af00110da62e5800886cf17e400443618a1e00221a7c50900110d361a6879286971044264433b8d3a1a42179c50305e50ce60038a90866f1d749eb42f185e22452199c0070b9909b6203826c864b09fc44d431d8806203a180c2a7043d0bee17b856e810f017404342f38a0214920fcc66d03f10bc6178836c83cb1e1c4c440cb81ca104a053c0a7054e1182053c0cb014e00240f48203003a0344180827082671c749e1840511b9029e17d871b098204cc0f4820303ca1b5405341e5803a034426080cb0dbe0964179801127ca049c0f2831d02ee142419283330bb61e94252872109890cce31288ab1152221c3c5432588e2032c2b9953514c2176cae48138863b15d44934133827a1b7c12c80cb04160bcc00881e9040600740688a152a5217940f2813302ed0c0646682fb8dc204f2179c0cb084655c413842ed87960bb41d4878d0bba1cea176d2f723ea16f497e42e980221e344e1874526ae08c216dce0d19223802162d0bd100d) (ReplayFast.packedGroup 6 0x15c0168223256a017c11292e5044e084412782a30b6a4cc49d09201093e126c98d932307e6025c054857d0e8220b4433829107a24c5c99983cb079e5bd47ba80908153006c9008029012e0b5c15185b5266200f402090df228a0b0c0a1815525ea46bc91b80e70a7630c46f482bf262e4ccc27089072669025e07e80fb235e050c8a2407b803601b415180290b6a4e84352920120e2564c97a86c9058652f486f931701ba00c414894f100e5015e00d80290b6a4cc4900807b00ae013c02990712636437c4e5914501ba0cba02cc01b0d3a00a601480a9264500a6036801b0052049c95a80590b5e025c06284d709d6546c99990710df64c6c01b81010fb24bd4396865a820300a40e681c3029902a600d8059012e0314a8d9071046e00a42d7844f078205a41829166812f006c02c80290b4605e408c847d0152006c01485a3024e05e408c847d26461a7c95a805f02a205744528163012e46bc8a290df1e3648dc97a80f9007206fc1688101030a0f141eb82be8203006c0148151235e058c91b81bf02ba451445290df0072068c02c8049024e168c08c92b50422093415187fd038e099412d8101061106163d883cd010d05e600d8127256a017c02c80290b4616bc8b384b3049e4c6c23b82a3264605a41f9815102ba22940b18049235e451486f923704a603e402087f504220ffa0a6d1af029a48da093c01b00b200a42d783430036377c34a868b22ce05a2054c66b02d1025e0368321054622940c290de80b3006c03680970d3e01640bc92f480b3006c036819b024e025c34a869f24fa09fc14281a1256a41c402c86bb0151068600d8127012e1a5493e82f704fe0a1495a9071200e5b920cdc01b012e066c01485a30d3e49f40938d4704761b7c649419b803601b401481270b4638a418392f500da006c04b869f02f31b7c19041278036025c34f86950dbe049a080c01b00da1a7c5d581011c45049e00d806d175600a42d985a306424bd431c95ef02022d941818bbe8203006c01485a30ae60e942db93230be6051a04bc0971b3a006c036927d012e040483880290b663d2c2d185fd047a0a1495a92f505ca0c8418f800719c605e44df4101803601b401485b302ba22940b192370372268204bd27d00520a8c09392f50202437c04b907102a205740b191af228a48dc0df83dd0a89025e142809682030a8c452907113761f14a2281010d5619b40cd83252569066e00d80290b5e066a080c01b20e226ec3e687b5050a040438d869926de0c3497282d1200e4ad2093c127058e437a093c01b054649f401485a30076068434c831b0626049c0a8815d02c64af403f91af228a48dc98d8017003203e43fa827708f61f4495a932307e61e9a093c01b0052168c2d79071012e17f495a827700564ac409341a180360a8c01485af030a41c404b85fd256a1aac0cdc68b0f3e05a204bc01b005216bc04b84c117b50616036802902a205740b1892f12da46bc8a2923705ce25fc3fe402980364e7400d9331030a00a483883bb26364084b354029803601b40c293a10d764ad40d0927d03360d140d3847d08f603544e38029027e25fa0d3d0210035068600d8185204211f4062951a8337229486f819b01e2099c97a419b8036061403f8019204211ea0c2d33126460ef483888a5003601b499883bd20e20ec498d849925ea4e8478d81850d3e41043c2801508fe214c3b380c30182031491b86372cde09ec30e813f262e4ccc8d7897f05a6137c29c87a2830b4c6c86f92b300da4c6c24c92f513461aac99a83050cd60acc3b792b5200e10cc36882f50fc608cc0f241798bca4cca0b2c1852086090c0bc861502c90616036904304860e64124417980da090c9b881650bba09220b2c06d02ca4352051c2430cc6028a0bbc06d049e26fc17a832124e1059600d808f2c51051e036843e8267090cb35840c816b02d430240cf80da26ba064d417003502ee8c9806d80360e040368177034e006c067869f02ee0e8c00d8473077e006c43f806d0656006c05d80c900da05dc3818573072a2c542db8b18817702ec0368adb02ed033e06780bb00da131c36d8acb02ed033e05d84c706ea05dc11f927c8177033c00d869500da26f400d80bb07f61a74036813314c9033e00d869900da08b2064c1770746001c036822d003601b40bb8395126e23bc5798913019e1a5438580c9034d033e06780bb00da05dc18c813382f2296a067c01b032605dc533806d83fa01b2052c7550eae0c2204bc44312424c6a036c3fb00360fbc05280cf065206840c281950e060f540369071246e437c018882b026646ba036c01b03420fbc067818520e201b4037805b014a0ca486f923707d60b9c0ca887f028e05a498d883102ca4cac8f6840f012e0fd495a93350fa20b7c26e88610c5a1fe425581bb266613ac22a4147814a033c0d080bb126904ce0a381b8819f033c1f782c7019e0fbc15e813303420294067905307de0fac0bb80bb0dbe1b540da844303b6255c0b4839509da13940b285ff1c6d04ce00d83ef019e0c5c0d0870302ba2f8403f40cf87d60fbc17381b32826006c0d080bb014a033c22183ef03660fac7e4817710fe05a498d8831124205943b8927c819f033c00d8695034206cc87140cf80361a5400d83ef036656dc0d0887f0265029600d891300360fac1f782e70dc2)))) (q (q (ReplayFast.packedGroup 6 0x454c35d9135003201243f6912d22ba09fc40a8bab0cda1bbc23c847b025a051a002c01b00da4544004810d07763ffc45290a7007a0ec48a986bb226a017c078816111aa053ca6d9125003244248ae81bf01be0b7c05c869906420c9c173914d000a196c23b40058cda14d423a86d50dc212e400284dd22ad02e603690a7235a11e492989631e165b2415188f0815316bc00d4077803604341dd83bd22a20e3c8a94065803600241bf800f003602a403b807b229a02e40328b77072e146c35186a516fe2eaca94869d1701019603d80a90172019404bc3970175019600d80ed015201dc8a680650d4602e42b980bb0a364cec24f8495012e12b412786e126d103b600d807b015201dc8a680b916261a94351869d01760a9428d8d41061254a46a340b9803600243c1934c80cb00240a58065015201dc03d8621032a02e400787870012453491d934f03c2053c83e805b01c600cc0809205037a03ec076811b072218543f287e909ae13ac27784e70a6a21942e4933f26a24d1437c83f8820300240a9934d021215943e48535267e0bf49a240ed81f61ffc1bb40b98012176c007815312e9019603680a900ee01ec3108009029602ec0a9814f00ca03040dd81e103b205044ba80ed0bd2040408a80b881db492c8ad81972429019603280ed073e00240a9814b024e49240d29158824f006c03683970d4a33f434e8a1519f103b6036812b15b22b541d6866f06622b5a032c06d003617a42f585db0c4200240a5878702a605044ba810101720454076859d021215a40328397249a1a94a9a89a2822b01b43c4811529b64dca08ac06d29b64932080c7890202486c9264101803617942f085db07e24dcc3b2834f0d1e159a05cc06d0172188c0f3893b16e102e69199125245640cc08a87d88153006c0368787290a002203bc01b00da1e1c0049485003600240ab815f06fe01ec007934d2b76176c0548b77072e1a9407a8077175502a600d806d0012055c03d815f06fe003c9a695bb02b6029c04b83972325029e00d87810cca041c4b5801b0e9202940e8841127be1d7a052c66b10761b841274097a0fa006c942828505024be4960869d147101ee01480d080ef28545c04059803600243c190948053064c00d400f80da41ccb414009803600a4351869d00b2003c93e85b52742002403d89bf00ee4cd404b823f01371b5404d4097803601dc99a80290d46003c93e85b5274201ec4df869d00b235dc6c080918dce24b203bc01b00da01ec00480290b6a4e8434e8059001e49f44b4807725ea08fcb4e407b8036002401485b527421a7402c800f24fa01ec11f80970122015c99a4097803601b401486a300b2003c93e8321100e148497a409180360164014869d001e49f4004807b047e11aa03dc077003600a4351805900f6003c93e8d6b072a029a03dc01b266a00a4351869d0dde359c1ca8e7880ef006c03680290b6a4e84351869d00b21c444b492f50daa218a004c01b005216d4309801b005244ec00d80290b6a4e840a3805917564cc4351869d001204248d7807700f64cb4b70873f012214e429d933326460edc24a849b003214ac535816e812301b40528e2906120eb4a4d407b803601b401485b52662002408491af00f64c8c29d81aa80f7006c03680290b6a0024084869d0d464cc402c8bab2742051c8d780770f0a1cfc24a849b0a5605c40b7812103520eb44c98ab480ef2e445c78b930a7214ec42d405980361a94014400f803600a43528059003600a47ce81a7001d010e039828f036d003e00d80290d4612cc5188009001e07640848c230ece16d40219333076e185423683692709010e00d806d005216d499886a30966010c29b9323092a126ca9f931b20e2035c26b865b006e21ec97a92b52b261f642fb8146808701b4184804325ea39640368e29060e1eec5bc4043803601b401486a3096625a47fe865b266a4ad4a9f89cc801f006c01486a3001e27dc95a91af0966093c2da933100ee4ccc1db93230a76010a03bd2b5235e14e4021c04300af1b54388404386124cd436a804304c207e2021c98b0772374a007c01b00521d9c2da8599270a094c11189248013006c03680290d4a1a8c02b927d00120c8440392f50bf625f40cf4009803601b402b80290b6a4e8434e86a500124b9480392b5001e010c03b93352abe07bc8e1833f07da4c5c1b783710ce501de00d80290b6a4e840a386a517561a743778ba68087006c01485b52742051c34e86a505360bbc0f29334801f01b493e827f0bfa1f6c97a4009803601b4151805724fa00a43529201042a003c00492b500be09fc2fe92f5093e126c497809726364c8c173804307e64c5c2be882d0521002600d805724fa00a435185b527421a7435286d50dc21e14388873f0ece4cd413c809b005608fc004845d019a07aa007c01b054600a42da800f256a1e1400d806d005216d49d0869d0e7e1d9c1788673262d003e00d80290b6a4e840a386a51756015c93e82152662480402f80a90f8a01dc838849f0936025c98d932300860fcc05c800f10de285203bc03500ed015e00d80290d4616d49d086a5240242b42598a31049e0a8c02b802d0422089411192e5256a0244838807b1756051c05487c500f219f407290df05864bd2054c829288a0a446c7863f18090246036801b00521a8c8568a310966) (q (ReplayFast.packedGroup 6 0x70c26f801c8033006c03e82252272088c89a82110056005c01791570136023489e807f0546001435180190506051c032804f22a2112c26084cf214e1ee446894c902e500be00d809b011a44f403e807f0546001434e86a30d4a006401d8fff096600bc00b82110446089489a913905062eac0a38065009e454422586d30e2225bc8ae404f85060b44072803700ea1f144148aa4805f006c00286a300fa00ec7ff808d227a0394252807f0546094c9d8802f009e4544853926311a21f54a3c80728093158c1db403b803601f400286a30092094c00d80050936454c26c803b28d2023489e807d1bbe44d4168809b00fe0a8c34e86a50422089489c82932b3a1acc388915c8077023489e807d1bbe44d4168800902c2449407380050936454c030865f037e00ea04dc01b00fa01fc002869d0d4600240868781215a12cc51880b9226a026c7ff849b093e33248a9915101be219c1e8915b01c203748ab40e18daa540206fc01b00fa0014351869d017244d404d8fff0092094c1129139042212cc51880090f0242b4664808d227a0b4403f82a328d20a4c35980dd22ae5734a80833281bb006c046913d001201f4002869d017244d404d8fff02c24494073849b22a6127c8a883f305a2043426c814f221206fc29d932907c102e62e1801a8137023489e80e500fa01fc1518009000a0b4414180790f8a1f1c3e688290fa61ed4185809b2272085c1c994b88137006c35184b30d3a1a943c0878329aa0894853825327622344236896309823c344b0891a811b006c036807d00fe0a8c00286a300121a943c090b50d92196c16190a7011a16243278a31224a24bc06f8fff0f7201cc3e387d3012a06540c5859c811b006c036807d000a1a747fe91350d4a00244b4915d011a3ffc24d892f22a60b9c1bf86750ab24532046c07d00fe0b0c85380050f720374039806d00360014351807d09661a9434e896922ba3ff489a807f057244e410b82c3214e196c15187c50f8e20a43e98d8f2b3a23443598e6b22ad01f6036801b000a1a9403f808d225a0a8c34e80090f0201f489e865b0102026c2c4864f125e27d41938fff214e1ee406d8281226a01cc1b28a390f8e0d743e98a9d012a234c2ce409b803644f405c807f000a1a743528019013608fc69d8d771b021c9446e88b719221b84694409b80da006c00286a50d3a25a48ae807f0d46026a05cc01b00da0014352807f0d3a1a8c00c878700ca25a411f809b22b901f6070807d0172051a03ec01b000a0384896807f05461a74004878100fa3ffc072803500ea1f143e387cd105220443da80ed226a401c30f84a122720d7413793ab0d660ce2076c0e505a253fc122407d803601b407080050d4a01fc046912d05461a74004810d0936127c8a9915101da44d4109890522ba053c0b0807d2212449422f914d0d0603cc8ad40fb86fe006a076c01b06fe187a070c01b225a001434e8009021a0a1413f8fff226a126c24f900722a6454489c82cf02c2053c892837f2212039c4ae81bf0a76569c8ae40b9803601b489680050d3a1a8c00c800900ca020413f823f226a0dfc48a8231229902060368f6a80ff01b400d80050d461a94190913d049e44b45aa803d80da218c11f8521100d00ee0a79108806301b41f44019803600142d585330a5a4564004849522a60dfc00c853b0a6e4424085915a8033006c0368005014216ac296873f0e861d1c299843b0d3a0064853800906fe00c489e849f1ffe1a948ac82430a2a06dc44c87cb0c7226ec164912c806302243f98a390652151a00cc01b0032449400285ab0a66127c7ff80dd006212548a991590a2a00240a5807322121f2c29d8899036d006600d80050b5614cc24f8fff01ba00c424a91530a5a456428a800900e61f2c44c817d036e188c29d915b22120dfc0854005803600243c1810d000a00648a983bd1ffe214c452847f029e449485380c1018a442429d803b04860f94296898d0372141c22a818d22b6446c31186928077006c004810d0032454c1de8fff000a053c8848853224a06fc23f80db114a429c1bf8499227a018420b803d226a0b4403b912d007609fc3b782b3042620541e385c90102204c29f824680ef19ac8b3403d803611fc061804b186e045c13d401980da006c00280090f0600647ff803d00ee04cc06b86fb225a01fc1428281227a44d432d94770d3e4ac203fc06d00360014201803d24a6456c0048a3f00323ffc03b94eb22ba051c3c4914d06fe271a01ec01b00da001400c8fff080600243c186990d1644d401e824307ca58e4331833b0cb6456c317913d0506051c2f785e117cd00f600d806d0d1644d434a86990cda001400c8fff29d6457420184492aee110c028912d0982429c140881523f244f440c83210fa60a8c46840198036100c23f80c5071e58e434a82430669001600d8009021a1e0c8a883bb07623ffc8a986bb114a44d4002913d00321a7c34c91ad02661354490827f225a0124259803c8033006c004810d22a20ec48a9878100320dfc9ef803d80360024086915107763ffc0a7910900fe031406080c3017a0ec48a986bb226a001489e82d1114a429c07087810f061fb423b847922ba14d43368695102a44b41278a3104a633242b181590dc20d2c2b48f0b10ae446a00cc01b000a44f4086915107763ffc45290a70762) (ReplayFast.packedGroup 6 0x1b47fb418380da3cda0c0c06d041d02be03680ae82fb4cb400d417980da14a20b9cda9003505c60368ddc82df01b4118416980da15620b1c06d18590576036892e82b301b470a415580da201a0a9c06d0e8905469d0801a829b01b4650414380da36aa0a0d629003504d603695ec825b2bac00d4127aa66006a091ca9d00350486442801a823f410400d411ba7aa006a08bc781003504563b3801a821b1d9400d410b8ec6006a084c7610035041e2d5801a820701b4714410180da3ac207bc06d1d5903ce03683ca81db01b419340e780da0f22071c06d19f103860368cfc81bf01b45b840dd80da33da069c06d1a0102e60368eea816701b45e040b180da32da052c06d0641026e3c1801a811b1e1400d408980da3042041c06d18b901fe0368c5a80fb01b4631407980da369203ac06d1db901762d3801a80a701b46c2404d80da382a01fc06d1c2100f60368e0c806b006c01d800914da40f483287810d4a1a7401e8035003601b4004869d200e0b2c01f802b20b241940ab804d06fe05149968a79032a1b840d6921b0c3e0f2c13d90110daa409484c907d01a6035c02e84b901fa02c4a9e8f0a807f095400d4035820e1b549e4400b82b60022000c01b00020064004800b06fe006c036869d0d461a940048781028a055c02992ad231e48ac364832101c606fc03a89f9007e00d403987c70fa6038c16382a321a202540ca81992406479a03ac06d255a1afc03692ad0642038c32d86c900b600fc01a80730f8a51e441482bd0d964b0415192a3042a0b64a9182910526479c35988d30b9e164426d92d680a7006c34e86a300121e0402d8a3914da401c90d8541122a09ec93891a314de4c4416680351de601cc3e2862d11ea138c9858187261d01261fe82f30a8100fe92d8a3924e1002e040800b00361a74027806d06ae0e4c357403786223312005c01b00da020414086a50002002c1cd94c68017006c03686a30e4a23743198fe08003006c07280010506002c01a821300ea1f1c3e688110f6a1a943518bab006e01b411a828301d900de03682470546218a00ec5b50035002e00d800906fe006c000828301ca0064004800b0c4201ec0a2815700f21f2c3e6880b0f6a1a8c00e917f03aa4882005c02f0002002c00c401d85a200da005c01b01ca0a0c004801d028e019403c87cd0f6a055c0a285b505a21a8c3528bab001600de12782a329fd007600d828300d600240038761028a2eac3c186a30d3a055c005882f0966093c00e822703a21bfc024812d0daa0cca005c06d01ca0a0c03c87cb11321f14a2287ef05a2016c94a917f244248340df92850c5a00dc29a81350302002c40d826928da1bc494c403780da0f74090402f8032008609280ce8003006c0728019001200bc351803f105e29b4127822505464a8c167800100f2055c3e6922b0f6a231a000c01b0d460024536882f044a4a8c167824f0546090c2d592d5045228c425990ad0142145407282f700b601ac3c0869d13f2000401082c905e64b2412090d10ebe54fc01b92d10986211c26b80430be223c201fc01b005e039400c807d050a496c34e900724ce0b3c01f802b085e014a01fc01b0d3a00243c085ab00fe28ec2958541280600fc24a834506c65424081917f14e2020c8ed407f80360024121806b05e60dfc1fe407d805e039400c804f00fe141403e407f803600240a2869d0f0216ac28a852b0a82125492d92d52596463c01a853b008501f600d804f0d4a2eac34e80090f0216ac121806b0e8e023c29382f30dc63c340c4875f07fa051c96b92d90dde0df2027c01b06fe002201fd403052d00be00c803f00aa00bc00d806d00561a8c35a844a805f006c00c803f00aa00bc07282f70012013c142925b0f021a7424a95092896401c1ad827914e24a1492f8409068a0d8c14b917f01ee072c3d5404f8036006401f802f00121e0c34e849504aa0154072800924b64b54965803500ea1f143f7814502ae463c915853b037e04d44aa80f709b223cc968403f803601b4017804f00a60394035801900121e0c352869d03a22eac03e92c924b64b5401b80750f8e1f2c3e98899028a055c8c7922b007e201403f854b05f2079c2bc818109ae0c3a03fc06d08d100fe00d800902ae48ac0a2918f006e1e0c96a8195023e048ca9385df08c635a441590d125824b5c17c8303011206b440b85790ab600b496c84dd0dd6102c160803e80fb006c12a800880a7006c072806b00120a1492d928b0f061e0434e96b304ee0d6c01b81d104f24a1406b80b3068a0d8ca9f917f0a6a072c8fe8072809f006c0138017005e01ac00c800902520dfc2da8157032a074434e804f050a4a5492d928b24420ff46b49435252d013e00d806d00d600642da869d004e005c09481d1032a00240ab814506fe039403c87cb1016013c30f891507fa19cc29a9435269a4d3c1a3923a809f06548c7922b07ba3512017c01b00d600640048053005e00ec4178a6d096628c42da8157259248ac09481d125aa065434e8d6900924b5a01dc6a3003500be00c8009003b006c3c092c5044e029200cc01b001200143c186a300fe01f40179157003212cc129846d09ca1b540c14019803600bc8ab808d227a01f403f8005001204343c093a70446089489a913900be00647ff849b093e0584070915322a244948ad83d101ce))) (q (ReplayFast.packedGroup 6 0x30c13d80c50e32030407387e70c3a01244ba8153072e07ba035c01700c6008c06280c10056009c0d3808d08ee04fc085816d025205f430e80be80c7009c060800100d60f9406b80c90486031401186370c3a062c03140d782b60542064c06b024a0f92035c07700d502fe0a880c3029a066406c804880d714cc33380c50002008c31b80c10486115407480f100d6032454f84c10dc2133406b852d03721cfc7c0808d049e02fc0f98f1e817f093c38980bf02ce2d1c09a8ac881af00040ad939e8193000429585330e7e056c04640018002015608a80d68003032400080c30182039c02a81090da20ce2000c0c903b20304062802b00aa11e4011802701de03ac09f861d02d60124088800081d70314015805508f2074412180ea81df008c31b40cd83d6003c06640c981820324013813f004601dc0b540c9818a00ac02a847904864ac40e8405583c204640158017088e074401580c508ee090c02a8119002e111c06480230c6e03bc4e2810e81df090c34581190e8e15841bc810e8193042c04680c900aa03eca114055823200ac00b84470216023402a81d08193046437086d30191035e07d808c8193030406180e7053e1e52011c2090056031406b847701de11e408c82432562008c064810e81af03bc0e880d701d74ac436e956881af082412180ef00460314a198165018e035c1f2838900c5035e04c85e1025d02662ee85ef208501de0888018804703ac07781510046046402a81d1256201dc0ab852c80ef09b40de4055818600ac02a87ed0375008e06280070d56030c01181fb18a5015634281cf024e046c23a835906990066004801902ae057c31b8001077d012607981930dda044a023c24300ee14aa000c047000202ea017c4eb0e8e104483b400180aa0004004801902b6057c0178243013201240e840998486002408b801902ae00040ad85270116026481e922110360ef4331928e8133006429380010732090c0818009022e00bc0ab80fb02b6035c0cf83bd050a0264982868b04f9067e819906504fe0f6c8258e1320f9035e00c852700020e641218103024a002408b802f02ae03ec0ad8965013240cc0f3844081330ef4140922b2596188c18e92d680ab0024000801902b6057c08b802f01f6425402a935d0062149c0459295050a0a04986896525a9022e33589f880ab0004004801902b6057c017841703a2015412180498a56012403bc1330a0a073a02ac0bb008f0004004801902b6057c01780fb0a2a0e5c84a803103a24d7402382730d1624ec0d98098806301dc94a828505024c3496a92ab14720464958402f805e0064004815f136e05f400080090032011c08c808b022e03ec02a8031124206d41ce86e11af900c601880ba80ab015415b403180024d741cb80308117037c1c98b6e808f022c00080090032056c06b813303a2011c87140d781ae022c00080bb008e1aac5d590e30dbe4d74052839703fa4c0206bc08b0002002400c815b036e105c0e8813312421b7c6ce408b80120064000815b01f6045c0db80d70686022c20b819f013207440689095209604cc1cb8d3304c232f206bc15b04f20d6c06b822f088a0742045c00902b606dc1a1811701f6022c02a86671481067e00080090032056c0db8343022e03ec20b81d10266035c0cf80ba836f1b6436e86aa81af09ec06b8648833f0aac1508099212a412c81e83970476250436f8c7a8093002408b815b03a2090c092852b026620c43a3808f0d1609cc83b861501aa06b47c0893b00920eec09d4145a0220eec8e3410f81e6043c9ae933b02a60e5c0c9410f81e603dc9a683bb20f903de0a982a102dd02661dd92a8806b00d405d408ba10622ec964403585420aac07b40018102000400c80350132041c087808b014e18da09cc4eb026d022e07e9011014e022c81940fd828a0022045c107212a412c1218515001203f407a88e1026e13ac27690970116049c1be85390c46098407d8dcc826f090ca9f94630a0a14aa07ed095211214ec07a81b70612225c13087ef275d029e0ab8008813300d400c80010012043c82580fb028a055c8089033014e03cc83e8153069204e4079907d069200ec0b781bf0012045c15a80f5033e06b4052861902d20a8c84c825d0cea422424a93df2a7e420c29a842d0852107c09b80870fe203f43e990250132477c7f5413981e641f483283db0162014e1ca8052814f00040878009003200d40ab9033028a404400e909501f6412c01d802901ea04e4832827f207a029c84b8623077d04e608480070012067c0d5817120fa029c1a4903d027208fc0c34139996a0e4c0ed410f8016006201ac0190012056c01a404982724d7a01ac0190002002401a8243022e03d40278048806b00d400480f501f628e2036c06d021d07f603695ee816f01b405b401b87ce006a0fcc06d05d107de03682ec83eb01b416d41f380da0b120f7c06d082907a6327801a813b01b404e41e180da1ad20eec06d06ad076e036857e83b31a7c00d41d780da125a0eac06d2169073e19d801a839b01b414a41c780da5a620dec01b00da21ca0ddc06d129a006a0dac06d0a3906ce03686be835b01b432d41ab80da1b2a0d4c06d0ce50696199801a83431c0400d419f80da1b220cdc61f00350666278801a832f01b4237419380da0ea20c4c06d0f19061e0368fe0830b) (q (ReplayFast.packedGroup 6 0x824017806900120742028c04901e602a4001805500a20024029c133005e003a028c003048614ac299808f00c2185409b86ec80932634068898d06d50116139800d0399010e019803f870602c2019c39b00a50036027800d0dde00fc33686ef0dee0034027803302621b3ca59814280670764019403f856a3c8a019c6d11bed00b6672839301c1003600686f703d61b540c1400d8736003401687bf010100b6012800d0cae1bbc27980330176090c081852b082e291401681850db60552019c4f302420094006863b065a1bdc37787550f0e13d427b81030066113c33a85670ada0b841b3812b116a0d543e08917148a00fc0eb8042806713d40818121004a18ec19687550f0e0114170867b116a23243e083510766075c019803f1af61b4c05940458cae098402282a1148a22f445f88771096004428b945102aa1b540594045856a2eaa021c243017610a401f8101017201d402293e8807f090c15a8039854202ea01ac2a10c760aa425b40338cda07d2016c8b5117e297c425806707c90036377839b030e07641ca803e8013000c28a8243087210bc21d80a70a5a141c15a804f005e002403c809d005a00d436a8033051a089414c822b015e06ec1e98039058200340218909092a24c40c480508087051c0d481e525fd00e618481690072051c0f28bf717fe1d6c4654039892a24c2006c2b500f200cc16080a70a5a0ad403c843b0a0e10bc21c809d005a00cc14c804f006a06ec057822b044a02841f286d5071a08441518009005e1454001849505f600343dc80730f8e1f4c01c90f3008624c4040403985f602540ca80ce801b0bec15d8219009200340ca819d032240a40618104801b00e404a80570faa003407c886928fa404c8029017201a0f84326818e80933fb42d481048067029c1f2852d0e7e013c12180330091015e01c8a4f0129012621780a1014e0f9429682b500f210ec2838439013a00b436a838d04861254024861503fe033a028c05120bd012602780f30a5a0ad403c86d5001200bc27983e50142090c001824b0292012402b822304f628e417582cd015607dc02c816902de06240d480cd0f7e1774036815880b30724376813b019603948eb885722ed015e296873f056a01e404e87470e86151c1648353019d014640f87b9008500d615a80790006015c0278243014e0f94296873f006700a40d080b68013052c004402f82c20022012c09b0011000e0048157001203d408c81e1005e2a7c012809b0006014452a402f8012026c00181570a65000e00481e101ea058408c8273013619b422180ad03a21a2c01a92c900064c04052939703aa06b43e782e305460b3436a94e1005e41e482a867f06e60d240a5900a805f017c9b0933b25d24d6410b959d0d72137441988c506e6217c03786fd076a5202001c009006a03d40b0811903c2110c841800905a2016401a809b01ea058408c81e108860744056810b0cda0394141801926c200cc03880030f8a052c9d69445237a0fdc8fc826b241a4d7c945933b09d600bc2598689012611da02cc00901ea078408c8443006a026c9ae40358012018c139811901ea078401a89210136058422181d10d1602b400c930d00b24b549b980a5272e07540d687cf00de1b54200934d29c2052c9b582630289018e0318018806b248401a83071dea3d3c1558f6c818725e414286a6818320dc39d87091f4d02fe3bf804080a301440de40ad8d0a01aa04cc00703d2057203ccae500f1023600480a9093e2ba203cc1af00f2301a043c0a1015202f4000843080f300243108079010e090c05493e1011e185409680fb02c603cc046843d02ee17849a7408d824a02a40564079801202a49f0808f0e7e0494096824301f601e405b4087873a090c31080a927c2023c30a8eb9014a040c2ee808705fe3672043c24302064c4c1cc803b049e055493a4079801203ec06081f103be11fc0e3406b8012026c0e84069801e4acc06440638a3602ea030c1250301015612181d28083003c06380990311008e0b880d50349005e0f480ec801f41f499f83bd26990016007854d01a5000601580c500460004002800703b209cc23c80552846005c19a80ea802f00040028273018a005c0a7815b000e0154a11802b08f203a401180c1004e090c4c683e5037218740c6859d02f21bb44ba8b38802f00140ec808d0e7e005c29586d9153d005e000800504e6031402a811f000e508c015847903b20cd4035400580aa018c00080c1018600ac07380410052054406b81bb0fda486c0a780bf000203a401180db0422001400b924922e248ac862924101de3bcc07c82dd00721e441e28086802f000407480f1002e434487990db21620d241ed80bb072e01e200bc005002e008c0d180d901de4d9455383cd00c201a2077c2a907325ab206cc0390346070400080f104220364260956901de429407c808728a60f0c4048549260103be8e391bf076246f206cc1c103da047404b91c6817f0004020802b018606ec3f680c101ce018c0648667066901ae0fc80c88083030406180e700c600040748023018a0844015806b02b6053c05f8119066a03ac23b853501b24cec002923b236e43940208ef301f207b41e1808681d7032406cc15301ee4d741cb8637032503269a6933f07624cea05fc00100d6053c08b80630046031401584790c6e) (ReplayFast.packedGroup 6 0x1023200140e6400180060e6c0f080050006000407a83950079000600080bb0052061c00182a1088605cc1cb836a800b0024003800500060e5402640078dbe001a004c39b0005001e02780070742000a003cc2b00020204130800700520014001839b017601fc004803b01050026336819b004a003a003cf3d1b3a001c0278c2a800f000c1d08003000a001c1a2878702c5001e006832d04c24ae40bd83a10106076403e4005800202ec0018005009e00ca002c003000a0074040863b0f7e098427a80071af622d41cd8103021a0b82003c7bf09ea13e427d8261047e1d74196863b085a1464a2882890c66210c02d8821109e230c1438337123e0d543d7962d27f60394a2981cb04421384042400580060024150866d0cae1aac0038005001a1d74196863b1186243c33b943b089e040c8558121004a13cc8738566800f001c36d82ae8013000c19680348007000c0404005916e2912001c009000a000c01d80f51acd000e002800302320732001c0010006002c00880091ad60c1c012801300ca4c3404c8d6e8007000400280091ace004400a8685001635ac1838003004a004c1cf8065261a00645738d6f014a005c088804f024e027c0b5856503610056000802500264254035804f00610046002800903b209cc6b3400580f6004400280150dce224a00ac01103b200b2002c01103b2061400881d9009e0094009800b060e1c8c47288b10c4a176c002812303564c32002c01b009e002c00a8787002207640028cca802b0034130801480230044005866d00121aac0038d6f001a013c6628037002b0eb400a401180760042009c0090016007c01d8012803f0004014809701a10056a1d838712221cdca3d40118012061a002c0050fad00260c18015030a1b840008011001224b4374863d00164fbc46e82570d7a1294815828d002a237c459891d04721acc1c987870546009410680f50e22007c3eb909f12ee28f41d783d9050252e4a6e886d07a21cc40179250803f0004329401180160c1cb0f80108013002c00f80f5072633840058009060e008401140098002002c1cf8393003e0054004802901a2013c01080f51a6e19e46658d730eba27743708a450dca349445a88bd0236049c44e884d111a0e9c2ed962f01fe0d446a3817f0e72170415640098042005400f80f5001236046bb8023ac3e2912010c00b0dc2008421482b08043000405d401f800200e40008657002a1aac0018025001600a436a80d103d629f445b88dd0dc2110c9ae923d072e0f743928d36802b001c00a801ba2e6002a00ac04f0002060c022800b056a09cc01f943b121e244445b88b32c5a34cc150801194fa24b2005c00b01ea002c00882b501c1004606f80e300220224005803b01ba290c45f882702aa0bfc00d400b8002037c00880890176002c06e81d902320384052802505fe0054014804f033603440ed8397255d00560088089001603740ec80e101be0bfc08c80e301a64d2c46f8823003e0054145401f8022022400580dd03b2038406f811901c60bfc069934b11be208c00f88b3050228f4449401f8022022406f800b01ba076407082ff0232006e1438015809e0772005c0010016037c05d82a1002202240cb8661116e237413986ad01c1002e32b80e3001604f4069400b800218ec06f80bb054200440cb8661116a229c006800a8023000406f801f01ba006c00380e10176004407a80e3002a18ec02781db016200a406880210aea040c36187250dca1bcc37888dd11be239408d8127116e227c411885111620e9c2ed82ad0cb20d7c145862901fe07143ef40218002037c00f80dd0036001c07080bb002203d402781db0336009496a4011800e00a406882a10d560e5c8a5866d0daa05d443888ab11ba07ac03780110c4a18ac38e87252a5a070c16a87dc803f000400d80250052034402780bb007604641cb819b03b64b5200dc00100ca034a005d0450015005602780b105fe022404886c2801f0e5c96a400b809e02c2004cd81060e034a000c0770002009408c83e50da2006a000c001009e0424004801f12f6002c0258447010e4aca005c001009e042400f800f0006002412180a9002a28bc005401f801200040548533008e035c035401b8002042402780230052090c05b81e30035003e000813d0013000402780070212090c07a8107011a01e404e80b5004e00ac5178f0d03a20024005c02102d5000602780010006012431080f3048602a401780a707ca14cc30a800902660102000c0490002090c310861500150006000800b811e05040674001800203d401d804901e6090c005818902de05a427e800503521efc021400b820e25d2000c0a900a20124310800101e6090c005861512e9002e07983e50146002c0074001800200841f240018092090c0c480510c4218542ee801f00a64acc05e800110b9014e024824303121774310861500a2007c09080f302d6265c06a80be803f012412181890732048407e800b0a4e426c04581a9003e4a6c2a08965050a1a2c06040518092188407982430a56023c30a897503120e642ee9370809301240288192809303cc02a80570092000c02e805280af2634024c243009204ba02ac2430092040c02a898d071501560838009014e14ca028c9e9019d012607980490006014402e862f0272)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37331 : (runProg 6 (evenMask 217) (s37331,get4 s37331 0) p37331).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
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
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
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
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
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
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h64 h76 h84 h90 h93 h104 h116 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have good : Claims4 f s37331 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3446,Z6747,(R u1 Z5 1)⟩,⟨Z798,(R Z4374 u93 93),(R (R (R Z7357 u28 28) u40 40) u104 104),Z798⟩,⟨Z1680,(R Z5184 u84 84),Z1680,Z1680⟩,⟨Z2432,(R Z5510 u93 93),Z2432,Z2432⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3675,Z6857,(R u7 (R u1 Z195 1) 7)⟩,⟨Z973,Z4614,Z7532,Z973⟩,⟨Z1818,Z5268,Z1818,Z1818⟩,⟨(R u116 Z2642 116),(R Z5576 u93 93),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u65 Z415 65),Z3863,Z7041,(R u65 Z415 65)⟩,⟨Z1196,(R Z4966 u93 93),(R (R Z7707 u40 40) u104 104),Z1196⟩,⟨(R u121 Z2112 121),(R Z5351 u90 90),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2856,Z5669,Z2856,Z2856⟩⟩,⟨⟨Z621,(R Z4254 u90 90),Z7212,Z621⟩,⟨(R u76 Z1439 76),(R (R Z5083 u84 84) u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2253,(R Z5416 u90 90),Z2253,Z2253⟩,⟨(R u116 Z3106 116),Z5794,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3509,Z6771,(R u65 Z28 65)⟩,⟨Z833,(R Z4407 u93 93),(R (R Z7406 u40 40) u104 104),Z833⟩,⟨Z1723,(R Z5203 u90 90),Z1723,Z1723⟩,⟨Z2454,(R Z5526 u93 93),Z2454,Z2454⟩⟩,⟨⟨Z288,Z3737,Z6885,Z288⟩,⟨(R Z1075 u93 93),Z4706,Z7572,(R Z1075 u93 93)⟩,⟨(R u116 Z1864 116),Z5296,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z2704 116),Z5596,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u76 Z470 76),Z3963,Z7068,(R u76 Z470 76)⟩,⟨(R Z1230 u84 84),Z4983,(R Z7748 u28 28),(R Z1230 u84 84)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5368 u90 90),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R (R Z2901 u40 40) u52 52) u54 54),Z5687,(R (R (R Z2901 u40 40) u52 52) u54 54),(R (R (R Z2901 u40 40) u52 52) u54 54)⟩⟩,⟨⟨(R u30 Z660 30),(R Z4278 u90 90),Z7242,(R u30 Z660 30)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5107 u84 84) u93 93),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u76 Z2277 76),Z5434,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R Z3263 u125 125),Z5819,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3550,Z6807,(R u1 Z44 1)⟩,⟨Z880,Z4442,(R (R Z7469 u40 40) u104 104),Z880⟩,⟨Z1758,(R Z5227 u93 93),Z1758,Z1758⟩,⟨(R u57 Z2518 57),(R Z5543 u93 93),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z320 71),Z3784,Z6932,(R u71 Z320 71)⟩,⟨(R u118 Z1112 118),Z4926,(R (R Z7600 u40 40) u104 104),(R u118 Z1112 118)⟩,⟨Z1924,(R Z5319 u90 90),Z1924,Z1924⟩,⟨(R (R Z2743 u54 54) u61 61),Z5616,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z573 76),Z4114,(R Z7130 u28 28),(R u76 Z573 76)⟩,⟨(R u30 Z1305 30),Z5032,Z7778,(R u30 Z1305 30)⟩,⟨Z2204,(R Z5384 u90 90),Z2204,Z2204⟩,⟨(R u121 Z2957 121),Z5707,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4297 u90 90),Z7275,(R u7 Z713 7)⟩,⟨Z1586,(R Z5123 u84 84),Z1586,Z1586⟩,⟨(R (R Z2318 u46 46) u61 61),Z5460,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3339,Z5842,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3620,Z6832,(R u7 (R u1 Z101 1) 7)⟩,⟨Z926,Z4510,(R Z7502 u28 28),Z926⟩,⟨Z1779,Z5243,Z1779,Z1779⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5560 u93 93),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z337 7),Z3829,(R Z6997 u28 28),(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),(R Z4943 u90 90),Z7637,(R u7 Z1149 7)⟩,⟨(R u7 Z1996 7),(R (R Z5335 u90 90) u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u118 Z2818 118) 126),Z5637,(R u126 (R u118 Z2818 118) 126),(R u126 (R u118 Z2818 118) 126)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4166 u84 84),Z7175,(R u76 Z589 76)⟩,⟨Z1374,(R Z5066 u84 84),(R (R Z7811 u40 40) u104 104),Z1374⟩,⟨Z2230,(R Z5400 u90 90),Z2230,Z2230⟩,⟨(R u121 Z3045 121),Z5763,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z749 71),Z4322,Z7324,(R u71 Z749 71)⟩,⟨Z1638,(R Z5151 u84 84),Z1638,Z1638⟩,⟨Z2404,Z5485,Z2404,Z2404⟩,⟨Z3388,Z6715,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3471,Z6753,(R u1 Z14 1)⟩,⟨(R u76 Z802 76),(R Z4386 u93 93),(R (R Z7372 u40 40) u104 104),(R u76 Z802 76)⟩,⟨(R u65 Z1695 65),(R Z5189 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2437,(R Z5514 u93 93),Z2437,Z2437⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3710,(R (R Z6864 u40 40) u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z994 u28 28) u52 52),Z4642,Z7540,(R (R Z994 u28 28) u52 52)⟩,⟨Z1833,Z5275,Z1833,Z1833⟩,⟨(R u116 Z2647 116),(R Z5583 u93 93),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u65 Z424 65),Z3875,(R (R Z7048 u40 40) u104 104),(R u65 Z424 65)⟩,⟨Z1201,(R Z4970 u93 93),Z7715,Z1201⟩,⟨(R u121 Z2121 121),(R Z5355 u90 90),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2865,Z5674,Z2865,Z2865⟩⟩,⟨⟨Z632,(R (R Z4258 u90 90) u93 93),Z7219,Z632⟩,⟨(R u30 Z1455 30),(R (R Z5087 u84 84) u90 90),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R Z2264 u12 12),(R Z5420 u93 93),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3231,Z5799,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3517,Z6778,(R u65 Z32 65)⟩,⟨(R u65 Z847 65),(R Z4414 u93 93),Z7417,(R u65 Z847 65)⟩,⟨Z1729,(R Z5207 u90 90),Z1729,Z1729⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z5530 u93 93),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩⟩,⟨⟨Z294,Z3758,Z6904,Z294⟩,⟨Z1079,Z4730,Z7581,Z1079⟩,⟨Z1879,Z5302,Z1879,Z1879⟩,⟨(R u116 (R Z2714 u84 84) 116),Z5600,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨(R Z491 u90 90),Z4055,Z7084,(R Z491 u90 90)⟩,⟨(R Z1234 u84 84),Z4987,(R Z7753 u28 28),(R Z1234 u84 84)⟩,⟨Z2177,(R Z5372 u90 90),Z2177,Z2177⟩,⟨(R u118 Z2908 118),Z5691,(R u118 Z2908 118),(R u118 Z2908 118)⟩⟩,⟨⟨Z679,(R Z4283 u90 90),Z7247,Z679⟩,⟨Z1554,(R (R Z5111 u84 84) u93 93),Z1554,Z1554⟩,⟨(R u76 Z2281 76),Z5438,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3320,Z5823,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3569,Z6812,(R u65 Z64 65)⟩,⟨Z897,Z4462,(R (R Z7479 u40 40) u104 104),Z897⟩,⟨Z1762,(R Z5231 u93 93),Z1762,Z1762⟩,⟨(R u121 Z2541 121),(R Z5548 u93 93),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z325 71),Z3792,(R Z6949 u28 28),(R u71 Z325 71)⟩,⟨(R u118 Z1121 118),Z4930,(R (R Z7607 u40 40) u104 104),(R u118 Z1121 118)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5323 u90 90),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u118 Z2755 118),Z5622,(R u118 Z2755 118),(R u118 Z2755 118)⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4126 u84 84) u90 90),(R Z7136 u28 28),(R u76 Z577 76)⟩,⟨Z1358,Z5041,Z7784,Z1358⟩,⟨Z2212,(R Z5388 u90 90),Z2212,Z2212⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z5724,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4302 u90 90),(R (R Z7284 u40 40) u104 104),(R u7 Z720 7)⟩,⟨(R Z1600 u93 93),(R Z5129 u84 84),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2332,Z5472,Z2332,Z2332⟩,⟨Z3353,Z5850,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3645,Z6838,(R u71 (R u65 Z127 65) 71)⟩,⟨Z940,Z4554,(R Z7512 u28 28),Z940⟩,⟨Z1791,Z5247,Z1791,Z1791⟩,⟨(R u118 (R u116 Z2599 116) 118),(R Z5564 u93 93),(R u118 (R u116 Z2599 116) 118),(R u118 (R u116 Z2599 116) 118)⟩⟩,⟨⟨(R u71 Z361 71),Z3833,(R (R Z7011 u40 40) u104 104),(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),(R Z4947 u90 90),(R (R Z7662 u40 40) u104 104),(R u71 Z1165 71)⟩,⟨(R u71 Z2019 71),(R (R Z5339 u90 90) u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2827,Z5646,Z2827,Z2827⟩⟩,⟨⟨(R u76 Z593 76),(R Z4186 u84 84),Z7182,(R u76 Z593 76)⟩,⟨Z1381,(R Z5070 u84 84),Z7827,Z1381⟩,⟨Z2237,(R Z5404 u90 90),Z2237,Z2237⟩,⟨(R u121 Z3055 121),Z5771,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z778,Z4334,Z7328,Z778⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5162 u84 84),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2409,Z5492,Z2409,Z2409⟩,⟨Z3415,Z6725,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,(R (R Z6759 u40 40) u104 104),(R u65 Z19 65)⟩,⟨Z811,(R Z4394 u93 93),Z7384,Z811⟩,⟨(R u65 Z1703 65),(R Z5195 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2444,(R Z5518 u93 93),Z2444,Z2444⟩⟩,⟨⟨Z247,Z3718,Z6871,Z247⟩,⟨Z1044,Z4662,Z7549,Z1044⟩,⟨(R (R Z1844 u40 40) u52 52),Z5280,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z2665,Z5588,Z2665,Z2665⟩⟩,⟨⟨Z440,Z3883,Z7055,Z440⟩,⟨Z1210,(R Z4974 u93 93),(R (R Z7726 u40 40) u104 104),Z1210⟩,⟨(R u121 Z2128 121),(R Z5360 u90 90),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2872,Z5679,Z2872,Z2872⟩⟩,⟨⟨(R Z650 u93 93),(R Z4262 u90 90),Z7223,(R Z650 u93 93)⟩,⟨(R Z1473 u61 61),(R Z5096 u84 84),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2269,(R Z5424 u93 93),Z2269,Z2269⟩,⟨Z3254,Z5804,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3524,Z6787,(R u1 Z36 1)⟩,⟨(R u65 Z854 65),Z4422,Z7438,(R u65 Z854 65)⟩,⟨Z1743,Z5215,Z1743,Z1743⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z5534 u93 93),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),Z3762,(R (R Z6912 u40 40) u104 104),(R u7 Z304 7)⟩,⟨(R u30 Z1087 30),(R Z4908 u84 84),(R Z7590 u28 28),(R u30 Z1087 30)⟩,⟨Z1905,Z5311,Z1905,Z1905⟩,⟨(R u116 (R Z2718 u84 84) 116),Z5605,(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩⟩,⟨⟨Z512,(R Z4065 u93 93),Z7100,Z512⟩,⟨(R u57 Z1248 57),Z4991,(R (R (R Z7759 u28 28) u40 40) u104 104),(R u57 Z1248 57)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5376 u90 90),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u57 Z2940 57),Z5696,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4288 u90 90),(R Z7254 u28 28),(R Z699 u94 94)⟩,⟨Z1564,(R Z5115 u84 84),Z1564,Z1564⟩,⟨(R u76 Z2286 76),Z5446,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3324,Z5832,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3575,Z6817,(R u65 Z68 65)⟩,⟨(R Z913 u84 84),Z4476,Z7485,(R Z913 u84 84)⟩,⟨Z1766,Z5235,Z1766,Z1766⟩,⟨(R u121 Z2550 121),(R Z5552 u93 93),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z329 71),Z3806,(R (R Z6966 u40 40) u104 104),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),Z4934,(R (R Z7618 u40 40) u104 104),(R u7 Z1135 7)⟩,⟨(R u118 Z1960 118),(R (R Z5327 u90 90) u93 93),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u126 (R u118 Z2803 118) 126),Z5627,(R u126 (R u118 Z2803 118) 126),(R u126 (R u118 Z2803 118) 126)⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4134 u84 84) u93 93),(R (R Z7147 u40 40) u104 104),(R u76 Z581 76)⟩,⟨(R Z1363 u28 28),(R Z5058 u84 84),(R (R Z7790 u40 40) u104 104),(R Z1363 u28 28)⟩,⟨Z2217,(R Z5392 u90 90),Z2217,Z2217⟩,⟨(R u57 Z3021 57),Z5748,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4307 u90 90),(R (R Z7302 u40 40) u104 104),(R u71 Z733 71)⟩,⟨Z1604,(R Z5138 u84 84),Z1604,Z1604⟩,⟨(R (R Z2342 u110 110) u125 125),Z5476,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3372,Z5856,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3653,(R (R (R Z6843 u28 28) u40 40) u104 104),(R Z162 u12 12)⟩,⟨Z958,Z4586,(R (R Z7517 u40 40) u104 104),Z958⟩,⟨Z1799,Z5252,Z1799,Z1799⟩,⟨Z2626,(R Z5568 u93 93),Z2626,Z2626⟩⟩,⟨⟨(R u71 Z366 71),Z3840,Z7023,(R u71 Z366 71)⟩,⟨(R u71 Z1172 71),(R Z4951 u90 90),Z7686,(R u71 Z1172 71)⟩,⟨(R Z2024 u104 104),(R Z5343 u90 90),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2831,Z5655,Z2831,Z2831⟩⟩,⟨⟨(R u76 Z597 76),(R Z4199 u93 93),(R (R Z7197 u40 40) u104 104),(R u76 Z597 76)⟩,⟨Z1389,(R (R Z5075 u84 84) u90 90),(R (R Z7843 u40 40) u104 104),Z1389⟩,⟨Z2241,(R Z5408 u90 90),Z2241,Z2241⟩,⟨(R u121 Z3059 121),Z5784,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z785 76),Z4348,(R (R Z7338 u40 40) u104 104),(R u76 Z785 76)⟩,⟨Z1659,(R Z5168 u84 84),Z1659,Z1659⟩,⟨Z2414,Z5498,Z2414,Z2414⟩,⟨Z3424,Z6732,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,Z6765,(R u65 Z23 65)⟩,⟨(R u1 Z825 1),(R Z4400 u93 93),Z7392,(R u1 Z825 1)⟩,⟨Z1713,(R Z5199 u90 90),Z1713,Z1713⟩,⟨Z2450,(R Z5522 u93 93),Z2450,Z2450⟩⟩,⟨⟨Z270,Z3729,(R (R Z6877 u40 40) u104 104),Z270⟩,⟨Z1050,Z4674,(R (R Z7560 u40 40) u104 104),Z1050⟩,⟨Z1853,Z5286,Z1853,Z1853⟩,⟨(R u116 Z2697 116),Z5592,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z460,(R Z3903 u84 84),Z7062,Z460⟩,⟨Z1223,(R Z4978 u93 93),(R Z7741 u28 28),Z1223⟩,⟨Z2145,(R Z5364 u90 90),Z2145,Z2145⟩,⟨Z2876,Z5683,Z2876,Z2876⟩⟩,⟨⟨Z654,(R Z4270 u90 90),Z7232,Z654⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5103 u84 84) u93 93),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2273,(R Z5428 u93 93),Z2273,Z2273⟩,⟨(R (R Z3258 u125 125) u128 128),Z5812,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3534,Z6799,(R u1 Z40 1)⟩,⟨Z868,Z4430,Z7455,Z868⟩,⟨Z1752,(R Z5223 u93 93),Z1752,Z1752⟩,⟨Z2507,(R Z5539 u93 93),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z316 7),Z3778,Z6921,(R u7 Z316 7)⟩,⟨Z1103,Z4922,(R Z7594 u28 28),Z1103⟩,⟨Z1920,(R Z5315 u90 90),Z1920,Z1920⟩,⟨Z2735,Z5610,Z2735,Z2735⟩⟩,⟨⟨Z519,Z4082,(R (R Z7113 u40 40) u104 104),Z519⟩,⟨(R u121 Z1277 121),Z5022,Z7770,(R u121 Z1277 121)⟩,⟨Z2196,(R Z5380 u90 90),Z2196,Z2196⟩,⟨(R u57 Z2947 57),Z5701,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4292 u90 90),Z7261,(R (R Z704 u94 94) u110 110)⟩,⟨Z1577,(R Z5119 u84 84),Z1577,Z1577⟩,⟨Z2295,Z5452,Z2295,Z2295⟩,⟨Z3328,Z5836,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z88,Z3609,(R (R Z6824 u40 40) u104 104),Z88⟩,⟨Z917,Z4490,Z7495,Z917⟩,⟨Z1771,Z5239,Z1771,Z1771⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5556 u93 93),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z333 71),Z3825,Z6986,(R u71 Z333 71)⟩,⟨(R u7 Z1143 7),(R Z4939 u90 90),(R (R Z7626 u40 40) u104 104),(R u7 Z1143 7)⟩,⟨(R u7 Z1990 7),(R (R Z5331 u90 90) u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u118 Z2812 118) 126),Z5633,(R u126 (R u118 Z2812 118) 126),(R u126 (R u118 Z2812 118) 126)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4147 u84 84),(R (R Z7163 u40 40) u104 104),(R u76 Z585 76)⟩,⟨Z1368,(R Z5062 u84 84),(R (R Z7803 u40 40) u104 104),Z1368⟩,⟨Z2223,(R Z5396 u90 90),Z2223,Z2223⟩,⟨(R u57 Z3031 57),Z5755,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4311 u90 90),Z7314,(R u71 Z742 71)⟩,⟨(R u30 Z1609 30),(R Z5145 u84 84),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R Z2347 u125 125),Z5481,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3382,Z5861,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3661,Z6848,(R Z166 u12 12)⟩,⟨(R Z967 u84 84),Z4598,(R Z7524 u28 28),(R Z967 u84 84)⟩,⟨Z1814,Z5258,Z1814,Z1814⟩,⟨(R Z2635 u52 52),(R Z5572 u93 93),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u1 Z389 1),Z3859,Z7031,(R u1 Z389 1)⟩,⟨Z1191,Z4959,(R (R Z7700 u40 40) u104 104),Z1191⟩,⟨(R u57 Z2091 57),(R Z5347 u90 90),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2843,Z5664,Z2843,Z2843⟩⟩,⟨⟨Z606,Z4229,Z7207,Z606⟩,⟨Z1393,(R (R Z5079 u84 84) u90 90),Z1393,Z1393⟩,⟨Z2245,(R Z5412 u90 90),Z2245,Z2245⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z5790,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z791 76),Z4362,Z7347,(R u76 Z791 76)⟩,⟨(R u1 Z1672 1),(R Z5180 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2428,Z5505,Z2428,Z2428⟩,⟨Z3430,Z6737,Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3447,Z6750,(R u1 Z6 1)⟩,⟨Z799,(R Z4376 u93 93),Z7364,Z799⟩,⟨(R u65 Z1689 65),(R Z5186 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2433,(R Z5511 u93 93),Z2433,Z2433⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3677,(R (R Z6858 u40 40) u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨Z976,Z4618,Z7533,Z976⟩,⟨Z1820,Z5270,Z1820,Z1820⟩,⟨(R u116 Z2644 116),(R Z5579 u93 93),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u65 Z418 65),Z3864,Z7042,(R u65 Z418 65)⟩,⟨Z1197,(R Z4967 u93 93),Z7712,Z1197⟩,⟨(R u121 Z2115 121),(R Z5352 u90 90),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2859,Z5671,Z2859,Z2859⟩⟩,⟨⟨Z623,(R Z4255 u90 90),Z7216,Z623⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5084 u84 84) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2254,(R Z5417 u90 90),Z2254,Z2254⟩,⟨(R u116 Z3117 116),Z5795,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3510,Z6773,(R u65 Z29 65)⟩,⟨(R u65 Z840 65),(R Z4408 u93 93),Z7408,(R u65 Z840 65)⟩,⟨Z1724,(R Z5204 u90 90),Z1724,Z1724⟩,⟨Z2461,(R Z5527 u93 93),Z2461,Z2461⟩⟩,⟨⟨Z290,Z3738,Z6887,Z290⟩,⟨Z1076,Z4708,(R (R Z7573 u40 40) u104 104),Z1076⟩,⟨(R Z1866 u104 104),Z5297,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u116 Z2706 116),Z5597,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u76 Z477 76),Z3967,Z7076,(R u76 Z477 76)⟩,⟨(R Z1231 u84 84),Z4984,(R (R (R Z7749 u28 28) u40 40) u104 104),(R Z1231 u84 84)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5369 u90 90),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R (R Z2903 u40 40) u52 52) u64 64),Z5688,(R (R (R Z2903 u40 40) u52 52) u64 64),(R (R (R Z2903 u40 40) u52 52) u64 64)⟩⟩,⟨⟨Z663,(R Z4279 u90 90),(R (R Z7243 u40 40) u104 104),Z663⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5108 u84 84) u93 93),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u76 Z2278 76),Z5435,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3317,Z5820,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3563,(R Z6808 u28 28),(R u1 Z45 1)⟩,⟨Z882,Z4446,(R (R Z7474 u40 40) u104 104),Z882⟩,⟨Z1759,(R Z5228 u93 93),Z1759,Z1759⟩,⟨(R u57 Z2521 57),(R Z5544 u93 93),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z321 71),Z3786,Z6940,(R u71 Z321 71)⟩,⟨Z1114,Z4927,Z7601,Z1114⟩,⟨Z1931,(R Z5320 u90 90),Z1931,Z1931⟩,⟨(R (R Z2744 u54 54) u61 61),Z5617,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4122 u84 84),(R Z7131 u28 28),(R u76 Z574 76)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5036,Z7779,(R (R Z1312 u28 28) u58 58)⟩,⟨Z2207,(R Z5385 u90 90),Z2207,Z2207⟩,⟨(R u121 Z2961 121),Z5714,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4298 u90 90),(R (R Z7278 u40 40) u104 104),(R u7 Z714 7)⟩,⟨Z1588,(R Z5126 u84 84),Z1588,Z1588⟩,⟨(R (R Z2319 u46 46) u61 61),Z5462,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3341,Z5846,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3627,Z6833,(R u71 (R u65 Z115 65) 71)⟩,⟨Z928,Z4512,Z7503,Z928⟩,⟨Z1782,Z5244,Z1782,Z1782⟩,⟨(R u116 Z2589 116),(R Z5561 u93 93),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 Z339 7),Z3830,Z7003,(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),(R Z4944 u90 90),(R Z7646 u28 28),(R u71 Z1158 71)⟩,⟨(R u7 Z1997 7),(R (R Z5336 u90 90) u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u118 Z2821 118),Z5640,(R u118 Z2821 118),(R u118 Z2821 118)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4170 u84 84),Z7176,(R u76 Z590 76)⟩,⟨Z1375,(R Z5067 u84 84),(R (R Z7818 u40 40) u104 104),Z1375⟩,⟨Z2232,(R Z5401 u90 90),Z2232,Z2232⟩,⟨(R u121 Z3046 121),Z5765,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z751 71),Z4328,Z7325,(R u71 Z751 71)⟩,⟨Z1640,(R Z5153 u84 84),Z1640,Z1640⟩,⟨Z2406,Z5487,Z2406,Z2406⟩,⟨Z3390,Z6717,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3472,Z6756,(R u1 Z15 1)⟩,⟨(R u76 Z803 76),(R Z4388 u93 93),Z7376,(R u76 Z803 76)⟩,⟨(R u65 Z1698 65),(R Z5191 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2439,(R Z5515 u93 93),Z2439,Z2439⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3712,Z6866,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z995 u28 28) u52 52),Z4646,(R (R Z7541 u40 40) u104 104),(R (R Z995 u28 28) u52 52)⟩,⟨(R (R Z1839 u40 40) u52 52),Z5276,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u116 Z2649 116),(R Z5584 u93 93),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u65 Z428 65),Z3880,Z7050,(R u65 Z428 65)⟩,⟨Z1203,(R Z4971 u93 93),(R (R Z7718 u40 40) u104 104),Z1203⟩,⟨(R u121 Z2123 121),(R Z5356 u90 90),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2866,Z5676,Z2866,Z2866⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4259 u90 90) u93 93),Z7220,(R Z646 u93 93)⟩,⟨Z1458,(R (R Z5088 u84 84) u93 93),Z1458,Z1458⟩,⟨(R Z2266 u12 12),(R Z5421 u93 93),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R (R Z3232 u61 61) u64 64),Z5800,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3519,Z6779,(R u65 Z33 65)⟩,⟨(R u65 Z849 65),(R Z4416 u93 93),(R (R Z7418 u40 40) u104 104),(R u65 Z849 65)⟩,⟨Z1731,(R Z5208 u93 93),Z1731,Z1731⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z5531 u93 93),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩⟩,⟨⟨Z295,Z3759,Z6905,Z295⟩,⟨(R u30 Z1081 30),(R Z4904 u84 84),Z7582,(R u30 Z1081 30)⟩,⟨Z1893,Z5304,Z1893,Z1893⟩,⟨(R u116 (R Z2715 u84 84) 116),Z5601,(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩⟩,⟨⟨Z493,(R Z4057 u90 90),Z7089,Z493⟩,⟨Z1235,Z4988,(R (R (R Z7754 u28 28) u40 40) u104 104),Z1235⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5373 u90 90),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u116 Z2911 116),Z5692,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z680,(R Z4284 u90 90),(R Z7250 u28 28),Z680⟩,⟨Z1557,(R (R Z5112 u84 84) u93 93),Z1557,Z1557⟩,⟨Z2282,Z5439,Z2282,Z2282⟩,⟨Z3321,Z5825,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3570,(R (R Z6813 u40 40) u104 104),(R u65 Z65 65)⟩,⟨Z909,Z4466,(R (R Z7480 u40 40) u104 104),Z909⟩,⟨Z1763,(R Z5232 u93 93),Z1763,Z1763⟩,⟨(R u121 Z2544 121),(R Z5549 u93 93),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z326 71),Z3801,Z6953,(R u71 Z326 71)⟩,⟨(R Z1123 u94 94),Z4931,(R (R Z7613 u40 40) u104 104),(R Z1123 u94 94)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5324 u90 90),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z2761,Z5624,Z2761,Z2761⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z4127 u84 84) u90 90),Z7139,(R u76 Z578 76)⟩,⟨Z1359,Z5042,Z7786,Z1359⟩,⟨Z2213,(R Z5389 u90 90),Z2213,Z2213⟩,⟨Z3018,Z5725,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z722 7),(R Z4303 u90 90),Z7287,(R u7 Z722 7)⟩,⟨(R Z1601 u93 93),(R Z5130 u84 84),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2334,Z5473,Z2334,Z2334⟩,⟨Z3355,Z5852,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z141,Z3647,(R Z6840 u28 28),Z141⟩,⟨Z942,Z4562,Z7513,Z942⟩,⟨Z1793,Z5248,Z1793,Z1793⟩,⟨(R u116 Z2602 116),(R Z5565 u93 93),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 Z362 71),Z3835,Z7016,(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),(R Z4948 u90 90),(R (R Z7673 u40 40) u104 104),(R u71 Z1167 71)⟩,⟨(R u71 Z2021 71),(R Z5340 u90 90),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2828,Z5647,Z2828,Z2828⟩⟩,⟨⟨(R u76 Z594 76),(R Z4190 u90 90),Z7185,(R u76 Z594 76)⟩,⟨Z1384,(R Z5071 u84 84),(R (R Z7833 u40 40) u104 104),Z1384⟩,⟨Z2238,(R Z5405 u90 90),Z2238,Z2238⟩,⟨(R u121 Z3056 121),Z5773,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R Z779 u12 12),Z4338,Z7332,(R Z779 u12 12)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5163 u84 84),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2411,Z5493,Z2411,Z2411⟩,⟨Z3417,(R (R Z6726 u40 40) u104 104),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3491,Z6760,(R u65 Z20 65)⟩,⟨(R u1 Z814 1),(R Z4396 u93 93),Z7387,(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),(R Z5196 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2446,(R Z5519 u93 93),Z2446,Z2446⟩⟩,⟨⟨Z263,Z3719,Z6873,Z263⟩,⟨Z1046,Z4666,(R (R Z7552 u40 40) u104 104),Z1046⟩,⟨Z1846,Z5282,Z1846,Z1846⟩,⟨(R u116 Z2693 116),Z5589,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z450,Z3884,Z7056,Z450⟩,⟨Z1212,(R Z4975 u93 93),Z7727,Z1212⟩,⟨Z2131,(R Z5361 u90 90),Z2131,Z2131⟩,⟨Z2873,Z5680,Z2873,Z2873⟩⟩,⟨⟨(R Z651 u93 93),(R Z4263 u90 90),Z7226,(R Z651 u93 93)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5097 u84 84),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2270,(R Z5425 u93 93),Z2270,Z2270⟩,⟨Z3255,Z5805,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3525,(R (R Z6788 u40 40) u104 104),(R u1 Z37 1)⟩,⟨(R u65 Z856 65),Z4423,(R (R Z7439 u40 40) u104 104),(R u65 Z856 65)⟩,⟨Z1746,Z5216,Z1746,Z1746⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z5535 u93 93),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z305 7),Z3763,Z6918,(R u7 Z305 7)⟩,⟨Z1088,(R Z4915 u84 84),(R Z7591 u28 28),Z1088⟩,⟨Z1911,Z5312,Z1911,Z1911⟩,⟨Z2719,Z5607,Z2719,Z2719⟩⟩,⟨⟨(R Z514 u12 12),(R Z4066 u93 93),Z7101,(R Z514 u12 12)⟩,⟨(R u57 Z1250 57),Z4998,(R (R (R Z7760 u28 28) u40 40) u104 104),(R u57 Z1250 57)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5377 u90 90),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u57 Z2941 57),Z5697,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4289 u90 90),Z7258,(R (R Z701 u94 94) u110 110)⟩,⟨Z1566,(R Z5116 u84 84),Z1566,Z1566⟩,⟨(R u76 Z2287 76),Z5447,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3325,Z5833,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3579,Z6818,(R u65 Z69 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4478,(R Z7491 u28 28),(R (R Z914 u84 84) u90 90)⟩,⟨Z1767,Z5236,Z1767,Z1767⟩,⟨(R u121 Z2551 121),(R Z5553 u93 93),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z330 71),Z3808,(R Z6972 u28 28),(R u71 Z330 71)⟩,⟨(R u7 Z1137 7),Z4936,Z7620,(R u7 Z1137 7)⟩,⟨(R u118 Z1969 118),(R (R Z5328 u90 90) u93 93),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u126 (R u118 Z2806 118) 126),Z5629,(R u126 (R u118 Z2806 118) 126),(R u126 (R u118 Z2806 118) 126)⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4136 u84 84) u93 93),(R (R Z7153 u40 40) u104 104),(R u76 Z582 76)⟩,⟨(R Z1364 u28 28),(R (R Z5059 u84 84) u93 93),Z7791,(R Z1364 u28 28)⟩,⟨Z2219,(R Z5393 u90 90),Z2219,Z2219⟩,⟨(R u57 Z3022 57),Z5749,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4308 u90 90),Z7307,(R u71 Z736 71)⟩,⟨(R Z1605 u93 93),(R Z5140 u84 84),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5477,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3373,Z5857,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3654,(R Z6844 u28 28),(R Z163 u12 12)⟩,⟨Z961,Z4590,Z7518,Z961⟩,⟨Z1805,Z5254,Z1805,Z1805⟩,⟨Z2629,(R Z5569 u93 93),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z368 71),Z3841,(R (R Z7027 u40 40) u104 104),(R u71 Z368 71)⟩,⟨(R u71 Z1174 71),(R Z4952 u93 93),(R Z7691 u28 28),(R u71 Z1174 71)⟩,⟨Z2083,(R Z5344 u90 90),Z2083,Z2083⟩,⟨Z2832,Z5656,Z2832,Z2832⟩⟩,⟨⟨(R u76 Z598 76),(R Z4200 u93 93),Z7202,(R u76 Z598 76)⟩,⟨Z1390,(R (R Z5076 u84 84) u90 90),(R (R Z7845 u40 40) u104 104),Z1390⟩,⟨Z2242,(R Z5409 u90 90),Z2242,Z2242⟩,⟨(R u121 Z3060 121),Z5785,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z787,Z4350,Z7339,Z787⟩,⟨(R u1 Z1663 1),(R Z5172 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2415,Z5500,Z2415,Z2415⟩,⟨Z3425,Z6734,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3501,Z6766,(R u65 Z25 65)⟩,⟨(R u1 Z827 1),(R Z4402 u93 93),Z7398,(R u1 Z827 1)⟩,⟨Z1717,(R Z5200 u90 90),Z1717,Z1717⟩,⟨Z2451,(R Z5523 u93 93),Z2451,Z2451⟩⟩,⟨⟨Z272,Z3732,Z6878,Z272⟩,⟨Z1053,Z4686,Z7561,Z1053⟩,⟨(R u116 Z1854 116),Z5288,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2698 116),Z5593,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R Z461 u12 12),(R Z3911 u90 90),(R (R Z7063 u40 40) u104 104),(R Z461 u12 12)⟩,⟨Z1224,Z4979,(R (R (R Z7743 u28 28) u40 40) u104 104),Z1224⟩,⟨Z2151,(R Z5365 u90 90),Z2151,Z2151⟩,⟨Z2878,Z5684,Z2878,Z2878⟩⟩,⟨⟨(R u30 Z655 30),(R Z4271 u90 90),(R (R Z7233 u40 40) u104 104),(R u30 Z655 30)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5104 u84 84) u93 93),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2274,(R Z5429 u93 93),Z2274,Z2274⟩,⟨(R (R Z3259 u125 125) u128 128),Z5813,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3545,Z6800,(R u1 Z41 1)⟩,⟨Z875,Z4434,(R (R Z7456 u40 40) u104 104),Z875⟩,⟨Z1753,(R Z5224 u93 93),Z1753,Z1753⟩,⟨(R u57 Z2509 57),(R Z5540 u93 93),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z317 7),Z3780,Z6926,(R u7 Z317 7)⟩,⟨Z1105,(R Z4923 u93 93),(R Z7596 u28 28),Z1105⟩,⟨Z1921,(R Z5316 u90 90),Z1921,Z1921⟩,⟨Z2738,Z5611,Z2738,Z2738⟩⟩,⟨⟨(R u76 Z522 76),Z4086,Z7122,(R u76 Z522 76)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5023,(R (R Z7771 u40 40) u104 104),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2198,(R Z5381 u90 90),Z2198,Z2198⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z5702,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z705,(R Z4294 u90 90),Z7262,Z705⟩,⟨Z1579,(R Z5120 u84 84),Z1579,Z1579⟩,⟨Z2306,Z5453,Z2306,Z2306⟩,⟨Z3333,Z5837,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3610,Z6825,(R u7 (R u1 Z89 1) 7)⟩,⟨Z919,Z4494,(R (R Z7496 u40 40) u104 104),Z919⟩,⟨Z1773,Z5240,Z1773,Z1773⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5557 u93 93),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z334,Z3826,(R (R Z6987 u40 40) u104 104),Z334⟩,⟨(R u7 Z1145 7),(R Z4940 u90 90),Z7627,(R u7 Z1145 7)⟩,⟨(R u7 Z1992 7),(R (R Z5332 u90 90) u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u118 Z2813 118) 126),Z5634,(R u126 (R u118 Z2813 118) 126),(R u126 (R u118 Z2813 118) 126)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4150 u84 84),(R (R Z7164 u40 40) u104 104),(R u76 Z586 76)⟩,⟨Z1369,(R Z5063 u84 84),Z7804,Z1369⟩,⟨Z2225,(R Z5397 u90 90),Z2225,Z2225⟩,⟨(R u57 Z3032 57),Z5757,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4314 u93 93),(R (R Z7315 u40 40) u104 104),(R u71 Z745 71)⟩,⟨Z1614,(R Z5148 u84 84),Z1614,Z1614⟩,⟨Z2401,Z5482,Z2401,Z2401⟩,⟨Z3384,Z5868,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3663,Z6850,(R u76 Z182 76)⟩,⟨(R Z968 u84 84),Z4602,(R Z7525 u28 28),(R Z968 u84 84)⟩,⟨Z1815,Z5261,Z1815,Z1815⟩,⟨(R Z2637 u52 52),(R Z5573 u93 93),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u1 Z392 1),Z3860,Z7037,(R u1 Z392 1)⟩,⟨Z1193,Z4960,Z7701,Z1193⟩,⟨(R u57 Z2093 57),(R Z5348 u90 90),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2848,Z5666,Z2848,Z2848⟩⟩,⟨⟨Z609,Z4230,Z7208,Z609⟩,⟨(R u76 Z1426 76),(R (R Z5080 u84 84) u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2247,(R Z5413 u90 90),Z2247,Z2247⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z5791,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z795 76),Z4366,(R (R Z7348 u40 40) u104 104),(R u76 Z795 76)⟩,⟨(R u1 Z1674 1),(R Z5181 u84 84),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2429,Z5507,Z2429,Z2429⟩,⟨Z3441,Z6741,Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3469,Z6751,(R u1 Z12 1)⟩,⟨Z800,(R Z4382 u93 93),(R (R Z7365 u40 40) u104 104),Z800⟩,⟨(R u65 Z1692 65),(R Z5187 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2434,(R Z5512 u93 93),Z2434,Z2434⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3707,Z6862,(R u7 (R u1 Z206 1) 7)⟩,⟨Z982,Z4620,(R (R Z7534 u40 40) u104 104),Z982⟩,⟨Z1822,Z5271,Z1822,Z1822⟩,⟨(R u116 Z2645 116),(R Z5580 u93 93),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u65 Z421 65),Z3866,Z7045,(R u65 Z421 65)⟩,⟨Z1199,(R Z4968 u93 93),(R (R Z7713 u40 40) u104 104),Z1199⟩,⟨(R u121 Z2117 121),(R Z5353 u90 90),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2860,Z5672,Z2860,Z2860⟩⟩,⟨⟨Z625,(R Z4256 u90 90),(R Z7217 u28 28),Z625⟩,⟨(R u30 Z1449 30),(R (R Z5085 u84 84) u90 90),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2256,(R Z5418 u93 93),Z2256,Z2256⟩,⟨(R (R Z3120 u122 122) u128 128),Z5796,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3512,(R (R Z6774 u40 40) u104 104),(R u65 Z30 65)⟩,⟨(R u65 Z843 65),(R Z4412 u93 93),Z7412,(R u65 Z843 65)⟩,⟨Z1725,(R Z5205 u90 90),Z1725,Z1725⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z5528 u93 93),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩⟩,⟨⟨Z291,Z3739,Z6895,Z291⟩,⟨Z1077,Z4720,Z7577,Z1077⟩,⟨Z1871,Z5300,Z1871,Z1871⟩,⟨(R u116 Z2709 116),Z5598,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4050 u84 84),(R (R Z7077 u40 40) u104 104),(R u76 Z479 76)⟩,⟨Z1232,Z4985,(R Z7750 u28 28),Z1232⟩,⟨Z2166,(R Z5370 u90 90),Z2166,Z2166⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),Z5689,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u30 Z664 30),(R Z4281 u90 90),Z7244,(R u30 Z664 30)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5109 u84 84) u93 93),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2279,Z5436,Z2279,Z2279⟩,⟨Z3318,Z5821,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3564,Z6809,(R u65 Z62 65)⟩,⟨Z885,Z4450,Z7476,Z885⟩,⟨Z1760,(R Z5229 u93 93),Z1760,Z1760⟩,⟨(R u57 Z2522 57),(R Z5546 u93 93),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z322 71),Z3787,(R (R Z6941 u40 40) u104 104),(R u71 Z322 71)⟩,⟨(R u118 Z1115 118),Z4928,Z7604,(R u118 Z1115 118)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5321 u90 90),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u118 Z2748 118),Z5618,(R u118 Z2748 118),(R u118 Z2748 118)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4123 u84 84),(R (R (R Z7132 u28 28) u40 40) u104 104),(R u76 Z575 76)⟩,⟨Z1341,Z5038,(R (R Z7782 u40 40) u104 104),Z1341⟩,⟨Z2209,(R Z5386 u90 90),Z2209,Z2209⟩,⟨(R u121 Z2962 121),Z5719,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4299 u90 90),Z7279,(R u7 Z716 7)⟩,⟨Z1589,(R Z5127 u84 84),Z1589,Z1589⟩,⟨(R (R Z2320 u46 46) u61 61),Z5466,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3351,Z5848,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3642,(R (R Z6834 u40 40) u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨Z932,Z4531,Z7505,Z932⟩,⟨Z1787,Z5245,Z1787,Z1787⟩,⟨(R u116 Z2590 116),(R Z5562 u93 93),(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u7 Z340 7),Z3831,(R (R Z7004 u40 40) u104 104),(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),(R Z4945 u90 90),(R (R (R Z7647 u28 28) u40 40) u104 104),(R u71 Z1161 71)⟩,⟨(R u71 Z2016 71),(R (R Z5337 u90 90) u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2825,Z5642,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z591 76),(R Z4178 u84 84),Z7177,(R u76 Z591 76)⟩,⟨Z1376,(R Z5068 u84 84),(R (R Z7823 u40 40) u104 104),Z1376⟩,⟨Z2233,(R Z5402 u90 90),Z2233,Z2233⟩,⟨(R u121 Z3047 121),Z5768,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z758,Z4330,Z7326,Z758⟩,⟨Z1649,(R Z5157 u84 84),Z1649,Z1649⟩,⟨Z2407,Z5488,Z2407,Z2407⟩,⟨Z3412,Z6718,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3475,Z6757,(R u1 Z16 1)⟩,⟨Z804,(R Z4390 u93 93),(R (R Z7378 u40 40) u104 104),Z804⟩,⟨(R u65 Z1700 65),(R Z5193 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2441,(R Z5516 u93 93),Z2441,Z2441⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3713,(R (R Z6869 u40 40) u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,Z4650,Z7546,Z1023⟩,⟨(R Z1842 u52 52),Z5278,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2655,(R Z5586 u93 93),Z2655,Z2655⟩⟩,⟨⟨(R u65 Z430 65),Z3881,Z7052,(R u65 Z430 65)⟩,⟨Z1205,(R Z4972 u93 93),(R (R Z7723 u40 40) u104 104),Z1205⟩,⟨(R u121 Z2125 121),(R Z5357 u90 90),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2868,Z5677,Z2868,Z2868⟩⟩,⟨⟨Z647,(R (R Z4260 u90 90) u93 93),Z7221,Z647⟩,⟨Z1461,(R Z5089 u84 84),Z1461,Z1461⟩,⟨(R Z2267 u12 12),(R Z5422 u93 93),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R (R Z3233 u61 61) u64 64),Z5801,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3521,Z6780,(R u65 Z34 65)⟩,⟨(R u65 Z851 65),(R Z4418 u93 93),Z7419,(R u65 Z851 65)⟩,⟨Z1732,Z5209,Z1732,Z1732⟩,⟨Z2487,(R Z5532 u93 93),Z2487,Z2487⟩⟩,⟨⟨Z296,Z3760,Z6906,Z296⟩,⟨Z1082,(R (R Z4905 u84 84) u90 90),(R (R Z7583 u40 40) u104 104),Z1082⟩,⟨Z1897,Z5306,Z1897,Z1897⟩,⟨(R u116 (R Z2716 u84 84) 116),Z5602,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨Z505,(R Z4058 u90 90),(R (R Z7090 u40 40) u104 104),Z505⟩,⟨(R u57 Z1239 57),Z4989,(R Z7755 u28 28),(R u57 Z1239 57)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5374 u90 90),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u118 (R u116 Z2917 116) 118),Z5693,(R u118 (R u116 Z2917 116) 118),(R u118 (R u116 Z2917 116) 118)⟩⟩,⟨⟨Z683,(R Z4286 u90 90),(R Z7251 u28 28),Z683⟩,⟨Z1560,(R (R Z5113 u84 84) u93 93),Z1560,Z1560⟩,⟨(R u76 Z2283 76),Z5440,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3322,Z5827,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3572,Z6814,(R u65 Z66 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4472,(R (R Z7482 u40 40) u104 104),(R (R Z911 u84 84) u90 90)⟩,⟨Z1764,(R Z5233 u93 93),Z1764,Z1764⟩,⟨(R u121 Z2547 121),(R Z5550 u93 93),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z327 71),Z3803,(R (R Z6954 u40 40) u104 104),(R u71 Z327 71)⟩,⟨Z1129,Z4932,Z7614,Z1129⟩,⟨(R u118 Z1956 118),(R Z5325 u90 90),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R Z2771 u125 125),Z5625,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z4128 u84 84) u90 90),(R (R Z7140 u40 40) u104 104),(R u76 Z579 76)⟩,⟨Z1361,Z5046,(R (R Z7787 u40 40) u104 104),Z1361⟩,⟨Z2214,(R Z5390 u90 90),Z2214,Z2214⟩,⟨(R u57 Z3019 57),Z5736,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4304 u90 90),Z7293,(R u7 Z723 7)⟩,⟨(R Z1602 u93 93),(R Z5132 u84 84),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2336,Z5474,Z2336,Z2336⟩,⟨Z3357,Z5853,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z157,Z3649,(R Z6841 u28 28),Z157⟩,⟨Z943,Z4570,Z7515,Z943⟩,⟨Z1796,Z5249,Z1796,Z1796⟩,⟨Z2613,(R Z5566 u93 93),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z363 71),Z3837,(R (R Z7017 u40 40) u104 104),(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),(R Z4949 u90 90),(R (R Z7678 u40 40) u104 104),(R u71 Z1169 71)⟩,⟨(R u71 Z2022 71),(R Z5341 u90 90),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2829,Z5649,Z2829,Z2829⟩⟩,⟨⟨(R u76 Z595 76),(R Z4191 u90 90),Z7187,(R u76 Z595 76)⟩,⟨Z1385,(R Z5072 u84 84),(R (R Z7834 u40 40) u104 104),Z1385⟩,⟨Z2239,(R Z5406 u90 90),Z2239,Z2239⟩,⟨(R u121 Z3057 121),Z5776,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z780 u12 12),Z4340,Z7335,(R Z780 u12 12)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5165 u84 84),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2412,Z5494,Z2412,Z2412⟩,⟨Z3418,Z6730,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,Z6761,(R u65 Z21 65)⟩,⟨(R u1 Z817 1),(R Z4398 u93 93),(R (R Z7389 u40 40) u104 104),(R u1 Z817 1)⟩,⟨Z1706,(R Z5197 u90 90),Z1706,Z1706⟩,⟨Z2448,(R Z5520 u93 93),Z2448,Z2448⟩⟩,⟨⟨Z268,Z3722,(R (R Z6874 u40 40) u104 104),Z268⟩,⟨Z1047,Z4670,(R (R Z7557 u40 40) u104 104),Z1047⟩,⟨(R u116 Z1847 116),Z5284,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2694 116),Z5590,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z458,Z3885,Z7057,Z458⟩,⟨Z1217,(R Z4976 u93 93),(R Z7735 u28 28),Z1217⟩,⟨Z2136,(R Z5362 u90 90),Z2136,Z2136⟩,⟨Z2874,Z5681,Z2874,Z2874⟩⟩,⟨⟨Z652,(R Z4266 u90 90),Z7227,Z652⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5101 u84 84),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2271,(R Z5426 u93 93),Z2271,Z2271⟩,⟨Z3256,Z5806,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3528,Z6795,(R u1 Z38 1)⟩,⟨Z859,Z4425,(R Z7447 u28 28),Z859⟩,⟨Z1749,Z5221,Z1749,Z1749⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z5536 u93 93),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩⟩,⟨⟨(R u7 Z314 7),Z3775,Z6919,(R u7 Z314 7)⟩,⟨(R u30 Z1090 30),(R Z4916 u84 84),(R (R (R Z7592 u28 28) u40 40) u104 104),(R u30 Z1090 30)⟩,⟨Z1914,(R (R Z5313 u90 90) u93 93),Z1914,Z1914⟩,⟨Z2731,Z5608,Z2731,Z2731⟩⟩,⟨⟨(R Z515 u12 12),(R Z4067 u93 93),(R (R Z7102 u40 40) u104 104),(R Z515 u12 12)⟩,⟨(R u57 Z1251 57),Z5015,(R (R (R Z7762 u28 28) u40 40) u104 104),(R u57 Z1251 57)⟩,⟨Z2189,(R Z5378 u90 90),Z2189,Z2189⟩,⟨(R u57 Z2945 57),Z5698,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4290 u90 90),Z7259,(R (R Z702 u94 94) u110 110)⟩,⟨Z1572,(R Z5117 u84 84),Z1572,Z1572⟩,⟨(R u76 Z2288 76),Z5448,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3326,Z5834,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3591,Z6821,(R u65 Z70 65)⟩,⟨(R Z915 u90 90),Z4484,Z7493,(R Z915 u90 90)⟩,⟨Z1768,Z5237,Z1768,Z1768⟩,⟨Z2556,(R Z5554 u93 93),Z2556,Z2556⟩⟩,⟨⟨(R u71 Z331 71),Z3809,Z6976,(R u71 Z331 71)⟩,⟨(R u7 Z1139 7),(R Z4937 u90 90),(R (R Z7623 u40 40) u104 104),(R u7 Z1139 7)⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R Z5329 u90 90) u93 93),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u126 (R u118 Z2807 118) 126),Z5631,(R u126 (R u118 Z2807 118) 126),(R u126 (R u118 Z2807 118) 126)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4138 u84 84),Z7155,(R u76 Z583 76)⟩,⟨(R Z1365 u28 28),(R Z5060 u84 84),(R (R Z7798 u40 40) u104 104),(R Z1365 u28 28)⟩,⟨Z2220,(R Z5394 u90 90),Z2220,Z2220⟩,⟨(R u57 Z3029 57),Z5752,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4309 u90 90),Z7309,(R u71 Z739 71)⟩,⟨Z1606,(R Z5142 u84 84),Z1606,Z1606⟩,⟨(R (R Z2345 u110 110) u125 125),Z5479,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3375,Z5858,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z164,Z3656,(R Z6845 u28 28),Z164⟩,⟨(R Z964 u84 84),Z4594,Z7519,(R Z964 u84 84)⟩,⟨Z1808,Z5256,Z1808,Z1808⟩,⟨Z2632,(R Z5570 u93 93),Z2632,Z2632⟩⟩,⟨⟨(R Z386 u104 104),Z3854,(R (R Z7028 u40 40) u104 104),(R Z386 u104 104)⟩,⟨(R u71 Z1175 71),Z4953,(R (R (R Z7692 u28 28) u40 40) u104 104),(R u71 Z1175 71)⟩,⟨(R u57 Z2086 57),(R Z5345 u90 90),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2834,Z5660,Z2834,Z2834⟩⟩,⟨⟨Z599,Z4206,Z7204,Z599⟩,⟨Z1391,(R (R Z5077 u84 84) u90 90),(R (R Z7847 u40 40) u104 104),Z1391⟩,⟨Z2243,(R Z5410 u90 90),Z2243,Z2243⟩,⟨Z3071,Z5788,Z3071,Z3071⟩⟩,⟨⟨Z788,Z4356,Z7344,Z788⟩,⟨(R u1 Z1666 1),(R Z5176 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2418,Z5502,Z2418,Z2418⟩,⟨Z3427,Z6735,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3503,Z6767,(R u65 Z26 65)⟩,⟨(R u1 Z828 1),(R Z4403 u93 93),Z7400,(R u1 Z828 1)⟩,⟨Z1718,(R Z5201 u90 90),Z1718,Z1718⟩,⟨Z2452,(R Z5524 u93 93),Z2452,Z2452⟩⟩,⟨⟨Z284,Z3733,Z6880,Z284⟩,⟨(R Z1070 u93 93),Z4698,Z7563,(R Z1070 u93 93)⟩,⟨(R u116 Z1858 116),Z5289,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2700 116),Z5594,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R Z462 u12 12),(R Z3919 u93 93),Z7064,(R Z462 u12 12)⟩,⟨Z1228,Z4980,(R Z7745 u28 28),Z1228⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5366 u90 90),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),Z5685,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z657,(R Z4274 u90 90),Z7234,Z657⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5105 u84 84) u93 93),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u76 Z2275 76),Z5431,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R (R Z3260 u125 125) u128 128),Z5817,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3546,(R (R Z6801 u40 40) u104 104),(R u1 Z42 1)⟩,⟨Z877,Z4438,(R (R Z7463 u40 40) u104 104),Z877⟩,⟨Z1755,(R Z5225 u93 93),Z1755,Z1755⟩,⟨(R u57 Z2512 57),(R Z5541 u93 93),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z318 71),Z3782,(R (R Z6927 u40 40) u104 104),(R u71 Z318 71)⟩,⟨(R u118 Z1106 118),Z4924,Z7598,(R u118 Z1106 118)⟩,⟨Z1922,(R Z5317 u90 90),Z1922,Z1922⟩,⟨(R (R Z2740 u54 54) u61 61),Z5614,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z529 76),Z4094,(R (R Z7123 u40 40) u104 104),(R u76 Z529 76)⟩,⟨(R u30 Z1294 30),Z5025,Z7776,(R u30 Z1294 30)⟩,⟨Z2200,(R Z5382 u90 90),Z2200,Z2200⟩,⟨(R u121 Z2955 121),Z5703,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4295 u90 90),(R (R Z7267 u40 40) u104 104),(R u7 Z707 7)⟩,⟨Z1584,(R Z5121 u84 84),Z1584,Z1584⟩,⟨Z2310,Z5455,Z2310,Z2310⟩,⟨Z3335,Z5838,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3611,(R Z6829 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z921,Z4502,Z7497,Z921⟩,⟨Z1776,Z5241,Z1776,Z1776⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z5558 u93 93),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u7 Z335 7),Z3827,(R Z6995 u28 28),(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),(R Z4941 u90 90),Z7631,(R u7 Z1146 7)⟩,⟨(R u7 Z1993 7),(R (R Z5333 u90 90) u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u118 Z2815 118) 126),Z5635,(R u126 (R u118 Z2815 118) 126),(R u126 (R u118 Z2815 118) 126)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4154 u84 84),(R (R Z7166 u40 40) u104 104),(R u76 Z587 76)⟩,⟨Z1372,(R Z5064 u84 84),(R (R Z7808 u40 40) u104 104),Z1372⟩,⟨Z2226,(R Z5398 u90 90),Z2226,Z2226⟩,⟨(R u57 Z3033 57),Z5758,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4316 u93 93),Z7316,(R u71 Z746 71)⟩,⟨(R u30 Z1620 30),(R Z5149 u84 84),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2402,Z5483,Z2402,Z2402⟩,⟨Z3385,Z5871,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3671,(R (R Z6851 u40 40) u104 104),(R u76 Z185 76)⟩,⟨Z969,Z4608,(R (R (R Z7526 u28 28) u40 40) u104 104),Z969⟩,⟨Z1816,Z5262,Z1816,Z1816⟩,⟨(R Z2638 u52 52),(R Z5574 u93 93),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u1 Z398 1),Z3861,Z7039,(R u1 Z398 1)⟩,⟨Z1194,Z4962,Z7702,Z1194⟩,⟨(R u57 Z2095 57),(R Z5349 u90 90),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2851,Z5667,Z2851,Z2851⟩⟩,⟨⟨Z611,Z4231,Z7209,Z611⟩,⟨Z1427,(R (R Z5081 u84 84) u90 90),Z1427,Z1427⟩,⟨Z2248,(R Z5414 u90 90),Z2248,Z2248⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z5792,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z796 76),(R Z4370 u93 93),Z7349,(R u76 Z796 76)⟩,⟨(R u1 Z1675 1),(R Z5182 u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2430,Z5508,Z2430,Z2430⟩,⟨Z3443,Z6742,Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3470,Z6752,(R u1 Z13 1)⟩,⟨(R u76 Z801 76),(R Z4384 u93 93),Z7367,(R u76 Z801 76)⟩,⟨(R u65 Z1694 65),(R Z5188 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2435,(R Z5513 u93 93),Z2435,Z2435⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3708,Z6863,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z992 u28 28) u52 52),Z4624,Z7535,(R (R Z992 u28 28) u52 52)⟩,⟨Z1827,Z5272,Z1827,Z1827⟩,⟨(R u116 Z2646 116),(R Z5582 u93 93),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u65 Z422 65),Z3868,Z7047,(R u65 Z422 65)⟩,⟨Z1200,(R Z4969 u93 93),Z7714,Z1200⟩,⟨(R u121 Z2119 121),(R Z5354 u90 90),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2862,Z5673,Z2862,Z2862⟩⟩,⟨⟨Z629,(R (R Z4257 u90 90) u93 93),Z7218,Z629⟩,⟨(R u30 Z1450 30),(R (R Z5086 u84 84) u90 90),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2259,(R Z5419 u93 93),Z2259,Z2259⟩,⟨Z3211,Z5798,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3515,Z6775,(R u65 Z31 65)⟩,⟨(R u65 Z845 65),(R Z4413 u93 93),Z7416,(R u65 Z845 65)⟩,⟨Z1726,(R Z5206 u90 90),Z1726,Z1726⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5529 u93 93),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨Z293,Z3756,(R (R Z6896 u40 40) u104 104),Z293⟩,⟨(R u30 Z1078 30),Z4726,(R Z7578 u28 28),(R u30 Z1078 30)⟩,⟨Z1873,Z5301,Z1873,Z1873⟩,⟨(R u116 Z2713 116),Z5599,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u76 Z481 76),Z4053,Z7082,(R u76 Z481 76)⟩,⟨(R Z1233 u84 84),Z4986,(R Z7751 u28 28),(R Z1233 u84 84)⟩,⟨Z2171,(R Z5371 u90 90),Z2171,Z2171⟩,⟨(R u118 (R u116 Z2905 116) 118),Z5690,(R u118 (R u116 Z2905 116) 118),(R u118 (R u116 Z2905 116) 118)⟩⟩,⟨⟨(R u30 Z666 30),(R Z4282 u90 90),Z7245,(R u30 Z666 30)⟩,⟨Z1553,(R (R Z5110 u84 84) u93 93),Z1553,Z1553⟩,⟨Z2280,Z5437,Z2280,Z2280⟩,⟨Z3319,Z5822,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3568,Z6811,(R u65 Z63 65)⟩,⟨Z887,Z4458,Z7478,Z887⟩,⟨Z1761,(R Z5230 u93 93),Z1761,Z1761⟩,⟨(R u121 Z2535 121),(R Z5547 u93 93),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z324 71),Z3789,Z6948,(R u71 Z324 71)⟩,⟨(R u118 Z1118 118),Z4929,Z7606,(R u118 Z1118 118)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5322 u90 90),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u118 Z2749 118),Z5619,(R u118 Z2749 118),(R u118 Z2749 118)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4124 u84 84),(R Z7134 u28 28),(R u76 Z576 76)⟩,⟨Z1353,Z5039,Z7783,Z1353⟩,⟨Z2210,(R Z5387 u90 90),Z2210,Z2210⟩,⟨(R u121 Z2963 121),Z5723,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4300 u90 90),(R (R Z7283 u40 40) u104 104),(R u7 Z719 7)⟩,⟨Z1598,(R Z5128 u84 84),Z1598,Z1598⟩,⟨(R Z2321 u61 61),Z5469,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3352,Z5849,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3644,Z6835,(R u71 (R u65 Z126 65) 71)⟩,⟨Z938,Z4539,(R (R Z7507 u40 40) u104 104),Z938⟩,⟨Z1788,Z5246,Z1788,Z1788⟩,⟨(R u118 (R u116 Z2598 116) 118),(R Z5563 u93 93),(R u118 (R u116 Z2598 116) 118),(R u118 (R u116 Z2598 116) 118)⟩⟩,⟨⟨(R u7 Z342 7),Z3832,Z7010,(R u7 Z342 7)⟩,⟨(R u71 Z1163 71),(R Z4946 u90 90),Z7654,(R u71 Z1163 71)⟩,⟨(R u71 Z2018 71),(R (R Z5338 u90 90) u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2826,Z5644,Z2826,Z2826⟩⟩,⟨⟨(R u76 Z592 76),(R Z4182 u84 84),Z7179,(R u76 Z592 76)⟩,⟨Z1378,(R Z5069 u84 84),(R (R Z7824 u40 40) u104 104),Z1378⟩,⟨Z2236,(R Z5403 u90 90),Z2236,Z2236⟩,⟨(R u121 Z3048 121),Z5770,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z774,Z4332,(R (R Z7327 u40 40) u104 104),Z774⟩,⟨(R Z1653 u94 94),(R Z5158 u84 84),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2408,Z5490,Z2408,Z2408⟩,⟨Z3413,Z6720,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3477,Z6758,(R u1 Z18 1)⟩,⟨Z808,(R Z4392 u93 93),(R (R Z7383 u40 40) u104 104),Z808⟩,⟨(R u65 Z1701 65),(R (R Z5194 u90 90) u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2443,(R Z5517 u93 93),Z2443,Z2443⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3716,Z6870,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1032,Z4654,(R (R Z7547 u40 40) u104 104),Z1032⟩,⟨(R (R Z1843 u40 40) u52 52),Z5279,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨Z2658,Z5587,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z431 65),Z3882,Z7054,(R u65 Z431 65)⟩,⟨Z1207,(R Z4973 u93 93),(R (R Z7724 u40 40) u104 104),Z1207⟩,⟨(R u121 Z2126 121),(R Z5359 u90 90),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2869,Z5678,Z2869,Z2869⟩⟩,⟨⟨(R Z649 u93 93),(R Z4261 u90 90),(R (R Z7222 u40 40) u104 104),(R Z649 u93 93)⟩,⟨Z1464,(R Z5093 u84 84),Z1464,Z1464⟩,⟨(R Z2268 u12 12),(R Z5423 u93 93),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R (R Z3234 u61 61) u64 64),Z5803,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3522,Z6782,Z35⟩,⟨(R u65 Z853 65),Z4421,Z7428,(R u65 Z853 65)⟩,⟨Z1740,Z5213,Z1740,Z1740⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z5533 u93 93),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩⟩,⟨⟨Z298,Z3761,Z6911,Z298⟩,⟨(R u30 Z1084 30),(R (R Z4907 u84 84) u93 93),Z7584,(R u30 Z1084 30)⟩,⟨Z1902,Z5307,Z1902,Z1902⟩,⟨(R u116 (R Z2717 u84 84) 116),Z5604,(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩⟩,⟨⟨Z509,(R Z4060 u90 90),Z7096,Z509⟩,⟨(R u57 Z1242 57),Z4990,(R Z7756 u28 28),(R u57 Z1242 57)⟩,⟨(R Z2186 u122 122),(R Z5375 u90 90),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z2939 57),Z5694,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z689,(R Z4287 u90 90),(R (R (R Z7252 u28 28) u40 40) u104 104),Z689⟩,⟨Z1562,(R (R Z5114 u84 84) u93 93),Z1562,Z1562⟩,⟨(R u76 Z2284 76),Z5444,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3323,Z5829,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3574,Z6815,(R u65 Z67 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4474,Z7483,(R (R Z912 u84 84) u90 90)⟩,⟨Z1765,(R Z5234 u93 93),Z1765,Z1765⟩,⟨(R u121 Z2548 121),(R Z5551 u93 93),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z328 71),Z3805,Z6965,(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),Z4933,Z7615,(R u7 Z1132 7)⟩,⟨Z1957,(R Z5326 u90 90),Z1957,Z1957⟩,⟨(R u126 (R u118 Z2800 118) 126),Z5626,(R u126 (R u118 Z2800 118) 126),(R u126 (R u118 Z2800 118) 126)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4130 u84 84),Z7146,(R u76 Z580 76)⟩,⟨(R Z1362 u28 28),(R (R Z5057 u84 84) u90 90),(R (R Z7788 u40 40) u104 104),(R Z1362 u28 28)⟩,⟨Z2216,(R Z5391 u90 90),Z2216,Z2216⟩,⟨(R u57 Z3020 57),Z5740,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4306 u90 90),Z7301,(R u7 Z725 7)⟩,⟨(R Z1603 u93 93),(R Z5134 u84 84),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2339,Z5475,Z2339,Z2339⟩,⟨Z3359,Z5854,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z160,Z3651,(R Z6842 u28 28),Z160⟩,⟨Z954,Z4582,Z7516,Z954⟩,⟨Z1797,Z5250,Z1797,Z1797⟩,⟨Z2625,(R Z5567 u93 93),Z2625,Z2625⟩⟩,⟨⟨(R u71 Z365 71),Z3839,(R (R Z7022 u40 40) u104 104),(R u71 Z365 71)⟩,⟨(R u71 Z1171 71),(R Z4950 u90 90),(R (R Z7679 u40 40) u104 104),(R u71 Z1171 71)⟩,⟨(R u71 Z2023 71),(R Z5342 u90 90),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2830,Z5651,Z2830,Z2830⟩⟩,⟨⟨(R u76 Z596 76),(R Z4192 u90 90),Z7196,(R u76 Z596 76)⟩,⟨Z1388,(R (R (R Z5074 u84 84) u90 90) u93 93),(R (R Z7836 u40 40) u104 104),Z1388⟩,⟨Z2240,(R Z5407 u90 90),Z2240,Z2240⟩,⟨(R u121 Z3058 121),Z5782,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z783 u12 12),Z4342,Z7337,(R Z783 u12 12)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5166 u84 84),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2413,Z5495,Z2413,Z2413⟩,⟨Z3422,Z6731,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,Z6763,(R u65 Z22 65)⟩,⟨(R u1 Z823 1),(R Z4399 u93 93),(R (R Z7391 u40 40) u104 104),(R u1 Z823 1)⟩,⟨Z1712,(R Z5198 u90 90),Z1712,Z1712⟩,⟨Z2449,(R Z5521 u93 93),Z2449,Z2449⟩⟩,⟨⟨Z269,Z3725,(R (R Z6875 u40 40) u104 104),Z269⟩,⟨Z1049,Z4672,(R (R Z7558 u40 40) u104 104),Z1049⟩,⟨(R u116 Z1852 116),Z5285,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2695 116),Z5591,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z459,Z3886,Z7060,Z459⟩,⟨Z1222,(R Z4977 u93 93),(R (R (R Z7736 u28 28) u40 40) u104 104),Z1222⟩,⟨Z2140,(R Z5363 u90 90),Z2140,Z2140⟩,⟨Z2875,Z5682,Z2875,Z2875⟩⟩,⟨⟨Z653,(R Z4267 u90 90),Z7230,Z653⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5102 u84 84) u93 93),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u76 Z2272 76),(R Z5427 u93 93),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3257,Z5810,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3530,(R Z6796 u28 28),(R u1 Z39 1)⟩,⟨Z864,Z4427,(R (R (R Z7448 u28 28) u40 40) u104 104),Z864⟩,⟨Z1751,(R Z5222 u93 93),Z1751,Z1751⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z5538 u93 93),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),Z3776,Z6920,(R u7 Z315 7)⟩,⟨(R Z1099 u54 54),(R Z4921 u90 90),(R Z7593 u28 28),(R Z1099 u54 54)⟩,⟨Z1919,(R Z5314 u90 90),Z1919,Z1919⟩,⟨Z2732,Z5609,Z2732,Z2732⟩⟩,⟨⟨(R Z518 u12 12),(R Z4068 u93 93),Z7112,(R Z518 u12 12)⟩,⟨(R u121 Z1276 121),Z5017,(R Z7763 u28 28),(R u121 Z1276 121)⟩,⟨Z2194,(R Z5379 u90 90),Z2194,Z2194⟩,⟨(R u57 Z2946 57),Z5699,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4291 u90 90),(R (R Z7260 u40 40) u104 104),(R (R Z703 u94 94) u110 110)⟩,⟨Z1574,(R Z5118 u84 84),Z1574,Z1574⟩,⟨Z2289,Z5450,Z2289,Z2289⟩,⟨Z3327,Z5835,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3608,Z6823,(R u65 Z71 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4486,Z7494,(R (R Z916 u84 84) u90 90)⟩,⟨Z1770,Z5238,Z1770,Z1770⟩,⟨Z2560,(R Z5555 u93 93),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z332 71),Z3823,(R Z6982 u28 28),(R u71 Z332 71)⟩,⟨(R u7 Z1141 7),(R (R Z4938 u90 90) u93 93),(R (R Z7624 u40 40) u104 104),(R u7 Z1141 7)⟩,⟨Z1977,(R (R Z5330 u90 90) u93 93),Z1977,Z1977⟩,⟨(R u126 (R u118 Z2809 118) 126),Z5632,(R u126 (R u118 Z2809 118) 126),(R u126 (R u118 Z2809 118) 126)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4142 u84 84),(R (R Z7158 u40 40) u104 104),(R u76 Z584 76)⟩,⟨(R Z1366 u28 28),(R Z5061 u84 84),Z7799,(R Z1366 u28 28)⟩,⟨Z2221,(R Z5395 u90 90),Z2221,Z2221⟩,⟨(R u57 Z3030 57),Z5753,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4310 u90 90),Z7311,(R u71 Z740 71)⟩,⟨(R u30 Z1608 30),(R Z5144 u84 84),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5480,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3378,Z5859,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3658,(R Z6847 u28 28),(R Z165 u12 12)⟩,⟨(R Z966 u84 84),Z4596,(R Z7523 u28 28),(R Z966 u84 84)⟩,⟨Z1813,Z5257,Z1813,Z1813⟩,⟨(R Z2634 u52 52),(R Z5571 u93 93),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z387,Z3858,(R (R Z7030 u40 40) u104 104),Z387⟩,⟨Z1182,Z4957,Z7699,Z1182⟩,⟨(R u57 Z2089 57),(R Z5346 u90 90),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2836,Z5662,Z2836,Z2836⟩⟩,⟨⟨Z602,Z4211,Z7206,Z602⟩,⟨Z1392,(R (R Z5078 u84 84) u90 90),Z1392,Z1392⟩,⟨Z2244,(R Z5411 u90 90),Z2244,Z2244⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z5789,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z790 76),Z4358,Z7345,(R u76 Z790 76)⟩,⟨(R u1 Z1668 1),(R Z5178 u84 84),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2420,Z5503,Z2420,Z2420⟩,⟨Z3428,Z6736,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3505,Z6768,(R u65 Z27 65)⟩,⟨(R u1 Z830 1),(R Z4404 u93 93),Z7405,(R u1 Z830 1)⟩,⟨Z1720,(R Z5202 u90 90),Z1720,Z1720⟩,⟨Z2453,(R Z5525 u93 93),Z2453,Z2453⟩⟩,⟨⟨Z287,Z3735,Z6884,Z287⟩,⟨(R Z1073 u93 93),Z4702,Z7570,(R Z1073 u93 93)⟩,⟨(R u116 Z1860 116),Z5292,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2703 116),Z5595,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u76 Z467 76),Z3939,Z7067,(R u76 Z467 76)⟩,⟨(R Z1229 u84 84),Z4981,(R Z7747 u28 28),(R Z1229 u84 84)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5367 u90 90),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z5686,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u30 Z658 30),(R Z4275 u90 90),Z7241,(R u30 Z658 30)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5106 u84 84) u93 93),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2276,Z5433,Z2276,Z2276⟩,⟨(R (R Z3261 u125 125) u128 128),Z5818,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3547,Z6802,(R u1 Z43 1)⟩,⟨Z879,Z4440,Z7468,Z879⟩,⟨Z1756,(R Z5226 u93 93),Z1756,Z1756⟩,⟨(R u57 Z2516 57),(R Z5542 u93 93),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 Z319 71),Z3783,Z6931,(R u71 Z319 71)⟩,⟨Z1108,Z4925,Z7599,Z1108⟩,⟨Z1923,(R Z5318 u90 90),Z1923,Z1923⟩,⟨(R (R Z2741 u54 54) u61 61),Z5615,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z545,Z4108,(R Z7128 u28 28),Z545⟩,⟨Z1296,Z5029,(R (R Z7777 u40 40) u104 104),Z1296⟩,⟨Z2202,(R Z5383 u90 90),Z2202,Z2202⟩,⟨(R u121 Z2956 121),Z5704,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4296 u90 90),(R (R Z7273 u40 40) u104 104),(R u7 Z710 7)⟩,⟨Z1585,(R Z5122 u84 84),Z1585,Z1585⟩,⟨(R (R Z2316 u46 46) u61 61),Z5457,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3337,Z5841,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3613,Z6830,(R u7 (R u1 Z100 1) 7)⟩,⟨Z922,Z4506,Z7501,Z922⟩,⟨Z1777,Z5242,Z1777,Z1777⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5559 u93 93),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z336 7),Z3828,(R (R (R Z6996 u28 28) u40 40) u104 104),(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),(R Z4942 u90 90),(R Z7633 u28 28),(R u7 Z1148 7)⟩,⟨(R u7 Z1995 7),(R (R Z5334 u90 90) u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u118 Z2816 118) 126),Z5636,(R u126 (R u118 Z2816 118) 126),(R u126 (R u118 Z2816 118) 126)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4162 u84 84),Z7167,(R u76 Z588 76)⟩,⟨Z1373,(R Z5065 u84 84),(R (R Z7809 u40 40) u104 104),Z1373⟩,⟨Z2228,(R Z5399 u90 90),Z2228,Z2228⟩,⟨(R u57 Z3034 57),Z5762,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z748 71),Z4318,Z7321,(R u71 Z748 71)⟩,⟨Z1637,(R Z5150 u84 84),Z1637,Z1637⟩,⟨Z2403,Z5484,Z2403,Z2403⟩,⟨Z3386,Z6714,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3672,Z6852,(R Z190 u84 84)⟩,⟨Z971,Z4610,(R Z7527 u28 28),Z971⟩,⟨Z1817,Z5267,Z1817,Z1817⟩,⟨(R u116 Z2640 116),(R Z5575 u93 93),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u1 Z405 1),Z3862,Z7040,(R u1 Z405 1)⟩,⟨Z1195,Z4965,Z7704,Z1195⟩,⟨(R u57 Z2102 57),(R Z5350 u90 90),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2853,Z5668,Z2853,Z2853⟩⟩,⟨⟨Z620,Z4239,(R (R Z7210 u40 40) u104 104),Z620⟩,⟨(R u76 Z1430 76),(R (R Z5082 u84 84) u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2250,(R Z5415 u90 90),Z2250,Z2250⟩,⟨(R u116 Z3105 116),Z5793,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u76 Z797 76),(R Z4372 u93 93),(R Z7356 u28 28),(R u76 Z797 76)⟩,⟨(R u1 Z1677 1),(R Z5183 u84 84),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2431,(R Z5509 u93 93),Z2431,Z2431⟩,⟨Z3445,(R (R Z6743 u40 40) u104 104),Z3445,Z3445⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37331 ok37331)
