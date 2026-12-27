import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s23281 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13690830912) (lf 155653) (lf 155653)) (node (lf 1450033) (lf 1117012562409111610) (lf 1450033) (lf 1450033)) (node (lf 57731139264581) (lf 6272559594774731063308) (lf 57731139264581) (lf 57731139264581)) (node (lf 3408225) (lf 130855843250256) (lf 3408225) (lf 3408225))) (node (node (lf 385035) (lf 139654083887216) (lf 385035) (lf 385035)) (node (lf 55531042054213) (lf 1144050653250650176) (lf 55531042054213) (lf 55531042054213)) (node (lf 130857655943338) (lf 7231844334202947633172) (lf 130857655943338) (lf 130857655943338)) (lf 963853892201398296)) (node (node (lf 7896026205551489900678) (lf 1080980466318344236) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 114362968211596) (lf 9371972922318135263308) (lf 114362968211596) (lf 114362968211596)) (node (lf 2040039) (lf 87971265249306) (lf 2040039) (lf 2040039)) (lf 112159246352456)) (node (node (lf 123705863954585) (lf 8412634131997808754742) (lf 123705863954585) (lf 123705863954585)) (node (lf 52233044189211) (lf 792710508083281932) (lf 52233044189211) (lf 52233044189211)) (node (lf 3391773) (lf 891813893100847152) (lf 3391773) (lf 3391773)) (lf 1026904284635660312))) (node (node (node (lf 1335443) (lf 15301640264) (lf 1335443) (lf 1335443)) (node (lf 12349374612) (lf 1144042956669141050) (lf 12349374612) (lf 12349374612)) (node (lf 57731273252903) (lf 828750301761896460) (lf 57731273252903) (lf 57731273252903)) (lf 3285391)) (node (node (lf 1695919) (lf 4295442476) (lf 1695919) (lf 1695919)) (node (lf 56630687899719) (lf 1117009263874179144) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826438324303) (lf 7231916391796985692180) (lf 69826438324303) (lf 69826438324303)) (lf 1105992)) (node (node (lf 828750302635278484) (lf 1080987063388209196) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 14966972619) (lf 8634112170965712289876) (lf 14966972619) (lf 14966972619)) (node (lf 1040507) (lf 104464342564896) (lf 1040507) (lf 1040507)) (lf 1144037459715145824)) (node (node (lf 1315075282931302404) (lf 9371927874227233570870) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 794717) (lf 5903588682303826657288) (lf 794717) (lf 794717)) (node (lf 3178801) (lf 936853188446388286) (lf 3178801) (lf 3178801)) (lf 9150593950447406153752))) (node (node (node (lf 13221798021) (lf 128657088397396) (lf 13221798021) (lf 13221798021)) (node (lf 34638576050203) (lf 1008918473160097856) (lf 34638576050203) (lf 34638576050203)) (node (lf 66528037642343) (lf 855785093665898508) (lf 66528037642343) (lf 66528037642343)) (lf 3449251)) (node (node (lf 14026940553) (lf 123151745286188) (lf 14026940553) (lf 14026940553)) (node (lf 57729259970569) (lf 1053967664244621384) (lf 57729259970569) (lf 57729259970569)) (node (lf 9372026984762366017742) (lf 122055723565076) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 16107044875)) (node (node (lf 6241394701) (lf 100059853570102) (lf 6241394701) (lf 6241394701)) (node (lf 132506252353681) (lf 9150593986731289870426) (lf 132506252353681) (lf 132506252353681)) (node (lf 3162371) (lf 104464611000356) (lf 3162371) (lf 3162371)) (lf 125354526933016)) (node (node (lf 129204361715875) (lf 119852807749690) (lf 129204361715875) (lf 129204361715875)) (node (lf 140202833862875) (lf 828752500516749320) (lf 140202833862875) (lf 140202833862875)) (node (lf 3408193) (lf 14899675230) (lf 3408193) (lf 3408193)) (lf 15704342572))) (node (node (node (lf 83572548509830) (lf 131956428636256) (lf 83572548509830) (lf 83572548509830)) (node (lf 139650796011678) (lf 1026940568519524416) (lf 139650796011678) (lf 139650796011678)) (node (lf 136355549880548) (lf 127552744914956) (lf 136355549880548) (lf 136355549880548)) (lf 3441023)) (node (node (lf 117108257235077) (lf 139646433034284) (lf 117108257235077) (lf 117108257235077)) (node (lf 8634004080183119200394) (lf 8412670172889455689804) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507191877809) (lf 936849887629803542) (lf 132507191877809) (lf 132507191877809)) (lf 128652189450284)) (node (node (lf 10805829787) (lf 1035927976698970166) (lf 10805829787) (lf 10805829787)) (node (lf 12544308438262509764628) (lf 9150621013826612281444) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3293453) (lf 8560145025396877279270) (lf 3293453) (lf 3293453)) (lf 819738699897421848)) (node (node (lf 3288719399) (lf 1053954470104891450) (lf 3288719399) (lf 3288719399)) (node (lf 53332555735073) (lf 8191210127429340741640) (lf 53332555735073) (lf 53332555735073)) (node (lf 3391829) (lf 8560181070686570725444) (lf 3391829) (lf 3391829)) (lf 136351656640566)))) (node (node (node (node (lf 286731) (lf 15033172032) (lf 286731) (lf 286731)) (node (lf 11216124826914795126800) (lf 1080987063388209210) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 59930162274341) (lf 7305577262904345001996) (lf 59930162274341) (lf 59930162274341)) (lf 3391845)) (node (node (lf 1187975) (lf 100060390408236) (lf 1187975) (lf 1187975)) (node (lf 125908377182403) (lf 1026932871938015304) (lf 125908377182403) (lf 125908377182403)) (node (lf 7315742765) (lf 87970862596116) (lf 7315742765) (lf 7315742765)) (lf 1080947482513244184)) (node (node (lf 13745439023113) (lf 1008923970718318636) (lf 13745439023113) (lf 13745439023113)) (node (lf 6376005711) (lf 9371999943915899535436) (lf 6376005711) (lf 6376005711)) (node (lf 2089175) (lf 1044936278955327514) (lf 2089175) (lf 2089175)) (lf 1080976069815566412)) (node (node (lf 123156108132496) (lf 8265096208204882935862) (lf 123156108132496) (lf 123156108132496)) (node (lf 104576584825608357357961242) (lf 10067288086) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3522845) (lf 7231979457584931782704) (lf 3522845) (lf 3522845)) (lf 1143997876692123672))) (node (node (node (lf 872488965) (lf 16643981384) (lf 872488965) (lf 872488965)) (node (lf 1396149973036711974) (lf 112155286896704) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 13208337187768711561254) (lf 7453205258689818394636) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 3408241)) (node (node (lf 3288473613) (lf 119852807700524) (lf 3288473613) (lf 3288473613)) (node (lf 1035941177349128326) (lf 1117010363385823304) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132507192090855) (lf 12349243412) (lf 132507192090855) (lf 132507192090855)) (lf 14362402902)) (node (node (lf 1269787) (lf 1080989262411497516) (lf 1269787) (lf 1269787)) (node (lf 16040845519) (lf 8855491114249139077204) (lf 16040845519) (lf 16040845519)) (node (lf 1007725) (lf 108862389141536) (lf 1007725) (lf 1007725)) (lf 1117024658043895920)) (node (node (lf 125355399856260) (lf 8855464076158700388406) (lf 125355399856260) (lf 125355399856260)) (node (lf 1826911) (lf 81372987424776) (lf 1826911) (lf 1826911)) (node (lf 3424567) (lf 891820490707484740) (lf 3424567) (lf 3424567)) (lf 9150666008041444212760))) (node (node (node (lf 319495) (lf 126458199326806) (lf 319495) (lf 319495)) (node (lf 11585104749883086422042) (lf 1144026463994478656) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 62129454227529) (lf 1044936278015803404) (lf 62129454227529) (lf 62129454227529)) (lf 3187075)) (node (node (lf 1543675923) (lf 131948912050220) (lf 1543675923) (lf 1543675923)) (node (lf 58829979623499) (lf 1053968763756265544) (lf 58829979623499) (lf 58829979623499)) (node (lf 1974385) (lf 828747003898052630) (lf 1974385) (lf 1974385)) (lf 16643981323)) (node (node (lf 1279072873453092876) (lf 963870381587251254) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 1080987069898670224) (lf 9150621008329054142554) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3350935) (lf 122056797306916) (lf 3350935) (lf 3350935)) (lf 136349643374616)) (node (node (lf 128654337392778) (lf 112155286896698) (lf 128654337392778) (lf 128654337392778)) (node (lf 123710025162911) (lf 828759097586614280) (lf 123710025162911) (lf 123710025162911)) (node (lf 3522881) (lf 107764890763326) (lf 3522881) (lf 3522881)) (lf 12214288438))) (node (node (node (lf 614411) (lf 128658162139236) (lf 614411) (lf 614411)) (node (lf 35738356162593) (lf 1026943867054456896) (lf 35738356162593) (lf 35738356162593)) (node (lf 61030211084331) (lf 82473304375316) (lf 61030211084331) (lf 61030211084331)) (lf 83571943604235)) (node (node (lf 1237015) (lf 1008918473160097836) (lf 1237015) (lf 1237015)) (node (lf 1679437) (lf 9150539935839179931724) (lf 1679437) (lf 1679437)) (node (lf 1085498367650955440) (lf 8560172038198548529174) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 139646432804875)) (node (node (lf 10671579287) (lf 918834384642572342) (lf 10671579287) (lf 10671579287)) (node (lf 14295793812) (lf 9150666049822886068324) (lf 14295793812) (lf 14295793812)) (node (lf 3293455) (lf 122056931524646) (lf 3293455) (lf 3293455)) (lf 9371765728147973521432)) (node (node (lf 7449468967) (lf 981901273039798330) (lf 7449468967) (lf 7449468967)) (node (lf 1585320401323032608) (lf 107761266884616) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3539285) (lf 127556503011396) (lf 3539285) (lf 3539285)) (lf 13690830906)))) (node (node (node (node (lf 1106053) (lf 16107044928) (lf 1106053) (lf 1106053)) (node (lf 131953275027600) (lf 1080989262411497530) (lf 131953275027600) (lf 131953275027600)) (node (lf 128108474179749) (lf 82472767504396) (lf 128108474179749) (lf 128108474179749)) (lf 3539301)) (node (node (lf 1302667) (lf 981884780365135916) (lf 1302667) (lf 1302667)) (node (lf 954875284410613892) (lf 1117004865827602504) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7315693645) (lf 6494001592850987663380) (lf 7315693645) (lf 7315693645)) (lf 1138732)) (node (node (lf 88520954929301) (lf 1117010363385823276) (lf 88520954929301) (lf 88520954929301)) (node (lf 6375989319) (lf 8265123246295321624660) (lf 6375989319) (lf 6375989319)) (node (lf 1761463) (lf 108861986488346) (lf 1761463) (lf 1761463)) (lf 981902375571374166)) (node (node (lf 2886000675) (lf 8265105215404137693238) (lf 2886000675) (lf 2886000675)) (node (lf 122060489179290) (lf 855780694075883568) (lf 122060489179290) (lf 122060489179290)) (node (lf 3211559) (lf 8560181059691454447664) (lf 3211559) (lf 3211559)) (lf 8043744270026546003992))) (node (node (node (lf 10000343173) (lf 125358016593996) (lf 10000343173) (lf 10000343173)) (node (lf 12416639127) (lf 125351037042752) (lf 12416639127) (lf 12416639127)) (node (lf 15638257863) (lf 8560027917512914272268) (lf 15638257863) (lf 15638257863)) (lf 3359091)) (node (node (lf 5436088337) (lf 128649974464556) (lf 5436088337) (lf 5436088337)) (node (lf 44535120453701) (lf 1053962166686400584) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507192058031) (lf 8560145015501272629268) (lf 132507192058031) (lf 132507192058031)) (lf 15033491552)) (node (node (lf 119857170497674) (lf 1080990361923141676) (lf 119857170497674) (lf 119857170497674)) (node (lf 62127843418185) (lf 9372026969911710318676) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826438225983) (lf 7305676355290286866468) (lf 69826438225983) (lf 69826438225983)) (lf 10201022488)) (node (node (lf 10847144912193109417990) (lf 9371981917422762115126) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 52232909938767) (lf 82472499068936) (lf 52232909938767) (lf 52232909938767)) (node (lf 3440955) (lf 936857586492899398) (lf 3440955) (lf 3440955)) (lf 589868))) (node (node (node (lf 1368199) (lf 139652339056726) (lf 1368199) (lf 1368199)) (node (lf 35738356211759) (lf 1026937269984591936) (lf 35738356211759) (lf 35738356211759)) (node (lf 132506789404901) (lf 104463000387596) (lf 132506789404901) (lf 132506789404901)) (lf 3416479)) (node (node (lf 10403111059) (lf 116553870278700) (lf 10403111059) (lf 10403111059)) (node (lf 129206509478091) (lf 1080992560946430024) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129722695729) (lf 87970996813846) (lf 62129722695729) (lf 62129722695729)) (lf 3892674567)) (node (node (lf 2214846487) (lf 1080963973643714614) (lf 2214846487) (lf 2214846487)) (node (lf 5704933443) (lf 9372026973210245202010) (lf 5704933443) (lf 5704933443)) (node (lf 3547567) (lf 891813892429758502) (lf 3547567) (lf 3547567)) (lf 83567715909656)) (node (node (lf 24741897609229) (lf 125351037042746) (lf 24741897609229) (lf 24741897609229)) (node (lf 140202699612319) (lf 891813890416492552) (lf 140202699612319) (lf 140202699612319)) (node (lf 3293511) (lf 114361960628286) (lf 3293511) (lf 3293511)) (lf 116560447045686))) (node (node (node (lf 1663115) (lf 128658296356966) (lf 1663115) (lf 1663115)) (node (lf 175926222913568) (lf 1080989262411497536) (lf 175926222913568) (lf 175926222913568)) (node (lf 109412288176133265261609002) (lf 7010456383720266088468) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 126452897726475)) (node (node (lf 84023517438318590189256710) (lf 1080976068271767596) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 114912724082885) (lf 8855419052257054507084) (lf 114912724082885) (lf 114912724082885)) (node (lf 1007699) (lf 122055857782806) (lf 1007699) (lf 1007699)) (lf 9060286522)) (node (node (lf 14966841503) (lf 1026920777310076982) (lf 14966841503) (lf 14966841503)) (node (lf 1540282755446358086) (lf 9150666050922397696102) (lf 1540282755446358086) (lf 1540282755446358086)) (node (lf 3211543) (lf 12349423658) (lf 3211543) (lf 3211543)) (lf 1116976278525132824)) (node (node (lf 16040468655) (lf 1144030862041055290) (lf 16040468655) (lf 16040468655)) (node (lf 123709957996704) (lf 8560181037701221892104) (lf 123709957996704) (lf 123709957996704)) (node (lf 3359067) (lf 114362497499206) (lf 3359067) (lf 3359067)) (lf 15033172026)))) (node (node (node (node (lf 1597573) (lf 14227767368) (lf 1597573) (lf 1597573)) (node (lf 1515685) (lf 1117019159478976570) (lf 1515685) (lf 1515685)) (node (lf 127558718357668) (lf 7231817308207136849932) (lf 127558718357668) (lf 127558718357668)) (lf 3359083)) (node (node (lf 1433735) (lf 1053942375476805676) (lf 1433735) (lf 1433735)) (node (lf 1026937276964839556) (lf 1026937269984591944) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 62129856929895) (lf 8781397857995132813332) (lf 62129856929895) (lf 62129856929895)) (lf 475147)) (node (node (lf 88520954912905) (lf 1080983764853276716) (lf 88520954912905) (lf 88520954912905)) (node (lf 14027448519) (lf 9150593983432754987092) (lf 14027448519) (lf 14027448519)) (node (lf 206716307144808) (lf 891813892027105312) (lf 206716307144808) (lf 206716307144808)) (lf 1144031962157006934)) (node (node (lf 11476967587) (lf 8265123229802647207990) (lf 11476967587) (lf 11476967587)) (node (lf 6241869901) (lf 127555697860712) (lf 6241869901) (lf 6241869901)) (node (lf 3244331) (lf 8781695110963702595632) (lf 3244331) (lf 3244331)) (lf 8265123213309972791320))) (node (node (node (lf 11074117765) (lf 136353133035596) (lf 11074117765) (lf 11074117765)) (node (lf 12416639129) (lf 136347495497792) (lf 12416639129) (lf 12416639129)) (node (lf 1908841) (lf 8560054939110678544396) (lf 1908841) (lf 1908841)) (lf 3252619)) (node (node (lf 11879456909) (lf 4832362540) (lf 11879456909) (lf 11879456909)) (node (lf 44535120453641) (lf 1035951066443415624) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411994831) (lf 108861583835156) (lf 131407411994831) (lf 131407411994831)) (lf 15435874315)) (node (node (lf 6241394715) (lf 1144042956669141036) (lf 6241394715) (lf 6241394715)) (node (lf 132505178595533) (lf 8855491115348650704982) (lf 132505178595533) (lf 132505178595533)) (node (lf 17114718431) (lf 12349374500) (lf 17114718431) (lf 17114718431)) (lf 116558433779736)) (node (node (lf 1035927981531652230) (lf 4832362554) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 105784551419033653416149022) (lf 828750301493461000) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277119) (lf 13557497930) (lf 3277119) (lf 3277119)) (lf 14630469676))) (node (node (node (lf 684626317392527492) (lf 136354072559706) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 69823216705591) (lf 981902372551442496) (lf 69823216705591) (lf 69823216705591)) (node (lf 1117024664621465828) (lf 108861046964236) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3539325)) (node (node (lf 10268876947) (lf 125351037042732) (lf 10268876947) (lf 10268876947)) (node (lf 129206509461699) (lf 1144046255204073544) (lf 129206509461699) (lf 129206509461699)) (node (lf 13577312605488510992432) (lf 91269531746326) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 126450682658823)) (node (node (lf 4228112411) (lf 954863182198341686) (lf 4228112411) (lf 4228112411)) (node (lf 51132995510293) (lf 9150621011627589025888) (lf 51132995510293) (lf 51132995510293)) (node (lf 3227913) (lf 1044936279760633894) (lf 3227913) (lf 3227913)) (lf 1053925882802307096)) (node (node (lf 11068532859376786292772) (lf 136347495497786) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 9371954918370892693662) (lf 1071957875511640072) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3391821) (lf 130854635290686) (lf 3391821) (lf 3391821)) (lf 125356540198966))) (node (node (node (lf 79174300680324) (lf 131957099724906) (lf 79174300680324) (lf 79174300680324)) (node (lf 13624729795) (lf 1117019159478976576) (lf 13624729795) (lf 13624729795)) (node (lf 15973834954) (lf 84672327663636) (lf 15973834954) (lf 15973834954)) (lf 10200743947)) (node (node (lf 118209782161559) (lf 1008922871206674476) (lf 118209782161559) (lf 118209782161559)) (node (lf 114362968260804) (lf 9150593979034708475980) (lf 114362968260804) (lf 114362968260804)) (node (lf 991349) (lf 7010483408616565243930) (lf 991349) (lf 991349)) (lf 112159514787904)) (node (node (lf 6509830169) (lf 1116992771199664182) (lf 6509830169) (lf 6509830169)) (node (lf 14967038103) (lf 9372063010803357253738) (lf 14967038103) (lf 14967038103)) (node (lf 3326231) (lf 8781505956480817807402) (lf 3326231) (lf 3326231)) (lf 1116976278525181976)) (node (node (lf 12819226791) (lf 1026940568519524410) (lf 12819226791) (lf 12819226791)) (node (lf 7181475939) (lf 122054918258696) (lf 7181475939) (lf 7181475939)) (node (lf 3277151) (lf 8781695123058330501190) (lf 3277151) (lf 3277151)) (lf 16107044922))))) (node (node (node (node (node (lf 286725) (lf 14227767360) (lf 286725) (lf 286725)) (node (lf 35737416622125) (lf 1144034160575987770) (lf 35737416622125) (lf 35737416622125)) (node (lf 59930162520133) (lf 828743704692031500) (lf 59930162520133) (lf 59930162520133)) (node (lf 3440993) (lf 127558247841886) (lf 3440993) (lf 3440993))) (node (node (lf 647179) (lf 139654620758136) (lf 647179) (lf 647179)) (node (lf 55531042086981) (lf 954875276826345544) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584194667) (lf 7305631310497920057364) (lf 7584194667) (lf 7584194667)) (lf 981868290710913048)) (node (node (lf 7896026205551422750854) (lf 1117009263874179116) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1695823) (lf 9371981929517390020684) (lf 1695823) (lf 1695823)) (node (lf 2040023) (lf 7010528444612839030810) (lf 2040023) (lf 2040023)) (lf 123154362794056)) (node (node (lf 123705863905425) (lf 9150503894947532996662) (lf 123705863905425) (lf 123705863905425)) (node (lf 51133398212635) (lf 792710508485935116) (lf 51133398212635) (lf 51133398212635)) (node (lf 3440925) (lf 936849889374634032) (lf 3440925) (lf 3440925)) (lf 1035911484024619032))) (node (node (node (lf 1597587) (lf 15435874376) (lf 1597587) (lf 1597587)) (node (lf 1499191) (lf 1117024657037197370) (lf 1499191) (lf 1499191)) (node (lf 61029808365639) (lf 7010483400919983849484) (lf 61029808365639) (lf 61029808365639)) (lf 3309935)) (node (node (lf 7600842271574581133446) (lf 4832313388) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 98531217785703672605851654) (lf 1144030862041055304) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826438324271) (lf 7453277320681902964756) (lf 69826438324271) (lf 69826438324271)) (lf 1138760)) (node (node (lf 828746454143238280) (lf 1117015860944044076) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16040714443) (lf 8855473099850629562452) (lf 16040714443) (lf 16040714443)) (node (lf 1007723) (lf 8560145022098342395936) (lf 1007723) (lf 1007723)) (lf 1117019160485757030)) (node (node (lf 10773348923200854310916) (lf 8486511180285328752694) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6241820749) (lf 7453115184498247565320) (lf 6241820749) (lf 6241820749)) (node (lf 3244337) (lf 12752191550) (lf 3244337) (lf 3244337)) (lf 9371954879332323426328))) (node (node (node (lf 1105927) (lf 131955623329876) (lf 1105927) (lf 1105927)) (node (lf 11585104751532957909034) (lf 1053954470104891456) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 62129454243913) (lf 891813890684928012) (lf 62129454243913) (lf 62129454243913)) (lf 3473785)) (node (node (lf 11879587985) (lf 125351036977196) (lf 11879587985) (lf 11879587985)) (node (lf 57729796874249) (lf 1080989262411497544) (lf 57729796874249) (lf 57729796874249)) (node (lf 9372026984762366017710) (lf 127553281785876) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 16107266160)) (node (node (lf 1279039888104259596) (lf 100060390441014) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 1080987069898670284) (lf 9371954915616207143002) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3187075) (lf 8560145024297365651492) (lf 3187075) (lf 3187075)) (lf 126454038577176)) (node (node (lf 95668988559498) (lf 125351036977210) (lf 95668988559498) (lf 95668988559498)) (node (lf 123710025195679) (lf 90169080578056) (lf 123710025195679) (lf 123710025195679)) (node (lf 3440961) (lf 15570763880) (lf 3440961) (lf 3440961)) (lf 16107044908))) (node (node (node (lf 106507) (lf 136354475212896) (lf 106507) (lf 106507)) (node (lf 139650795946142) (lf 1080983764853276736) (lf 139650795946142) (lf 139650795946142)) (node (lf 1925227) (lf 6272568606372032331796) (lf 1925227) (lf 1925227)) (lf 3473791)) (node (node (lf 14295441557) (lf 954875276826345516) (lf 14295441557) (lf 14295441557)) (node (lf 8634058124478226456714) (lf 8486457149184428113996) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 132506789224625) (lf 12349259798) (lf 132506789224625) (lf 132506789224625)) (lf 131948911886343)) (node (node (lf 10805829783) (lf 1080963973643763766) (lf 10805829783) (lf 10805829783)) (node (lf 1745092) (lf 8855491123045232099428) (lf 1745092) (lf 1745092)) (node (lf 3162383) (lf 107763280150566) (lf 3162383) (lf 3162383)) (lf 7527091320773662916632)) (node (node (lf 7449485359) (lf 1080976068271767610) (lf 7449485359) (lf 7449485359)) (node (lf 1585320401457348688) (lf 8560145008904202862600) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3424597) (lf 114362363281476) (lf 3424597) (lf 3424597)) (lf 139650191573046)))) (node (node (node (node (lf 286739) (lf 15301640256) (lf 286739) (lf 286739)) (node (lf 11879694480) (lf 1117015860944044090) (lf 11879694480) (lf 11879694480)) (node (lf 107598678076773038304280644) (lf 7453151215494289850380) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3424613)) (node (node (lf 1302673) (lf 918834384642424876) (lf 1302673) (lf 1302673)) (node (lf 125908377247941) (lf 1035940071326974024) (lf 125908377247941) (lf 125908377247941)) (node (lf 7584194661) (lf 8560009907512451268628) (lf 7584194661) (lf 7584194661)) (lf 1116976279532273688)) (node (node (lf 18143619768329) (lf 1026938369496236076) (lf 18143619768329) (lf 18143619768329)) (node (lf 5302214727) (lf 9150666036628746534988) (lf 5302214727) (lf 5302214727)) (node (lf 2089143) (lf 7231979445490303877146) (lf 2089143) (lf 2089143)) (lf 1117004867103031372)) (node (node (lf 1008894837821472912) (lf 8855392018564662329398) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 104576584816600607743361050) (lf 891797396467007514) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195173) (lf 8560145030894435418160) (lf 3195173) (lf 3195173)) (lf 8412634115505134338072))) (node (node (node (lf 1409359877) (lf 17046683720) (lf 1409359877) (lf 1409359877)) (node (lf 1396149973036711958) (lf 116553870278720) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 16040927463) (lf 7674566187574735667212) (lf 16040927463) (lf 16040927463)) (lf 3457393)) (node (node (lf 2214731785) (lf 123151745237036) (lf 2214731785) (lf 2214731785)) (node (lf 1035945575395639430) (lf 1008926169741606984) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 140203907735787) (lf 1044936278552674324) (lf 140203907735787) (lf 140203907735787)) (lf 14362435670)) (node (node (lf 6107389979) (lf 1117018059967332396) (lf 6107389979) (lf 6107389979)) (node (lf 1712209) (lf 9150639019429028773972) (lf 1712209) (lf 1712209)) (node (lf 893021) (lf 114359947362336) (lf 893021) (lf 893021)) (lf 1144046255808168048)) (node (node (lf 30239724199971) (lf 9150611981338590085174) (lf 30239724199971) (lf 30239724199971)) (node (lf 53332690034775) (lf 8559955857719852957704) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522871) (lf 936856486981271620) (lf 3522871) (lf 3522871)) (lf 12214255660))) (node (node (node (lf 581639) (lf 128657222615126) (lf 581639) (lf 581639)) (node (lf 1564735) (lf 963886874261880896) (lf 1564735) (lf 1564735)) (node (lf 66527500738633) (lf 7231979437793722482700) (lf 66527500738633) (lf 66527500738633)) (lf 3219847)) (node (node (lf 1812127763) (lf 136347495432236) (lf 1812127763) (lf 1812127763)) (node (lf 99740291179273090748661770) (lf 1080990361923141704) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856946225) (lf 7010456384819777716246) (lf 62129856946225) (lf 62129856946225)) (lf 16644137080)) (node (node (lf 1279072873855746060) (lf 981884780365168694) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 1080987069898653840) (lf 8855491117547673960538) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3449251) (lf 127554355527716) (lf 3449251) (lf 3449251)) (lf 139648178307096)) (node (node (lf 26941055131685) (lf 116553870278714) (lf 26941055131685) (lf 26941055131685)) (node (lf 140202833862863) (lf 96766150443016) (lf 140202833862863) (lf 140202833862863)) (node (lf 3547567) (lf 7674737351848366751806) (lf 3547567) (lf 3547567)) (lf 12214337590))) (node (node (node (lf 1155211) (lf 131956697071716) (lf 1155211) (lf 1155211)) (node (lf 175926223028272) (lf 1117015860944044096) (lf 175926223028272) (lf 175926223028272)) (node (lf 59930565173291) (lf 8559964871516177481748) (lf 59930565173291) (lf 59930565173291)) (lf 1105931)) (node (node (lf 47832447000599) (lf 1026932871938015276) (lf 47832447000599) (lf 47832447000599)) (node (lf 59928551661581) (lf 9371900864724097204300) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507124760752) (lf 108861718052886) (lf 132507124760752) (lf 132507124760752)) (lf 100064618414134)) (node (node (lf 12819095707) (lf 954863182198407222) (lf 12819095707) (lf 12819095707)) (node (lf 14295793812) (lf 9372063007504822370404) (lf 14295793812) (lf 14295793812)) (node (lf 3326223) (lf 127554489745446) (lf 3326223) (lf 3326223)) (lf 83567179153432)) (node (node (lf 11879702699) (lf 1008922871206674490) (lf 11879702699) (lf 11879702699)) (node (lf 123710025113761) (lf 8560172030501967134728) (lf 123710025113761) (lf 123710025113761)) (node (lf 3359063) (lf 130855037943876) (lf 3359063) (lf 3359063)) (lf 14227767354)))) (node (node (node (node (lf 1138821) (lf 16643981376) (lf 1138821) (lf 1138821)) (node (lf 131953275027600) (lf 1117018059967332410) (lf 131953275027600) (lf 131953275027600)) (node (lf 15571132612) (lf 6272586616372495335436) (lf 15571132612) (lf 15571132612)) (lf 3408231)) (node (node (lf 1433739) (lf 1008906378532012076) (lf 1433739) (lf 1433739)) (node (lf 1026932878448541828) (lf 1144026463994478664) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315693613) (lf 7231871355800711905300) (lf 7315693613) (lf 7315693613)) (lf 12214919222)) (node (node (lf 101715094462613) (lf 1144031961552699436) (lf 101715094462613) (lf 101715094462613)) (node (lf 7449731143) (lf 8855419056655101018196) (lf 7449731143) (lf 7449731143)) (node (lf 1144050660230742198) (lf 91270202834976) (lf 1144050660230742198) (lf 1144050660230742198)) (lf 1008923973335646294)) (node (node (lf 3422871587) (lf 8412679167994082541622) (lf 3422871587) (lf 3422871587)) (node (lf 14698496154) (lf 936845487368699952) (lf 14698496154) (lf 14698496154)) (node (lf 3309863) (lf 114361021104176) (lf 3309863) (lf 3309863)) (lf 8265105198911463276568))) (node (node (node (lf 11074084997) (lf 126457528238156) (lf 11074084997) (lf 11074084997)) (node (lf 12819292327) (lf 126450682888256) (lf 12819292327) (lf 12819292327)) (node (lf 15638257831) (lf 7010528436916257636364) (lf 15638257831) (lf 15638257831)) (lf 3391859)) (node (node (lf 5436219409) (lf 131948912001068) (lf 5436219409) (lf 5436219409)) (node (lf 57729259987013) (lf 1080983764853276744) (lf 57729259987013) (lf 57729259987013)) (node (lf 140203907735759) (lf 7453367392674450538516) (lf 140203907735759) (lf 140203907735759)) (lf 15033171979)) (node (node (lf 981871590588432522) (lf 1117019159478976556) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 62128917192777) (lf 9150566962934502342742) (lf 62128917192777) (lf 62128917192777)) (node (lf 1720444884832075870) (lf 8560054952304818077732) (lf 1720444884832075870) (lf 1720444884832075870)) (lf 10201071640)) (node (node (lf 819750800901554310) (lf 9150666024534118629430) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 69825364451415) (lf 8191029983444245594120) (lf 69825364451415) (lf 69825364451415)) (node (lf 3473723) (lf 13289062470) (lf 3473723) (lf 3473723)) (lf 13690830892))) (node (node (node (lf 1630343) (lf 123159932829786) (lf 1630343) (lf 1630343)) (node (lf 35738356211743) (lf 1053958868151468096) (lf 35738356211743) (lf 35738356211743)) (node (lf 136904835916005) (lf 8191210129628363997196) (lf 136904835916005) (lf 136904835916005)) (lf 3441021)) (node (node (lf 1220629) (lf 117653516124204) (lf 1220629) (lf 1220629)) (node (lf 120410282221763) (lf 1117021358502264904) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129722499121) (lf 8560009908611962896406) (lf 62129722499121) (lf 62129722499121)) (lf 3892674571)) (node (node (lf 4228128799) (lf 1116992771199549494) (lf 4228128799) (lf 4228128799)) (node (lf 5704933395) (lf 9372063002007264231514) (lf 5704933395) (lf 5704933395)) (node (lf 3383707) (lf 909828290939273254) (lf 3383707) (lf 3383707)) (lf 918817891967926296)) (node (node (lf 26941055082509) (lf 126450682888250) (lf 26941055082509) (lf 26941055082509)) (node (lf 9371954918371161194702) (lf 936849886690279432) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3342663) (lf 8560226103384309628990) (lf 3342663) (lf 3342663)) (lf 117659958689846))) (node (node (node (lf 1155085) (lf 131956831289446) (lf 1155085) (lf 1155085)) (node (lf 5033746499) (lf 1117018059967332416) (lf 5033746499) (lf 5033746499)) (node (lf 109412288167125515646877738) (lf 7231817312605183361044) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 131950455947275)) (node (node (lf 84023517546408279848181766) (lf 1117004865827602476) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 114912724082829) (lf 9150566957436944203852) (lf 114912724082829) (lf 114912724082829)) (node (lf 811091) (lf 127553416003606) (lf 811091) (lf 811091)) (lf 128649974464523)) (node (node (lf 1318945) (lf 1035927976699035702) (lf 1318945) (lf 1318945)) (node (lf 1540282755446358038) (lf 9372063008604333998182) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 3227927) (lf 1044936280029069354) (lf 3227927) (lf 3227927)) (lf 1143997876692008984)) (node (node (lf 11745452199) (lf 1117010363385823290) (lf 11745452199) (lf 11745452199)) (node (lf 123709957996704) (lf 111059801817096) (lf 123709957996704) (lf 123709957996704)) (node (lf 3391835) (lf 8560226107782356140102) (lf 3391835) (lf 3391835)) (lf 15301640250)))) (node (node (node (node (lf 1204359) (lf 14362001480) (lf 1204359) (lf 1204359)) (node (lf 1515669) (lf 1144040757645852730) (lf 1515669) (lf 1515669)) (node (lf 1892455) (lf 7305604284502109274124) (lf 1892455) (lf 1892455)) (lf 3391851)) (node (node (lf 1695879) (lf 1080963973643681836) (lf 1695879) (lf 1695879)) (node (lf 47833655337027) (lf 1035944469373550664) (lf 47833655337027) (lf 47833655337027)) (node (lf 69826572574827) (lf 6494019607249497178132) (lf 69826572574827) (lf 69826572574827)) (lf 1138746)) (node (node (lf 101715631349909) (lf 1117012562409111596) (lf 101715631349909) (lf 101715631349909)) (node (lf 14966989007) (lf 8634103163766457532500) (lf 14966989007) (lf 14966989007)) (node (lf 25233924212) (lf 936849888300892192) (lf 25233924212) (lf 25233924212)) (lf 1080983766396960858)) (node (node (lf 11476983971) (lf 8412697182392592056374) (lf 11476983971) (lf 11476983971)) (node (lf 761947) (lf 891817187676307518) (lf 761947) (lf 761947)) (node (lf 3375405) (lf 882809992917844030) (lf 3375405) (lf 3375405)) (lf 9371927857734559154200))) (node (node (node (lf 13221601413) (lf 139651667968076) (lf 13221601413) (lf 13221601413)) (node (lf 16711622839) (lf 139646433034304) (lf 16711622839) (lf 16711622839)) (node (lf 62129454243941) (lf 828759097855049740) (lf 62129454243941) (lf 62129454243941)) (lf 3375481)) (node (node (lf 14026940557) (lf 112155286831148) (lf 14026940557) (lf 14026940557)) (node (lf 57729259986953) (lf 1080987063388209224) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407411994799) (lf 111060607123476) (lf 131407411994799) (lf 131407411994799)) (lf 15436177510)) (node (node (lf 1812111373) (lf 1117024657037197356) (lf 1812111373) (lf 1812111373)) (node (lf 132506252353743) (lf 9150639020528540401750) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114587327) (lf 1044936279626416164) (lf 17114587327) (lf 17114587327)) (lf 117657945423896)) (node (node (lf 1400875) (lf 112155286831162) (lf 1400875) (lf 1400875)) (node (lf 105785658228184424395685918) (lf 7453205256490795139080) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3309887) (lf 1044946176573243466) (lf 3309887) (lf 3309887)) (lf 15033172012))) (node (node (node (lf 684626317392527492) (lf 139652607492186) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 96114251522628260181950494) (lf 1117010363385823296) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 131957033582820) (lf 8560199054298754662412) (lf 131957033582820) (lf 131957033582820)) (lf 3359103)) (node (node (lf 117108257235091) (lf 128649974579244) (lf 117108257235091) (lf 117108257235091)) (node (lf 129207314800843) (lf 1144050653250650184) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577312604388730732592) (lf 96767089967126) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 128649974349831)) (node (node (lf 4228112407) (lf 963870381587300406) (lf 4228112407) (lf 4228112407)) (node (lf 12544308438262509879364) (lf 9150639026026098540640) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3293449) (lf 1071957877524906022) (lf 3293449) (lf 3293449)) (lf 1116976278525018136)) (node (node (lf 11068532859376786292748) (lf 139646433034298) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 9371950412022486253726) (lf 7305766411889671651336) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3457357) (lf 8560289153779092930622) (lf 3457357) (lf 3457357)) (lf 126456051843126))) (node (node (node (lf 918813498284261508) (lf 136355146301546) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1613893) (lf 1144040757645852736) (lf 1613893) (lf 1613893)) (node (lf 15973834922) (lf 6272613642368306118676) (lf 15973834922) (lf 15973834922)) (lf 10201686040)) (node (node (lf 6715326495144419672198) (lf 1026937269984591916) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 936861435992506508) (lf 8634103159368411021388) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 958565) (lf 7231844337501482516506) (lf 958565) (lf 958565)) (lf 117656804573248)) (node (node (lf 4362346513) (lf 1144014369366540342) (lf 4362346513) (lf 4362346513)) (node (lf 14430036119) (lf 9372063014101892137072) (lf 14430036119) (lf 14430036119)) (node (lf 3424537) (lf 108863060230186) (lf 3424537) (lf 3424537)) (lf 1143997876692058136)) (node (node (lf 16040452263) (lf 1035947767908483130) (lf 16040452263) (lf 16040452263)) (node (lf 7181492323) (lf 127552476479496) (lf 7181492323) (lf 7181492323)) (node (lf 3318163) (lf 122059347443786) (lf 3318163) (lf 3318163)) (lf 16643981370))))) (node (node (node (node (node (lf 548869) (lf 14362001472) (lf 548869) (lf 548869)) (node (lf 35737416605713) (lf 1026943867054456890) (lf 35737416605713) (lf 35737416605713)) (node (lf 59930430971973) (lf 7010429357724455305228) (lf 59930430971973) (lf 59930430971973)) (node (lf 3490145) (lf 130857453863016) (lf 3490145) (lf 3490145))) (node (node (lf 81605370723245044590002182) (lf 100059450884140) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 55531042021381) (lf 981896874993221704) (lf 55531042021381) (lf 55531042021381)) (node (lf 7315742821) (lf 7453205263087864905748) (lf 7315742821) (lf 7315742821)) (lf 1008889888475185176)) (node (node (lf 1253401) (lf 1144030862041055276) (lf 1253401) (lf 1253401)) (node (lf 5436465227) (lf 8855491109851092566092) (lf 5436465227) (lf 5436465227)) (node (lf 2039991) (lf 855785094605422618) (lf 2039991) (lf 2039991)) (lf 139647037456456)) (node (node (lf 88521290481808) (lf 9371864823832450269238) (lf 88521290481808) (lf 88521290481808)) (node (lf 52232909840411) (lf 855760903269236748) (lf 52232909840411) (lf 52232909840411)) (node (lf 3473693) (lf 12349472816) (lf 3473693) (lf 3473693)) (lf 1080947480969412632))) (node (node (node (lf 1597603) (lf 15704342600) (lf 1597603) (lf 1597603)) (node (lf 30239992635415) (lf 1144046255204073530) (lf 30239992635415) (lf 30239992635415)) (node (lf 61029808136231) (lf 7231844329804901122060) (lf 61029808136231) (lf 61029808136231)) (lf 3342703)) (node (node (lf 1140957193) (lf 112155286781996) (lf 1140957193) (lf 1140957193)) (node (lf 98531217821735768159698950) (lf 1026938369496236104) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 110620845065368920025317422) (lf 96766955749396) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 14228185172)) (node (node (lf 828750302635278472) (lf 1144037459110920236) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 14966972615) (lf 9150621005030519259220) (lf 14966972615) (lf 14966972615)) (node (lf 1007707) (lf 107762877497376) (lf 1007707) (lf 1007707)) (lf 1117021359777448042)) (node (node (lf 15369281699) (lf 9150593966940080570422) (lf 15369281699) (lf 15369281699)) (node (lf 761941) (lf 76974940848136) (lf 761941) (lf 761941)) (node (lf 3359031) (lf 999903583229689918) (lf 3359031) (lf 3359031)) (lf 9150611964845915668504))) (node (node (node (lf 73735) (lf 136353669906516) (lf 73735) (lf 73735)) (node (lf 11585104751532957909018) (lf 1080976068271767616) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 66527500755017) (lf 936849886958714892) (lf 66527500755017) (lf 66527500755017)) (lf 3506553)) (node (node (lf 14027071633) (lf 126450682822700) (lf 14027071633) (lf 14027071633)) (node (lf 12101532530700077023300) (lf 1117018059967332424) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 9372026984762097385646) (lf 130851816718356) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 16643981319)) (node (node (lf 1279072873855795220) (lf 918834384642457654) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 1008921229322190992) (lf 8855464095949909688410) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3195139) (lf 108862657576996) (lf 3195139) (lf 3195139)) (lf 128653061865496)) (node (node (lf 1053937981793255562) (lf 126450682822714) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 123710025162959) (lf 828753600028393480) (lf 123710025162959) (lf 123710025162959)) (node (lf 3473729) (lf 15973417070) (lf 3473729) (lf 3473729)) (lf 16643981356))) (node (node (node (lf 221195) (lf 139653010145376) (lf 221195) (lf 221195)) (node (lf 1144019320927797406) (lf 1117012562409111616) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 61030211084387) (lf 828744804740546580) (lf 61030211084387) (lf 61030211084387)) (lf 3506559)) (node (node (lf 14295408773) (lf 963882476215304236) (lf 14295408773) (lf 14295408773)) (node (lf 8634058123378647646346) (lf 8634031101774372962380) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132507124957392) (lf 104463671476246) (lf 132507124957392) (lf 132507124957392)) (lf 131948911886347)) (node (node (lf 12819112095) (lf 1116992771199598646) (lf 12819112095) (lf 12819112095)) (node (lf 1745044) (lf 9150639028225121796196) (lf 1745044) (lf 1745044)) (node (lf 3244303) (lf 108862791794726) (lf 3244303) (lf 3244303)) (lf 8412535036313332006936)) (node (node (lf 3154468903) (lf 1117004865827602490) (lf 3154468903) (lf 3154468903)) (node (lf 1585320401457348640) (lf 7305793433487435923464) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3473749) (lf 8560226106682844512324) (lf 3473749) (lf 3473749)) (lf 524346)))) (node (node (node (node (lf 548899) (lf 15435874368) (lf 548899) (lf 548899)) (node (lf 16107577518) (lf 1035953265466703930) (lf 16107577518) (lf 16107577518)) (node (lf 107598678076773038304280612) (lf 81373255860236) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3457381)) (node (node (lf 1433745) (lf 954863182198259756) (lf 1433745) (lf 1433745)) (node (lf 125907840311429) (lf 1053954470104891464) (lf 125907840311429) (lf 125907840311429)) (node (lf 7584194637) (lf 8781370836397368541204) (lf 7584194637) (lf 7584194637)) (lf 1143997877296545816)) (node (node (lf 18143619751945) (lf 1053959967663112236) (lf 18143619751945) (lf 18143619751945)) (node (lf 6375989323) (lf 9372062994310682837068) (lf 6375989323) (lf 6375989323)) (node (lf 1892567) (lf 8560145018799807512602) (lf 1892567) (lf 1892567)) (lf 1035944471588290644)) (node (node (lf 123156108083344) (lf 9150539923744552026166) (lf 123156108083344) (lf 123156108083344)) (node (lf 14899962058) (lf 855775196517744678) (lf 14899962058) (lf 14899962058)) (node (lf 3309861) (lf 107763951239216) (lf 3309861) (lf 3309861)) (lf 9150503878454858579992))) (node (node (node (lf 2483101701) (lf 116561923440716) (lf 2483101701) (lf 2483101701)) (node (lf 1396149973036613654) (lf 119852807815232) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 131407277777095) (lf 87970325725196) (lf 131407277777095) (lf 131407277777095)) (lf 3482023)) (node (node (lf 3288473609) (lf 125351036928044) (lf 3288473609) (lf 3288473609)) (node (lf 1035945575865442438) (lf 1026940568519524424) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 132507192090831) (lf 7231979442191768993812) (lf 132507192090831) (lf 132507192090831)) (lf 14630871130)) (node (node (lf 86871821664394) (lf 1144039658134208556) (lf 86871821664394) (lf 86871821664394)) (node (lf 53331750412361) (lf 9371999948313946046548) (lf 53331750412361) (lf 53331750412361)) (node (lf 1711434936395595868) (lf 127554087092256) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 10200907800)) (node (node (lf 10846928735012479320070) (lf 9371972910223507357750) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 69825498701915) (lf 6124994647185017716744) (lf 69825498701915) (lf 69825498701915)) (node (lf 3359035) (lf 13154844740) (lf 3359035) (lf 3359035)) (lf 475180))) (node (node (node (lf 1122439) (lf 131955757547606) (lf 1122439) (lf 1122439)) (node (lf 35738356244535) (lf 981901273039798336) (lf 35738356244535) (lf 35738356244535)) (node (lf 66528037642313) (lf 7305766414088694906892) (lf 66528037642313) (lf 66528037642313)) (lf 3375485)) (node (node (lf 10134659219) (lf 139646432968748) (lf 10134659219) (lf 10134659219)) (node (lf 113813212455107) (lf 1117019159478976584) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129856913457) (lf 828750302432985110) (lf 62129856913457) (lf 62129856913457)) (lf 17046683659)) (node (node (lf 1302559) (lf 1026920777309962294) (lf 1302559) (lf 1302559)) (node (lf 5839167571) (lf 9371999951612480929882) (lf 5839167571) (lf 5839167571)) (node (lf 3482023) (lf 8781695104366632828964) (lf 3482023) (lf 3482023)) (lf 819738698689380376)) (node (node (lf 26941055131661) (lf 119852807815226) (lf 26941055131661) (lf 26941055131661)) (node (lf 140202699612375) (lf 855785093397463048) (lf 140202699612375) (lf 140202699612375)) (node (lf 3162439) (lf 108864402407486) (lf 3162439) (lf 3162439)) (lf 12214403126))) (node (node (node (lf 1269899) (lf 136354743648356) (lf 1269899) (lf 1269899)) (node (lf 175926223028256) (lf 1144037459110920256) (lf 175926223028256) (lf 175926223028256)) (node (lf 61030076604459) (lf 8781325800401094754324) (lf 61030076604459) (lf 61030076604459)) (lf 100064618266635)) (node (node (lf 47832447049751) (lf 1035940071326973996) (lf 47832447049751) (lf 47832447049751)) (node (lf 100344827939107644646129676) (lf 8412679180088710447180) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132506722107568) (lf 8560181045397803286550) (lf 132506722107568) (lf 132506722107568)) (lf 1080963973643681803)) (node (node (lf 14966579355) (lf 981884780365283382) (lf 14966579355) (lf 14966579355)) (node (lf 1761367) (lf 8855491124144743727206) (lf 1761367) (lf 1761367)) (node (lf 3195157) (lf 7010555475006696325162) (lf 3195157) (lf 3195157)) (lf 83567716024344)) (node (node (lf 11879702695) (lf 1080980466318344250) (lf 11879702695) (lf 11879702695)) (node (lf 15101313232) (lf 7674737322161552801800) (lf 15101313232) (lf 15101313232)) (node (lf 3408215) (lf 8560289157077627813956) (lf 3408215) (lf 3408215)) (lf 14362001466)))) (node (node (node (node (lf 1204357) (lf 17046683712) (lf 1204357) (lf 1204357)) (node (lf 16107577488) (lf 1144039658134208570) (lf 16107577488) (lf 16107577488)) (node (lf 15571132580) (lf 828747003226963980) (lf 15571132580) (lf 15571132580)) (lf 3457383)) (node (node (lf 1695883) (lf 1026920777309929516) (lf 1695883) (lf 1695883)) (node (lf 1026937276495052932) (lf 981901273039798344) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315497005) (lf 7453232284685629177876) (lf 7315497005) (lf 7315497005)) (lf 12214255627)) (node (node (lf 88520954929289) (lf 1026940568519524396) (lf 88520954929289) (lf 88520954929289)) (node (lf 7449862223) (lf 9150566961834990714964) (lf 7449862223) (lf 7449862223)) (node (lf 2039929) (lf 96767761055776) (lf 2039929) (lf 2039929)) (lf 1080981567373705302)) (node (node (lf 6644097059) (lf 9150548930943806783542) (lf 6644097059) (lf 6644097059)) (node (lf 6510321755) (lf 1044931878828441648) (lf 6510321755) (lf 6510321755)) (node (lf 3326247) (lf 122057602613296) (lf 3326247) (lf 3326247)) (lf 9150548914451132366872))) (node (node (node (lf 13221568645) (lf 128656551526476) (lf 13221568645) (lf 13221568645)) (node (lf 12282290327) (lf 128649974579264) (lf 12282290327) (lf 12282290327)) (node (lf 16040911015) (lf 7305676342096147333132) (lf 16040911015) (lf 16040911015)) (lf 3506547)) (node (node (lf 9731940489) (lf 136347495383084) (lf 9731940489) (lf 9731940489)) (node (lf 40136939708425) (lf 1117012562409111624) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203907735727) (lf 8560172037099036901396) (lf 140203907735727) (lf 140203907735727)) (lf 15301927012)) (node (node (lf 2214813717) (lf 1080992560946429996) (lf 2214813717) (lf 2214813717)) (node (lf 53331750363153) (lf 9150593984532266614870) (lf 53331750363153) (lf 53331750363153)) (node (lf 1720444884832075838) (lf 7010555471708161441828) (lf 1720444884832075838) (lf 1720444884832075838)) (lf 10201137176)) (node (node (lf 1035923583015338118) (lf 9372026953419035902006) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 69825364451407) (lf 8559964864919107715080) (lf 69825364451407) (lf 69825364451407)) (node (lf 3506491) (lf 1044943977549987910) (lf 3506491) (lf 3506491)) (lf 14227767340))) (node (node (node (lf 9739988966106397196292) (lf 125358956118106) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 69823350956087) (lf 1117009263874179136) (lf 69823350956087) (lf 69823350956087)) (node (lf 136905372803301) (lf 8560145011103226118156) (lf 136905372803301) (lf 136905372803301)) (lf 3473789)) (node (node (lf 5704458261) (lf 119852807815212) (lf 5704458261) (lf 5704458261)) (node (lf 129206375243971) (lf 1144042956669141064) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129454063665) (lf 7305649325995941199894) (lf 62129454063665) (lf 62129454063665)) (lf 9328607276)) (node (node (lf 6375612447) (lf 100060390490166) (lf 6375612447) (lf 6375612447)) (node (lf 6107619411) (lf 8855464099248444571744) (lf 6107619411) (lf 6107619411)) (node (lf 3178761) (lf 936849888703545382) (lf 3178761) (lf 3178761)) (lf 1008889885857513496)) (node (node (lf 59926672416805) (lf 128649974579258) (lf 59926672416805) (lf 59926672416805)) (node (lf 8265145767599913156766) (lf 12349145096) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3457353) (lf 122058542137406) (lf 3457353) (lf 3457353)) (lf 119858981978166))) (node (node (node (lf 5167751181) (lf 136354877866086) (lf 5167751181) (lf 5167751181)) (node (lf 13356277955) (lf 1144039658134208576) (lf 13356277955) (lf 13356277955)) (node (lf 109412288176132714901618730) (lf 7305604288900155785236) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 10200743943)) (node (node (lf 84023517546408279781031942) (lf 1144026463994478636) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 112713566560397) (lf 8412724216084984234060) (lf 112713566560397) (lf 112713566560397)) (node (lf 679987) (lf 130851950936086) (lf 679987) (lf 679987)) (lf 128652189450298)) (node (node (lf 4362346527) (lf 1053942375476953142) (lf 4362346527) (lf 4362346527)) (node (lf 1540278906820018198) (lf 9150666053121420951658) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 3277079) (lf 7231979454286396899370) (lf 3277079) (lf 3277079)) (lf 83567716073496)) (node (node (lf 12819226795) (lf 1144031961552699450) (lf 12819226795) (lf 12819226795)) (node (lf 15101198496) (lf 114358336749576) (lf 15101198496) (lf 15101198496)) (node (lf 3473755) (lf 122059079008326) (lf 3473755) (lf 3473755)) (lf 15435874362)))) (node (node (node (node (lf 1335431) (lf 14630469704) (lf 1335431) (lf 1335431)) (node (lf 12416491669) (lf 1080992560946430010) (lf 12416491669) (lf 12416491669)) (node (lf 61029942616135) (lf 7674539165976971395084) (lf 61029942616135) (lf 61029942616135)) (lf 3441003)) (node (node (lf 1433759) (lf 1116992771199516716) (lf 1433759) (lf 1433759)) (node (lf 47834058006599) (lf 1053958868151468104) (lf 47834058006599) (lf 47834058006599)) (node (lf 69826572574823) (lf 7231889370199221420052) (lf 69826572574823) (lf 69826572574823)) (lf 524299)) (node (node (lf 6789122479188201341064) (lf 1026943867054456876) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16040730831) (lf 8855464092651374805076) (lf 16040730831) (lf 16040730831)) (node (lf 16712016057) (lf 12349341728) (lf 16712016057) (lf 16712016057)) (lf 1117012563684425818)) (node (node (lf 93469629776035) (lf 8855419040162426601526) (lf 93469629776035) (lf 93469629776035)) (node (lf 6510321749) (lf 999903578733396030) (lf 6510321749) (lf 6510321749)) (node (lf 3391789) (lf 891817192172601406) (lf 3391789) (lf 3391789)) (lf 8412724187497681911832))) (node (node (node (lf 11074183301) (lf 119860995244116) (lf 11074183301) (lf 11074183301)) (node (lf 16711622809) (lf 954875276826345536) (lf 16711622809) (lf 16711622809)) (node (lf 66527500755045) (lf 7010555458514021908492) (lf 66527500755045) (lf 66527500755045)) (lf 3408249)) (node (node (lf 10805715081) (lf 116553870213164) (lf 10805715081) (lf 10805715081)) (node (lf 57729796874309) (lf 1117015860944044104) (lf 57729796874309) (lf 57729796874309)) (node (lf 140203773485263) (lf 8781559987581718446100) (lf 140203773485263) (lf 140203773485263)) (lf 15704612970)) (node (node (lf 2214764557) (lf 1144046255204073516) (lf 2214764557) (lf 2214764557)) (node (lf 132506252353741) (lf 9150666042126304673878) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203773386943) (lf 7231979450987862016036) (lf 140203773386943) (lf 140203773386943)) (lf 119856968712216)) (node (node (lf 58827831877675) (lf 116553870213178) (lf 58827831877675) (lf 58827831877675)) (node (lf 123710025195735) (lf 87970057289736) (lf 123710025195735) (lf 123710025195735)) (node (lf 3350935) (lf 13960151120) (lf 3350935) (lf 3350935)) (lf 15301640236))) (node (node (node (lf 79174032212100) (lf 125359358771296) (lf 79174032212100) (lf 79174032212100)) (node (lf 105015575691422) (lf 1144031961552699456) (lf 105015575691422) (lf 105015575691422)) (node (lf 136355080093924) (lf 114358605185036) (lf 136355080093924) (lf 136355080093924)) (lf 3383707)) (node (node (lf 14295408787) (lf 131948912115756) (lf 14295408787) (lf 14295408787)) (node (lf 129207314768067) (lf 8043735291414593568844) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192074449) (lf 855785094336987158) (lf 132507192074449) (lf 132507192074449)) (lf 128651921014828)) (node (node (lf 6375596055) (lf 981884780365217846) (lf 6375596055) (lf 6375596055)) (node (lf 12544308438262509879316) (lf 9150666047623862812768) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3326217) (lf 7231979452087373643814) (lf 3326217) (lf 3326217)) (lf 819738698957897752)) (node (node (lf 11068532857727317475340) (lf 981896874993221690) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1843297) (lf 7674701293364533772296) (lf 1843297) (lf 1843297)) (node (lf 3490125) (lf 7674737355146901635140) (lf 3490125) (lf 3490125)) (lf 128655075131446))) (node (node (node (lf 112159850864778) (lf 139653681234026) (lf 112159850864778) (lf 112159850864778)) (node (lf 46734412161093) (lf 1117021358502264896) (lf 46734412161093) (lf 46734412161093)) (node (lf 130857655943338) (lf 828750302298767380) (lf 130857655943338) (lf 130857655943338)) (lf 83571943997464)) (node (node (lf 7895918115861830975622) (lf 1035944469373550636) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 114362968260748) (lf 8855464088253328293964) (lf 114362968260748) (lf 114362968260748)) (node (lf 958549) (lf 7305631313796454940698) (lf 958549) (lf 958549)) (lf 119856096297024)) (node (node (lf 6510092321) (lf 7822338321638029361206) (lf 6510092321) (lf 6510092321)) (node (lf 122060220711062) (lf 720652914045222924) (lf 122060220711062) (lf 122060220711062)) (node (lf 3490073) (lf 855785096081817648) (lf 3490073) (lf 3490073)) (lf 981868287690866712)) (node (node (lf 16040583343) (lf 1053962166686400570) (lf 16040583343) (lf 16040583343)) (node (lf 1876069) (lf 130851011411976) (lf 1876069) (lf 1876069)) (node (lf 3342687) (lf 122059750096976) (lf 3342687) (lf 3342687)) (lf 17046683706))))) (node (node (node (node (node (lf 155659) (lf 14630469696) (lf 155659) (lf 155659)) (node (lf 62126769446957) (lf 1053965465221333050) (lf 62126769446957) (lf 62126769446957)) (node (lf 57731139018789) (lf 7231790286609372577804) (lf 57731139018789) (lf 57731139018789)) (lf 3514795)) (node (node (lf 1187979) (lf 100059853537324) (lf 1187979) (lf 1187979)) (node (lf 125907840311491) (lf 1008918473160097864) (lf 125907840311491) (lf 125907840311491)) (node (lf 7315742797) (lf 7674566191972782178324) (lf 7315742797) (lf 7315742797)) (lf 1035911486239457304)) (node (node (lf 18143619768341) (lf 981902372551442476) (lf 18143619768341) (lf 18143619768341)) (node (lf 5436465223) (lf 9150639015030982262860) (lf 5436465223) (lf 5436465223)) (node (lf 2089191) (lf 12349292570) (lf 2089191) (lf 2089191)) (lf 1053954472319729740)) (node (node (lf 123156108132504) (lf 8043735279319965663286) (lf 123156108132504) (lf 123156108132504)) (node (lf 104576584825608357357961290) (lf 891789699885613068) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3490077) (lf 1044936280431722544) (lf 3490077) (lf 3490077)) (lf 1116976278525247512))) (node (node (node (lf 7158066364012550996100) (lf 16107044936) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 34638307581975) (lf 1144050653250650170) (lf 34638307581975) (lf 34638307581975)) (node (lf 13208364209916567371846) (lf 7305631306099873546252) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 3375473)) (node (node (lf 2214731789) (lf 116553870164012) (lf 2214731789) (lf 2214731789)) (node (lf 963883583311200390) (lf 1080981565829988424) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 110621361578709332299202606) (lf 8781442893991406600212) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 14227767307)) (node (node (lf 828750302635262088) (lf 1053967664244621356) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 16040714439) (lf 9371981933915436531796) (lf 16040714439) (lf 16040714439)) (node (lf 1007675) (lf 8560172043696106668064) (lf 1007675) (lf 1007675)) (lf 1144042956669141003)) (node (node (lf 15369281669) (lf 8634103147273783115830) (lf 15369281669) (lf 15369281669)) (node (lf 761933) (lf 828743704423596040) (lf 761933) (lf 761933)) (node (lf 3408183) (lf 1044939579503476798) (lf 3408183) (lf 3408183)) (lf 9371972893730832941080))) (node (node (node (lf 188423) (lf 139652204838996) (lf 188423) (lf 188423)) (node (lf 11585104751532957843482) (lf 1117004865827602496) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 66528037642341) (lf 12349177868) (lf 66528037642341) (lf 66528037642341)) (lf 3539321)) (node (node (lf 14027202705) (lf 128649974513708) (lf 14027202705) (lf 14027202705)) (node (lf 1663051) (lf 1144039658134208584) (lf 1663051) (lf 1663051)) (node (lf 9372022478413690945710) (lf 5903651740395191353366) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 16644104312)) (node (node (lf 1279072873855795212) (lf 954863182198292534) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 1080978823360118928) (lf 9150612001129799385178) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3318163) (lf 114360215797796) (lf 3318163) (lf 3318163)) (lf 131951596797976)) (node (node (lf 128654538793098) (lf 136347495432250) (lf 128654538793098) (lf 128654538793098)) (node (lf 140202833862871) (lf 91268592222216) (lf 140202833862871) (lf 140202833862871)) (node (lf 3506497) (lf 1071984267011932264) (lf 3506497) (lf 3506497)) (lf 17046683692))) (node (node (node (lf 352267) (lf 126459138850916) (lf 352267) (lf 352267)) (node (lf 1144019320927797406) (lf 1144034160575987776) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 61030211084363) (lf 7453160227091591118868) (lf 61030211084363) (lf 61030211084363)) (lf 3539327)) (node (node (lf 954846693886673028) (lf 981896874993221676) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8634058124478159274122) (lf 8855392030659290234956) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507124957360) (lf 107762206408726) (lf 132507124957360) (lf 132507124957360)) (lf 136348770959404)) (node (node (lf 14966595743) (lf 1144014369366474806) (lf 14966595743) (lf 14966595743)) (node (lf 14295793812) (lf 9371999957110039068772) (lf 14295793812) (lf 14295793812)) (node (lf 3260687) (lf 114360350015526) (lf 3260687) (lf 3260687)) (lf 9150404799263056248856)) (node (node (lf 4228243495) (lf 1144026463994478650) (lf 4228243495) (lf 4228243495)) (node (lf 1585320401457250336) (lf 7674728314962298044424) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3490133) (lf 122058944790596) (lf 3490133) (lf 3490133)) (lf 589882)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15704342592) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131953275027600) (lf 1053967664244621370) (lf 131953275027600) (lf 131953275027600)) (node (lf 107598678076773038304034852) (lf 8781316788803793485836) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3506533)) (node (node (lf 1695889) (lf 963870381587218476) (lf 1695889) (lf 1695889)) (node (lf 1026937276964839618) (lf 1080976068271767624) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7584194605) (lf 6272640663966070390804) (lf 7584194605) (lf 7584194605)) (lf 1105964)) (node (node (lf 1261025489527668744) (lf 1080981565829988396) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 7449731147) (lf 9150548947436481200212) (lf 7449731147) (lf 7449731147)) (node (lf 1892535) (lf 8560172040397571784730) (lf 1892535) (lf 1892535)) (lf 1080980467862077524)) (node (node (lf 2617548835) (lf 9371900852629469298742) (lf 2617548835) (lf 2617548835)) (node (lf 14899962010) (lf 101166881873968) (lf 14899962010) (lf 14899962010)) (node (lf 3162407) (lf 108863462883376) (lf 3162407) (lf 3162407)) (lf 9150539907251877609496))) (node (node (node (lf 9463472261) (lf 123158993305676) (lf 9463472261) (lf 9463472261)) (node (lf 105015777091735) (lf 123151745351744) (lf 105015777091735) (lf 105015777091735)) (node (lf 131407277777063) (lf 7010501415318493364236) (lf 131407277777063) (lf 131407277777063)) (lf 3539313)) (node (node (lf 3288604689) (lf 126450682773548) (lf 3288604689) (lf 3288604689)) (node (lf 8486466157489704943750) (lf 1035947767908483144) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132507192090799) (lf 104463537258516) (lf 132507192090799) (lf 132507192090799)) (lf 15033171975)) (node (node (lf 119857371897994) (lf 1053968763756265516) (lf 119857371897994) (lf 119857371897994)) (node (lf 53331750395977) (lf 9150666041026793046100) (lf 53331750395977) (lf 53331750395977)) (node (lf 2089087) (lf 7010528450110397169700) (lf 2089087) (lf 2089087)) (lf 100065759117336)) (node (node (lf 10847144907794593103878) (lf 9150620988537844842550) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 69825498701911) (lf 828744803935240200) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391803) (lf 1044942878038360132) (lf 3391803) (lf 3391803)) (lf 524332))) (node (node (node (lf 1237127) (lf 136353804124246) (lf 1237127) (lf 1237127)) (node (lf 69823350956091) (lf 1008922871206674496) (lf 69823350956091) (lf 69823350956091)) (node (lf 13282196226605860028488) (lf 7674701295563557027852) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3391869)) (node (node (lf 10403094675) (lf 112155286896684) (lf 10403094675) (lf 10403094675)) (node (lf 120410416455883) (lf 1144040757645852744) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129722695761) (lf 7010483406417541988374) (lf 62129722695761) (lf 62129722695761)) (lf 17046790270)) (node (node (lf 2214846491) (lf 1035927976698921014) (lf 2214846491) (lf 2214846491)) (node (lf 6107603027) (lf 9150666044325327929434) (lf 6107603027) (lf 6107603027)) (node (lf 3514795) (lf 855785095410728998) (lf 3514795) (lf 3514795)) (lf 83567179038744)) (node (node (lf 59926672416811) (lf 123151745351738) (lf 59926672416811) (lf 59926672416811)) (node (lf 140202699612367) (lf 882806691161735176) (lf 140202699612367) (lf 140202699612367)) (node (lf 3227975) (lf 8560181067388035842110) (lf 3227975) (lf 3227975)) (lf 112162400469046))) (node (node (node (lf 1400971) (lf 139653278580836) (lf 1400971) (lf 1400971)) (node (lf 1441187619047604256) (lf 1053967664244621376) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 109412288176133265261609034) (lf 828747003763834900) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 117656804573195)) (node (node (lf 84022336846697872777953286) (lf 1053954470104891436) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 100344827939109294114897932) (lf 9150548943038434689100) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1007715) (lf 114359276273686) (lf 1007715) (lf 1007715)) (lf 9328656442)) (node (node (lf 14966579351) (lf 1008906378532159542) (lf 14966579351) (lf 14966579351)) (node (lf 52232641372183) (lf 9150639029324633423974) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162391) (lf 8560081977201117233194) (lf 3162391) (lf 3162391)) (lf 1026904284635545624)) (node (node (lf 12819243183) (lf 1117009263874179130) (lf 12819243183) (lf 12819243183)) (node (lf 15101313184) (lf 108860778528776) (lf 15101313184) (lf 15101313184)) (node (lf 3490135) (lf 111063962566726) (lf 3490135) (lf 3490135)) (lf 14630469690)))) (node (node (node (node (lf 1335429) (lf 13690830920) (lf 1335429) (lf 1335429)) (node (lf 3959873587) (lf 1080990361923141690) (lf 3959873587) (lf 3959873587)) (node (lf 15369535652) (lf 7010456379322219577356) (lf 15369535652) (lf 15369535652)) (lf 3342697)) (node (node (lf 1302663) (lf 1035927976698888236) (lf 1302663) (lf 1302663)) (node (lf 8412670172895966150788) (lf 1008922871206674504) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1957999) (lf 91269397528596) (lf 1957999) (lf 1957999)) (lf 12214951990)) (node (node (lf 101715631349911) (lf 1053962166686400556) (lf 101715631349911) (lf 101715631349911)) (node (lf 14027448523) (lf 8634085149367948017748) (lf 14027448523) (lf 14027448523)) (node (lf 206716307144808) (lf 882806692772347936) (lf 206716307144808) (lf 206716307144808)) (lf 1117010364392734806)) (node (node (lf 11208532131) (lf 9371909859828724056118) (lf 11208532131) (lf 11208532131)) (node (lf 6241869909) (lf 104465953677374) (lf 6241869909) (lf 6241869909)) (node (lf 3195179) (lf 127555160834096) (lf 3195179) (lf 3195179)) (lf 9371909843336049639448))) (node (node (node (lf 10000375941) (lf 131955086458956) (lf 10000375941) (lf 10000375941)) (node (lf 855785096552431766) (lf 131948912115776) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1071984270166769830) (lf 7453250294686092181516) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3539315)) (node (node (lf 10805715085) (lf 139646432919596) (lf 10805715085) (lf 10805715085)) (node (lf 57729796874311) (lf 1026943867054456904) (lf 57729796874311) (lf 57729796874311)) (node (lf 140203773485287) (lf 8781532965983954173972) (lf 140203773485287) (lf 140203773485287)) (lf 15436144742)) (node (node (lf 2214813709) (lf 1117021358502264876) (lf 2214813709) (lf 2214813709)) (node (lf 123709085573325) (lf 9150611998930776129622) (lf 123709085573325) (lf 123709085573325)) (node (lf 1720444884831944766) (lf 8560081973902582349860) (lf 1720444884831944766) (lf 1720444884831944766)) (lf 112160387203096)) (node (node (lf 1035927981061849222) (lf 9372062982216054931510) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 69825364418639) (lf 84671522357256) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522875) (lf 1071965575314260038) (lf 3522875) (lf 3522875)) (lf 14362001452))) (node (node (node (lf 9740205138888510980100) (lf 131956025983066) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 69823350956079) (lf 1144030862041055296) (lf 69823350956079) (lf 69823350956079)) (node (lf 1117024664621465828) (lf 8560172032700990390284) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3506557)) (node (node (lf 10182981044251920580612) (lf 123151745351724) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 129207314784459) (lf 1117024657037197384) (lf 129207314784459) (lf 129207314784459)) (node (lf 13577312605488510992464) (lf 90170020102166) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 9328656428)) (node (node (lf 2080595991) (lf 918834384642506806) (lf 2080595991) (lf 2080595991)) (node (lf 1744981) (lf 9150612004428334268512) (lf 1744981) (lf 1744981)) (node (lf 3211529) (lf 12349390886) (lf 3211529) (lf 3211529)) (lf 1026904284635430936)) (node (node (lf 59926403915789) (lf 131948912115770) (lf 59926403915789) (lf 59926403915789)) (node (lf 9371954918371161194654) (lf 1044936277747367944) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3293515) (lf 127556100358206) (lf 3293515) (lf 3293515)) (lf 123157516910646))) (node (node (node (lf 81000834017446539126980612) (lf 139653412798566) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 13624713411) (lf 1053968763756265536) (lf 13624713411) (lf 13624713411)) (node (lf 131407411765419) (lf 7674539170375017906196) (lf 131407411765419) (lf 131407411765419)) (lf 10201653272)) (node (node (lf 100615582834835) (lf 981901273039798316) (lf 100615582834835) (lf 100615582834835)) (node (lf 114912724033677) (lf 8634085144969901506636) (lf 114912724033677) (lf 114912724033677)) (node (lf 13651140117477859147826) (lf 828750302701420570) (lf 13651140117477859147826) (lf 13651140117477859147826)) (lf 9060286528)) (node (node (lf 4362346521) (lf 1080963973643829302) (lf 4362346521) (lf 4362346521)) (node (lf 14967038151) (lf 9372026982006338224234) (lf 14967038151) (lf 14967038151)) (node (lf 3293463) (lf 7453340383171314171946) (lf 3293463) (lf 3293463)) (lf 1026904284635594776)) (node (node (lf 16040452267) (lf 1008926169741606970) (lf 16040452267) (lf 16040452267)) (node (lf 6913040483) (lf 8560226073697495678984) (lf 6913040483) (lf 6913040483)) (node (lf 3490139) (lf 127556637229126) (lf 3490139) (lf 3490139)) (lf 15704342586)))) (node (node (node (node (lf 1597575) (lf 15033172040) (lf 1597575) (lf 1597575)) (node (lf 1351829) (lf 1117021358502264890) (lf 1351829) (lf 1351829)) (node (lf 61029942616103) (lf 84671790792716) (lf 61029942616103) (lf 61029942616103)) (lf 3457387)) (node (node (lf 1695903) (lf 1144014369366392876) (lf 1695903) (lf 1695903)) (node (lf 56630151028807) (lf 1080980466318344264) (lf 56630151028807) (lf 56630151028807)) (node (lf 69826438324327) (lf 93468420816916) (lf 69826438324327) (lf 69826438324327)) (lf 1138752)) (node (node (lf 720660063086346376) (lf 1053965465221333036) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 13893198023) (lf 9150611997831264501844) (lf 13893198023) (lf 13893198023)) (node (lf 16712007864) (lf 1044936279357980704) (lf 16712007864) (lf 16712007864)) (lf 1144034161180262490)) (node (node (lf 1351717) (lf 9150566945342316298294) (lf 1351717) (lf 1351717)) (node (lf 6510321741) (lf 1044939575007182910) (lf 6510321741) (lf 6510321741)) (node (lf 3457325) (lf 909831590682116158) (lf 3457325) (lf 3457325)) (lf 8486511163792654336024))) (node (node (node (lf 13221666949) (lf 123159530176596) (lf 13221666949) (lf 13221666949)) (node (lf 136351858475160) (lf 981896874993221696) (lf 136351858475160) (lf 136351858475160)) (node (lf 57731273498697) (lf 8560081960708442816524) (lf 57731273498697) (lf 57731273498697)) (lf 3424633)) (node (node (lf 11879456905) (lf 117653516058668) (lf 11879456905) (lf 11879456905)) (node (lf 44535120437257) (lf 1035953265466703944) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203773485231) (lf 114359142055956) (lf 140203773485231) (lf 140203773485231)) (lf 16107044871)) (node (node (lf 6241394709) (lf 1144050653250650156) (lf 6241394709) (lf 6241394709)) (node (lf 123709085556881) (lf 9372062999808240975958) (lf 123709085556881) (lf 123709085556881)) (node (lf 140203706269886) (lf 7305766427282834440228) (lf 140203706269886) (lf 140203706269886)) (lf 123155503644696)) (node (node (lf 90068884478223274941366282) (lf 117653516058682) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123710025195727) (lf 8560009900915381501960) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375425) (lf 1044949475108126800) (lf 3375425) (lf 3375425)) (lf 15435874348))) (node (node (node (lf 83572078723204) (lf 126458870415456) (lf 83572078723204) (lf 83572078723204)) (node (lf 139650796011694) (lf 1008926169741606976) (lf 139650796011694) (lf 139650796011694)) (node (lf 136355549880550) (lf 122055186694156) (lf 136355549880550) (lf 136355549880550)) (lf 3408255)) (node (node (lf 10268876933) (lf 136347495497772) (lf 10268876933) (lf 10268876933)) (node (lf 8043708269824413548682) (lf 8265096220299510841420) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507192074417) (lf 909828289865531414) (lf 132507192074417) (lf 132507192074417)) (lf 128649974349835)) (node (node (lf 6375858207) (lf 1026920777310011446) (lf 6375858207) (lf 6375858207)) (node (lf 102762974726246480931749908) (lf 9372063005305799114848) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3195149) (lf 7305766428382346068006) (lf 3195149) (lf 3195149)) (lf 819738699360550936)) (node (node (lf 11068532859376786243596) (lf 1026932871938015290) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 53332689952801) (lf 104462731952136) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375445) (lf 108864805060676) (lf 3375445) (lf 3375445)) (lf 131953610063926))) (node (node (node (lf 112159649513604) (lf 136355548954736) (lf 112159649513604) (lf 112159649513604)) (node (lf 55530505183301) (lf 1117024657037197376) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772237994) (lf 7010483405318030360596) (lf 15772237994) (lf 15772237994)) (lf 954846692946640920)) (node (node (lf 7896026202252887867526) (lf 1053958868151468076) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 112713499443340) (lf 9150611993433217990732) (lf 112713499443340) (lf 112713499443340)) (node (lf 2089209) (lf 7674566195271317061658) (lf 2089209) (lf 2089209)) (lf 128652189450304)) (node (node (lf 53330676293657) (lf 8043699250522946633782) (lf 53330676293657) (lf 53330676293657)) (node (lf 1794139) (lf 720652914447876108) (lf 1794139) (lf 1794139)) (node (lf 3375389) (lf 882806693846089776) (lf 3375389) (lf 3375389)) (lf 1008889885857742872)) (node (node (lf 8781505959783715651750) (lf 1080983764853276730) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59930430972003) (lf 6124985642184786214924) (lf 59930430972003) (lf 59930430972003)) (node (lf 3375457) (lf 127557308317776) (lf 3375457) (lf 3375457)) (lf 589888))))))
set_option maxRecDepth 524288 in
private def p23281 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1622302c6070c0917de30385f68bdf181c2f745e78c0e179a2eec6070bb9161e30385868c3f18b430f46158c5a18522edc62d0bb5175631685d48c1b18b430645418cba150230cc65d0c3116f62de86248c2f16f430b45fd8b7a17f22fdc5fb0c4516362fd858c8bf318842fc400f8c96003a2c5c64b0b1514b632c852c8c9f195c296464d8c9e14b231bc64d0a5918d632a852c8c63194c29644f78c6e13da2a2c63509ed150631884f6801f151400740cb8a82003a05ac0cb008e3a5a017c0b5005e0162724c5251d7d14de29085369c5701bc7304e2380de394a710c0531c550b7e03882de80ff01ac03f41b380a206ca170c07105c10b9603882e4836f01440db41b580a206d20dcc0510371070e03781c2838b01bc0e241c780de071a2ddc06f1c41072603781c88553014c1544101809e0402081c04f02050186026806080f701ac03d407d80d601f207fc04f01fd03f602780fc825b01b4096413180da04c2155c05305550ab602982ac854f014c15345b984f2392202ec03300b9167e0608e9e81f7058c027811101f515de316859e876b02b4711407980d601e21d8c03904b701ac05b807881eb0ec475480f5076a15dc2dd825a87630ecc1d885b904b50abe02982ae9daf059c1ed4d53895614fa2ddc5fb0b75337e6a9822719bd3b56064810701dd0a5e01182969cb7072c76845678886396a042c56701093b4e063831b01453b463d787ad049e1f1a2e6c5cd0aa918be31785cb0b9209c2767c06f03d6028a171c07105c515ce042857301e10b9e03882e69d9b01440f680a29d970c6c1ed400b844e002a764c02900ed16662ac85989d1b3a34042456b8ad60212743c045021603c22b1c563010918ce74381ae8b7316e404245938ca218cc27b45618ac2164a3e4c24f0f913a86022802d00a9168e2ac85a29d23042c05581e10017011475085fb0b2606b400580031d213a86022855b0aee3a82763c24f129516e62b386210b71083e271820e9d8b07c42634e3989be38e22e9c5bd0ba53b0e0f884e49d833adc1384ebf872a0d541d583889d0301447404ebd849e09aa75dc65f0b5f19442d745618bf6158275cc0b904153ade31f85c28a33146475ac52d0c7a1944327451b89f20d3c1cb851a8a9f153c2f34e8183da3a021a5c34b07c939ee32f85f38ca217ca2d6c5ad0cba39ea31fc6410c7d15a62b480848bc319442f0455384d6154c2d64eb3867a13aa29bc3af0a6d3ac621e8e1e9d5f085c12c82449d5b02dc7414eab863a028a2a3c0b50a8d18e6019805e8ab318e42ac4e238092388a754c047010a15cc07a4ea58cba16b202dc03100b5388e01580548abf192c2af45a18b42082232dc4f70a5a388c318459789f21646737852d1c46196a2c7c0670092064475281bf0b22192c2cb454980923a922a3c06b005e01e22a1c5d3010a15242b540058b1e164c2a185470aaa174400245658aca0212002c00500ad173e31c85ce9d4f0c841ed4ea5832206ba751c879037a1fe2750c055000203ba74fc0331c753a762b980848aeb15d404245738ae618e42b245758ace15d40774005800a0a8a741c06b1d0515be324856e9d37011c01680ab02163a6602a8e85810a3a142aa4e8f9d1e163a74bc15701dd3a56324858e80b3013402c45cd8c921732746ce8d0ad104be036812e9d27022c10540fb819a03ea748c0ef00aa15bc747c6490aa915b6325856c9c8f01c47234e8d835a3a2e2a385929d13197c30dc6510c353a1e2c980850a8e15a22d0c0850b423a1632485629d0700dc03c4267811602341334e81832e06ca315c4d90a9b15343154e7f8a6a39f670a851684c300d4718413380da04ca12fc261013a097a2d5c09f04c515462a885aa8a370d742f3851b0a9f153c3224e7b8b7e09b273cc4450a2d051609581449ccf399c2d6454b8c7e152c2e1826a9cef03140c44e7585420dc2739c17104c602841ec45538aa616fa738c5bf0b4b19742d24e6f8a4214da736c0e306c939ae075822a8b07160c2f1c6410bc515f62a7857c8b6b17dc30385b49cd3177c2f8c65d0be1399e32e863a9ccb030c1054e638a9616a411545eb8cba17aa1b9c0eb06e539860fa81c29cbf0a2c17c4e5d85ae0be272dc5210a66135c32d865d0c4d39661f1834b8c7e190430143438686023c1a54e5789fa0d341ad4e55802a008c1484e538332070a02fc04d00bd38de13c8e369ca32fd415b8bee9c9f014c154850d054d016e02680bd0232016a2bac6210ae93936296860b0c82194a725c50d06fa014c18f82a89c93014c18f82a69c8f0c841734e4589fe140c1e94e4389ca13b40f8832901453906044818d812e06220c3c18d0116061a71fc09d031138f6280845a80bb013405f805c9c77013402e4e398186084a71bc071063e0b7a71ac37d0a1a38ca716c07104ee38b2719c31907af014c13a82a887a70f5c04f83d29c630134060805c9c5f013418c82a89c5b0bc418b82de9c570c641534e298a5a09ac32786510b81389e0d381a5004d38961c3852d0be2388e32e864c9c43066c0e14e1f89f214642068e1d8c7a182632886089c3714b42cf862d0ca938661ca83889c2f146429a8e158c76384e32e865a9c2313e428d4e0f8f86122443c4e0d891e081c26d4e0b8a4e085c12682429c130e5429283ab06aa0e1a703c207091e076228bc4f90a2d) (q (ReplayFast.packedGroup 6 0x3ecc5d3804f009a041c5d74fb3809e31940268bb898fb006c00880e698cb31f4085810d18c931f663e810919993ec604b808903153ebe12a8e6f1f5b09ac7d5c5c90ccd3b8e04c80891dc51ade15086b69ceb004400e81a88cbb197473a4f83813602247c14013809a38ec03080130302028a2e7c1e10b9d3ea60f08590800b00140d74fa79ce209b27d2c18f03d206ba01ac03500bd0c9e19382a88baf09dc16f456583c602a42b242cb859612942fd85d68ad3011c0ae85689f47044407e4f7b9ef61292589cf090a2d187e1cd83a5162517d630f85f49f4304a4122474d80ea1d327cfc63d0c12102a7cec3f908153e6e2378e890a653e661408f249e6f11fc79b847885ff0b5c17f4f31882a104c0208f309f2f125403a8f958c6a176c1774297802a0a5a7c9c25504d93e4601d807e9f1f13e41d08f069f1b35cc62481cd1b0d3e2e038806f08fd3e261d280d51e7d3e1e19884d69f0b0fdc27d865a9f0713741a44f818ae60f927bfce130a6915162a285e706b53df61d18f068e0f12543834c6f8952139a601cc7d18de04dc60146e180e201bc243847f0dc10c3e18784a7894e3dee2fd85688c9313e412c86489a6b07440e58c3c985f30bc0e68d349ef310e420a470780e201bc24487069ec712240de824908e216ce30f85b28c5718ac31a4f058c6a398e306840a98ff3c14238470788fe1c1a602c5271ec51546035806d0aa2301463f813b1845305e2d785a68cc3398c3304551982e33e2115c22b1c2215443234e9782563a5c1224f7780e201b41c94f758a9e0d7260ec13d026a3072787cf0f0c613dce795835a9ee312ac2754f6f89f2145c31e8c718c121764277840c982f31c409e8c16980b04d409b8c049edb04ec6164f6b9952341c09d8c469ed307cc0cd81b4880f0b0420388209ecf1484244849f1ecb176432f85349ec712240de86371d4a090a7b0c1970369032e024818f01950c36034830d0ac52e8605480af174106860c781a09ebf05940514f5d81863d6e0b380a29eb30c9c1564f5783d6388a7aac48b1e813d4e2208445087a2b0a70ece1d0a2d3d2e0278f4a9ea313e47834f4f840e38a27a6c4d90a9a190a662cc9f08da331273dce7b07113d2e029837c9e930afc67345738c0a193a0b4c0470ae503460b480d102053a7619282ac8c0f0c7c303458582a23a74079416b82d607d412e4149874e01d417785850291085605c807a841b0854046820c9e8f09647a2ce111e8738547374f4187ee103279fc34d06b93cf61f28f3b8c0a199279cc49b0a693cde0fb8e228c0f09e415442998c0e1872147c28f00320a6279ac6350a9a136a799c0bb00f53cc613b82909e5f115420a4f2d84321052795c5e70c9d3ca61d6839507c93c9e16b8eee9e4b1784304840b09e60d6a791c24f048d3c8631a861f08e53c7e145836a9e3b0a2c20b4f1b819e04b278cc33d07e93c5e1d4838e9e2b178c2d84f1385ae0e32788c5870c9d3c3e2f1835c9e030e847804f0d82e60fba2e8c3970ba13c2e25a80a29e133adc1364f079d6a3842782c61f0c6915fe752857e9e0718fc30e4f0180ca018c77fc17d028d3bf631f8e109df70c6c1a080a29d170fe423945d1869e0e2a2c2c5db0b09173e02485d10b9e3a2c2b28009035d3be603580b70145173617182e704ee0c020c4c0c503110a8e15185cd008930a66c78bbb856a36325d1cba3177602946144ba38156029c5d14ef783de3b721e5c06d07960f04051801b02653bd60b480d102593bce05f8ef1806a38ea077c15b044e03ba0dfc0ad03ca06440df4eef877a0e32776c0cf1dd705840964ee9871a04ba773c0c303093b9604e81849dc713841094d9f8186061404e820a99bf337c6cf4ee186320aa276fc34f070d3a3e04e8e92835b063c7508e8f03593b76063820e9d0702e47414e9b82c63a6a32cc01100f102d632c80b49db702841a24ed383de05c47694ed9895a028a76ac1ef041516562de85949d9303340814ebf874614b2757c1e1083e13342524ea98062017a74dc11703093a5e75286369d2300941494e878b6e13da73fc3a70cad06fe0e68029037d398619383d680b300cc02c418987d60622729c5c90a59386629e81fd04c9385e20882948cbb17bc2a24659844609722ccc0bb05ee01ea0dfc1bf0b32015232bc52d0cab1724136465382ca0612328c03100b1193628880fc8c6702ec03c415f816e061207ac15f01e916460248632809714842c8400580960012325c1511d35165e29085968c93148470b464182a23b52316c1511d0d18960a88e908c47018c764458f83ca163a310c5271d5d015e2908e7e808b011402b4055808a015223ac52308e911ce291847288e3148c238446f8a4611ba1c3c525070d06b602481ac80ef018c03b41bf80ce06fa151c04b05450b2e03482ca854b012c15241af809206ba0d8c049036103c602380f081e7011c07940ef808e03ba1b0c4fd06c10d7e27e835e86bb13f41ae45338a4214ca121c52704850e2e292838a871314941c4460b8a4a3862124c5270491091e2938246848b149c122435b89fa0d6a29ac5210a69103e27d840e881713ec205440d89f610322d4c6410b5115ee320857a8c0f190430545d98ca219322e5c6510bb11676328859c8b0319442c045638c92158a065c649019517262e585c88b6f172c2db45898b96) (ReplayFast.packedGroup 6 0x1a4c05a8d108d6b1ad415f82c11be51ad66ee82c31bc11a9604c8e64800f0f740034585876a078474243df8016025c029801b066a1612003c3df000d1a4e04b801b02591a3e04b808903091a2614584128427138c10940a980c60784054856a85970adc1654673867a0b12312c2270c4919c60e980768cd70ee42fe85788cb3137c109464b837a382a301c49d084d175624e859184aa14d2005c04f0b22002c10d8c688017002c2ea836f07523eca2eac59100a6086c65c40018622010c0ae836f0cde02b40f0856302d2155400080548b23014c00583a91e96013c6d98ce306de1aa22b2c0530aca36cc2acc2b91b79084608d82108a93377c1608df689c30ad415d8de88423014c0268e5117f5046e15c82bb1bfd002e08d800b0ab2152415c85d50b220aec04c808900a6180c108820f0549084604c808900a2013c10e8edd1a9634b46b58cf3005a02ac08580550aaa3a5410884e11c0a10947d2462381323b746f44591843636f20c8c1910b21175608d85d504363612301c3eb043637022eac11b066a1a3c10f821b188e074c69c45498236014c2a445cf9b2a37f22bdcf430a2d15960268bd48ab301342ac8bd48427026404482128ab3086c08d4549843636ca236c05300a235920cacdf1058637da08dc053023632e2005c00b0d61046e00586b102360ae46608cbf009e01341f58c691912047c0858676832706540c9854087cf145c2a0863a823701345d4400b809a0f740058ba907ba002c029804d0236086c5e842cb85662f9a08dc21b0016046c026821f1781046e0058007059601341f386030af6043c33b8bd502362ef2165c00b0d6e01341658bfb033e1b1c22584150d690c3e04c808904150b2e04d808900160b2c1a48f8309c60144026821b178a3edc5ec8bc9175e063c1898425015e19ac2c842cb809a001c10d8bd2858b105c23041bf87ee102a005c00b043606fc16282bb19850b160298cb8837f001c35b81bf08721b1c28b86430c8a175430282c507c609ec1ce83690d4906fe00382b5197e026c044834506923e0c0df8051192632dc21281e906260ba42648099003a0c3c65982730596118c23681c519390c3e0288c9309c632840568cb703d20ba404c801d05e6301c0e18c9d039a15242b08622837f0ba427184c905e20bdc2ac8cbb013200740e1830f1f6204146528c0d198a06fc64f455980a232445ff80511932325404c801d038611f464781cd08da1b72187c04f00860c3c6368ca7191a32f460780ad03c2042c0a88069061600a474c430f809e013402183130ab22e8c6428c671946302c085815100c600a41874559884a07a41898099009e010c00e806904e60b2c231846d038a318c6008c9b18f600a4052810b02a20c3e02a85590ac9002e0058007012e37040c48dbc854b36cc15d8dc28017013c0058ce302163472005c0070d6e026c044805300a2013c0268043024a1a2c3348db319c6355c6de8d1d056a0aec0a88349068a02ac6d685171b86132426e84e305e218ec6e28d851b72384c18981e9084a09cc187800b0b9e14dc152462d856a36aa1a8c01f0022385a003c05306a2001c6d945d3882239d219ac0890cb1001e10d8335000d1616096853d8a7a33f409d8c268a7b04f409a8c1a800f086c003853d057e0b0c1a886b700a6013c6758cb902120d9434586810cfe145c1ce854f1cad001e29e8007020a3ec47004543821631a2003c0070cee0cd6027804d065b390408f40f385ae11e2003c53d057e0b0c1a8832d066a1adc003868b0a2e18ec3228e130c0a03cc1f2c3a107c903ce1b6805300a2013c6758d650a121a3428885851cdd001e1b68053003e004408d8df71bbe34a400382950a860a4a003c04f00a633ac0a880511aca00742088d451d4215542b7862d01e6001c113864b1b9a07947158d7a8a870a2c286845c8a7b0d441a9c04d00a62fba1a8c32d066a0ccc35b82b705720ac429e87290a2e18f431d86450bc2384c30286710d261c3c1ce8e5706c20d6c1f2835306a20d3c38d8543020e174c34445438e2a19cc028804f009a010c5d98bad079a1cac737853302a6079c21285430549174e082815101e215e42e982a50836117a349c32f066614f438486710d6e0ac415c804d0d262fa2386c18f1f511a4e14584608ce30adc15c804d17f514f615c82b7009a14f45fd45a3849e39ba29ec53d009a0ac415c8be88a7b007c0088fb9052a104422882b9056e0cb419a83330d6e026c04b8051009e013470c8bb1178e2f0c29e83d90a22168c5ef82270d25168e04c809704c914f60268051178e013c5d8852f1d1a14f42d1870d0ce21c8c253851702a21914302800c9d1b01440268bc7031e013c5d8804317be056c11381e70cd63a327dcc2b9009a19b45ea44a780a201345e3804317fa168c0f484a68cdb086c1b245858086089c0f3866d0b092ebe026804f175e05447208bb89f6f07a40f08bd909be2f22151cda917a100361ce83e48007003400182a2974f013c0268ba69b530ae415f8da89c33014c0268bf9057237d2700c053009e0ae4675810b1a51168e029804d17fa10945f742098b460822632c09700a6013c6778df1044e10946e88e191c011ade63280531bea3ecc28086b70d4136567018edd1b293ed60268bf89f67013c029837d0d51319604d80970a0613fc1ec4ba798ca))) (q (ReplayFast.packedGroup 6 0x3842108c63f0a2d083e0f681b88363065c0db41ad8916102a0d5c1011d92049a002c0bb00f9000e00180048347111c2208a0c832b23fc2478b2883270d341ba407780ee3db468040ed889203b20c7c5110a1e0aaa0c6c2b90d6905a60a28acf09322b520a2c49d09362b22099c8290882208a07ac0f51ca1046e5fd80f582360652077c82101db113443640d7833206a2065c16d1e3502d61cd8144816309d471040ab84c6142c12e40a785aa11e204dc4c10142130a028c03b00f100ae030805f011e0064153401d8922102a005c3f71f3e145a000c09b01120144027800b003a0004055802b056a0ae415d8cd919ce33bc67986dd0426304466d80a5014e0d147c182e919ea10942e98cd70ce215847d240a7809e000400e800b0156013415c8cef01a6029c67883eb023e33440868676814f0ea41f780970112061402780510156336415d8cf3056a339c2e98cd7031e0ea47a582b919de084c66d81e1020a0ed405385548157013c0268bb0814f3a540d782a10d51015610c841680a70e5c1a7835a800f0e5c1a7800680873854708401b8a96145a007c57307d1001e2f0835a8003002c064801d01a60144027804d000e00ac15a82b9021200041088d671bc6003c08f86a51b2602b41da81e10aaa155c2b78e950ada035c6a381ad031e088c0d781ab18ca37f2007c0070016042433b400180a6002c0038109003a0ad401580c901a60144027804d0086000408f866900360154053868106ca0f1c1de867f0d1a1a0c27e834f0a420e5c1ad85df0be20e1c1c4827302ae03c42b8800f032604d468940a78016001c084801d009a034c0278001023e19a415d82b500a2010c14e80a71ac6188c6928bbb015605442c240a7803a0a74150800b000e042402680d3009e000408f86690576026402880430dba029c6168d2d1a26029476e8d15076a07842aa8e950ac603b40d840a78d2601de09e8135183d015600e82b50016034c6f380770dba029a00dc3a906de3d2c340400180a60074003800b0212032406983eb1e96000403b86dd00361a041b780a68003014c1f58f4b0016001c084801d05760ad40288d631bce188c0008bba8037002c069805307d63d2c0b983dd003a001c08482bb0192015402180770dba029c0ae831106de06ac00d866f0df615e42fe851707720eec32385c904da09c412a8257049e02b407a40a7803a0aec15c800b005602640288e031ad2317c6fd85cf00c609cc1da85550aae032c2b680d71a91006e1b7801a80a7002c0038109003a015402980a707520dbc7a5801b0d01029e029800700160424069804f009a1adc196868a80a7001c00e82bb0572014c02780a706fa0ea405840a7803a001c15c82bb014e0dbc058c5170c8a181435883a107c5029e00580070212007415d82b901a6013c02687130d02145c08f864502e618141d083e8803708f438b400780160074069804f009a02d400d811f000e0a7c14e86870a1a1a02003c0b5009a002c069804f0036047c3348bbd00a22f1c00e80a70446089c5ef800701622fec1598be90dba04f45d24007809a002c069804f023e2ef45fa800707ea1a12058c15100a201345e380c90136025c0448ef717960784057816906da0dbc7da80b106923e0c1ec84c90a5e129a058c099012e0224026813504ca0f2c5db40a78cd2054402680c90132022402180ef0aea02c405380af17ea2e945e586dd17d20acc1078bfa81df01440268bc703c207a45e58bfd1dc61964108401b816a0074005804d003608445fa82b1060e2fa4099818d0536068c064804d008615d40318069174a2fcc17a80ee85370134059830f1795068e02681570d262eda0c6c04d00a22f1c04c80970446089c12e8bde826701440268bc7013207840f48bcb1c722ff200dc0890016007405a801b031901ee13883e90c0a171a00dc0c9012e0224026801b00220f741f58bf902ba0c441b781ab0af217f41dc837f02662edc09d8385174a2fcc179807a816b01340058105020e1a3c5de405580aa002c0698ba7020a1a3a02ac04d17aa014c1528055015a029400e82b9056a02d46c18d7f0dba30ea05ac055014a007415a809b011202d42718347188e0bdc6d640b580aa029400e82b90112004403c8c4480ab002c01580550aca02d40d1804f19c6013400e800b01a6013c0918fb107d63d2c6e0836f0d01068e2aa856f0aae002c015801d01a60144027804d00860474334829b1a3a338c6ab80770c8205440648db9061609cc0d1429b809a002c069804f023a19a42aa856f0aae007415c802b00a2010c68d8ce11aaa19040a880c901e20a6c14e81a38346003a0d5c15d06de03c20d1c1ab0ac502d600e82b51b5900761ef80530d4a363c05a83df00160d4c19a801c81df0224008807a803b1c240698053003a065403b8109015a025c0298051008635946f781e1076a15540c4830d1be901de00f801105e20d94148401d8e12032408480ad0056014c23683b50aaa155c2b7855f0ada162c06b8d4518b2063c00f8011003a074c17481a307fa0a4a00ec053003a01dc33881cd01de38ac698430d82ba0c3206bc35106ae035a384c053009e33aa36ec0110b3103be029804f19aa34fc06480ee816b0d4c00580b507bd1b1e1038270816b1a940298099012e01440278c2919d6359408480c9076a15542b780ef1b9a) (q (ReplayFast.packedGroup 6 0x37be046808b04c537761278f669b7b361469c81cb1ae136e65bc81bd144d2f4615b82c317a1365623f84af0385166601d85989b0705bc0924d7b811a023c26343e789f20f9a6b5c31d068935a612a82590fc91a8600086a09acb07ec0da4721938e09644b2471f875e2cca38cc7210e3e0eac38c499f875214ca1a9c24f06a6091a4a4c24f04aa25223cdce0b13dd1e665008e0b133d1e4e6d182699b0a09a468e4773849a1dca3c8c7910f320ecc3c947978f360eac3cb4959937a09644ac4d5584aa093c4a94d49931e27c47058a569a7f27041d989be9a6b059413141338266209a698c24f08d934561988d149a370e643384d15891a3cd2299ce7d0a650b3617e85cd059a391a689c49b04aa015a688c275055511be1fc846e9a03112c223882699fb0b245774cf587520bca678c25504d529661a7834d14b133ae27d856299b70a0c66d4ce79f5614d2670c08f07b5336e1408a9099b30bdc53c4cd7869e0d545874337867e0cdc0514cd580820a4c29bc0250351010e02185368e473c0c2c546838926121449b4629888e081c00d44d9892613ec2ec86370d0618a430c84d903961c8a662c43d10bd3306163858a8c4f3dfc3134085810a17e41dc4cbf86aa0ecc73d8e6e997b3cf47374b6396c6120c244848512511e461d683af0f211c8e1fc84708c5f148c7268f9c89b718bc26d45c5840e38342e2826a8beb17d4237471b8e361c8a65dce111c2a14d22e2c54d0b8932de04f83449967081c40342e386420b8a622c49b188918ae103862a86e70d541d58372994f09ec0294ca389361642102c20709b1080e1028203010932862ec865f0a65327e290852316f1327619082e0993709f472b4c998a46176264ace591c21324e6498495090e23fa649cae50912238a305c34f0c15324600b802505212d362918b4c91d33244243848911d1324657b8495123d06560ca84830912240207dc0fb1c69323e1ce83971681323619083d8990b0d3458e454f872e153a1cac395162915be22f856e98f70fec24c847098db191c7084c6783d60712632c27705c12c265848487091223d2584c939092a2c22614cc290912120c49e4935926a121c244848311e12d2e6328b4b09122462632c483091e245a5bacb750912120c49d4c6398c6121c24488f298c724dc24a8b0698bf1224241889a988b3d3428b4c3b893a110426b4c2f8b2209547d64b4d8a4214945a64bad8a4a2eb2616c5d90b8209c25bacb75091e24da614cb77091e24e2582c2a10c0524d66148b05092a24d2172c27705c930a6246848f11dd2d8e5b1848f0916249a5b1cb63092624d2613c49709cd307e249800a983701d40bb8c26966b0ecc1d68b3498230e841cd8b40981f09540254c0b865e0f8a603c44b0ffd300627c851897ff09ec1b44bfd86c60d9413b803f05252fce2288412974312145d04af9874e0e8457c4af587422bd2520c3a1074e290257ac3a715e900f6020803d06d12f9e12a8e2897b3127c3ce8e890a692c461cd83a116212f1624b820109d52f062428e1d1f392eee24985d8976f0d3c1a68b328803100432d4bb389220a0c58e4ba3862e2e8a5d7c49f0a652eb61a78b1c974f0a0c7924ba3867a0b8a5d0c48911851a1e5918686964f0fdc7584b239d8613b2590cec509d92c7627e8f7295f70cf41f84adf867a0fb2567c33d09c92b2e21e85188e2f1c5c1704a3d807201fa506c45509c91c6e242871a8e2f028404787168f3b0fec24f846e83db139427381ed0e57031c1054729865613b2391c723092612444774723924e125457d471b8912121c475471784161aa20eece1b03b9177603a864f0bba0bb238ac291082d1c4e1d283a1074e2b7a387c3a715d11c261d38a3c8e0705f432b46fb84aa195a370c43d0a2d1b7618b83ec8d63114420a46a9862e0c8c27546a5862e0b82349cf2b06c11a3613c831f05c11a2e6e88dcd05623722343c323098d195632a86668d0b000438146838a460fe4242840d9c9a1032340c1fd09d519fe22288668cef05f40bb879c8ce30ecc025422b81d608aa337c1770c1d19a677683ee8cb305f4320c24d094d188e0be860f84aa129a2fec2c50831174e2da82488ac7122c2b145cf82e609b22ddcec11c21162e2428e8a8b0b199429943e78a460fec1f3457986be15ce2f3860e85cf0c8c0fb82e68ae309dc209456f83321052173c1c5004a0b9a2b6c4410a2d159613d84128ac7111c28c414b9e22052a2b0c3f70876122c782455f893a14ca2abcb29093a2c822aac49b093e2b2a08dc49b093e2c8a07ac0f50235153e1a785d11cd20d6a2a5c3b31b4915262f885fe8a37035428d41ab83560492270ce5304dd134e24c8b26898718142e483e909a609c223ac3fb093e11d2006c3af049e05f429b8f3b001913061408e56828b051456844a79e123842236c49d0a690f7e0b080a2801f05f400743cb8a4214621ddc63d0a2d0ed60bc8776866b13ec19a437583ee139a1a9cebb0a690d46241848516390cd6291848507f23c82196c3a71f2d002e21e800a802702f4009430d9a6a30ba0a4c49502910636195818c8153012405442cb85760b2a0d0c4e10a9100b601681a08617058c7d14307815a2e8217bc43b1ea90bce12a8e6e854b0e7479f418982ce062214fc1f51c450a7624a86e0853707cc2dd427385c209dc1b442138a9e) (ReplayFast.packedGroup 6 0x26600084ff09da139459184ad0a063e2c7ae83f51d260f6204bc3a1074e2a1a044c491119d013e127894e80530ae41588bea803f0af46f840119e620a3a000c001061e004427684ff0e0a080428286eb1f5e1bda008c08900220fac28f8001003e0d8c11e804f009a19f463e8542803f022428f833d0cda007a008c001011213fc19e8701061e004428a84c91e660e9c38286f70132025c02682630de2093c5ce8be118a6012c6ed849100510c3e1d480890a3e0fbc11e868e8113022427f8385061e35aa1c2c6b70752140c789868487070e941d38ae284cb1a6c34f869104ca1a8c30c8093012201c4037806d089e1aec24481bd0a0e1b3c131824f1aee340c1c183850b2d1a8e13284450d4515762ae86d68d5b08e411046ab8e520fa234bc217049a301230ccf770d59185e10385528beb0d3c06a835c8b3738447338e0a8abb1bfc37e86f90dde06f4038806b00de01b403a8c3718260b2409586f480ef01dc63a444f9f161af214ec707053a1eca1c3c2c9090e17d41c341d985063c42022c1d9037a18642cd40298052113c02286170ab915462478f4e85df01d4177454b9d4a382a186c43905761ad2132c6cb0a0a1a6c13286970d3e024c048824d04ba0c342a5821d0aa1152e04880871e110c36049809104ba1a7c34b824d010e082c186869084cb13fc2818f77012202541ed809304ca1a7c34b86cf0d361ab4355824d0a9530261d0852702fa30b229ec53d1811003e1d0800e861b01ac037830c9f87024c04882629f83148c24383a70bb127ae1d083a513d53efe011831f87260c7c1c64a4f8742293a7dec39b074a27a27ddc39b074227da5a1c3a11685297e1d0839b14bd0b3e16783bf07193ee629184831ea1339e1278ce71c693ede1d085d89e0b0ea47894eab9d6e1b8267dc3f71e0918be242862e8f4712447ca479799f61392258c4b11d551e463c887970f453ed629082591ec9083e0dc820f09cd12de25b847a9f6708442d84fb18a4e38a27d6c36501970e4c065838c9e4b3c941dd4e91802e3a427d4c03700fd3e961068d869b1b0afc6c64e1785160d8a67dc3291c2d33de01c8f32982b096410b8242938b271467b8c1499070cf417c4a7b895211e24e2c13d182925866ce84211a9d029653d89c504b22582022c0a500890c6618c82ac8aa7382c1268552990309fc00e4c799f563e4a612c3ed018a0fba610c4fd074a176260ccc19027604d46124c19983204f467d4c099842302263acc0d18f204dc6444c7398e604dc6404c21990604dc63a4c15984204d460a4cf7827633da220c44110da21fc21d887488833e94435844110cd3e9621e844710e53e8e5ea810b19c53e7e19085d69997054c66540038842000a7cec48f09162362632c31718c93e5e163838c9f0704b4149c0150525091610b8244863f05b4096410182de0402157c78d15de03ac4c1429380460a4a0f9c0c100c1066e0cd81f3036509e618f8279055d3e0613b8c9c9eff0b5c1c94f7587820e3a7b9c0cd01fd06e60fd81b88dbb0efc36e838c9edb0e947a84209815a08240224f6787423e027aac0d506c12e8e1a68ba29e9b14847a84f4b86420b7a354c6a9095a11e27a1c39b0bb13cf627c83a70795146627c83a70a310e262da83889e57109420f8db48cc319847374e79817a0fd20e3c479038d392625584e69bcb12ac23d42279aae089c6d1471982563922388c2b51bc91a163428719075e0eb43884bbf869639e2083c109020e2efa790c3a518012e8e7ba85169623085c12682288b9b2e8c2e6446f890a11ba23bc3a516210b9e23b82e69d7712147ce4a218a423aea2bac52114410c2e066830a808f011c2ba4bbb89f62eea788c527073a1a4e27e869298e313ec6384f0b89c6117a64dc3a319353aae0628eaa9e1308f40c24ef7840e09ba259c4b31e15160e1cd834f01aa0d742c180b49c2f07c47ae4e0387820fc21f2c17d07c92c8659084e49beb32a45ea810919c506860d08be91c2e2fea5fcce031bea0aec5fc4ee38512104a5d6c39717593b761d483ee803f004400f82908ebb093c3ae471f966a1c7c5a04e399c722a02764c4af03d613aa0ecc1bd03b13b161de838e9d870a8459f4ec1839609aa510c5270a46288275dc5250a4e280a6b6c28906cd278624a848913c134be254847a948712542448a42986706ec72845318a623722186c30d1ada30cc0e98d2e9ca701c4729488584aa093c4424deb8fd20e8c3f54de7810e024c10545319bce14c46f54eb1886e14342dc4e99888a21da734c0a11cd107ae0f581f108f53a5635884a91d1b3d5c23d4e8b9e6211e2744c1eb03853a160de82429cfb08fc6d14cb7811632da6c2cd39188e074c6c24e7b8082104a637c45118dd39d66f78ed49cd3023c1054e598332072267ecb3319fa2cea729c277004d334600b80250e29150e6688c890a862ea2078c0c901e133467298bb1021a3342729c10702122ef2670c08b19c1394624b847a991b32341c94e4183fa131a6dccdb9127d38e6513824d136d38d6127826c9b2b11e423f81991b29387616e84789c33193411b4e1785662fba274cee1064e13a2702c495107535ae2768d6b09cd35564148863065e20e2390cd550e41380612789429bfb09345104ddd89fa377230cc61908e135a63f187fd049a20523e4cd690f921f2a6fdcd9508f1)))) (q (q (ReplayFast.packedGroup 6 0x3e1a0cbc19708290a6675d829908dd0f7e1ef813b026e321a1efcc0d026a30aa159c06d07bd03be624813d1a3d03b60768d0101de21aa076c87f01da20a200fc2b3003d37de6f48df7056237fa788c12b14591bae01981971c7602347b0850f0dd53c3e0958cbe9e0713ec27e8b1e8f470e8c14187a286df37541b78dcc99f30d545264ccf936629fc1268a22999721fc3e282071025331e1fa816707d9268e25d8c0282b7027c16f4159868213aa0abc5210a4e289a0a8ca3702fa2aea078c36f01e1053e0a7815702a2056c67c414f9346053c0ac8cce9347332c663499192de268c15089909c2b384470a85908adb15b478186f68dd71bac71d4dc78882115c6e14d599b8e3cac6ac470f874a1c3a784c33d09da0bf405c8ee49dff05dc67346558caa11b2772c2fd00a20be276cced915fe12544954ed98926124447946838d0624ac2448b649d6f124c24887b29d430cac7014c81887e0fdc640465d86aa0eac32e4e9788be1052749c12b1ae539fe27d848b143539ee08b81869ccf13ec3174e4d82da04ba725c34f0a4e3c3a2d6c24d0b5a35ca722c95f0922255a305c3a907c91526305854907c938e605e8e9e9c5f093c589468180e601c21c4c24d0711098e1268b1283df098c0f78680980f301c4054e1b8736270225dc4bb08f10e261d2812b069e0e241224e01984a06141f74df182e63b72699cd3306c91c0e1d087029bb70e8450d4d7782fa3e4a6b9c24d04891a4e610860109fa09f4197869307d204f47ca4cd382fa38d2645cc8b020e334a6b7c17d1ecd293e1d28a4e9ad70cf4276457f8afe0e3269bc3bd15bd0a4e149831e8aff15fc1c74691882a3cc479b468f8d1e1a42699cec5077a19a25d3c1291e2d2d4e12c8e6e81c31c7c5a940db81b603840134205891e08124a6c491174d07f606281fc8beb0e5c2fa46fd88862532014c2b7005101c61d08efe809b01c402646fb8a421bea33fc4fd1e0d151627e854489b3148c26c466b889619fa078c66b01e1156e18b855a8d7b1af437e8dde85470a8c6d8440b87ee10f42054d0389f63022270c52709c10e7e1cf82831e4901ee0be807a995f0fdc378843b0ae60072652c24d1911325e2498c0086970d2c70844d7893a135a205c40b1cad323e0be8c389913085c7354c7d89fa3c3a63dc24f1d7a3eac7374ba787462e9a1e5c4f9079531e62ca838c98eb123c31841fd863a07f2634c2171d2d03ee07d836298cb13ec21f83f709223934640440b8ae6102a629c3a501aa084c79f4c3f82ee16167088eb71c690dc61a683710bde161261ccc7905e51bf637e8df0868f30941a383ec986f120c6224b5182562d42618c4850926231a0a9c15502a615ea616cee90721077e03a83a71c36077a609c4fb09fa2a62605c4951f6d300e23f847903ee131226bc62709ad1e5e3cb84ec97df0ef47628eef04ee15fe77a8e4a81f70fb407d83ee816b04ac0bb824d016a15fc1224beb825609122c9c527042e164a1e6c3cd1e252f8639584e497530e7c60544f787ee13da217c2d701960da205dc6ef082e0bfc0cc8039017506e621781b88c4b32bc6528c69175232243128c96973b04b4098816d07192dfe00b802101cd2df60468ee495c7009420a8294950f02dc03e4a1b8a4e17624fec24d04b228ea4fac31705bd271621c8415088126c631884ef0815265e23885b30485256e4a4895a931f1c7c5af486790ce10ec221882090cf208c2248866929b10fc43548f5804a070c0e481f7014d221628384ff08b91dee22380568ee7008400a81a88ed7149c7a8476988aa39ec797475d849a1c12257c4af1db10076141801c8e5313bc70f47218472037c110470782ee39fa382c17716251c061d3848d0c6109066d38d730482342237fc07106423d6a0e6c1cd187e30c40e58c388dfb1af415f8bee82972df45bf814a832307940c846f99f4634722eec4950bb9077624a8075074e077237bc48318f51bd60de8c148de30d3414183a306b51bbe16b847e817701e404680bb1cba0712256c3a507422c621cacc8f072a2c62022c48f09320fec02241fd83fa3d7a18dc31b095a095412c876a839b07346b781d11a6d07360e981cd1a650c8e04d84c5064611fa168c2d108f11bae04681b28b1b06f43f3455b85e20d1a0f8c58d0ab5013619181f100991b3e0568ea0817f1b3c717404d809a02fc05146d782de03f20c8c067032116561788c64835f16540d746cf803238c235ec6bd17d20ae46f146bd85620ad45fa40c98a46032235dc7570d6f12543c546b58926124447a46a389221d4a34fc9c518051a6e423824f0fd502960528a1b049a26c2348c9ad14ea093450a468f8d1e257c12c89c28d1f0954127894c809f029412a804e8d0b194444388a104b22332328c885113e093445b44ad86361dcc3bd431b86361da21e1c7211c710326292852713f9011e064804680f70e8403d431b8eba1d7a187c30f02f205dc404430f8e7e05f439940998d0a20aa03bc0c10ca1000604c831b000213fc7c5830f070a0cf41f58efb0a3e05b41e184ad08fe0b7c00c8f33043601da256cf8b0132000427f830f070a3bec0b684ad07d60cf403b8f33002e070a342c2551c0119f64c789f1049a295a30cc9f5132e093452e44ad8436147a227c35506e10e160f584af09cd0c3e281831b1c8a0f6465b816d1efd) (q (ReplayFast.packedGroup 6 0x136c0b9817707ea0fbc3c387510a160cac1e084470456300226dc821091631b426d85070881136e1cd88a3040e1b1c26d85c3065618fc1f685170b89228e28588a298db122c27d8f250bb2158c2e08efc950b0e6c1d38a8489ab05dc363400f82fa13e4636800f0b9213541384aa781c61ab23c2cad70f0a1d744bb44c39e4a2b145618a31156e145c0be83a10c8a191c2618c008b8b0f0455a422b939a25b410b824d0b8a2b5c553822b0f0925b61cd896c939b0e6c4e64fa793a22b1451887810eba25c2451c8a31172237c444875d0ea13e8e37884831581016e02d82209c7f023471f40ab8a7e05940554fa1811e027c0c24f5d9f462ab45444c17849a35cc60b8c8882ff09340bf8fa719113bf636388de9593002c5e08ac88aef15dc4ec4efb958a2c4c51846a1817201f2159c6a10565036e35080da83fb1a840fe47978d421e5a37fc6a10dfd12be35084ae89631a8425844b38d4212ca729c6a11ca50cde35083369d9f1a847674ef98d423d72769c6a11df13a863508efa9c871a847694e278d42390a675c6a11c4d028e35080a2804f1a840134abf82fa1b1a55cc3ab06952ab6248848b151d2a6e3638e0d02e63a82378c48509162b421cec3c11e25076e27f81da866b125446c41db866a2a640ed839d0de2253454e84851542304c5568a9707422a6a19ac50903b60e74378894d155a0e943f38c131e4a2ae455f8a3915522af4569834d090a003c58e832b04f60be41638335037a237a55fc3a51e4a3f1c7834ab983b60e7437883a51e4a2b144a688d915822abe2448f50955b0f0456f494d895603ca378cc130de22a64541849115420e9c54d46f198261f9c4a683a50a123c9404486f10c61022624980888de3178c77e8a910de22aa20b5cd530a160e3c0b58de4929b0e945628a8911b212543b5460b8782354c2858de502d63dd2300cf250aa21ec21cec4ff073917c60bb865689eb0e941d38a82880b13d47d08f74873b1f9c0ed8c13104217c456b848b15423c9451c8405157a0e742ec86010c16122c5508abd073a100479286371d4a35cc2a2c129071d101655083a51472122c79286371d4a2534200c50b12f10ffe20083ff080a15122f8c7e70be2076c5568aaf146e09340a884a6955b28dc5568aaf8a1625da556ce110c7a16bc4a6cd7302523dd22f8c94d1042111c24585f1152e3c94552c3a1180128ae2458f251e4125360ed83c11042111c3f3894d14560fbc285817304c625aa4e9cd73049a04e4136494d8be22082468c3c10dba0d1a340c509154d17c61d28f2519d516264a683ba8a830fdc10b8e871ae5076e27f81da85f706646f241db9826076c54a8a9915422344249839b1535076e2a089d303b611dc6098f2505f62ab455a88d51556124c7db863d0b110bee6098f250be20bec51c88b9145e124c7db85498c7a1a0217dc2fb0926235c09585490756142446945f194622adc09585490756142455245898dc2141c55742fb869e3c9417d8a39157a04ac0078bad0c6e14b4195827b0be216241c58abf00e10bee79282fb0c6218fc340c5070dc228ca17dc34f1e4a2eb4318827b0c7e1b8417d832b001e141c55c42fb9e4a14b42c486370be204ac1c582c70a0e0bec3408ab883b7076c7e485409f973b9472380789f933eac12dc33d15be0fd416680b704b63b94723c0191c8d3f1e249848511b53eae19e84ab110a13924e9cc1313a227344ec83971146124c79286310c7e1b844e94acb9e2a0912558c1bb08f52a2e7928aad146223644b88397049a15420edc4ff03b525ce10b8f2507f206f474382488c5f0934381457793a2111c4eb44b78076096a201c5930806014a0edc8190a82304c25b8a8b12e62ab45598ab5145a2ac41d2848b088e3c9431a862f0aee153413d88d5040e06f470681db066a0cac55fc073058e0bea4b9c0ed105212dc41083971e4a25cc5688485180125ce609897310412a2e6098acb13a112de6098a8b096e2acc55a83a5157d12de54584b71f3b122c24988dc896f03b425b4f5392ee111c4bc44b798262a2c565850b096d2afe792856292e73c9455f44b7872e3c947a985d90a5a18f42db8973096e145c51c44b79e4a382c0dd8c01096e2b324b9c50712e53d4e1cb834f1e4a0fdc7a982170cb53d4e7928c0112f12b2e79289cd13ae276455fc3970ac52a2e5458507157d2a2e5568ac3158a0e5c7928f531f3a30022a0c4ff18262b2c5418a851392141c7928a9115120d3c54585410a1625a22a0c3f7042e15027bec43d10452b2e6098f2515962ab454a8ab509223df2565c82109220e646098fab15422a6e54d8f2515953eae7d588209f8b12ac23c4fab850612445d64a9b8a0e2a6a2a0c5410c761b827d1c48d09222b0a01bc07f1f2200dc1b44f8780fe3e4401c84169ebf117c7984f5b9542336c5624f4f840e1ec24e9c50713a53cae1e083ee9e4b149c3f34f17945e0f0451d4e258a4a3892760c0c71d99398e1a68c7c9be7122c6104c95874232522b9c21d0a8506b614083f7098215cc0d6449989320812680c24d1d82382a672c24b1aa50e7e248839e8427084c671c3a51cad10062008b1c990f0fdc7314bf7849a09b2113c22719c52fc61cd8a1a86df0dbc672456189f61582388c82910da10fc43a402980522fdc3888df2831b112c3f94029831a00a45f84c2b891a) (ReplayFast.packedGroup 6 0x25bc4b9850f12e2061c37c89778436150a4b9c639006a10624b8c735088a1d0a4b7c23904ca235c4b782871ef225c407b8cea92e309947bc812101b233aa090c1231c7204824b7c8d712db10e4209496b875e0f924aac44510bd250e74c882a91b309f424a8b1c8d0f2b3c19e86871e11235e287866a91ab009400c81a891a70e9c57048a3871e0c8406547a79ed211ea335c66b1efa19ac410447d838e11f2092c121024a00c4718478586d23e0c1c7477f895213923bec5b106d11dee1d38f4c8b6303942d843d987b205b41c9418d831a1f9a3bbc1870e470c3c68e46f19056112c43746e19ad602e4166466984ca10e433446819cca0fd2334c33d15be1e5c78c460f8eee112c3ba45d3840235aa2e2c7a708961e22067c0cf02610ffe1d2834d07fd16fe28a80ec83bf12540ef45b181ba009a2bbc39b1e1d158e1278cba8a9314847b245458a42148c5b345418b222f1467844cf9e4a2eec3d8407b827a27644bc8ac5001e2b6c51c807b157a05f427d82591e4a1c0c64785ad092212141d6812915222b4c7bf8ab480f704f4562807b001e2b6c51c89d909f625e412c8f2505322ad42a083a5099d150632b84d19be2012a267c4d1154103ee07d836488070e941d08a9684530d3c201413d827a003c0ed85450a9208a470885410c7a18ec32385af099e1724122812b145a334c55542298a8a003c0ed8e111e8a18f431d83a90b5e158c267824504523c422b1c9b91e1a183a2a4c00f1055151600781db09f23c944bd8971128625542a2896f0e06124c444454589f2151471a81731e320fbc4b483a909220e9c025454589f217042df8e130b460ea456f896909220e9c50d45419372188c4e742299e8e37c42c2413d801e3c94114813d15b62b1456b897913b213ec2458299156a13464bc8a39090205dc7368786899f09647098ea51cde0ea42a28244890330e45d385ac87030eb461c413d81da04f214cc12b0736100209ec299090208a4007825f03b613442678381146e2c4c09e87848703076c245836501c6145c2bd83cb0c7a0ea42d7824502520e041c78a2d0eba1df2261c4c30489133e26783ba89a3003c0ed825f04523e9c77d813d81c6118409e44cf8b5e091456c8a3b1cfe130e09c8b12853308a400789711ea6076c4aa836501c61d840bb82988903003c4e889d70aee122c4ed8f2503b630043bd857b074e273424d83a913923c4c4ea434b83363ac2114cc13001e3c941a5822915b62a845628ad712f227642458259098616dc60a81bb074a3ed424b849b15a61bbc2408cdb15220b1c2ee88de89873c94333852d0a6a3ce41d1849715a603cc548422981da0d2c60982290986145c31e863b0b5e384c26884cf12d62a7c12c8c1509163ce450d81bb153a0e9c3778a82899f145c31e85af1e4a16242678c15037628ac5478c210dde1bc2268c5af1e4a2a645618971182a30840dd8f5d0dde3e8a267cf251be625da261c00f1e4a2b1c56c8aa309163c82114c00f13a2272c4eb89db09160e941e5419184b2085c70a8e110c8218f431d86471e8e05542d785a50b920c5460a82291d7a02bc0c844018c6e3a94310434b81da003c0ed834b0456003c0ed8c131e4a145c31e85af0bb2100424584c313ae2fac55944c392ee250c4b68e7e8803304c54c8ac3151627421a5cc131e4a2a845628ad712f2276455a83a5091631a209ec173196204f409a8c551a1a151c77a811e853325e4589895484570e941cd8a9483b702644aa809913fa26e20a8c7e70f62207440d8825102e085c1cd80ab837a02aa0a5c17d018701d40a5400f89fe003a055c2c906aa04ac2e9838a80f7124c46f400f905201ec06184f9001e3c943c0877f0ea2124c7db863d0dc202aa061c1db1cda003c0ed87810696030c1cd85c50ef9030e7928c01087a02ae2838782801f20a408280ab030e076c00783a1145e05dc3368d1c801f02ac0078f251042030c45c8bbb0a91030e28484cf01863f1c4a68088818705dc267849311ae234c55c88d4815705441d3839b03b60414007822b158a2ad4548860b07820cf456982cf1eea0e3457d82c716fa0acc77680ab01860da424b84ed04f610e414c422b82a20e6c1ee852f080208ac51a8a31117226e451681bd1e2e141c1c68a33058e1c8c370422b82a21004007822b02ee14ac70885bb0c7a080430d850709860cf427584ed092e10e4564827b19060b1c23789d50c82142c4ba44c3874e2a144e488cf151a0f040de8cc107191006007860b1f562a12115c17713a21904285897082a308ac26889d902a2142455488df001e130c3058400898727640a885408803130c20045418a122aa455a835513b228e427d8f250a0e142c566854112f11346115834b099f13ec7928f0686970d2c007422b9e4a2b147a8800f11b21254244822a8987305c27d821707ba14bc51a83f912e606f47b183550492125c51685b11e2e16a429f824b19110d2e0448fab1f8d08ae5448fab15810546094812b1eea2ad2007c7ff09fe003c03dce6d03b5003e115800f15862b5c0a88abb07421a047928f5106961bc455683a907563c4c559400f8456003c03d83a1103d01ee27d8f250ac620a2007cf2509862b1455b800f09a2133c03d422b83b63c9441085c504562acc56b839b1f3a3d422e2c36509b73dd41e0866884571424410848b1e4a))) (q (ReplayFast.packedGroup 6 0x1cb205cc0970172145c31e85af08de162c3ab875d0fe5162e4e185c50c1e085c1248a75025204ac7ba8a6088df02e404b85170c7a13e41da846f0c821fca237c60114d2376c4e140b98a46025c242858b1c222f0431e864704f6186c2e48c01153a22f41058a8d067a320c163846f092e13ac1008e8f01723b544e48ee700f22aa429f48bd917a27aa54ec097154522f618786408b17121429180970a2e18f4304861b1d7609ec552880915462a7464182c70b16308445e4aa99c06391a551c5170c7a182475d8a9f84f60d8a33bc6771ae52a76401858910012a661b18e1717de174a54bc489090623224dec489090e22ea45ec9bd037a22f246ec601184101de03b82b517ad222e24a83a304fa23720c9c34d032510a65be8ed287cf003c55142258912121c445419387f60f9c1508429044a064a54ac4891f6d2a3e4f088b08edf3c7449a47578eae192c3b74677826a19021dac677076a29a2388c66b0e210c36288830c951b0cf41804a8b89f23c0a542c52318fd26c627d89b08e53148432b45dd874e1772001c2bb000513de27d84f68a5314a43944399802e2b8a1c3c399070d2a0e6d78db5056236fa451c0cb05c2027c78d88a28f0b027c3c24a319462257a53bc68f09261a12537c2551b4d2726138826b02ee0c6a4c5c0971f6627244c54109821233ca52bc3a1162d294e0cf821d17fe103a501c39b1405292e1cd8b42948b0e6c6004a43874a0e6c4c34a3b873622a251bc3a1112528d6103826b19e237f21f0ce0d07c21b1a519cc21149528c604b84b513021c246898832945f33e45254a2d87420e9c57b4a17812e3002502cd73027219024edca17087a28424ebc3a11409274659689f114ae192c48249c996522cc448086f513d926761cd899c935b008c17049a78f6a081c40141b383f6065c0d949898f6a1b1c401466f8cde295a4c2c3a5074e0e6c56e4981874a0e9c572495f874a257a4bfc3a7106125d619687de91a70e94469844712bf0e9c573425782ee1bea104c43d009d029612b8208809f013c05249558a4e148c3fb48c5901610f4406441984c2106244cc38f071a3bd4346837c90e32614524824d13cd20ce1d283a715d51c261d287088ec70e941d089888e9b0e9c1d0882e80870954021466f8cde22f2370c74d0ec51a1e3438895090a2262343c4890926269a337c9bd0dea294a300cc31174229ba270c17d09c116361d48c38896b0e941d3897c84170e944e44191874e20d20c6c3a5074220fa04bc09711ae06443d8818d102e0e9c4ed8825119e3c9427c852d0b6e1ffc32587e6831b025c21c818d0d0e2b3c25a8d6b067a39941058afb1c061b82201c975091222220c6c191031a16342018f250f622abc4124191888a025c0c886010cd30e9c41946018322111404b87bf106621c424a89d08b1b10e4344454580ea28c20c8c669012e11144aa8871145e1efa0c6c0970cd5054653b84891189025e21c818d0a8a0cb428a807b0d1225fc04b81910a8a19bc28a832d031a01ec28684390d1223440a889da83231514337832d09f23c940c889db0c6e3a940ed87ff0b1a180470589d6812f1514337851508720634196807b0d12064479280971ea119be0c68265087219bc4af48cf9302233c24388da9303122424a8a8c92ff0e9c40b495f8a8a0cb409ec51502791e2e1d3839b15e11dee5a88a248a8b1514516430d879203ea165c30d05962f9415e8bec8ecb2f445e982bb1b6115160c6826508721514337c6b11dc606942d883648ba70e9c1cd897e8b8b230c53781bd138515160c68a330a0e39b422585d31c2218f42a287650b8a1c6c7a883a70f1619bc58045c5887235ac5678201092e16ec0bb85c48ecb16bc53a860f918629bc37a89c28ba7112c196843912be26b43b281770ef6174c2dd45c58c1e38542e2477b865a112c44a89a709121dec4c04a3388961ef4434885d145f12242918f8e831b06345178818831b063451781911e4a3db2518c0d5181928be0c68a2d865a113440887c30fbe21e437887f89457149c2918a1c91bb27f47a8419183222b4424488dc93b70cb43e641918906123c46d418d831a141c20d832d1006211c3e881910fd506360c6850d17e609ec708863d0bc20e944ed89fd89e20d6a4edcf511cae1edc244884a93ab1f2429a40ab842e02aa4e8c5231ea11bc60de859a831b141c378841b180e0cb428a813d089606340c887d887e73e841f949cf850e104a4e6c47b08fe12f416f49438fca04ac403492f925e250a463ca430f66121c463432d8a160cb24e5ca45092a2322497c483091e24ba3cec79d07523e5a196c50f065a235a2c6c9cb089a1ec42c6882493973a8c3e149c9874e20b24dcc4390831250e5b684891261235e46b85150265235e226844510e5212670287c681b7036c1b2432d909210e41968b230d0213b2196c849067a235c19584390a1e250c290856509f226e440b832d0f6126e627c84450f7e0cb44194971861e0fa439f496f8bc217641b08c928f3f05dc0be879e909325bc28789430a2238443228605109225c43ff48498a2221224b8c81b12d6207a424c44512aa25c442483af192925ee65b8e7692f3069c3904971888a2554197883292df25bc28788d7087225c44b989790462061c46b897b043e3de24bdcbd51952043468e41ed9aca07b24bcc43911ae) (q (ReplayFast.packedGroup 6 0x2cc05c8253145a0fa41d28a5684a702cc04b82430a2e18f432385af0b92094c600834f140e247c12683511c150d3e0be86410fed098e05980b9012e13e412185170c7a191c2d785c904c6249c1a78a0f049a382c50d8351839e09aa1a7c3a51cda2c6a131c0b304c6090c04b85170c8e172431e85af0c1202e41ac8351069e0fe4202c3a510810fe6071836b04f60fe42074359812e145c32385c90c76384c31e85af09261c6c5b188b1067a09346b9854104da04ac49c81731c06245a1a8c0b3012e094c600434f874a39b447f4263848602cc43480970a2e191c2e4863d0b5e098c1a789d30742281a131c0970926247c458817d04c50d3e04b85170c8e172431e85af0b8a31c2129c5270fed090e059880e8453145c31e863f0c1226c20a8c5e1045102ce04b85230166094c12185170c7a0d640a88e17080a1194059824306b205441298e1706a210141ee80970a2e191c2e4863b1c2618f42f985e106da148c1d28c2109121b943718509185209546788b130b220bcc25180af02ea12842338085069e174409a835c880b025c28b863b1c2618f42d78843194614244e8435184a6054470b83590486025c28b86470b9218f429184050b260d44232c48318410d46459856d124105461ac80970a2e18f42918b63184202cc05c824306b239b404b85090a2e191c2e4863b1c2618f42d781510a460d44600415182a235cc09c84c286b3090c04b85170c8e172431d8e130c7a16bc12980b30a4602e41ac8e17061210142c985090ca22c4c0be892511561194610459391f2229c2b6c17d17ed101628b863d0b5e148c20244c384da3e4c33e43598486094c05985230172025c1848e6d0986300424283588987145c31e85af13d611a612684c288cb382c2348590848702cc05c8e6d04862a5c232446b837a15b2232c523012e300428b863d0b5e0e94284866e8487025c05c80b304a639b41848a4f0a46145c600863d091216bc45082170a1212244508685119a015c234824286133c6419e8d3715be060c7e582cc84a702cc12986770611094e23580b3017239b404b84f90a121bc42dd85170c7a20b43a980970a2e191c2e4863b1c2618f429184f91802094c24484871612239c2c88cf1069e125c24f84650402164c457845109cd20b604b85170c7a148c27c871b18021d4e1d28fc1105916ee05c8e6d0e1216ea378c3bd113119de05c8e6d0a1228c22a7c12b0a9d16ee4de875288d702cc29180b9012e11ac70886470b9239b43898c0111d205f47c98509161111ae2918097137a290460044058912192c4f58c0087d3038c78f415193da328c4f840b3816627240a883a50f6a1bc43f540b39392054404b85170c7a17842d780b30d0e12242418195121e3cfc33b88b28613025c2918935180102ce05989c902a2025c28b86470b9218ec709863d0bc216bc2918309067a150460084890f6a0fa445b825112250fa624485170c7a16bc3d6824d1ae611ac095834d080a241a184c0970a4622946004253812e324c60042518cee3cfa059c9c902a2025c28b863d0b5e02cc50289ea8167145c32286050c7a16042918c011f72122445f88dd02fa0f947808641162616ec1f483090da2094c12880b30b412376244890911560d3423548bf914e196447c446b89f211aa452c0970a2e18f427c8489090e324c47288a5069a11ae2cd846b0b251f4e24388a48bd70e6c4ee435986b2122448e865911590d662918c0113ae148c27c86f1049a1c0c48e4193890e14620a8c1511392025c28b863d152e250a0a8c9c906b2025c28b863d0b5e05445f9850704f619bc0c987d3117d064e2f08ce282a3025c28b863d0a46054445f84891465054604b85170c7617ac32186150a46200c1d28c01012e12240a8819311710d661ac89c914a2025c28b863d0a4623721acc4851392148c04b8517178218f44018a33145e0d646004a2f8bc20e9479f49cf94b228ba4e4ce6d017126262918a948fa726fc37a8a5c8eaf273c67584148ea7025c343c5231801180624484870ea502e605c87dd01721d1405c86010172203a300c0970eba1fda2e2c7c107f334043fb41cb916228d450e40b981721cbc05c80970eae18043ab80b90a2a08fc0e580970a2e18f429184f90f5612247e08c0108de17143e78a9905160cf45468e5f0fa62fcc01785b90f9a1f6c15082a28397025c34385170c8e172431e861b0c12148c27c87ab08de1f640bb8fc107f2387c75d82710f9e09ec0e5833d19820be23abc0b90f95180628b86430a9a1f7c3d58207093230dc3ed85070fc5171661087d088df2a943eb40b988de171405c80970ead02e62e284830172025c28b863d0a4622f428b863d09f2385c30048c182f22302124c0eb0f6d02e612480b9012e1d0440589890a2e191c2e481770d8e1ef24c4c75d14210926124846f88de1cca124ca9d012e121405c89c90492145c32385c90c7a148c0bb8c211311272654e80970a2e18f424289438a4622f661088028eaf145c32385c90eba05dc36387ac8c1f14643f446019f8220022e2c09701722044124c75d0ff102e604b80b9049211bc28b863d09f23f04291875d0f5a122461087eb1c2e1fa22c5c28b043e0da2124c0970a2e162c31e85af0f5e1f9410b86f5037a092440a81291eea250a2c5c5170c7a148c27c8809152a1eba237c7310de2) (ReplayFast.packedGroup 6 0x29cc4d5825516d50a6e14d843508f523e671081a091e30e6c4788a67140609344d048f191e2095412c8e1a91e33b1c4ae46779e7a22fa149c2430b360892085c6771276122c49541078216041c5d5410d97c6348c0868cb084e709cc14945bb8b762e920dfc43f037d23ae30382a9004a37ea237c34308dd134e31a8c8709a523a6249848b1241239e663818507e9238e042893f010a2de45138a810c9626da3abc7571b911d4e3a9828e91bb360c0d548db8976388c23f48bf917e096412a89ba917f251412789568f0b284c0de892a8ea70b5414a42e584be1d4a139c2e51f021e1413948b1820604722abc55713c91e465dc87911a2d22be6ba8d3d03a2312a3afc6f90ebd155e523898311e6192c58344d39cce2dba1a7cb2b069e27ba08dc4d30236155a20ec41f083a357a0a2c1db028a376216ac8f505a922ae046808f0989186630c895b04b225244df44d39662134c59648a58a423282445c5210a4a268200fc01f1bed0cd645284910926238a044c089066a2a2200fc01f1bc60adc6ef42b997c6374c15c8dce881310244458b1e914b23ec24a8ae090d302141e1886891330e9433e488f874a0e6c58a41cb874a072a2bfc3bd0afd19f633e8959049e09544a34869942626ac5b2821710d122362908527170a279c03a88b683ef11fc0fb8478911709f41408afe881309fc1408ae885d735046288dc903ae0bac20488ea90d3284c602892a905b2e5c7a846b789261ada0bcc17902ee29aa104c68f04120f0a3eec7a102fa1de23e8c25509691e4e6e88bdf057237323c8c2b51a311dae5fe80ca88fb27944c18af3016a291a206c4fb08190aa615483270c0e028423e47659ca637ea3afc793044e1d7a3a9c31b0ea51d5e5ef82b51b991d4e1e987911ba91c7e5db8c7c85bb0b74065471b8a4a149c50046f18a4a149c4fc46e58a4a149c4ff432383860c8a2c1cb2f0f522d3c2c18a2281c30f4c07042d585aa11fa371cc8d071d03860708dc08dbf149c50a46db8db6123c246848b11d51b6e36d8929092a2bf236dc491092623c2343c32316c519de247849316d1038638f898f01c20eac59f466f907e0eb441e465d88221172328c45f0266370a316c7c5029220e22ddc5bb18b9119e2338bca8213330c0848bfa8a8b2a4455087870a8a237a1a8c04106a1042e645810d021631aa2f5c7b10bd6125440b402985f2181c01444c380460a52160ccef1e922ec215fcbcb1b260ae46c741b98372207a15ec4c305820af415f8bfa85832fd41608dfe820f041c5da434b895229ec1a58d2e88071d2420187e08bd7205c4148f3d105509266308d971a9633cc0e98248859737a40d082cb17f517161d38bba8b770ae462c40d781ae34ba2c9c5b91eb211e20dcc3af105505a60cd81b908f505160b481448adb15b420f84211b6d15b66a8841d1ab5156620b8e5308fd155623d806f01ae1d5c745454181ae11ea0f8cdb30ab22f52016c1f100590c8e191847a8a6f16e4216847883ef07dc0e142498f56092439644c39bd2378c1618be889470fec10b865c89432f0c6a382b91a8911be01f829488cf36346c94465978e358c15f8d6683cf36046bf82b5179107960f281e903ce35e21a8c53705290d0e011801901cd0b2e15f8e211bfd021e1a180870ead05a60b4835080530b2c01444058e92213c3f0834901d633b21a4c84f054221d2131c26306920b0c15e8bce86932f5c15f8dae86131d9420242a385460c243168bd2810f021c04a8348880b2f5c6df82b91b69100e075884e87f32c3c075898c86b320e4164885885a70b4c6d643518aaa2b621a7c1bd12050c266d482b1179d0b4e5ea82b51b65098e6df8bd3058236aa0a2c14515a9094e1d388e283272b7c19e8c83198e3a9a0afcf19067a064c663815e84a30e9c1cd88e684870e9c2f54225874e0e6c51f41cb873629320c9c33d059a2b7a05cc12b168902ce1cd8852810b02143ee8085017227240c980b30396290c1de8eef05a615fa0e5c0b3010a272425a41938326272404283a50fa1064e2918085012e064c62f8c008327025c04280b91392064c19e81cb0d0e1224201888f042609ec5468c830a8e16e435e41cb911a251c244876a8327148c112867f0a46064c4be41959d5a01e419f83f4826b0e6c4cc40b9812e0214059852b0a4611ba059c085012e148c60084890f55021605c80b304c6021409a83e9080904d604280b3017239b44c0408584a6098c05980b9012e090c28b863d0c8e16bc2e4808507d20c2409a8195146a072c4c5857518422ddc70581cf1d79065605c80b304c6094c1218085061204d41f480970a2e191c2e486430a9a18fc27c8509032a18c41a78a2a832b025c28b863d0bc216bc2478195143a094459c413587d2025c28b86470b9218f42f085af11fe0d44458824d1ae609b4094812b026a2d2c79f8ec512190c2605c8263010a0fa4121825301660c2442080970a2e18f42f085af0fee0944425434f95360322042c0b3010a0d3c24a8834869f025c28b863f09f218c404280b9016639b404b85170c7a17847928841111620d2042c253017202cc1218e6d012e145c32385c90c76384c31e85e107ba1b7c36d88ef11fe0d3c1b68509127216441798f9319e20c540f1817b11b609f4029817501090d4627c8a1b11610d3e47788ff121a326c46d425384c6))))) (q (q (q (ReplayFast.packedGroup 6 0x2a2c08586350c1a0ffc5398a7905ee29fa1ffca8b021618d430684990a5a16dc21d878509c22dc459e89b31e82085c1ff44e185ee26bc4998b59049a081c27047859356249c34b44999432284c17b8a2288771e744f742a59516042c31a86310a5a15342f185c90b6e1e1421d8a5b14d60a9452a443b8f361e7421d8b3d054a2d7221dc7a916b210ec24c47a982fa0a944888995049a3bda24ccb591246269424c892716b51e764c68927126117de2f185f70f361e747258b33054a2d023cecb0f162a1c6458c479b93de27cc1528a0a89ef1c6c5b88b3d14462cbc5b489b30f360d3427b462b88ae223c38d800f0c56158414089ef131a3a4c58a47998f361e6466c8a728f331e6422b479b9446333c4d98beb169d1e6617b862a8ef3003c220888f15161c6c31a86310a5a18342f185b70ef229cc52d84c114a91de622b8f410c57284c4d58e93168d0e2e06780d3111e09ec688862b07161c6c318852d0bc616dc4838bb706bd0e2e13d87790f3a34441c54779911e1de21c5c0cf0c56034c447871b0716296c7318a548c5713f44f78b25161e2c5455082a102562e2a1c5c88f0e3618c4327852d0c56178c2fb85b7092e11e423d82c703761e6466b835f0f360e2a3bccb3d1446333c59789b30ef22d3a3cec88f113a22d446589031222246c12687799cae04ac565458394fe1ea40bb8582897b1de449440779b6a36bc03b8a8288fb11f446542df85be12f448a47678ece05dc16f416187823cac7008161071d1de63bc80d514a917963ce8bae89a713ec269440988123d6a2bcc4ef0af1177e204870f0eb6255c49c8bb706be17942ef860d1d4a155c640845692b7105c0658c911ca524ae78a8e0a8f0b2cdc58f82a516ad046600784090231115e50c8b491d2626ba08cc44108ae315c68781371a4e046448e82bc8def2d945b48b610f0a1bda34bca7316ca284c4d5869712551e163c28b6492b324c464d8b3b12b226524a4c949135509ce139836892b3244432589f292af2bfc5b28a1313562d1c49580ab166d25265b28a130c9624aa4a3c5250a4e27024a2c47f08f212fc711414b830e052a2a5c54b0c6d15e6292852709e21bc44ee857913d10b7e32b82df199d24f660c8c73181924e638d898d162a2c9458f89ef1262335c27bc2170b6e13da498c98d1656240c32589ee9253296c79f8a54923b0c640d0414b82961de223ec89d1252248a061c47d15f2061c0bb80c28f43182c79583c11f423dd41c689ad1dd51e367e289491bc91d6e4658965148e296c4e3822514ca02ac53e414b95f21d6c3c6814b0f4109760c38af904b9245e2938523143d1d9e3d087670e05097612e88ca922b154448e86568ee3288c3d48a7f13662cf40bf8b5c897b05dc3b342df8a5a195c2e486c7116a093444e425d948e245c06140b5919622d43ad889d016a246a0fac019122a07d423c847b02b614fa0fac019002e12fc25e81c305be11fa0adce2b03ea0974012815a8ecf1dc41268766923b05dc3ad4919892a123c58542d985b212f423c45b1851216c248ac5391e9611e2383c24f04491ad635a8706804f0b5401348a78956229c2758e891bc90ce619e83391bca24167118e2b013a23f61ea8d52914f27d46fd42dd85ba16c208dc11b0c76384c321854d074a229a474c48b092624c22b1c5271272284208dc3a51662046c2b189ec914f046c10288a711fa34c448240b98172123c47448f78916124c09589188c830e941cd88f6896b3cac1108eed1ee9054604284f912ae12d41ce86410a56232432c8e110c7a191c31f85af0b92054448089a918ea2252480c59b049a35cc13581cf11d304ac48a41518916124c480891902a2226a320c085096a0e747a88fbd1486072c70886410c7a16bc49e44b58db612d47a8438b930e251c095838a91671b6c38985d8879b02144ad83cd08ee25f40d1465992b2122c24988b28347068c7088f510c7a2324474891d0cb225120d1c1a30a2e300431e88c911d225624bec5250a4e1bc44a78eab13f5256e4ab876389f2384431e85f30ec611dc2ec88c911d224744ac865913361c644c947638b5e021427c87630bb223244748959128a249e4938e0a92b322b42478a108ec727ac5278a050ec5255e28a85270346115c5cc494f8a4e149437288a913822afc4fb491d96aa123c48e48d395ea234c52041a38346276a4a4c4ab1c921394744802513e9234e128878b0486234c2e94945912a123c4d449438a2a112c03d48d3849a18a225ac70911a612d428b863d0b5e28146f5493d827235ca49cc9e3141227b44ed839e91d3122c5dd88e91166190444d48e982fa23a2464c8c9091e124c53848c99192122c461442f810a0f2c33b8c1f113223c413d842e926b0804613492d9c8a30544e18491137524961fb84fb0bb214b47b285a70b8216dc5888d01124924a645a875b02fe2442493c1bb0ddd249620f840c8f4b35ec0ac470796021254496443595fe1e945b58a73086a148438349218a421c0a48fc4fb19f5245e0bc87788ab306742ac4913840e081475e8cf1093a253a487c49701e515e614185790039242628b863d18022eec245893c8deb021453e896511961bd44e349079656240c4f7898d0c96295247dc52d1c5216dc12389c6842719f430c821307851f4641987d10e11181e3038e6108f10ca619483da886b) (q (ReplayFast.packedGroup 6 0x1f143fd884507f6085c32584fd176e3a1a139ca3d04e60f04305838d010a396413c834884e7152c1b281a50956229c23d8023053e13846a9808d013a3b2474f810307d60472078c0550442067c078812f810a0116022887e81e301541b282211e6e03c41ce8f5e81e301541108f37058e01041b280f108be104c13d82f507c2117c46b8cab189203bc09d8181025e3422078c05504423cdc1b28f5e80ab010402a80f1069e1584139894d010a1a0c48b862b1516187c04284ad122e13dc409462b810a0da4388827b10f6218c43683a11ccd09ce2b0834f0082015407882730689187e44e88b5119618bc49143cf8d420014275439f833637921a2c713068a02143418955102613dc3e243458e260d14436884f0ff620e4422834d0a4e2eca1a2c3451c22191432386050b920f3c462880110160e7c40143cf87ca05f41d48ce504d90d1642e882f107e33142c4427384e605ac22e84ab079e392427280c7068915861a780410ac2015230bcef507251556255847b08f2138416d85548ac303c42b083e90bef25342b1c08512aa21ec40987c5095a122427b456181e2158443188130fc21f143fd88390a4e093424a870309fa0d944224561810a12ac23d847905b60d942708555811a0d1476444e19c4633440e1434f8082015407884e1069e12660858498869f0d3c2208459041a0d943b18527172a1fe43f282070f590d3e36d834f0933218c43688130ff6332c681434f8882145c31e84f90db60d9438988b31436158c3f487f30fd61fd465787ec82bb204c2aa887e81e30dfc08283dd07820d941a7860b010a126419e8f7501a2158418c828f08121c4422e8de1196a37b4674831102ba03c22b0c3c1043231e420b449987820fb21a4c87b0f8a1fec41c8829069206f403a8c34869f0d9427088d1073a003c0d1c08509320d3c140891710fe21d41d2856080ab068c02a85f70193183404288130d0603242a7c85910c621b442784fb0a9d183622e84ab1c9213947348e8f018e3b5447e43d58a960c862558de508f2056c6a983211e960f54012809d038517de02a81a30946096c0d180550bdf128c2a5c08501571f1442c839b0155128e25581cb08ba2b3a0e5c45d0f1901560d1804100aa072c04280c90a960fa41c48a6514aa259453c8a5b138e29ac51c8a7d09fa128a2a7c3ab1add0e2642c8863109e0eac1c4454b80aa01040d181cb010a30443e280ab90b221ec42787e10ff602ac41c41cb89560b6420b847b08f238b476484eb1cca070c7478ef30042040c08f4055834601540e5825a8713216442287e107121fea0e5c33d0956072a1f0c859108a153c3fd405583460f8402a83650f8a223c3ad8c630e3613de43d88450fc21fec0de84fd0a950f8604284ab00aa0cf40e5cec909d6399478c4055895611e423d815b1aa63e7c02a41a3834613841b284f71026223c545810b0e3614b42db862a834713840e580b9888225f41f080850bde0b5428b863d0b5e116410682a90172068c6008fbb08d226720d1c52b03450f864648a5f180102e628b86470b92190c2a6863d0b5e02e46008fbb08d228dc1f08207132236422f7c6db11a630020e5c4e108820d940e5861f0dca17bc4648f508bdf1b9430f8517180218f432386590b5e17242f7849311ee35cc44d45ef920226a20e5c4f90a2e18f42f78947039623242ec45ef8a2e191c2e486430a9a18f42d780b90bde190460085250a4e22a22f7c6c71c1a05cc19583f48173196424580b9091e35cc44a45e7930a13be28b8c010c7a149427785270de218244f4801d13b9155643188450f8a1fec66584fd091e30222a2c085128a0b1c46b85170c7a17cc2a2884d10ae3824430454588ee145c31e86470be617244a78c01091e1eec3dc87b70e321eb2022c87b10ea1f143fd8ccb0089138610c8e96897b3bac7ba4041847e01040b08776880b33541b4433985ae3cda17dc91911e6123449d42e7891e12343d9404180820b7a0d8c4ab05b21dcc46a81b105ce0ce400b845d0aa90b9e74684ea85b312ac0d2847b0bce0b6448242df830e08fc39142918b3e0c020fac9cd1e960a7c173853e83630bec4534041847e0884020802311aa04c46b681b10596057c51e8f6a8363010411f822111aa008c07f81b105aa0b6479b85d70826117c6f2829f1c463d5c31c8b7d0ebd010611f822100820d9416581f5010a08fc11081a70c720aac12d8a3d05220b4c2a242cb810a0d3c5ba84fd05bd07d63b980ff010a01ec388845d055610120d4c2cb00f5010611f8221097a179c27081a908b200cc020803903ea0c0447c807a89c308fc11084bd0bce069c27045e7914e16ce19c8de51d92388a270cf37047e138422f84128b0739e447344e184f238b4208805f01ea194225ec017033206946f2847f08f6110422c8539097a01ec02f82ca897b38b41f642df911e245c32785e7097a245c44782df0b050e5619b82fc86e70e54327871f0bde26343c78b0f16320dcc58a44d389fa2e241fcc3f90f1d0d3e4f7898d14aa240c597834f0c2d126653989490b661bda22bcec315b506fe54584ad0d2e1a0c22b871b001e0a040df843f09a506fe0df8a7888af1a0c5458917095a27bc4c68a55069e152a0dfc71b09f618d4296860d0b6e06fc22b443b8e3612b431885f70c9d0ffe38d86350a5a18342db879885ef) (ReplayFast.packedGroup 6 0xf2c0d8c5270ff9068e25484e7070a1cac3bf418981ca097c3588417041a09ec7c88213111a06243878ccb05f62e447148a55190a296a0c4c0e5082e3e4412f827b0426223420a843909f2145c31e8189041617620c4c6b1014502ae1b280e504be057c5108131130a068c0d883c31db2062405583c304be12a41e7828f081232b4625813b1a1506c60af836503462614072808503520a6c51081b1095229ec71b8437087230020d8c0ed09dd06ae22388808353021412f8a770db612a41e7828f05d5068e4c280e51442097c3588415082e3244215827b0426065c0428c630311065e23d8479038602842eb4189841a332c5c88e2914ca2a0452d8d1b148d058612f816102d71c4422e8dd682c31a3c53b8685009e19f41048161085e0a0c43841618d1e29dc02786190cfa1f44205415f81ca144a0aeccd10391056e3d78489101d0546300874482972f84273414193ca0b24500412f874e103208ec337072a3b4c1fa411988ba139a078c7b50f6e1cb462987c481cb142c01440cf9032206c39a8c531051032e1878d2c819320e403a87c481731f14422887f0172204a01cc0390429031e3de87b30b121ed205cc4fd0aa100a62848028810f0e9c1cd8af280ab123c24587bc808b1fec42c840302563322014c507005100ce488807515dd00a60148045010e01542fb8087017200cc0698029008a01540638ed910c620e43fd886d03b22112063c085129a0d1205ac493092a2bb202ac0b9010e0114014803301a601542568151054a149c3fd40558172021c01480550066034c1e680b48173021c0228029006602e42b1894d0aa902e606980b902b9030e0db8169032d02e604280b505ae1bbc2b781f6816b1c4c0518e111ea218f429384f10bc20d743f540a385ce1f0c24a8836810f00a402a803301c63dcc0438187061e100c66640878066015401480450196021c0518085129a2ff2051c27901c6061c7b98f77043e385c20b8ea91f5216c414486f90e2e0e7c0b582db1bca0f4429d81c101461d7c11380c70ec21b842dd4087810e1164220849901c6061c065808505ae3ea436d8b99180231240a08d1e810f08340718087010a245c5ba877108fa385c0698fa904ba2be43b38207171d021e7bb82dd034a3a5a022c029010e02d402280b5010e00a402a80330172158c2558fc505b2105c6f282f11d9213ac0e18e8f1cca3bcc0d58b7e817300a41ea8086816b021c014803301c602d470b80c8816b034c7d48321010a1d6c05a8c630186052a043c02900aa00cc06980870172110454580cf079a042c21d40cf951611dc36d8579180210ea05cc087005200cc06980b901b2033c078808516ea0392078cf8b05aa33ac74b40cf810e00a401980d3019e0bec072c43b09fa2112067c087010a3a5c7af89448173021c014803301a63dcc05c847d0ee21c6c269848f06e502e604380290a8a3a5a043c0551b8e00cc02a802901ba038c754845f0ca2385c04380f50b26152a014c03309b600a401980e501c602e4069807b08ba033c19e8acf0a720fb2067c78d010a177a014c03301ca038c05c807b034600cc05c80e501c6033c03d845901be1d4c07885470c6600a2078c03301ca037c07180b9019e0b54155875300f61164180833f1c760682067c441019e3ea436d828f0bce0462072c033043e02e401980e5068611bc388845d1d5206a2072c0b9006603c422e80e51ad62b3c7848e691d0612ac2e640e5841a00cc07280f1032a00cc05c845d0e223dcc12440f1817203c40e5854a81e300cc02a80b90a96110422c807b1d5203c413c80f51c5a01da078c07b0882116423f8479097e3d640e18e9100ed02e602a80330172087c25a811d01e20cf41f682cd1d0614e427540f1823a021401980f1043e3de402a84b501c62dd41c585fc823b00cc05c80f1043e036406f8f8b082a009c0b4845f0ab20cf425581c10d0213aa05cc03301e2036407180df0172152c10f895a81e300cc078821f1c2e2dfc08e816102be0b2a08ec417082a07dc178845f07ea331c47384ab1dce0562078c0b901e21e842a540f191a2152a05cc0330172182c7e28de502b6354c7cf821f082d02e6019821f1d2d015610d8032808b183408e404187360e9441e40338082015411080f1008a02e409780330ac5047604281be80671dcc25581b102d615041e880330206047471f81891cca13aa097ca8b033e1164220812f079a042c25683ff17320bda097c44108b204bc0a8c84510fe20e443a886d195e213a097c7130db62e6460040b98ee602e4202845d01920da418f82f109da2c8c747805d1cca22c205cc773033e101405c831f05ae04ba05cc0b91026042c38d854e808b03c402a8221008a0d942b184ab05b203cc2aa404581e20154110804102a20fa40fa819f008a204c19c838883eb021419c854482a3054402a822100820d940908f5f0c2d054602a8221033e117c0978f370d2235b40fa40f180aa0884078877302a209cc19e825b097a380a12dc4a304b509ce02a822101e2054446a877304e6182c38b831e84e7015411080f10bde05460cf827302a20e740974151833e0d940a8810b0ef109ce46886db0882067c1b285e70ef103c602a8221008203c41b28273067a0a7c1e08e03071e0b3c0c183b105660c042088b22853f06942d98085122e21ec40988750fc2))) (q (ReplayFast.packedGroup 6 0x2dc06786ad01a61454072857509f2145c31e85e101e2046c2ec818d067a0fb41d4857b18421a6c401411b8a560d843da8489108103c6105896e819f3de40a880c7006202dc02080cf0a2a046c072857501e2300208dc0e5031a0cf478c88e7198e3b9c3d240f18a2a145c31e85e104f6144429580f10912210472b884a819f082c0d483ca816f14540728575108e1f1c43e84891e410106018815100823de428a80e50aea13e428b863d0c76384c05b85d9023622f205bce0f02b624bc69884830fed010628a80e50f8e1ff443e887708d62202018c27b018e14540a88f79082a117c3038161082a09ec0a880c71ef200c4146819100821ab476480b7031a0fb478c819503061bfc17e40b781a6145407285170c7a18ec2f08e1306c2200c3f5869b0b46015c1d4849707da03cc3374041818e14840a88f7900be033c600818d00820b5c17e8ee5016e3c62067c5150a22033c0c480f083230bc426e8478831312840ea81d7057e16ec0f58eb882c314540728847074a145c31e85e11cae144442840318a2a03940a88f79041605841e581890061058628a80e5108e1ff442485271ed9054620b81510a1e031a0a8c1611ef2145c32385c90c76384c0cb80c705122a9c70b81a303220f2c0ad80b91c6a05dc0a841918cd206445d7849f0a6a1c5c1d4838d033506a628a80e502b606243828150834705847bc85170c76384c31e861b1c2e1454072820d0ede117c04d83cb0cd206441fd849f0a6a11c46a68e5b1b31065e28a841508be031c70b8415154e05847bc851501ca065c0c483cb03460e9c40041a38a42093c307419b8e0e090a0cbc5170c7a16bc02b857b092e0ea423d81bb032e0e3c09482470fca1c14398419788f205ac2758e690bad062676884950fd2093c40041619c2e3de40b0416b89ba38b423c41618a2a03943fe883b1092149c28c40c78a2a008420b827b1c2e3de40b085170c7a18ec2d785e11c2602143e489d5092e11ec07981bb02d63054063824682d71fac02987ee82c33de428a80211c2e057e28a80e5102a1f1c3f187fd108e0e94293824d1802006c0e7859a818f04ac3ea40ab9f160212010c0210156031a098c4930f6503764ef84951159031e07280c701ba14ac105897f06c609ec005850d0cd103767a680459d6e0112063c6b510de20ec3fe83a70a4e250c60040b9951e27843e940ab8156039406380b88063105421c80308173021420a8439017200c602b857b092e0ea423d841719a213840cb8e55013a00c2063c4150872039412f8e6d047e368c05cc685117e125433b40ab81ca02ac419841508721ff42938849180102ae73680ab082902d60728882803b145c31e85e10a560cd400e8ba309e602d4472835f0506242a03dc20b079501163de8495106100c6096838e804303940188021002a01fc02280dd0e1e055c12f83c30262031c5458ed9052e18c429685e30b6e057c54583c304be102403d80b91896058469788af10d2241c260891082c33a240d181d30f89057e07283c304be05aa098c20d19960bec5c88e29187a232c03a8a4681bb0114018801500fe0084072825f010a031c14b80dd026234bc2548a7b0376066c0e185b900f602340d48e3b038e22643ab41318db6070206ec045018e03940b040c78062011472a8416803b145c5d1863d016a1824485801d11c902a611f8220808b00c406e8364806303940af80a9008a00c406380df026206220d1c28f081236220c4c8831db22a2c1e1825f02ae1c3c7b284971db22a2c02583a9051e1024298413181ca0f0c12f81570e1e1ac40c4820d19960bec5c8852d0b6e238c71486f4818f039407f80e7007e031c76c8a8b04be08fc1e184351b363374157828307f1031e07286b1026100c602280a902be082c018808501ca034c06f81891f5202140d18521039234bc0cd81bb14f612a475881c708720cd45d180b5018d072636d8f50838f01ec75884390395068e41986b50345062620b841502d232442ac8e53085612ec0e3403181ce00c401f8188834713e4708863d0bc2176429384f106ba27c20c4c0e5047e021420b818914f601ec2dc82d2831308fc36d818904163d320c4c25f10660724416413184be08fc1068188808b057c05480450ed6038c07286b1082a097c11f820d0262062666583c31af904c6071823f01ca097c05587c91b4502ae07284390e9620543f1875d0ff901160af80a901c603fc09880ab008905361cd885a808b038c072823f008a021411f8fa9029a34bc0d181bb0872288428b863d0c8e16bc2e4818918020a4c2e9418984be29dc35a892d1a0a310409b826c829b097c51086db01da118460088f11b4d02ae0af86b10152038c07f80e504be08fc106854b082a10ac2198479082e175c7548fa10ebd02a60af80e506ca02ac0c481d9015102e614784091a7902a6545870f02ae3b6431b8ea50c62178c2ec85c101720f0c12f828f00f6102469e81f500963d941d48497062a0f3c62580a90dea25642ab40a98992106c2318d2f0376066c6ae81e9071e1294094812d0b7a23ec0a680a883eb26dc5138a811a0224fa05cc3c302ae02e20ecc085035207042548d2f03460f3c0dd843900f6082c0e5c25f0796145c31e85af1a923e64347888d1801070610581c083931a3c33e82130cfe0a0c290852713cd070607681bf9802) (q (ReplayFast.packedGroup 6 0xe6c39e40b39d4e3b92053c547052101ee04e809f098d01de2b986f8809b3bd40914029921e015a010c0210a2a0ff404284630052013403b8447087a06ac4ba88110d7e1b0403d88570736060c24981c680f70ff40d5844712ea06c43fc407780f614540148077009a13ec51080a70166145c31e85af01ae122c0a685d881af28943bd8d72816701dc28a80290fc5029e28a8029102901ee28a8029009a145c321854d0c7a16bc010808501e6125c03b807b01ae205203dc9b512ce081444f40778262021403d8515005201341fe8077007a19641e588f1147615ec2868d3f073618a44ff40778262145c31e804d00ee029c059899d0c521eaa098c085008a008203dc515005201ec02685170c7a16bc0428021102a1f8c0988a21121211a450141318a2e18f42d780d7924e1ff2059c51500520134127819a814f13ec4ae89631282122c5f84077809a01da03dc04d07fa04f405385210a2a00a428b86470b9218ec70984590042021412f82d5055201ec12a8cf105e616445378b131b9e0c4424b8155015e1e9c6b081f311d21ae43868c011a8604fc10e8cb080f7029c03d804d0a2e191c2e486430a9a01dc295899d1226082444b40a780f6148428a8029009a0ff422c88c90f960834042825f180223c40b08d8b073632cc531407b804202140268515005203c2026c04d07fa250a026c1cb09920214010804d1a5e0d2c0dd80a701ae06ec20d8515005201ec52585170c7a16bc0598e0b116e28845dd40b391162eec44f407b810a118c29085170c7a18ec32286471c2618142e480b319e200f412a82f30b22078c136831502aa129405785bd00f61b44369856a80f701ec5dd40b38a4202cc5dd813081af297c28a802901ae299c4668525192d035e52f8517079618f432284930b5e18140988c151141029e254833d024e13aa026c1cb0a2e18f402680a70a2a00a45258a2117761f1a053c1cb009a070428a85170c7a035c32385c90c76384c1fe845d0992021423180210a420954179859119e22c4c18a8155092e078c10080af014e13a43d382130d721e7c2528e6d0b7a11dc2b58bbb0db1084e28a802904be07ce6e784251ac1070628a80290a2e191430281c10262227a06bc5150052035c3d7404d87fa145422e8021010a0cf45678d6b1e1204f44758e8f009a03d20e5c5150052021401081f30396021401085150052145c31d8e130f5e04d43e341f385ae0ff428a8a7b08ba3c2424981f310ee1484552885e83e70b5c005827b1cba0bfc31980171bf5035e249881501ae20220e5c08500420b5c1fe851514f6117478487cb0382225c4448893146e05f45df83a90719070628a802909261f8c06b87d68363249c07985b7092e07020cdca2112a2252c2458a4482c3233401e88a0826b243c2c841319126221c44883ad07c903760948f7e81af0e841e540b3874204d203dc3a1016501de28b863d0a422eec1e5848b113501160798f13092e267a01ec5170c7a16bc3248c331829008628a83fd0052008401e8045088e10f475b809710761f3c3a68463042a2002022c51507fa00a4010803d10761d3475b83ca807b008411380210a2a039441d801d033e00f436d8f6f010a145407285170c7a18240228077044a09443c585d304aa18a203bc19f081e09ec46a8515033639b41b48a531c9e04f42308076808b1c240f9895f0fa218a201ec021003a067c29480850a2a0394022807b180220cc5938b03007a035a03dc01d033e145c31e8609081e087c13d836900f500862488213003a067c24883a71edd007600e8031026220c200ec031026225fc0188515026203940b08f51004214540728495039604c401888c30d6a04c4196803101ba30fc0d88aa70d5a034c00e4229858e06ec23f420b8c76191c70985c90a6a24d413541cb8a2200820e0c6670b21058629086de8043145401041398766072a098c51501ca058441d813102722a9c0b0832d10021fa471781770e6d04c60b0813902621454072832d00f620cc4f38527180104c60988161874e058409c8491065a2a7c11441618272082c248832d07960704114413982c204e4113c44b102d04e60b082270f9e200428b86470b9218f42d78515005220ec1e58f93027218843f44227806201120b0c49102c2084e223843d089602141d387ff08c6145401487cd042620ac10ac4f90df605f435786b30305084e41584f90df609542684161874e124428a83cb005205820c1c4f90a421bec12a8e2902ea05ec0c1859703c60c547bd42098a2e190c2a6861507ee002c61d82b10c0507de03a82c918b507d61fb8b04825f0fdc09741f3874a094a0e0c3fd038107ae27f80e483d3149c14c41d987461a4a0ebc4fd0f4506b622481ac83ab02844d141d38a2a03920e5c355070d06ae0d5886e8393127461541c78f7a111c3e141c1850609fc1f341b18d761adc35140c7874609f406341a986161b5c1f741a3891e123445d419b877e0b6c1c64197934e210a0cac2a118b1031e27c83bb0bc2031a0c8c0a10b5506267d6836506c609dc451418389f23d920b0c1b11801056e1d382ec82a306040c184ae824f138c0f586808237049c0918163020503c616b80f3180622ac18e8ee4818f27f42ec4031818e143c01840cf9cd213aa05bc07d1af60f3a020c1f30b0500c620b8041006209ec06381511ef2) (ReplayFast.packedGroup 6 0x59634582990f25045e05481810d62004c1f58165185a045c152ce33082d045e009833d0062318c054808707d60a74358887501ca0a9408b823906fa097c1b78b3b167e33f45ec42a5806202a400980e5053a327c15242af83aa2b6c51c8ce713b10a9619e80e51b46097c2888aa704910a7601880e5048d082e1eb841683b70fec5778b3f19fa121c24f8f9a83330b6c56d41658b2a105a0a8c257071902a66cf80a88127024c04a84c6815302a427583eb02b22df40c2816502c614fc05ec33d00621ac40098c63017a08fc0a8816b8e1e09420a8c511054902f601880bd046e144420b81b5054a324205ec3c31b4502a635880e50077004c3d2807b0309004e7c5803b067a3b2405e816b1ad61aa463784eb1ee2115400981510332181c25b841105fa0b5c56f8ed71a6a02a410d81f10a22076c6d140a98a2202a20ccc0bd0076105c0cac3b1151905ae05e803b067a3b247324127862610947bd40bd9e3200ee05e81a7017a1da40938c6f02d61aa41568031082e00ec0ca40bd833238ec05e8e3107e906660cc84550872082c07285ea844f0e9c24a86308417049c6378199044e082c1f64227853a06640938c6f02d61aa415683eb0d7a10440f8821b06ca089a14ec12718de06641fa820b9e6611540b586a9055a082c20880310329082e20b821905a5066620a80111e6d049e093801108fe11e426f8f57082905ae0b581990b3e38e41fa41998a12140c0cc816b0a2223ac6ca825f0022104421c805f0eae17aa0b5c417082a082c26e816b1c3a15fa105c5030062105428483f5024e05cc16784ea838b093c04b82af010a145c717857b0c7a082c0b983a9006217842288afb053a233c0e282b9091220d215cc8ef093e23b20e2c1a5090e12540bb875901b6144447f8c9b1219066674a8c6e826f342468f8137189103762b68d5880e706640e28c6706e9005e15c80171b960aec5ee407185ae0bf403980dd00e100a61278028854b143c152850510ea03940ab84171f22344442788391052204c0648749048e0e9c1508b870be10b7646f8a910f0e306c51c42db947231ec4ec42d985b20a843c3817714710b663ca817714b50b3e24b88831026339c3fd42a5843e0d92139c24f04e506f61fd849f091206f410b82a4859b21d41e182ca8157144405586ca859725846d342c987b20f4a161cf35033e26e215fc52117cd0ade208828e856710e427c8517119e3ad2157c09700ad0aae0758e6b0cc216a41d485c30b9e0fba030ce3b0e420182154c21900610a7e11d829e854b09644cb429f847a003a14dc483012e311212ec25d10150a6605e8ef08527311c68e81371a0d0a463ff8c8f1055000e6d28bcd1b3a35f46a78da70622000a12bc59508250046209801106ca087c20a424790261fec1278882844b167c02e84ea83ab2b3456d849f15a5073611e8503001d06b61938ee109c9064e15e8ee10341051623f81d51c4503fe2dc83191a220be2059c42d1eb102b62e48e350fcd000e05681e100050226288850b07b5017e3e48d68809f0ecc1b8402f8f6e2014103884c801f08fc280800e8057349469482b51779005e16182b717b5003e336800f0436005c01780610056017c01a808b018202f400a812d048d005e10d800f047e005c14c8089030e033c02780b3044a03fc2a1814505e213fc18f82e4828b051411f40b3847e1474149404f802e08fc14c800f0436033c14784ff009d022610d800f047e005c14c808901660cf40a2c51d01e902ce044828f009e22140d040899d3a0ab418c83f2801f022414c800f002e19b414782911e320cf456f8fa116fa12dc6cf82fd198e13ac05982d7098d022614c800f002e086c1b58c130522064c27a8089028a06b20c9c19315be3c645468167077e10a20d6c00f03b63c943c087890ec21e0c3ba8751124a1db20a2c7cd0ffe095c415401784320a640a2801f002e344401a845b047e086c1b28399044a03fc0e681070359089600a84c2835b1ce4046873b0e861d040d68746839b2df40e184ff041a03d41958599039a1a1c7688224828b0a6400788270e6a1f343ff8823105605dc12a8654811b0e9439c401f8dfa219c43940178532086422d823f09fe0a6c030802b00be02340608017003e0c8c0a2429b89fe0a6c149c91d05250a6e12f81db1bae37246a0840717bd0a6610c823f0a3a105214bc08d1db5013e12f804e8527147415e404f8eae0c6c027867d0c320a8406a8cb8828b026c12f814485231cd440f87cd0ffe1f9c0bf881a851b0c742624273865a015a136c45d0e22073212ec7bd040e21aa09cc87510f60fec09c425b835618c2129c7470e5a081c3994251908a204c44187fb10ea1f146ee887a832b20a443a884f01920652067c319055a3d640674249905220e4422884f0f8a0d3446c4247927a14f415883df19fe0f7c60e8c768347068c4e540db81b60a241b142439d1e39a41ed4139909e220c41c8859027221ea113ccd10e2a105c0118764844b1f0c3e384d70f7d02ce67080b2842b3a7413c838c8393110c0e4421396f236e45b983fb1509076624a81d883970ebc0e542099a22104a0e5c3e31e76157a0e3cca70825070624e85668357383c24784830f8100364658923127e2444481800d1169066e1d088628307122c24987c2829b093c09fc627040904c622b8b7281af)))) (q (q (ReplayFast.packedGroup 6 0x235a003c2071996021402e849301460974039896d1ef209ec46b8e1100b218f4003885680e7332c02e81cf040e1f7c28b863d0b5e382c3fc405d840e1f7c665808500f6017466583a3079601ca03dc207199601ec41b807307463d3203dc085004209744b68f7904f6235c02c8bad10ad017641b805d00e70394440405d8a2e18ec70983cb026a0e5c42b405985ae236a01dc207102900e6083822f0219004e4138f4f0ffd00460e5852b0381000e02c845501ca0044001805d00e6016422a803900761c3c0098c9f049101ce0098039002200ec02c845508a2085400180731cda01ec05b82dc80f7004c01d805908aa114443a8e6d05b20aba039c0130076016422a845110ea01cc15084571676127c7368a5b0f2a3bfc4f940738076016422a8883002600ec02c845510f60164228803b08aa21d41fd8439093e109c30a86630c26186c00880390026318c2f2405980f600441c683c1002201ec7df8003002201ec7778039071a01cc02c834101220efc19582a70726034409480130126022404381a08113233c04480d30a86047c39a40898aca0222048ce9f083102261c683a9012213d4044820109ce125c45284fd1031024e01c801100260622048c09111c1022604488e111723ebc4444089811202447d7814912d102460a48a9281130524514407b8ae201ea039c50f0072004401d801300e60cac12b839302521414209827b0c5a034c1b280879caa0c7a039c0110006004c1f883bf164100ee00183ef0072004c042850b00e62fcc01d804d0a46025c27c83a90a2e18f431d8e13010e1764244848716120ae4299408790662ebc1c1407b8072000c0098c9d0d4a0fc2039c0390062104401d80111caa3cc418f403b8026025c01c8031043e00dc1b48411007501360098039009a0624008404d80260134285808480bb0ef41f7404d8072004c4c080970aea300400980391612231c0e280b88077000c10c821f01de32aa008c01100060fba008c03b0a0200ec22a8011010e004c27f824300ba01ec273403b81ca004c01c803b002201340398451027101ce0088ce10072090c03e80870006004c273805d02da01ec3588219043e1a7a02ecce11d96389a01dc51501ca004c01c80310076025c0088003048613b47658cf702da086409b403b8022004c22881d3048600ec02e84ea807700e4009851503a6004467080311d3e00ea02ec07b0651004602c80390026004426e80b3009a004426e8dc5082e021c01c850d0022137427183c9043602241b28c91023500461a080870a060f1c1e48ea1002614341e28415082601cc719809109ce017476a8ec104320042048c41503f639042888219010a0b32043c01300720b8c0438503078e379c048809309ce13ac05f86ca812301ac22880a90161021e04a809107b6039404a809109fe0f6a026c04d0122025404383db09fe013404a8091017a021e026850301550136026805980060fd2026c497009a017404e84e31c863a3c19d83411d9e3b3409d801100720f1c04380130432086c3588058802300e400982e31c9a0ddc21b88750ada004209dc33b017b03941ed409d8a06283427f8e8f1d95017600985151cd2021474780e50a220f6a026c49709d6139c228845502b200e400983a900060394726807d00ba02740b8816f07920c6405f887503aa013415080b3017a049410d853c817f02cc018405d892e13ac273845501ca0cec00983db00ba02a6288808480bb125c2758ea109ce1154072833b07b600e400980a900ba07e4059845508a202fc10d836519a2046e28881b6817f03946d18511078502ce22a8225007502a62288455017e00ec152405d8072125c273845508a2056443a805d011313ac750833b0112139c01c845501ca004c12f823f03fe39b410c815c80bb01f46ab84250192310a026c1db167500e678c80038152000c20881950072000c0548e3902ca004c01dc41108a2039410c821f0aea0dac02e82d306321444042816a8073059407280a90006059401c845109d600ec0098093034a036c2ba805d000613ac0548e390822086402682a280bb0174414404d81660ddc1f6403987da05940728039015238e47348e8f07b6367c10c821f06f2048a01cc039015238e46cf8219043e01341c94039800602a400984111c7200e47348e8f0402059434682e103d617340118d9f1cda04b42ba838f0d7a0ea40cc805d89ea0aca001c00307d61e5c6f384ec8007004c56f83ed04ae0544001805d03fa092c05483b102ca05cc009826501622c4c2ae40b184ca1b9c392870b03ee1c7202ec003184a3b542734011848236ec0a08a1e800702a41f6805d0a16000c0f785110302004c56f8151076200440b2821f1dd202c4088c32d189232ac09d8d088163004c5a68adf010e0d94124405d800607bc0098adf02ca02a40b98085016214fc273805d1d02379c0d2821f01b604440118e5517e6064c1574111810a0f0c091811b0a1a21d41bd82ca8163000c0b2801315be0fb40a8818103de00446128085010e06cc3f0887b0d960d6425884b319be044402cc36504a1000e05483ed184a01640f78165030a058c072821f1bea367c273803b17e61434058850f03660c6c00141ef843202a20b2c455022f140c14f851e81533cbc14e86b100620394054818102e6004c08b83ed03de0abc0b283250415) (q (ReplayFast.packedGroup 6 0x1d0c10482a1088612746fc809b01e2013c39e405d80521cec0008003000e12341748013066201740e085010e850176000800307520ecc1f683470e7a0c5c1c6402980520174281874880bb0004284874b1c2e1cdc0098003000e113428b86430a9a14340e4874280531ce401487370746000400180070a061d2427e80e504a61d2c009805d0a423452014c0710a061d2404b80290a121d2c04683ca80e3000439c850300521d2427e8f270e7a14941cb8f0680530004001807b000d004627f874a800301c400085030e75000639f80730e9601c4009836d075e14043a18011000e00a422a874512e60824000401186660ebc008407b891e1cb2039c4ff00e301cc3a48e110c7a1484038873f0e9213e401881a50e5a19ec60589890e6e1d1416a807a80e301c40c680730e6e1cb43a484951e9901c63a480e50e96384432286050c7a16040c6873f09f21cb4399830f12e22624794832b0e8a01c439e407381ca1d2a014c0070e7e115427f874b175e104c32f866504f6178430280291c2e004c5d4873680531ce40c68e56802b14bc33d841b06da00a41d380150e6d00a629080290e6e319400940438542004a014c52f0cf6106c1b680159e32005456f402789261cb200acb7d1f420cf40b383db1df2239c08e82d70f49001e40880290fbe00543a380871102001c43087f902fe142442640158ff201cc06f80d901c6210c413800710c213f406980290fbe085c408824d0a4e0e8400a887f0d86087c3e181d9180a20dc43c8043004e21ac20b8501018609ec0ce8361037624aa039c01510fe08f405287c300521f7c10b8811049a149c00388610742209c27e81d9180a20dc43c822106723cdc42b82c7025617442da8244808720440038861104e1f0c0ec883709fa05f414081831ece2eb41d48f1310ad005600388610a2a03944408015109a0ebc02180950c76384c40885a30ff1010e28a80e51102005442687df000e21840218810802b204400a85110fbd005628a80e51102001c3118860800f1b0c01488110fbe01cc048887f0e8e008400a886b10ae03940188881034a1f0c12a80db1086001c1358faf0b860ecc31f80a880e701cc27f888080e700a43ef8811010e1d1c03987f88167118c14d40a3874e028a058c3971dbd02b625c82d0815703340d440a3892a0bba039c01510ae04ac1cd80290fbe07ac440850300e6213200ac0290fbe20440f588810a420954736884309fa0e943fc825f042e02ac43f8503047a213400a834d0a021f0c36e8873180a21e40d88c03106e028c543827900ea3d9432d8423189902ae27e881103d6220429080290fbe1454010808510d606c40188837033e1f0c00381de805302ac0f58881015a1d1c282887f012a191c2e4863b1c2618fc19684f90a22213440885210d821afc3fc8e3504e6168c75e817502f60edc0f185a11cda089c4218837074a00a412d40ad8a0a0242055c0ab1102141407240ab90ae0e6c40887f90256093c65f8511109902961b28842813b140c00ac50507ea0fbc46e8e31024a00540b78102812321fc0728881013a0244421409d81ca220443f809d10fe03940528e108153145c02e884c814b1f0c01888810a4213e431f82270b1620da04ec86b00420cb440881771c5e1fe2048c52101aa0e9428d8e1110ae18f432286470bc215f42e48f5504f60244435802105022eec142832d102205dc3828271014a043a048c3a512da30040d580bb0145021e0bb808710c21fe461c8481075a215a043c58d010e215c048884d1f2617042f0809d0bea210a04ec22301f5026671a8e711949021e043884d012309547c985c30b5232243fc40879d8a04a42d687f8809b08ec0e6400180022fe2009c013015a1f32009c0130152021c40f804d10561ffc0dc8c8e810f0134415801301321cd428287cd0ffe021c792823d0a06147c280881b08721f9c1108823042e1ec407180911032209c1d2834d000620840558f848133013441587ff013a206c05687cd01320aac10b87e6813b027440c8013020a1ffc0bb804d10560c3470083a9187214143e6409d8026027405440ad8a0a004a04ec7ff02ee01344158f89015a17a2043c087013a02ac00984550f62123c41340ab9042124c3d8409d8432147c0094087810e10e408b8012810f067c00981eb1056021c04e881f0a0a1f3414881b90153140c40d409d802602742808822813b000c41087ff013a3d040568610813b004c792817302fa207c00188210a023c64411812f102d021e0f5882b0ffe004c41385050f9a140441180910f61013627f80139e4a20a40098817009a209424383a7142d01360098829009a067c00e404d905201344108013102e124459388230a1e04f2026c8290026205c27c8f250f6201344b6827b010d013607285eb002720a43ff809d103e0394415804d0a2e18f400980031042133c1d288191cda1f9c61f87348027145c321854d0c7e1ec43ff84f91e4a209c0098205091e31d4622849707362094079881c809b1ec4072809d103e1ffc41484f91e4a0cb404b80210132118c410804d12da3de44138133051601641158550813b0f7441480e51056207c3ff817d0b0a1f9a04ac32d0a2d024e228834a8123127412a813e8113145c31e86430b3a15347038c330409021e0ee82290bb901ee145877c80e7096465f405d8a1a) (ReplayFast.packedGroup 6 0x54006823b047207ac1b58023058a007400180010e1e3b64545801680470864006401f801600640d086bd002a003411d82190ce500560068219001a08ec11c8187002a002c00c802b1a4a34a404082b11a550056036803100b90036005801905a607ac030800d0dd6016c2a38def003e08da006c00b03d60884006854700c20204754805b0602022c06c83f50a0a007409685110dc60382006c00b00320b4a005c00b0472003400a85050a1e11740164015801a002c00a80e90046034c282850f08ba1c440134023801a0d941a8400d802a002c11c800d0a8e045400fcef505250036005823912f20034143807f002a141413b82890a1e03dc07c81eb173a0c7c5108985003e197410f81110491007e00a800b01f200342828289050e03dc13b831f130a07ac51080310491003600a800b0472143c07b80f90032007c28281f10b321054785800c803f07ac2088ceb1f86379c035400b8a1e002a00bc247010d002e2828023004a116c00f8035002a09ec00c81eb007e011c0008007001608bc00b80650071002e02a8ed1048e384432385c900a2002c26a880c80a30974437880b1d7a1fca023c023004a371a01fc023004a086c6e34025804600947968015006a008c0128505003207ac1848047046a03740008875101a21dc61f87f4804b141422f402380460094028841108aa000c018818700da086c68e4025804600d400a80190a0a00943888015007e1444055403f830e032a012c0cd007e000c07380f5051632dc3264023806a005400c8023004a000c0c3823106123bd42cc869e804b008c2828035002a0064388802506ca0a3c034833d01e901a673d805d1a59009601185050049008e01180518a0a1172011c01503d6104401884550006088473d806d045e091c6904015802a00d4011823b00a2143c22e845f000600040c3897680bb01b402e80730769014628780230436014420a8015006a008c11d871102120002028c2190045011e455809b051a0c742ad89a28047143c00a8035004608dc28280471ec22df40414047806a00b422e845f000600040c386f8805b1054012c7111b85008e00a803503d637bc00086530df100560f580231bde018411c82331aae143c28285111cea01440068015043e048200ac239020a1c8420a8aa70e220a541478bd71a76361c47a80150059003611c81eb08ba117c32e803100062a9c6c2800c8047143c2828511047207ac11b8f690046117422f865d0062000c3568aa7001a34e46b88dbd03a23a0c6234023847208dc2878505004609847798dc30dd613b44e240238a1e08e411b85050472048c071821f073210540f68dc68033006413a818e8033063c01285110a1e0ab405081c30a1e1444156808f00c20c6415e8009031e008c00c8025011a144428782ad013e025407e80a1036a3864047806106060c647ac8505044601a422e8003082e062c10e812d1cd201e4232846700ee1894160814f060e079402340958a22143c156808f00c20c6411c8263019e01a2046c1eb0a22143c0c882ac810f204c44181770e51020e37c80008103030403040698a0a10c422f40678a42100202dce3900b501960628e9a80c713f475f40619d3e0182004c063011a18f404a80a5011a18f403186990a2e10e4004806500ce1a741a98497011a170475e8201099a139c376400980ca019c34e806306a6023431e85a700d2118c004808301022c442a980870a2d02360f586990b5e1a7403280671e461b32034c0630d3a0214034806500ce07ac39380950c7a16bc046406980c6025c03482110c3901a60f580690d72018c287808480d301a403383fb08ea11cc24486e88123120c64c40638d3a018c0b9817d02ee1acc33c809d0d91018e03280630122051c0a183a501a60d9435340918b0e171c04886951f2602960f586cc813b08f404e40918a0a1b22046cf230de5021e757841f035d01ee705858f162101ce010849300e60cb40cf807b03d606fa03dc32d031a0e840f58aa710ca0c3c4048e2f0fe101ce2498021065a3dbc59383a10a1e217a038c81302fa218a037c81311062484431406d82f21f72035c26500d601bc03682411f1a1b52016c02d0d9d017602e874f02fa1d5202ec1771181013e1878790804f33cc6e181131985005620a826c80230b1c1d980b0800300442808015011a00043a0874901ca00843a5832d004d004600a808d00021d043a180110e92039421e874b004f009c1e540118e86004c00880010e8210fc00a8739050202342908027123d00a62248012802b00043a084fb0026005428a844b004203943a585210a2e190c31f86150052001c2458631154a035c39f8d330e7607d42878742805300043a08013002a112c28a80e50e96145c32385c90c76384c31e85210e66008433c8675099200a439882730b4638bc75e83a9062a05cc0ba817b03c62bec2d085c50e6d00a600087410896145c32385c90e661cfc6698730802b1d242828749009a00540008e3d0a3d0056397873300021d0428185010e761d0c27f874b04aa005439f830f07420ebc65e400180521d240008003000e004c226803101ca067c39682530e961ccc04480b30e8900a6008805d0e6e385c02e8737000200a400180070e72013c21c84530e8612740008003000e1cb4399814d0e61013e280873b002600042978003000e))) (q (q (ReplayFast.packedGroup 6 0x75c2ee8305003217e40058099004a0db45a981e90771005e10b80671d0a07a40948017003d008e0118009092600b2011c04f0016008c00f84890059013e02780068047024c011404f899207ac0598089091e017c241801f001601246178e510376154c0274005800a2e4a05bcf87170502d60538a7a816307ac281800b010a097c7368e7c80b301642a8805a80f302c403c4051809201d4038404f80a2123c02740b380ba123c02c40b180aa303c40240af80ae01d402e40ab803e1214040c09f00dd014e040805307560152011c1650045005e053801681530dfc1ed40178722005a053c2d7002d025e24d84d8806b029c0f5800b012e0004034803d005e009c01a8024814f39b40534097814e025c699839b002d029e1d280208047008c01340a584be35f2004c00910d9028e00480b480470024011406f801201ba019c009006502860048874813f0024123409d801204c204dc009019102660048248812f00240cd409580120bea047c009021502360048682811700240ab40898012332a043c0091db1021600483c28107002464f408180122cd203fc009167901e6004899480ef00244e34073801229fa038c009130501b60048a4680d700244b240698012220a032c0090d890186004892280bf0024465405d801224fa02dc009150101660048b7a80af0024586405580122cfa029c00916bd014600488b4809f0024511404d8012254a024c0091139011600489b2807b00243fd4039801220e2018c009122100be004884e805b00243e240278012204a012c0090fc100860048844803f002443d4015801224ec49b849b127d004e782801680233c4c00b400d871a005a004c00b001a005401881a5034e00b428a801300120044208801f0126000c475802109ba38c423d8025047e061c027402587d20a5c0e1402186ce004c10e80e31d520a8a00fc00d005a001c00f8021110e07ac0b0402183d6145c31e863f09f2123c40a85210e0200944008045002d007e00a802d001a001c018819f011200b400681eb0f561f1c01e87ac802300340048015005a007c34481eb0062145c31f819f09f2001c0088021102a1ebc4008521044d008600385170c761694709863d0b5e067c231804d0112175403d87ac80231f2c04487aa801b00b400a80130872113400f8006801300340048015006200b428a80210022117a010c1eb1e620512008c015005a014401881a70026104400880211c620b4a010c015005a00c40d3801108220024006820d004201440f58013054638e471d826704d200e2008c50d0a6d003600480210a2e191c2e4805502bd00260288057002a145c31e85f30bc2014410680110012065c6c340098a2a00540168051004207ac28b863d0bc217cc008846302d2117c6ab850d0a6e012428b86470b92097c33e8d9d162609ac057800d134e078465d81530011004628a802d006208340f5801300b6143402c80170022014a010c051002a00c401685150a2e18f42f085f30042015c106880303d6004c02d850d00b2009c00b801184f6104c29b80a703ce3cdc0068011005d016e078845f038e005a02bc015005a00c400985150126007c32e88eb014e0b4a010c1eb0026005440185170c7a172c02d80030042015c400405b8026068c063880080af145c31f852109f2089c3d74055802a000c3a68f4d00aa12543d58d770f7501563e78d77105d01461548014809b001c04487c68043292440188cd14da09f419780a2802b008400a87d8808f13ec2498728808309fc009400f8016003a01fc3310025005e00b8859009a007600581eb04be017c6d1401b84be2e4200bc00b0042005c00a899a802f006c26480168037007401680070026002c226801b13362574018819f0112224200dc013089a0054018819f100e02243dc4017801607ac42d80070006201c42986230fa9005611180211016088c010801503d621ba00ac223010a005421c85150b7e1c44111834a802b006c12a82230042021427c851700ae15ec31e863b0c8e18fc2d285c904d6078c18a849704aa14842318f9302aa02bc00a84a509961c04012883101e6215200ac5bd0bf6005400b80490459006e12a85150836006c1008041007e015c24b81188083006c111802104b9006e12a801b007f106c335403b849e195a01ccd9d00260adc6cd82b1056a36842cf8bcc806b05dc04c402d8016021200fc00b0696007a015c4971d65009e40183a5139e0d6a012c5251e85008e001887503d6220c3f0825500e21f14011885904be1fec0de887b036235540648f87189e25ec611402380e207ac441838110c5007e0f58025102a0094011801f070a052c24b800b03d6004c013880c804b008c00f83850296125c005802503d6004c70a87db004f111402f8056804b002c0f58023000621940be805f094d008e00f83850296125c0b281eb0046220c0b280030016066c3f0886300e209542c886670cca1724302826f04021aaa011c1651025007e001801f06ae06340b2800b03d60214128401f801602141078165108a059400581eb010a21d40018ee30d1206b46318af904be0f0c00f80230a92084a011cb9f171a10845cd401f883a07ca00ec00b004100260048126803300241014017801215a200ac0090ad50036440803b0f8d002e0098015001a08e4020800d0436007c00580190342) (ReplayFast.packedGroup 5 0x2240f5800100320a2c00380098a4202bc05b4007801a000400c828b012a09ec0448009000d0036106808903d6002c04f801a801307ac01a800b001201b402b82bf00e1002601a803f01363e52000c019002607ac058800b013e097c000801f001e36742dc800d007a0094034400183d60024005825f013e002c00c80b1006e39b4000800f0202310466e8021006500260f580190162002c00a801100a600240118493002d008e02e805f00c2323c024401783d6006405880150022014c29280350026002427d85d900f217b42274011801213ec0f58015015607ac00c809f002a004c0588011004639cc38880ff08ba373a00ac01903d6002427d80b1003e003c00a8069005a009c2498016802b022407684611f49004e01d80a3002600542908087006a002427d8019016218d42ed8029100a01b4338807500960ea4020800d058e056a014c0350012011c0bb8001003f39b400c40158a42021c01a800909f6017c32b870302e6012c76e8060802700d40f58009007600ac00a8013003e020c01780070052025a017c1eb001213ec02c4013802a023c00484fb014600640588521002620142a8807e802719c4009804a802b023c0f5800909f60064058803100ba19c402585490752004400a402b807600d40f5800909f60134017808d0086017c02e8e290e0608042a4802b00c1010e01d802f011a00240f584fb00de01a400b8026805f07ac0268019006a02c4028804f0142010c017404f8012124c0f584fb003202c453d804f058e029c0298bbb1c4a197c1aa8e6f00a9014600c80b10062017402880430bfe02847098a7b009e39bc02980a680a30064058805f00620174021896b01420184027c33d003202c42548a7b015a3b2475980a71d1e399405483f0809b006405885210a4a020c05a809c807707ac04f4025803202c42bb802e804702b405880a705920042010c0eb00a1006600c8007004200d4011802509fa07ac02d807700160214027806a804b07ac27e803b08c600d4011808b184214b42d3865f0b6e002c04580850aa201a401e802508da01ea01dc1eb003e013402d802109fa008c24d803500ee3ed401d404d8042007c27e804d093601a2026c069006a024432f859100c6002c0264063806a008c1278548809f149c31b85491d4a125c24d8c151562007a00cc1eb00d200b40278003151600640138023002f07ac0458003001200d45dd86370cbe3a940058035010a00f40128cf5002d013e01081eb004613f4040403b801601aa00cc1eb00d2148401084fd0046009c01680390746176432f80630b92019404d803d013e00ec7d88cd300de05d400180090506)) (q (ReplayFast.packedGroup 2 0x140c000c0191cda0004002800300160b7a002c1eb003200040058089041a00141f4823f013e0292002c02d0072026c00280a3012a083404481eb006a002c039804504aa0afc5c88b8104ce01f2002c009012a001c1068089006a000401f80050586077a002c00517010026106808903d600240004007841a) (ReplayFast.packedGroup 0 0x6000414f801c8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23281 : (runProg 6 (evenMask 217) (s23281,get4 s23281 0) p23281).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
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
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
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
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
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
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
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
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h28 h44 h64 h84 h90 h94 h100 h108 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have good : Claims4 f s23281 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5116 u20 20) u84 84) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1182,(R Z5564 u93 93),Z1182,Z1182⟩,⟨Z2563,Z6889,Z2563,Z2563⟩,⟨Z3759,(R (R Z7845 u44 44) u108 108),Z3759,Z3759⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z5191 u20 20) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1726,(R Z5652 u96 96),Z1726,Z1726⟩,⟨(R (R Z2771 u113 113) u125 125),Z7074,(R (R Z2771 u113 113) u125 125),(R (R Z2771 u113 113) u125 125)⟩,Z4014⟩,⟨⟨Z544,(R Z5274 u86 86),Z544,Z544⟩,⟨(R (R Z1976 u110 110) u118 118),Z5742,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u123 (R u121 Z3046 121) 123),(R (R Z7303 u44 44) u108 108),(R u123 (R u121 Z3046 121) 123),(R u123 (R u121 Z3046 121) 123)⟩,(R Z4470 u100 100)⟩,⟨⟨Z791,Z5458,Z791,Z791⟩,⟨Z2299,Z6057,Z2299,Z2299⟩,⟨Z3452,(R Z7690 u28 28),Z3452,Z3452⟩,(R Z4843 u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5132 u20 20) u84 84) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R Z5583 u93 93),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨Z2623,(R Z6936 u28 28),Z2623,Z2623⟩,Z3823⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5222 u86 86) u93 93) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1773,(R Z5670 u100 100),Z1773,Z1773⟩,⟨Z2839,Z7120,Z2839,Z2839⟩,(R (R (R Z4142 u20 20) u84 84) u100 100)⟩,⟨⟨(R Z595 u108 108),(R Z5295 u86 86),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u71 Z2018 71),Z5779,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z7457 u44 44) u108 108),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,Z4670⟩,⟨⟨(R (R Z885 u20 20) u26 26),Z5487,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6716,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3545,(R Z7736 u28 28),Z3545,Z3545⟩,Z4887⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5153 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1461,(R Z5601 u96 96),Z1461,Z1461⟩,⟨Z2671,(R Z6992 u28 28),Z2671,Z2671⟩,Z3861⟩,⟨⟨(R u71 Z367 71),(R (R Z5240 u86 86) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1834,(R Z5694 u100 100),Z1834,Z1834⟩,⟨Z2872,(R (R Z7167 u44 44) u108 108),Z2872,Z2872⟩,(R (R Z4179 u20 20) u84 84)⟩,⟨⟨(R u14 Z667 14),(R (R Z5418 u93 93) u96 96),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z2076,Z5821,Z2076,Z2076⟩,⟨Z3317,(R (R Z7535 u44 44) u108 108),Z3317,Z3317⟩,(R (R Z4762 u20 20) u84 84)⟩,⟨⟨Z1062,(R (R Z5513 u93 93) u96 96),Z1062,Z1062⟩,⟨Z2430,(R Z6796 u28 28),Z2430,Z2430⟩,⟨Z3615,(R (R (R Z7763 u28 28) u44 44) u108 108),Z3615,Z3615⟩,(R (R (R Z5069 u20 20) u84 84) u86 86)⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z5175 u20 20) u84 84),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R (R Z1602 u93 93) u96 96),(R Z5626 u96 96),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨(R (R Z2718 u84 84) u100 100),(R (R Z7032 u44 44) u108 108),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,Z3883⟩,⟨⟨Z481,(R (R Z5257 u86 86) u100 100),Z481,Z481⟩,⟨Z1920,Z5711,Z1920,Z1920⟩,⟨Z2914,(R Z7252 u28 28),Z2914,Z2914⟩,(R Z4240 u86 86)⟩,⟨⟨(R u71 Z733 71),(R Z5438 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z2162 u44 44),Z5855,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3378,Z7603,Z3378,Z3378⟩,(R Z4801 u100 100)⟩,⟨⟨(R u7 Z1135 7),(R Z5538 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2469,Z6853,Z2469,Z2469⟩,⟨Z3708,Z7801,Z3708,Z3708⟩,(R (R Z5100 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5120 u20 20) u84 84) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1205 u20 20),(R Z5569 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2579,Z6894,Z2579,Z2579⟩,Z3776⟩,⟨⟨(R u71 Z319 71),(R (R Z5210 u86 86) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1746,(R Z5657 u100 100),Z1746,Z1746⟩,⟨(R u62 Z2781 62),(R (R Z7078 u44 44) u108 108),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z4038⟩,⟨⟨Z548,(R Z5278 u86 86),Z548,Z548⟩,⟨(R u7 Z1986 7),Z5749,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u123 (R u121 Z3056 121) 123),(R Z7360 u28 28),(R u123 (R u121 Z3056 121) 123),(R u123 (R u121 Z3056 121) 123)⟩,Z4542⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z5466,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z2318,(R (R Z6217 u44 44) u108 108),Z2318,Z2318⟩,⟨Z3458,Z7697,Z3458,Z3458⟩,(R Z4848 u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5136 u20 20) u84 84) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1363 u28 28) u59 59),(R (R Z5587 u96 96) u100 100),(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,⟨(R Z2637 u59 59),Z6940,(R Z2637 u59 59),(R Z2637 u59 59)⟩,Z3827⟩,⟨⟨(R u7 Z337 7),(R (R Z5227 u86 86) u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1814 u100 100),(R Z5678 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2852,(R (R (R Z7133 u28 28) u44 44) u108 108),Z2852,Z2852⟩,(R (R Z4154 u20 20) u84 84)⟩,⟨⟨Z599,(R Z5300 u86 86),Z599,Z599⟩,⟨(R u71 Z2023 71),Z5783,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z3181 62),(R (R Z7470 u44 44) u108 108),(R u62 Z3181 62),(R u62 Z3181 62)⟩,Z4722⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z5496,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2401,(R (R Z6744 u44 44) u108 108),Z2401,Z2401⟩,⟨Z3575,(R Z7741 u28 28),Z3575,Z3575⟩,Z4901⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5160 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1472 u30 30),(R Z5607 u96 96),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2678,(R Z6999 u28 28),Z2678,Z2678⟩,Z3866⟩,⟨⟨(R u1 Z389 1),(R (R Z5244 u86 86) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1879,(R Z5698 u100 100),Z1879,Z1879⟩,⟨Z2878,(R Z7178 u28 28),Z2878,Z2878⟩,(R (R Z4183 u20 20) u84 84)⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z5422 u93 93),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R Z2081 u100 100),Z5830,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3328,(R (R Z7561 u44 44) u108 108),Z3328,Z3328⟩,(R (R Z4766 u20 20) u84 84)⟩,⟨⟨(R (R Z1074 u86 86) u93 93),(R (R Z5521 u93 93) u100 100),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2434,(R Z6829 u28 28),Z2434,Z2434⟩,⟨Z3619,(R (R Z7772 u44 44) u108 108),Z3619,Z3619⟩,(R (R (R Z5088 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5179 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1614,(R Z5632 u96 96),Z1614,Z1614⟩,⟨Z2723,(R (R Z7049 u44 44) u108 108),Z2723,Z2723⟩,Z3895⟩,⟨⟨Z493,(R Z5261 u86 86),Z493,Z493⟩,⟨Z1924,Z5715,Z1924,Z1924⟩,⟨(R Z2927 u118 118),Z7270,(R Z2927 u118 118),(R Z2927 u118 118)⟩,(R Z4251 u86 86)⟩,⟨⟨(R u71 Z742 71),(R Z5443 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z2187 u105 105) u110 110) u122 122),Z5860,(R (R (R Z2187 u105 105) u110 110) u122 122),(R (R (R Z2187 u105 105) u110 110) u122 122)⟩,⟨Z3388,(R (R Z7627 u44 44) u108 108),Z3388,Z3388⟩,Z4812⟩,⟨⟨(R u7 Z1148 7),(R Z5543 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2480 u44 44) u64 64),(R (R Z6859 u44 44) u108 108),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3715,(R (R Z7813 u44 44) u108 108),Z3715,Z3715⟩,(R (R (R Z5104 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5124 u20 20) u84 84) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z5574 u93 93),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2602,(R (R Z6913 u44 44) u108 108),Z2602,Z2602⟩,Z3783⟩,⟨⟨(R u71 Z324 71),(R Z5214 u86 86),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1760 u100 100),(R Z5661 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u62 Z2789 62),Z7096,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R (R (R Z4124 u20 20) u84 84) u86 86)⟩,⟨⟨Z573,(R Z5283 u86 86),Z573,Z573⟩,⟨(R u7 Z1995 7),Z5761,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u123 (R u121 Z3060 121) 123),(R (R Z7379 u44 44) u108 108),(R u123 (R u121 Z3060 121) 123),(R u123 (R u121 Z3060 121) 123)⟩,Z4590⟩,⟨⟨(R u1 Z823 1),Z5474,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6497,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3500,Z7716,Z3500,Z3500⟩,Z4868⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5142 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u123 Z1377 123),(R (R Z5592 u96 96) u100 100),(R u123 Z1377 123),(R u123 Z1377 123)⟩,⟨(R u123 Z2647 123),Z6957,(R u123 Z2647 123),(R u123 Z2647 123)⟩,Z3833⟩,⟨⟨(R u7 Z343 7),(R (R Z5231 u86 86) u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1819,(R Z5683 u100 100),Z1819,Z1819⟩,⟨Z2858,Z7143,Z2858,Z2858⟩,(R (R Z4162 u20 20) u84 84)⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z5304 u86 86),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z2042,Z5787,Z2042,Z2042⟩,⟨Z3231,Z7505,Z3231,Z3231⟩,(R (R (R Z4754 u20 20) u84 84) u93 93)⟩,⟨⟨(R Z942 u20 20),Z5502,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2412,(R (R Z6760 u44 44) u108 108),Z2412,Z2412⟩,⟨Z3593,(R Z7749 u28 28),Z3593,Z3593⟩,(R (R (R (R Z5061 u20 20) u84 84) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5164 u20 20) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1558,(R Z5611 u96 96),Z1558,Z1558⟩,⟨Z2693,(R (R Z7005 u44 44) u108 108),Z2693,Z2693⟩,Z3875⟩,⟨⟨(R u65 Z424 65),(R (R Z5248 u86 86) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1900,(R Z5702 u100 100),Z1900,Z1900⟩,⟨Z2891,(R (R Z7198 u44 44) u108 108),Z2891,Z2891⟩,(R (R Z4197 u86 86) u93 93)⟩,⟨⟨(R u7 Z710 7),(R Z5428 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u57 Z2091 57),Z5836,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3339,(R Z7590 u28 28),Z3339,Z3339⟩,(R (R Z4772 u86 86) u100 100)⟩,⟨⟨Z1082,(R (R Z5526 u93 93) u100 100),Z1082,Z1082⟩,⟨Z2443,(R Z6841 u28 28),Z2443,Z2443⟩,⟨Z3649,(R (R Z7787 u44 44) u108 108),Z3649,Z3649⟩,(R (R Z5092 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5183 u20 20) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5640 u96 96),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2741,Z7059,Z2741,Z2741⟩,Z3955⟩,⟨⟨Z515,(R Z5265 u86 86),Z515,Z515⟩,⟨Z1951,Z5729,Z1951,Z1951⟩,⟨(R u57 Z2943 57),(R (R Z7287 u44 44) u108 108),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4374 u93 93) u100 100)⟩,⟨⟨(R u71 Z751 71),(R Z5448 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z2210 u44 44) u59 59),Z5866,(R (R Z2210 u44 44) u59 59),(R (R Z2210 u44 44) u59 59)⟩,⟨Z3424,(R (R (R Z7648 u28 28) u44 44) u108 108),Z3424,Z3424⟩,(R Z4824 u93 93)⟩,⟨⟨(R u71 Z1165 71),(R Z5550 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6867,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3733,(R (R Z7823 u44 44) u108 108),Z3733,Z3733⟩,(R (R (R Z5108 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5128 u20 20) u84 84) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R Z5579 u93 93),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R (R Z2612 u118 118) u122 122),Z6924,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3801⟩,⟨⟨(R u71 Z328 71),(R Z5218 u86 86),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1764 u100 100),(R Z5666 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2826,Z7106,Z2826,Z2826⟩,(R (R (R Z4135 u20 20) u84 84) u93 93)⟩,⟨⟨Z583,(R Z5289 u86 86),Z583,Z583⟩,⟨(R u71 Z2010 71),Z5772,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z3093 u28 28) u59 59) u64 64),(R Z7446 u28 28),(R (R (R Z3093 u28 28) u59 59) u64 64),(R (R (R Z3093 u28 28) u59 59) u64 64)⟩,Z4618⟩,⟨⟨(R u65 Z843 65),Z5481,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u62 Z2356 62),(R Z6563 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3521,Z7732,Z3521,Z3521⟩,Z4876⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5146 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u90 Z1423 90),(R (R Z5596 u96 96) u100 100),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2666,Z6980,Z2666,Z2666⟩,Z3854⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5235 u86 86) u96 96) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1825,(R Z5688 u100 100),Z1825,Z1825⟩,⟨Z2863,(R (R Z7154 u44 44) u108 108),Z2863,Z2863⟩,(R (R Z4171 u20 20) u84 84)⟩,⟨⟨(R u14 Z656 14),(R Z5309 u86 86),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z2059,Z5811,Z2059,Z2059⟩,⟨(R u123 Z3254 123),(R (R (R Z7527 u28 28) u44 44) u108 108),(R u123 Z3254 123),(R u123 Z3254 123)⟩,(R (R Z4758 u20 20) u84 84)⟩,⟨⟨(R Z968 u84 84),(R (R (R Z5509 u93 93) u96 96) u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2423,(R Z6783 u28 28),Z2423,Z2423⟩,⟨Z3610,(R (R (R Z7755 u28 28) u44 44) u108 108),Z3610,Z3610⟩,(R (R (R Z5065 u20 20) u84 84) u86 86)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z5170 u20 20) u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1566,(R Z5617 u96 96),Z1566,Z1566⟩,⟨(R Z2714 u84 84),(R (R Z7018 u44 44) u108 108),(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3879⟩,⟨⟨(R u90 Z469 90),(R (R Z5252 u86 86) u100 100),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z1909,(R Z5706 u100 100),Z1909,Z1909⟩,⟨(R Z2900 u64 64),(R (R Z7223 u44 44) u108 108),(R Z2900 u64 64),(R Z2900 u64 64)⟩,(R Z4233 u86 86)⟩,⟨⟨(R u7 Z719 7),(R Z5433 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z2154,Z5845,Z2154,Z2154⟩,⟨Z3353,(R Z7595 u28 28),Z3353,Z3353⟩,(R Z4780 u86 86)⟩,⟨⟨(R Z1098 u30 30),(R (R Z5530 u93 93) u100 100),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2452,(R Z6847 u28 28),Z2452,Z2452⟩,⟨Z3672,(R (R Z7793 u44 44) u108 108),Z3672,Z3672⟩,(R (R Z5096 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z5187 u20 20) u84 84),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u65 Z1698 65),(R Z5645 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2766 u113 113) u118 118) u125 125),(R (R Z7064 u44 44) u108 108),(R (R (R Z2766 u113 113) u118 118) u125 125),(R (R (R Z2766 u113 113) u118 118) u125 125)⟩,(R (R Z3979 u20 20) u84 84)⟩,⟨⟨Z529,(R Z5270 u86 86),Z529,Z529⟩,⟨(R (R Z1971 u110 110) u118 118),Z5736,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7298,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4428 u96 96)⟩,⟨⟨(R u14 Z771 14),(R Z5452 u100 100),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u123 Z2234 123),Z5871,(R u123 Z2234 123),(R u123 Z2234 123)⟩,⟨Z3430,Z7659,Z3430,Z3430⟩,(R Z4836 u96 96)⟩,⟨⟨(R u71 Z1172 71),(R Z5560 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2512 57),(R (R Z6878 u44 44) u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3754,Z7832,Z3754,Z3754⟩,(R (R (R Z5112 u20 20) u84 84) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5117 u20 20) u84 84) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1184,(R Z5565 u93 93),Z1184,Z1184⟩,⟨Z2566,(R Z6891 u28 28),Z2566,Z2566⟩,⟨Z3760,(R (R Z7849 u44 44) u108 108),Z3760,Z3760⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z5192 u20 20) u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1729,(R Z5653 u100 100),Z1729,Z1729⟩,⟨(R u62 Z2774 62),Z7075,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z4018⟩,⟨⟨Z545,(R Z5275 u86 86),Z545,Z545⟩,⟨Z1977,Z5746,Z1977,Z1977⟩,⟨(R u123 (R u121 Z3047 121) 123),Z7334,(R u123 (R u121 Z3047 121) 123),(R u123 (R u121 Z3047 121) 123)⟩,(R Z4486 u100 100)⟩,⟨⟨Z802,Z5462,Z802,Z802⟩,⟨Z2304,Z6059,Z2304,Z2304⟩,⟨Z3454,(R Z7692 u28 28),Z3454,Z3454⟩,(R Z4844 u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5133 u20 20) u84 84) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1341,(R Z5584 u93 93),Z1341,Z1341⟩,⟨Z2625,Z6937,Z2625,Z2625⟩,Z3824⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5223 u86 86) u93 93) u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1788,(R Z5671 u100 100),Z1788,Z1788⟩,⟨Z2840,Z7122,Z2840,Z2840⟩,(R (R (R Z4144 u20 20) u84 84) u100 100)⟩,⟨⟨(R Z596 u108 108),(R Z5296 u86 86),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u71 Z2019 71),Z5780,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7459,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4702⟩,⟨⟨(R Z887 u20 20),Z5489,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u62 Z2365 62),Z6725,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3547,(R (R (R Z7737 u28 28) u44 44) u108 108),Z3547,Z3547⟩,Z4888⟩⟩,⟨⟨⟨Z88,(R (R Z5154 u20 20) u84 84),Z88,Z88⟩,⟨(R Z1469 u30 30),(R Z5604 u96 96),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2672,(R Z6994 u28 28),Z2672,Z2672⟩,Z3862⟩,⟨⟨(R u71 Z368 71),(R (R Z5241 u86 86) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1837,(R Z5695 u100 100),Z1837,Z1837⟩,⟨Z2873,(R (R Z7168 u44 44) u108 108),Z2873,Z2873⟩,(R (R Z4180 u20 20) u84 84)⟩,⟨⟨(R (R u14 Z673 14) u30 30),(R (R Z5419 u93 93) u100 100),(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,⟨(R Z2077 u100 100),Z5822,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3318,Z7537,Z3318,Z3318⟩,(R (R Z4763 u20 20) u84 84)⟩,⟨⟨(R (R Z1070 u86 86) u93 93),(R (R Z5515 u93 93) u96 96),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2431,(R (R Z6802 u44 44) u108 108),Z2431,Z2431⟩,⟨Z3616,(R (R (R Z7764 u28 28) u44 44) u108 108),Z3616,Z3616⟩,(R (R (R Z5070 u20 20) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5176 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1603 u93 93) u96 96),(R Z5629 u96 96),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2719,Z7041,Z2719,Z2719⟩,Z3884⟩,⟨⟨(R u90 Z482 90),(R Z5258 u86 86),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1921,Z5712,Z1921,Z1921⟩,⟨Z2923,(R (R (R Z7253 u28 28) u44 44) u108 108),Z2923,Z2923⟩,(R Z4241 u86 86)⟩,⟨⟨(R u71 Z736 71),(R Z5440 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R (R Z2183 u105 105) u108 108) u110 110) u122 122),Z5857,(R (R (R (R Z2183 u105 105) u108 108) u110 110) u122 122),(R (R (R (R Z2183 u105 105) u108 108) u110 110) u122 122)⟩,⟨Z3382,(R (R Z7608 u44 44) u108 108),Z3382,Z3382⟩,Z4802⟩,⟨⟨(R u7 Z1139 7),(R Z5539 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2475 u44 44) u64 64),Z6854,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3710,(R (R Z7808 u44 44) u108 108),Z3710,Z3710⟩,(R (R Z5101 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5121 u20 20) u84 84) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R Z5570 u93 93),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨Z2581,Z6895,Z2581,Z2581⟩,Z3778⟩,⟨⟨(R u71 Z320 71),(R Z5211 u86 86),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1755,(R Z5658 u100 100),Z1755,Z1755⟩,⟨(R u62 Z2783 62),Z7080,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z4042⟩,⟨⟨Z551,(R Z5279 u86 86),Z551,Z551⟩,⟨(R u7 Z1990 7),Z5750,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u123 (R u121 Z3057 121) 123),Z7362,(R u123 (R u121 Z3057 121) 123),(R u123 (R u121 Z3057 121) 123)⟩,Z4548⟩,⟨⟨(R Z809 u96 96),Z5470,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z2320,Z6265,Z2320,Z2320⟩,⟨Z3489,Z7703,Z3489,Z3489⟩,Z4853⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5137 u20 20) u84 84) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1364 u28 28) u59 59),(R (R Z5588 u96 96) u100 100),(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,⟨(R u123 Z2644 123),Z6941,(R u123 Z2644 123),(R u123 Z2644 123)⟩,Z3829⟩,⟨⟨(R u7 Z339 7),(R (R Z5228 u86 86) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1815 u100 100),(R Z5680 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2853,(R Z7135 u28 28),Z2853,Z2853⟩,(R (R Z4156 u20 20) u84 84)⟩,⟨⟨(R u14 Z609 14),(R Z5301 u86 86),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z2030,Z5784,Z2030,Z2030⟩,⟨(R u62 Z3191 62),(R (R Z7479 u44 44) u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩,Z4726⟩,⟨⟨Z928,Z5497,Z928,Z928⟩,⟨Z2402,Z6746,Z2402,Z2402⟩,⟨Z3579,(R Z7743 u28 28),Z3579,Z3579⟩,(R (R (R Z5058 u20 20) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5161 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1553,(R Z5608 u96 96),Z1553,Z1553⟩,⟨Z2680,Z7001,Z2680,Z2680⟩,Z3868⟩,⟨⟨(R u1 Z398 1),(R (R Z5245 u86 86) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1894,(R Z5699 u100 100),Z1894,Z1894⟩,⟨Z2882,Z7179,Z2882,Z2882⟩,(R (R Z4184 u20 20) u84 84)⟩,⟨⟨(R (R u14 Z678 14) u30 30),(R Z5423 u93 93),(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨(R Z2082 u100 100),Z5832,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3333,(R (R Z7562 u44 44) u108 108),Z3333,Z3333⟩,(R (R Z4767 u20 20) u84 84)⟩,⟨⟨Z1077,(R (R Z5522 u93 93) u100 100),Z1077,Z1077⟩,⟨Z2435,(R (R Z6835 u44 44) u108 108),Z2435,Z2435⟩,⟨Z3620,Z7777,Z3620,Z3620⟩,(R (R (R Z5089 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5180 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5636 u96 96),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2726,Z7051,Z2726,Z2726⟩,(R (R Z3903 u20 20) u84 84)⟩,⟨⟨Z503,(R Z5262 u86 86),Z503,Z503⟩,⟨Z1943,Z5716,Z1943,Z1943⟩,⟨(R (R Z2928 u118 118) u128 128),(R (R Z7274 u44 44) u108 108),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,(R Z4322 u100 100)⟩,⟨⟨(R u71 Z745 71),(R Z5444 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z5862,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨Z3390,(R (R Z7628 u44 44) u108 108),Z3390,Z3390⟩,(R (R Z4813 u93 93) u96 96)⟩,⟨⟨(R u71 Z1158 71),(R Z5544 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2489,Z6861,Z2489,Z2489⟩,⟨Z3716,(R (R Z7814 u44 44) u108 108),Z3716,Z3716⟩,(R (R (R Z5105 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5125 u20 20) u84 84) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5575 u93 93),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R (R (R Z2607 u113 113) u118 118) u122 122),Z6920,(R (R (R Z2607 u113 113) u118 118) u122 122),(R (R (R Z2607 u113 113) u118 118) u122 122)⟩,Z3786⟩,⟨⟨(R u71 Z325 71),(R Z5215 u86 86),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1761 u100 100),(R Z5662 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u62 Z2790 62),Z7099,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4130 u20 20) u84 84)⟩,⟨⟨Z575,(R Z5284 u86 86),Z575,Z575⟩,⟨(R u7 Z1996 7),Z5765,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u123 Z3069 123),(R (R Z7419 u44 44) u108 108),(R u123 Z3069 123),(R u123 Z3069 123)⟩,Z4594⟩,⟨⟨(R u1 Z825 1),Z5475,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),Z6513,(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,⟨Z3505,(R (R Z7723 u44 44) u108 108),Z3505,Z3505⟩,Z4869⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5143 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u123 Z1385 123),(R (R Z5593 u96 96) u100 100),(R u123 Z1385 123),(R u123 Z1385 123)⟩,⟨(R u123 Z2648 123),Z6973,(R u123 Z2648 123),(R u123 Z2648 123)⟩,Z3835⟩,⟨⟨(R u7 Z344 7),(R (R Z5232 u86 86) u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1821,(R Z5684 u100 100),Z1821,Z1821⟩,⟨Z2859,Z7146,Z2859,Z2859⟩,(R (R Z4163 u20 20) u84 84)⟩,⟨⟨(R Z651 u93 93),(R Z5305 u86 86),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z2047,Z5794,Z2047,Z2047⟩,⟨(R (R Z3232 u59 59) u64 64),Z7510,(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩,(R (R (R Z4755 u20 20) u84 84) u96 96)⟩,⟨⟨(R Z964 u84 84),Z5506,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2413,Z6761,Z2413,Z2413⟩,⟨Z3594,(R (R (R Z7750 u28 28) u44 44) u108 108),Z3594,Z3594⟩,(R (R (R Z5062 u20 20) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5165 u20 20) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1559,(R Z5613 u96 96),Z1559,Z1559⟩,⟨Z2694,Z7006,Z2694,Z2694⟩,Z3876⟩,⟨⟨Z440,(R (R Z5249 u86 86) u100 100),Z440,Z440⟩,⟨Z1902,(R Z5703 u100 100),Z1902,Z1902⟩,⟨Z2894,Z7200,Z2894,Z2894⟩,(R (R Z4199 u86 86) u93 93)⟩,⟨⟨(R u7 Z713 7),(R Z5429 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u57 Z2093 57),Z5837,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3341,(R Z7591 u28 28),Z3341,Z3341⟩,(R Z4773 u86 86)⟩,⟨⟨Z1088,(R (R Z5527 u93 93) u100 100),Z1088,Z1088⟩,⟨Z2448,(R Z6843 u28 28),Z2448,Z2448⟩,⟨Z3651,Z7789,Z3651,Z3651⟩,(R (R Z5093 u20 20) u84 84)⟩⟩,⟨⟨⟨Z247,(R (R Z5184 u20 20) u84 84),Z247,Z247⟩,⟨(R u1 Z1672 1),(R Z5641 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2744,Z7060,Z2744,Z2744⟩,Z3963⟩,⟨⟨Z518,(R Z5266 u86 86),Z518,Z518⟩,⟨Z1954,Z5730,Z1954,Z1954⟩,⟨(R u57 Z2945 57),(R (R Z7288 u44 44) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4407 u93 93)⟩,⟨⟨Z758,(R Z5449 u100 100),Z758,Z758⟩,⟨(R (R Z2212 u44 44) u59 59),Z5868,(R (R Z2212 u44 44) u59 59),(R (R Z2212 u44 44) u59 59)⟩,⟨Z3425,(R Z7650 u28 28),Z3425,Z3425⟩,(R Z4825 u93 93)⟩,⟨⟨(R u71 Z1167 71),(R Z5557 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2505 u108 108) u128 128),(R (R Z6870 u44 44) u108 108),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3735,Z7825,Z3735,Z3735⟩,(R (R (R Z5109 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5129 u20 20) u84 84) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z5580 u93 93),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2613,Z6925,Z2613,Z2613⟩,Z3803⟩,⟨⟨(R u71 Z329 71),(R Z5219 u86 86),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1767,(R Z5667 u100 100),Z1767,Z1767⟩,⟨Z2827,Z7107,Z2827,Z2827⟩,(R (R (R Z4136 u20 20) u84 84) u93 93)⟩,⟨⟨Z584,(R Z5290 u86 86),Z584,Z584⟩,⟨(R u71 Z2012 71),Z5775,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u59 59) u64 64),(R Z7448 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u59 59) u64 64)⟩,Z4638⟩,⟨⟨(R u65 Z849 65),Z5482,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6573,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3527,(R Z7733 u28 28),Z3527,Z3527⟩,Z4882⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5147 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 Z1424 90),(R (R Z5597 u96 96) u100 100),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2667,(R Z6982 u28 28),Z2667,Z2667⟩,Z3858⟩,⟨⟨(R u71 Z364 71),(R (R Z5236 u86 86) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1828,(R Z5690 u100 100),Z1828,Z1828⟩,⟨Z2864,(R (R Z7159 u44 44) u108 108),Z2864,Z2864⟩,(R (R Z4172 u20 20) u84 84)⟩,⟨⟨(R u14 Z657 14),(R Z5310 u86 86),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z2064,Z5812,Z2064,Z2064⟩,⟨(R u123 Z3256 123),(R Z7529 u28 28),(R u123 Z3256 123),(R u123 Z3256 123)⟩,(R (R Z4759 u20 20) u84 84)⟩,⟨⟨Z1023,(R (R Z5510 u93 93) u96 96),Z1023,Z1023⟩,⟨Z2426,Z6787,Z2426,Z2426⟩,⟨Z3611,(R Z7757 u28 28),Z3611,Z3611⟩,(R (R (R Z5066 u20 20) u84 84) u86 86)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z5171 u20 20) u84 84),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1579,(R Z5623 u96 96),Z1579,Z1579⟩,⟨(R (R Z2715 u84 84) u100 100),Z7025,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,Z3880⟩,⟨⟨Z470,(R (R Z5254 u86 86) u100 100),Z470,Z470⟩,⟨Z1911,(R Z5707 u100 100),Z1911,Z1911⟩,⟨(R Z2904 u64 64),(R (R Z7244 u44 44) u108 108),(R Z2904 u64 64),(R Z2904 u64 64)⟩,(R Z4237 u86 86)⟩,⟨⟨(R u7 Z722 7),(R Z5434 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z2157 u44 44),Z5848,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3357,(R Z7596 u28 28),Z3357,Z3357⟩,(R Z4782 u86 86)⟩,⟨⟨(R Z1100 u30 30),(R (R Z5531 u93 93) u100 100),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2453,Z6849,Z2453,Z2453⟩,⟨Z3675,Z7794,Z3675,Z3675⟩,(R (R Z5097 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z295 u78 78),(R (R Z5188 u20 20) u84 84),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1712,(R Z5646 u96 96),Z1712,Z1712⟩,⟨(R (R (R Z2767 u113 113) u118 118) u125 125),Z7070,(R (R (R Z2767 u113 113) u118 118) u125 125),(R (R (R Z2767 u113 113) u118 118) u125 125)⟩,(R (R Z3980 u20 20) u84 84)⟩,⟨⟨Z540,(R Z5271 u86 86),Z540,Z540⟩,⟨(R Z1973 u118 118),Z5739,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7299,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4434 u96 96)⟩,⟨⟨(R u14 Z772 14),(R Z5453 u100 100),(R u14 Z772 14),(R u14 Z772 14)⟩,⟨(R u123 Z2235 123),Z5872,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z3434,(R (R Z7669 u44 44) u108 108),Z3434,Z3434⟩,(R Z4837 u96 96)⟩,⟨⟨(R u71 Z1174 71),(R Z5561 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2518 57),(R (R Z6879 u44 44) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3756,(R (R Z7837 u44 44) u108 108),Z3756,Z3756⟩,(R (R (R Z5113 u20 20) u84 84) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5118 u20 20) u84 84) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1196,(R Z5566 u93 93),Z1196,Z1196⟩,⟨Z2572,Z6892,Z2572,Z2572⟩,⟨Z3762,(R (R Z7851 u44 44) u108 108),Z3762,Z3762⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z5208 u86 86) u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1732,(R Z5655 u100 100),Z1732,Z1732⟩,⟨(R u62 Z2777 62),Z7076,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z4022⟩,⟨⟨Z546,(R Z5276 u86 86),Z546,Z546⟩,⟨(R u7 Z1981 7),Z5747,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u123 (R u121 Z3048 121) 123),(R Z7353 u28 28),(R u123 (R u121 Z3048 121) 123),(R u123 (R u121 Z3048 121) 123)⟩,(R Z4510 u100 100)⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z5463,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z2310,Z6067,Z2310,Z2310⟩,⟨Z3455,(R (R (R Z7693 u28 28) u44 44) u108 108),Z3455,Z3455⟩,(R Z4846 u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5134 u20 20) u84 84) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1355,(R Z5585 u93 93),Z1355,Z1355⟩,⟨Z2632,Z6938,Z2632,Z2632⟩,Z3825⟩,⟨⟨(R u7 Z335 7),(R (R Z5224 u86 86) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1791,(R Z5674 u100 100),Z1791,Z1791⟩,⟨Z2848,(R (R Z7124 u44 44) u108 108),Z2848,Z2848⟩,(R (R Z4150 u20 20) u84 84)⟩,⟨⟨(R Z597 u108 108),(R Z5297 u86 86),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u71 Z2021 71),Z5781,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7464 u44 44) u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,Z4716⟩,⟨⟨(R u90 Z899 90),Z5492,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R (R Z6727 u44 44) u108 108),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3572,(R Z7738 u28 28),Z3572,Z3572⟩,Z4892⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5155 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1470 u30 30),(R Z5605 u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2674,(R Z6996 u28 28),Z2674,Z2674⟩,Z3863⟩,⟨⟨(R u71 Z369 71),(R (R Z5242 u86 86) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1839 u44 44),(R Z5696 u100 100),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2876,(R (R Z7169 u44 44) u108 108),Z2876,Z2876⟩,(R (R Z4181 u20 20) u84 84)⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R Z5420 u93 93),(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨(R Z2078 u100 100),Z5825,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3319,(R (R Z7548 u44 44) u108 108),Z3319,Z3319⟩,(R (R Z4764 u20 20) u84 84)⟩,⟨⟨(R Z1072 u86 86),(R (R Z5516 u93 93) u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2432,(R Z6808 u28 28),Z2432,Z2432⟩,⟨Z3617,(R (R (R Z7765 u28 28) u44 44) u108 108),Z3617,Z3617⟩,(R (R (R Z5071 u20 20) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5177 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1604 u96 96),(R Z5630 u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2720,(R Z7043 u28 28),Z2720,Z2720⟩,Z3885⟩,⟨⟨(R u90 Z486 90),(R Z5259 u86 86),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1922,Z5713,Z1922,Z1922⟩,⟨(R (R Z2925 u118 118) u128 128),(R (R Z7261 u44 44) u108 108),(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩,(R Z4243 u86 86)⟩,⟨⟨(R u71 Z739 71),(R Z5441 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R (R Z2185 u105 105) u108 108) u110 110) u122 122),Z5858,(R (R (R (R Z2185 u105 105) u108 108) u110 110) u122 122),(R (R (R (R Z2185 u105 105) u108 108) u110 110) u122 122)⟩,⟨Z3385,(R (R Z7614 u44 44) u108 108),Z3385,Z3385⟩,Z4807⟩,⟨⟨(R u7 Z1141 7),(R Z5540 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2477 u44 44) u64 64),Z6856,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3712,Z7810,Z3712,Z3712⟩,(R (R (R (R Z5102 u20 20) u84 84) u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5122 u20 20) u84 84) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R Z5572 u93 93),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨Z2582,(R (R Z6897 u44 44) u108 108),Z2582,Z2582⟩,Z3780⟩,⟨⟨(R u71 Z321 71),(R Z5212 u86 86),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1757,(R Z5659 u100 100),Z1757,Z1757⟩,⟨(R u62 Z2786 62),Z7081,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z4046⟩,⟨⟨Z557,(R Z5281 u86 86),Z557,Z557⟩,⟨(R u7 Z1992 7),Z5752,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u123 (R u121 Z3058 121) 123),Z7368,(R u123 (R u121 Z3058 121) 123),(R u123 (R u121 Z3058 121) 123)⟩,Z4570⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z5471,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),Z6413,(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,⟨Z3495,(R (R Z7708 u44 44) u108 108),Z3495,Z3495⟩,Z4857⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5138 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1366 u28 28) u59 59),(R (R Z5590 u96 96) u100 100),(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩,⟨Z2645,(R (R Z6942 u44 44) u108 108),Z2645,Z2645⟩,Z3830⟩,⟨⟨(R u7 Z340 7),(R (R Z5229 u86 86) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1816 u100 100),(R Z5681 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2854,Z7137,Z2854,Z2854⟩,(R (R Z4160 u20 20) u84 84)⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z5302 u86 86),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z2035,Z5785,Z2035,Z2035⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z7484 u44 44) u108 108),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,(R (R (R Z4751 u20 20) u84 84) u86 86)⟩,⟨⟨(R Z938 u20 20),Z5498,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2404,Z6751,Z2404,Z2404⟩,⟨Z3589,(R (R (R Z7744 u28 28) u44 44) u108 108),Z3589,Z3589⟩,(R (R (R (R Z5059 u20 20) u84 84) u86 86) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5162 u20 20) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1554,(R Z5609 u96 96),Z1554,Z1554⟩,⟨Z2683,Z7002,Z2683,Z2683⟩,Z3873⟩,⟨⟨(R u65 Z415 65),(R (R Z5246 u86 86) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1898,(R Z5700 u100 100),Z1898,Z1898⟩,⟨Z2885,(R Z7192 u28 28),Z2885,Z2885⟩,(R (R Z4187 u20 20) u84 84)⟩,⟨⟨Z705,(R Z5425 u93 93),Z705,Z705⟩,⟨(R u57 Z2086 57),Z5834,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3335,Z7566,Z3335,Z3335⟩,(R Z4769 u86 86)⟩,⟨⟨Z1079,(R (R Z5524 u93 93) u100 100),Z1079,Z1079⟩,⟨Z2439,(R Z6839 u28 28),Z2439,Z2439⟩,⟨Z3642,(R (R Z7778 u44 44) u108 108),Z3642,Z3642⟩,(R (R (R Z5090 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5181 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5637 u96 96),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2735,Z7052,Z2735,Z2735⟩,Z3915⟩,⟨⟨Z512,(R Z5263 u86 86),Z512,Z512⟩,⟨Z1949,Z5719,Z1949,Z1949⟩,⟨(R (R Z2930 u118 118) u128 128),Z7276,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩,Z4359⟩,⟨⟨(R u71 Z746 71),(R Z5446 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z2189,Z5863,Z2189,Z2189⟩,⟨Z3413,Z7634,Z3413,Z3413⟩,(R (R Z4814 u93 93) u100 100)⟩,⟨⟨(R u71 Z1161 71),(R Z5548 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z6864,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,⟨Z3718,Z7815,Z3718,Z3718⟩,(R (R (R Z5106 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5126 u20 20) u84 84) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R Z5576 u93 93),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨(R (R (R Z2608 u113 113) u118 118) u122 122),(R Z6922 u28 28),(R (R (R Z2608 u113 113) u118 118) u122 122),(R (R (R Z2608 u113 113) u118 118) u122 122)⟩,Z3789⟩,⟨⟨(R u71 Z326 71),(R Z5216 u86 86),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1762 u100 100),(R Z5664 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u62 Z2792 62),Z7101,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4131 u20 20) u84 84)⟩,⟨⟨Z577,(R Z5286 u86 86),Z577,Z577⟩,⟨(R u7 Z1997 7),Z5766,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3071,(R (R Z7440 u44 44) u108 108),Z3071,Z3071⟩,Z4610⟩,⟨⟨(R u1 Z827 1),Z5479,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u62 Z2351 62),Z6527,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3506,(R (R Z7727 u44 44) u108 108),Z3506,Z3506⟩,Z4874⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5144 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u123 Z1387 123),(R (R Z5594 u96 96) u100 100),(R u123 Z1387 123),(R u123 Z1387 123)⟩,⟨(R u123 Z2657 123),Z6975,(R u123 Z2657 123),(R u123 Z2657 123)⟩,Z3840⟩,⟨⟨(R u71 Z361 71),(R (R Z5233 u86 86) u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1822,(R Z5685 u100 100),Z1822,Z1822⟩,⟨Z2860,Z7150,Z2860,Z2860⟩,(R (R Z4166 u20 20) u84 84)⟩,⟨⟨(R u14 Z653 14),(R Z5307 u86 86),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z2048,Z5800,Z2048,Z2048⟩,⟨(R (R Z3233 u59 59) u64 64),Z7513,(R (R Z3233 u59 59) u64 64),(R (R Z3233 u59 59) u64 64)⟩,(R (R (R Z4756 u20 20) u84 84) u100 100)⟩,⟨⟨(R Z966 u84 84),Z5507,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2415,Z6762,Z2415,Z2415⟩,⟨Z3595,(R Z7752 u28 28),Z3595,Z3595⟩,(R (R (R Z5063 u20 20) u84 84) u86 86)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5166 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1560,(R Z5615 u96 96),Z1560,Z1560⟩,⟨Z2703,Z7007,Z2703,Z2703⟩,Z3877⟩,⟨⟨(R u14 Z453 14),(R (R Z5250 u86 86) u100 100),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1903,(R Z5704 u100 100),Z1903,Z1903⟩,⟨Z2897,Z7208,Z2897,Z2897⟩,(R (R Z4200 u86 86) u93 93)⟩,⟨⟨(R u7 Z714 7),(R (R Z5431 u96 96) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u57 Z2095 57),Z5840,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3351,(R Z7592 u28 28),Z3351,Z3351⟩,(R Z4777 u86 86)⟩,⟨⟨Z1089,(R (R Z5528 u93 93) u100 100),Z1089,Z1089⟩,⟨Z2449,(R (R (R Z6844 u28 28) u44 44) u108 108),Z2449,Z2449⟩,⟨Z3656,(R (R Z7791 u44 44) u108 108),Z3656,Z3656⟩,(R (R Z5094 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u14 Z267 14),(R (R Z5185 u20 20) u84 84),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u65 Z1689 65),(R Z5642 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2745,Z7061,Z2745,Z2745⟩,(R (R Z3977 u20 20) u84 84)⟩,⟨⟨Z519,(R Z5267 u86 86),Z519,Z519⟩,⟨Z1957,Z5732,Z1957,Z1957⟩,⟨(R u57 Z2947 57),(R (R Z7289 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4408 u93 93)⟩,⟨⟨(R u14 Z761 14),(R Z5450 u100 100),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨(R (R Z2213 u44 44) u59 59),Z5869,(R (R Z2213 u44 44) u59 59),(R (R Z2213 u44 44) u59 59)⟩,⟨Z3427,Z7652,Z3427,Z3427⟩,(R (R Z4826 u96 96) u100 100)⟩,⟨⟨(R u71 Z1169 71),(R Z5558 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R Z6874 u44 44) u108 108),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,⟨Z3738,(R (R Z7827 u44 44) u108 108),Z3738,Z3738⟩,(R (R (R Z5110 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5130 u20 20) u84 84) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 Z1328 90),(R Z5581 u93 93),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2619,Z6927,Z2619,Z2619⟩,Z3805⟩,⟨⟨(R u71 Z330 71),(R Z5220 u86 86),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1770,(R Z5668 u100 100),Z1770,Z1770⟩,⟨Z2830,Z7110,Z2830,Z2830⟩,(R (R (R Z4139 u20 20) u84 84) u96 96)⟩,⟨⟨Z593,(R Z5292 u86 86),Z593,Z593⟩,⟨(R u71 Z2013 71),Z5776,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u123 Z3106 123),(R (R (R Z7449 u28 28) u44 44) u108 108),(R u123 Z3106 123),(R u123 Z3106 123)⟩,Z4644⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z5485,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R u62 Z2360 62),Z6589,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3528,(R Z7734 u28 28),Z3528,Z3528⟩,Z4883⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5149 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u90 Z1436 90),(R Z5598 u96 96),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2668,Z6983,Z2668,Z2668⟩,Z3859⟩,⟨⟨(R u71 Z365 71),(R (R Z5237 u86 86) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1830,(R Z5691 u100 100),Z1830,Z1830⟩,⟨Z2865,Z7162,Z2865,Z2865⟩,(R (R Z4176 u20 20) u84 84)⟩,⟨⟨(R u14 Z663 14),(R Z5311 u86 86),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z2070,Z5814,Z2070,Z2070⟩,⟨Z3257,Z7531,Z3257,Z3257⟩,(R (R Z4760 u20 20) u84 84)⟩,⟨⟨Z1032,(R (R Z5511 u93 93) u96 96),Z1032,Z1032⟩,⟨Z2428,(R (R Z6789 u44 44) u108 108),Z2428,Z2428⟩,⟨Z3613,(R (R (R Z7759 u28 28) u44 44) u108 108),Z3613,Z3613⟩,(R (R (R Z5067 u20 20) u84 84) u86 86)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z5172 u20 20) u84 84),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5624 u96 96),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R (R Z2716 u84 84) u100 100),(R (R Z7027 u44 44) u108 108),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3881⟩,⟨⟨(R u90 Z476 90),(R (R Z5255 u86 86) u100 100),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1914,Z5709,Z1914,Z1914⟩,⟨Z2910,(R Z7248 u28 28),Z2910,Z2910⟩,(R Z4238 u86 86)⟩,⟨⟨(R u7 Z723 7),(R Z5435 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z2159 u44 44),Z5850,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3359,Z7597,Z3359,Z3359⟩,(R Z4799 u93 93)⟩,⟨⟨(R Z1101 u30 30),(R Z5534 u93 93),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2454,Z6851,Z2454,Z2454⟩,⟨Z3677,Z7798,Z3677,Z3677⟩,(R (R Z5098 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z5189 u20 20) u84 84),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1723,(R Z5648 u96 96),Z1723,Z1723⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7072 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R Z4002 u100 100)⟩,⟨⟨Z541,(R Z5272 u86 86),Z541,Z541⟩,⟨(R (R Z1974 u110 110) u118 118),Z5740,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7300,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4440 u96 96)⟩,⟨⟨(R u14 Z774 14),Z5454,(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R (R Z2237 u105 105) u108 108),Z6041,(R (R Z2237 u105 105) u108 108),(R (R Z2237 u105 105) u108 108)⟩,⟨Z3437,(R Z7688 u28 28),Z3437,Z3437⟩,(R Z4841 u100 100)⟩,⟨⟨(R u71 Z1175 71),(R Z5562 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2560,(R (R Z6880 u44 44) u108 108),Z2560,Z2560⟩,⟨Z3757,(R (R Z7843 u44 44) u108 108),Z3757,Z3757⟩,(R (R (R Z5114 u20 20) u84 84) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5119 u20 20) u84 84) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1197,(R Z5568 u93 93),Z1197,Z1197⟩,⟨Z2576,Z6893,Z2576,Z2576⟩,Z3763⟩,⟨⟨(R u71 Z318 71),(R (R Z5209 u86 86) u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1744,(R Z5656 u100 100),Z1744,Z1744⟩,⟨(R u62 Z2780 62),Z7077,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z4030⟩,⟨⟨Z547,(R Z5277 u86 86),Z547,Z547⟩,⟨(R u7 Z1984 7),Z5748,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u123 (R u121 Z3055 121) 123),(R (R (R Z7358 u28 28) u44 44) u108 108),(R u123 (R u121 Z3055 121) 123),(R u123 (R u121 Z3055 121) 123)⟩,Z4540⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z5465,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z2316,Z6073,Z2316,Z2316⟩,⟨Z3456,(R Z7695 u28 28),Z3456,Z3456⟩,(R Z4847 u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5135 u20 20) u84 84) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1358,(R Z5586 u93 93),Z1358,Z1358⟩,⟨(R Z2634 u59 59),Z6939,(R Z2634 u59 59),(R Z2634 u59 59)⟩,Z3826⟩,⟨⟨(R u7 Z336 7),(R (R Z5225 u86 86) u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1813 u100 100),(R Z5677 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2850,Z7127,Z2850,Z2850⟩,(R (R Z4151 u20 20) u84 84)⟩,⟨⟨(R Z598 u108 108),(R Z5299 u86 86),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u71 Z2022 71),Z5782,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7466,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,Z4719⟩,⟨⟨(R u90 Z910 90),Z5495,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z6738 u28 28),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3574,(R Z7739 u28 28),Z3574,Z3574⟩,Z4893⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5156 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1471 u30 30),(R Z5606 u96 96),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2677,(R (R (R Z6997 u28 28) u44 44) u108 108),Z2677,Z2677⟩,Z3864⟩,⟨⟨(R u71 Z370 71),(R (R Z5243 u86 86) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1871,(R Z5697 u100 100),Z1871,Z1871⟩,⟨Z2877,Z7173,Z2877,Z2877⟩,(R (R Z4182 u20 20) u84 84)⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R Z5421 u93 93),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R Z2079 u100 100),Z5826,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3326,(R (R Z7557 u44 44) u108 108),Z3326,Z3326⟩,(R (R Z4765 u20 20) u84 84)⟩,⟨⟨(R (R Z1073 u86 86) u93 93),(R (R Z5519 u93 93) u96 96),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨Z2433,(R (R Z6814 u44 44) u108 108),Z2433,Z2433⟩,⟨Z3618,(R Z7768 u28 28),Z3618,Z3618⟩,(R (R (R Z5072 u20 20) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5178 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1605 u93 93),(R Z5631 u96 96),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2722,Z7047,Z2722,Z2722⟩,Z3886⟩,⟨⟨(R Z488 u78 78),(R Z5260 u86 86),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1923,Z5714,Z1923,Z1923⟩,⟨(R (R Z2926 u118 118) u128 128),(R (R Z7268 u44 44) u108 108),(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩,(R Z4248 u86 86)⟩,⟨⟨(R u71 Z740 71),(R Z5442 u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z2186 u105 105) u108 108) u122 122),Z5859,(R (R (R Z2186 u105 105) u108 108) u122 122),(R (R (R Z2186 u105 105) u108 108) u122 122)⟩,⟨Z3386,(R (R Z7623 u44 44) u108 108),Z3386,Z3386⟩,Z4811⟩,⟨⟨(R u7 Z1146 7),(R Z5541 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6858,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3713,(R (R Z7812 u44 44) u108 108),Z3713,Z3713⟩,(R (R (R (R Z5103 u20 20) u84 84) u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5123 u20 20) u84 84) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z5573 u93 93),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z2586,Z6900,Z2586,Z2586⟩,Z3782⟩,⟨⟨(R u71 Z322 71),(R Z5213 u86 86),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1759 u100 100),(R Z5660 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u62 Z2787 62),Z7095,(R u62 Z2787 62),(R u62 Z2787 62)⟩,(R (R (R Z4122 u20 20) u84 84) u86 86)⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5282 u86 86),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u7 Z1993 7),Z5759,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u123 (R u121 Z3059 121) 123),Z7375,(R u123 (R u121 Z3059 121) 123),(R u123 (R u121 Z3059 121) 123)⟩,Z4578⟩,⟨⟨(R u1 Z814 1),Z5472,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),(R Z6493 u28 28),(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,⟨Z3498,(R (R Z7714 u44 44) u108 108),Z3498,Z3498⟩,Z4866⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5141 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1373,(R (R Z5591 u96 96) u100 100),Z1373,Z1373⟩,⟨Z2646,Z6950,Z2646,Z2646⟩,Z3832⟩,⟨⟨(R u7 Z342 7),(R (R Z5230 u86 86) u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1817,(R Z5682 u100 100),Z1817,Z1817⟩,⟨Z2855,(R (R Z7141 u44 44) u108 108),Z2855,Z2855⟩,(R (R Z4161 u20 20) u84 84)⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z5303 u86 86),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z2041,Z5786,Z2041,Z2041⟩,⟨Z3211,Z7503,Z3211,Z3211⟩,(R (R Z4753 u20 20) u84 84)⟩,⟨⟨(R Z940 u20 20),Z5501,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2407,(R Z6754 u28 28),Z2407,Z2407⟩,⟨Z3591,(R Z7746 u28 28),Z3591,Z3591⟩,(R (R (R (R Z5060 u20 20) u84 84) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5163 u20 20) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1557,(R Z5610 u96 96),Z1557,Z1557⟩,⟨(R Z2692 u20 20),Z7004,(R Z2692 u20 20),(R Z2692 u20 20)⟩,Z3874⟩,⟨⟨(R u65 Z418 65),(R (R Z5247 u86 86) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1899,(R Z5701 u100 100),Z1899,Z1899⟩,⟨Z2890,Z7193,Z2890,Z2890⟩,(R (R Z4188 u20 20) u84 84)⟩,⟨⟨(R u7 Z707 7),(R Z5426 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u57 Z2089 57),Z5835,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3337,(R Z7588 u28 28),Z3337,Z3337⟩,(R (R Z4771 u86 86) u96 96)⟩,⟨⟨Z1080,(R (R Z5525 u93 93) u100 100),Z1080,Z1080⟩,⟨Z2441,(R Z6840 u28 28),Z2441,Z2441⟩,⟨Z3645,Z7780,Z3645,Z3645⟩,(R (R Z5091 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5182 u20 20) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5639 u96 96),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2740,(R Z7058 u28 28),Z2740,Z2740⟩,Z3939⟩,⟨⟨Z514,(R Z5264 u86 86),Z514,Z514⟩,⟨Z1950,Z5723,Z1950,Z1950⟩,⟨(R u57 Z2942 57),(R (R Z7283 u44 44) u108 108),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4372 u93 93) u96 96)⟩,⟨⟨(R u71 Z749 71),(R Z5447 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z2207,Z5864,Z2207,Z2207⟩,⟨Z3422,Z7641,Z3422,Z3422⟩,(R Z4820 u93 93)⟩,⟨⟨(R u71 Z1163 71),(R Z5549 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R Z6865 u44 44) u108 108),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,⟨Z3722,(R (R Z7819 u44 44) u108 108),Z3722,Z3722⟩,(R (R (R Z5107 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5127 u20 20) u84 84) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 Z1248 57),(R Z5578 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2611 u113 113) u118 118) u122 122),Z6923,(R (R (R Z2611 u113 113) u118 118) u122 122),(R (R (R Z2611 u113 113) u118 118) u122 122)⟩,Z3800⟩,⟨⟨(R u71 Z327 71),(R Z5217 u86 86),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1763,(R Z5665 u100 100),Z1763,Z1763⟩,⟨Z2825,(R (R Z7103 u44 44) u108 108),Z2825,Z2825⟩,(R (R Z4132 u20 20) u84 84)⟩,⟨⟨Z578,(R Z5288 u86 86),Z578,Z578⟩,⟨(R u71 Z2007 71),Z5770,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3092 u44 44) u59 59) u64 64),(R Z7445 u28 28),(R (R (R Z3092 u44 44) u59 59) u64 64),(R (R (R Z3092 u44 44) u59 59) u64 64)⟩,Z4614⟩,⟨⟨(R u65 Z840 65),Z5480,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u62 Z2354 62),(R Z6535 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3519,(R (R Z7728 u44 44) u108 108),Z3519,Z3519⟩,Z4875⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5145 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1388 u89 89),(R (R Z5595 u96 96) u100 100),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R Z2662 u113 113),Z6976,(R Z2662 u113 113),(R Z2662 u113 113)⟩,Z3841⟩,⟨⟨(R u71 Z362 71),(R (R Z5234 u86 86) u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1824,(R Z5687 u100 100),Z1824,Z1824⟩,⟨Z2862,Z7151,Z2862,Z2862⟩,(R (R Z4170 u20 20) u84 84)⟩,⟨⟨(R u14 Z654 14),(R Z5308 u86 86),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z2058,Z5805,Z2058,Z2058⟩,⟨(R (R Z3234 u59 59) u64 64),Z7520,(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩,(R (R Z4757 u20 20) u84 84)⟩,⟨⟨(R Z967 u84 84),Z5508,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2418,(R (R Z6775 u44 44) u108 108),Z2418,Z2418⟩,⟨Z3596,(R Z7753 u28 28),Z3596,Z3596⟩,(R (R (R Z5064 u20 20) u84 84) u86 86)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5169 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1562,(R Z5616 u96 96),Z1562,Z1562⟩,⟨(R Z2713 u100 100),Z7014,(R Z2713 u100 100),(R Z2713 u100 100)⟩,Z3878⟩,⟨⟨(R Z464 u26 26),(R (R Z5251 u86 86) u100 100),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1905,(R Z5705 u100 100),Z1905,Z1905⟩,⟨(R Z2899 u64 64),(R (R Z7211 u44 44) u108 108),(R Z2899 u64 64),(R Z2899 u64 64)⟩,(R (R Z4204 u86 86) u96 96)⟩,⟨⟨(R u7 Z716 7),(R Z5432 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z2136,Z5841,Z2136,Z2136⟩,⟨Z3352,(R (R (R Z7593 u28 28) u44 44) u108 108),Z3352,Z3352⟩,(R Z4778 u86 86)⟩,⟨⟨Z1095,(R (R Z5529 u93 93) u100 100),Z1095,Z1095⟩,⟨Z2450,(R Z6846 u28 28),Z2450,Z2450⟩,⟨Z3668,(R (R Z7792 u44 44) u108 108),Z3668,Z3668⟩,(R (R Z5095 u20 20) u84 84)⟩⟩,⟨⟨⟨Z270,(R (R Z5186 u20 20) u84 84),Z270,Z270⟩,⟨(R u65 Z1692 65),(R Z5643 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2761,Z7063,Z2761,Z2761⟩,(R (R Z3978 u20 20) u84 84)⟩,⟨⟨Z522,(R Z5269 u86 86),Z522,Z522⟩,⟨Z1963,Z5734,Z1963,Z1963⟩,⟨(R (R u57 Z2948 57) u59 59),(R Z7297 u28 28),(R (R u57 Z2948 57) u59 59),(R (R u57 Z2948 57) u59 59)⟩,(R (R Z4422 u96 96) u100 100)⟩,⟨⟨(R u14 Z770 14),(R Z5451 u100 100),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R u123 Z2232 123),Z5870,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨Z3428,Z7654,Z3428,Z3428⟩,(R Z4832 u96 96)⟩,⟨⟨(R u71 Z1171 71),(R Z5559 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2509 57),Z6876,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3739,(R (R Z7828 u44 44) u108 108),Z3739,Z3739⟩,(R (R (R Z5111 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5131 u20 20) u84 84) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z5582 u93 93),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2620,(R (R Z6928 u44 44) u108 108),Z2620,Z2620⟩,Z3806⟩,⟨⟨(R u71 Z331 71),(R Z5221 u86 86),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1771,(R Z5669 u100 100),Z1771,Z1771⟩,⟨Z2836,(R (R Z7114 u44 44) u108 108),Z2836,Z2836⟩,(R (R (R Z4140 u20 20) u84 84) u96 96)⟩,⟨⟨(R Z594 u108 108),(R Z5294 u86 86),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u71 Z2016 71),Z5777,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3123 u108 108) u122 122) u128 128),(R Z7451 u28 28),(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z3123 u108 108) u122 122) u128 128)⟩,Z4646⟩,⟨⟨Z864,Z5486,Z864,Z864⟩,⟨(R u62 Z2362 62),Z6593,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3531,(R Z7735 u28 28),Z3531,Z3531⟩,Z4884⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5150 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5600 u96 96),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2669,Z6990,Z2669,Z2669⟩,Z3860⟩,⟨⟨(R u71 Z366 71),(R (R Z5238 u86 86) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1831,(R Z5693 u100 100),Z1831,Z1831⟩,⟨Z2866,(R (R Z7163 u44 44) u108 108),Z2866,Z2866⟩,(R (R Z4177 u20 20) u84 84)⟩,⟨⟨(R u14 Z665 14),(R Z5312 u86 86),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z2071,Z5816,Z2071,Z2071⟩,⟨(R (R Z3261 u125 125) u128 128),Z7532,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩,(R (R Z4761 u20 20) u84 84)⟩,⟨⟨Z1046,(R (R Z5512 u93 93) u96 96),Z1046,Z1046⟩,⟨Z2429,Z6791,Z2429,Z2429⟩,⟨Z3614,(R Z7761 u28 28),Z3614,Z3614⟩,(R (R (R Z5068 u20 20) u84 84) u86 86)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z5173 u20 20) u84 84),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R (R Z1601 u93 93) u96 96),(R Z5625 u96 96),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨(R (R Z2717 u84 84) u100 100),(R (R Z7031 u44 44) u108 108),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z3882⟩,⟨⟨(R u90 Z480 90),(R (R Z5256 u86 86) u100 100),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨Z1919,Z5710,Z1919,Z1919⟩,⟨Z2911,(R Z7251 u28 28),Z2911,Z2911⟩,(R Z4239 u86 86)⟩,⟨⟨(R u7 Z725 7),(R Z5437 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z2161,Z5852,Z2161,Z2161⟩,⟨Z3373,Z7598,Z3373,Z3373⟩,(R Z4800 u96 96)⟩,⟨⟨(R Z1102 u30 30),(R Z5536 u93 93),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2463,(R (R Z6852 u44 44) u108 108),Z2463,Z2463⟩,⟨Z3707,(R (R Z7799 u44 44) u108 108),Z3707,Z3707⟩,(R (R Z5099 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z5190 u20 20) u84 84),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1724,(R Z5650 u96 96),Z1724,Z1724⟩,⟨(R (R (R Z2770 u113 113) u118 118) u125 125),Z7073,(R (R (R Z2770 u113 113) u118 118) u125 125),(R (R (R Z2770 u113 113) u118 118) u125 125)⟩,Z4010⟩,⟨⟨Z543,(R Z5273 u86 86),Z543,Z543⟩,⟨(R (R Z1975 u110 110) u118 118),Z5741,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u123 (R u121 Z3045 121) 123),Z7302,(R u123 (R u121 Z3045 121) 123),(R u123 (R u121 Z3045 121) 123)⟩,(R Z4456 u96 96)⟩,⟨⟨Z777,Z5456,Z777,Z777⟩,⟨Z2295,Z6043,Z2295,Z2295⟩,⟨Z3451,(R Z7689 u28 28),Z3451,Z3451⟩,(R Z4842 u100 100)⟩,⟨⟨Z1177,(R Z5563 u93 93),Z1177,Z1177⟩,⟨Z2561,Z6888,Z2561,Z2561⟩,⟨Z3758,(R (R Z7844 u44 44) u108 108),Z3758,Z3758⟩,(R (R (R (R Z5115 u20 20) u84 84) u96 96) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23281 ok23281)
