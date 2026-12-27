import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s41007 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326235) (lf 90117) (lf 90117)) (node (lf 10805813397) (lf 14630469643) (lf 10805813397) (lf 10805813397)) (node (lf 104466155454618) (lf 8043699249423435006004) (lf 104466155454618) (lf 104466155454618)) (node (lf 66526426882121) (lf 8559964864919107715080) (lf 66526426882121) (lf 66526426882121))) (node (node (lf 221195) (lf 3391821) (lf 221195) (lf 221195)) (node (lf 6644097059) (lf 1035911484024619032) (lf 6644097059) (lf 6644097059)) (node (lf 14295867589) (lf 8855473083357955145782) (lf 14295867589) (lf 14295867589)) (node (lf 123710025162959) (lf 7010456379322219577356) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 1543675923) (lf 3473789) (lf 1543675923) (lf 1543675923)) (node (lf 12550758563) (lf 7896071240443822080028) (lf 12550758563) (lf 12550758563)) (node (lf 59928551710733) (lf 13690830920) (lf 59928551710733) (lf 59928551710733)) (node (lf 1621361843598311496) (lf 6125039690877872898070) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 13745439023113) (lf 1080962875676033076) (lf 13745439023113) (lf 13745439023113)) (node (lf 3691421747) (lf 954857684640268332) (lf 3691421747) (lf 3691421747)) (node (lf 14698586323) (lf 8486511197877514797142) (lf 14698586323) (lf 14698586323)) (node (lf 1728691) (lf 8560289140584953397286) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1204359) (lf 3309863) (lf 1204359) (lf 1204359)) (node (lf 10805829783) (lf 702645109585575960) (lf 10805829783) (lf 10805829783)) (node (lf 96111964126363120197550110) (lf 117659824472116) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 136903762043093) (lf 8781397851398063046664) (lf 136903762043093) (lf 136903762043093))) (node (node (lf 7527046286980775231620) (lf 3277145) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12148121765) (lf 117657945423896) (lf 12148121765) (lf 12148121765)) (node (lf 127007486173379) (lf 8265123232001670463546) (lf 127007486173379) (lf 127007486173379)) (node (lf 1585320401457315872) (lf 8191210129628363997196) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 46732801155093) (lf 954846689523597323) (lf 46732801155093) (lf 46732801155093)) (node (lf 792728653582860428) (lf 8043744272225569259548) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6376005711) (lf 15033172040) (lf 6376005711) (lf 6376005711)) (node (lf 1654954) (lf 7305793441184017317910) (lf 1654954) (lf 1654954))) (node (node (lf 84628054144109948558278664) (lf 981884780365135883) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 3557072917) (lf 8265105209906579554348) (lf 3557072917) (lf 3557072917)) (node (lf 14295916741) (lf 136354475212896) (lf 14295916741) (lf 14295916741)) (node (lf 16577781943) (lf 7969885260326791331908) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630814725) (lf 3391797) (lf 4630814725) (lf 4630814725)) (node (lf 53330676293657) (lf 7527082313574408159256) (lf 53330676293657) (lf 53330676293657)) (node (lf 860289795624386718) (lf 7896071254737473241142) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 52232909840411) (lf 8191246156226359771144) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 1695889) (lf 3514795) (lf 1695889) (lf 1695889)) (node (lf 11745419427) (lf 7527046286976412385308) (lf 11745419427) (lf 11745419427)) (node (lf 48933166964745) (lf 8855355995265201438784) (lf 48933166964745) (lf 48933166964745)) (node (lf 1605796) (lf 7010456383720266088468) (lf 1605796) (lf 1605796))) (node (node (lf 117110136283269) (lf 918820090991050763) (lf 117110136283269) (lf 117110136283269)) (node (lf 11879702699) (lf 7084360466799689891884) (lf 11879702699) (lf 11879702699)) (node (lf 16040714439) (lf 8486484170782192386124) (lf 16040714439) (lf 16040714439)) (node (lf 132507192058031) (lf 7969714100451206758426) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 972865490711117960) (lf 12886007872) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 135802505322663) (lf 819754093060210740) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215151174) (lf 972858891627593748) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1711434936395595836) (lf 8191327260602071187536) (lf 1711434936395595836) (lf 1711434936395595836)))) (node (node (node (lf 1237127) (lf 3547567) (lf 1237127) (lf 1237127)) (node (lf 106113677861009) (lf 7084387477402337886232) (lf 106113677861009) (lf 106113677861009)) (node (lf 5033730115) (lf 9150503894947532996662) (lf 5033730115) (lf 5033730115)) (node (lf 1843405) (lf 6124985642184786214924) (lf 1843405) (lf 1843405))) (node (node (lf 5435957257) (lf 3506545) (lf 5435957257) (lf 5435957257)) (node (lf 15637815461) (lf 9150395794262824747036) (lf 15637815461) (lf 15637815461)) (node (lf 99135754527527676485861384) (lf 119859653066816) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 128108608413863) (lf 7674728321559367811092) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 87421443301523) (lf 981879282806915083) (lf 87421443301523) (lf 87421443301523)) (node (lf 11216124835161333661712) (lf 8855256905078282829868) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 132506252353743) (lf 117661971955796) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192074417) (lf 7969930278730879074340) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 8043492070650799079562) (lf 1008918473160097803) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8120606745) (lf 7896071253637961613364) (lf 8120606745) (lf 8120606745)) (node (lf 135804653068439) (lf 5534689829625983565832) (lf 135804653068439) (lf 135804653068439)) (lf 3211535)))) (node (node (node (node (lf 155659) (lf 3522845) (lf 155659) (lf 155659)) (node (lf 1302559) (lf 15436144742) (lf 1302559) (lf 1302559)) (node (lf 4362575931) (lf 9150503893848021368884) (lf 4362575931) (lf 4362575931)) (node (lf 66526963769429) (lf 8559982879317617229832) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 1269899) (lf 3211601) (lf 1269899) (lf 1269899)) (node (lf 11476983971) (lf 8265060162915189489688) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 136351656640566) (lf 1630279) (lf 1630279)) (node (lf 1008928926708973774) (lf 6272613637970259607564) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 10403094675) (lf 9060286475) (lf 10403094675) (lf 10403094675)) (node (lf 33538393350187) (lf 918820090991411228) (lf 33538393350187) (lf 33538393350187)) (node (lf 12249124497688531337228) (lf 1080980466318344264) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16712016103) (lf 7969714098252183502870) (lf 16712016103) (lf 16712016103))) (node (node (lf 48930482233367) (lf 12080021511) (lf 48930482233367) (lf 48930482233367)) (node (lf 12550840499) (lf 1116987273641525292) (lf 12550840499) (lf 12550840499)) (node (lf 14430134467) (lf 126458199326806) (lf 14430134467) (lf 14430134467)) (node (lf 958517) (lf 7969930285327948841008) (lf 958517) (lf 958517)))) (node (node (node (lf 1335435) (lf 3244331) (lf 1335435) (lf 1335435)) (node (lf 12819095707) (lf 9150287705672744402968) (lf 12819095707) (lf 12819095707)) (node (lf 106115691405495) (lf 8855446060660679245876) (lf 106115691405495) (lf 106115691405495)) (node (lf 136903762043033) (lf 7969849198544423469064) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 647185) (lf 3440987) (lf 647185) (lf 647185)) (node (lf 1482917) (lf 9150593950447406153752) (lf 1482917) (lf 1482917)) (node (lf 1035941177349128326) (lf 9150666026733141884986) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 123710025179345) (lf 8560181039900245147660) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 99516071190675) (lf 1008889885857349639) (lf 99516071190675) (lf 99516071190675)) (node (lf 96768634421388) (lf 117658213859356) (lf 96768634421388) (lf 96768634421388)) (node (lf 7449731147) (lf 16107044936) (lf 7449731147) (lf 7449731147)) (node (lf 7315497005) (lf 7674737329858134196246) (lf 7315497005) (lf 7315497005))) (node (node (lf 88520954929289) (lf 1080963973643681803) (lf 88520954929289) (lf 88520954929289)) (node (lf 12148162708) (lf 8486484153190006341676) (lf 12148162708) (lf 12148162708)) (node (lf 119311307415701) (lf 675614719150833672) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121032793) (lf 8191291225207982391364) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 13221568645) (lf 3178809) (lf 13221568645) (lf 13221568645)) (node (lf 87046201075363972919787536) (lf 8855247886883911794712) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 35738356162593) (lf 9150449851752004452406) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967070923) (lf 8560199052099731406856) (lf 14967070923) (lf 14967070923))) (node (node (lf 1302663) (lf 3309929) (lf 1302663) (lf 1302663)) (node (lf 15503581351) (lf 8855211860285916020764) (lf 15503581351) (lf 15503581351)) (node (lf 44535120437257) (lf 8043735284817523802176) (lf 44535120437257) (lf 44535120437257)) (node (lf 57731273482311) (lf 6493974571253223391252) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 7822230218758660702340) (lf 981870486713761803) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11745452199) (lf 7896017206044386557996) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192783) (lf 8855446073854818779212) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 8191327230915257237530) (lf 1974385) (lf 1974385))) (node (node (lf 50031738724379) (lf 117656804573256) (lf 50031738724379) (lf 50031738724379)) (node (lf 1107989974220161190) (lf 8264961099116549947444) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 119311441748119) (lf 972886379418288198) (lf 119311441748119) (lf 119311441748119)) (node (lf 3318163) (lf 8560289168072744091736) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40133852209157) (lf 3211591) (lf 40133852209157) (lf 40133852209157)) (node (lf 7084274890716363292816) (lf 7822284261949826400280) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 13624713411) (lf 8855392018564662329398) (lf 13624713411) (lf 13624713411)) (node (lf 1679517) (lf 7231790286609372577804) (lf 1679517) (lf 1679517))) (node (node (lf 9731940489) (lf 3375481) (lf 9731940489) (lf 9731940489)) (node (lf 127555161342116) (lf 819740898920677404) (lf 127555161342116) (lf 127555161342116)) (node (lf 12175256455500821782538) (lf 123158187999296) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 135805189808295) (lf 8191246162823429537812) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 118208171548823) (lf 819754091852234763) (lf 118208171548823) (lf 118208171548823)) (node (lf 132504104607919) (lf 837764093523214380) (lf 132504104607919) (lf 132504104607919)) (node (lf 132506252353681) (lf 8486511196778003169364) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507124957360) (lf 7969849215037097885734) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1286173) (lf 1008922873824018516) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 9150449850652492824628) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571222) (lf 7305577260705321746440) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3326223)))) (node (node (node (node (lf 548883) (lf 3293473) (lf 548883) (lf 548883)) (node (lf 6375612447) (lf 16643981319) (lf 6375612447) (lf 6375612447)) (node (lf 4362575925) (lf 8486457135990288580660) (lf 4362575925) (lf 4362575925)) (node (lf 66526426865689) (lf 7969714090555602108424) (lf 66526426865689) (lf 66526426865689))) (node (node (lf 80999653353768227677749252) (lf 3391829) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1351717) (lf 7896161310237346398232) (lf 1351717) (lf 1351717)) (node (lf 56630687883331) (lf 1080966172667084858) (lf 56630687883331) (lf 56630687883331)) (node (lf 1008928926440472734) (lf 7969714092754625363980) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 12013723795) (lf 810731504870522904) (lf 12013723795) (lf 12013723795)) (node (lf 59926403915789) (lf 1116978477548503068) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713566560397) (lf 1008923970718318664) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712016103) (lf 7969741119849947774998) (lf 16712016103) (lf 16712016103))) (node (node (lf 18143619751945) (lf 864791193073483830) (lf 18143619751945) (lf 18143619751945)) (node (lf 12282388643) (lf 8043699245025388494892) (lf 12282388643) (lf 12282388643)) (node (lf 8043744303020015894674) (lf 123159932829786) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147447) (lf 8560181067388035842110) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1597603) (lf 3457325) (lf 1597603) (lf 1597603)) (node (lf 14966841503) (lf 774702703623634968) (lf 14966841503) (lf 14966841503)) (node (lf 106115691372703) (lf 9150620987438333214772) (lf 106115691372703) (lf 106115691372703)) (node (lf 136904298930329) (lf 7305793433487435923464) (lf 136904298930329) (lf 136904298930329))) (node (node (lf 385055) (lf 3244383) (lf 385055) (lf 385055)) (node (lf 12148056197) (lf 9150666008041444212760) (lf 12148056197) (lf 12148056197)) (node (lf 44535120453701) (lf 963875879145504832) (lf 44535120453701) (lf 44535120453701)) (node (lf 15101272225) (lf 8560226075896518934540) (lf 15101272225) (lf 15101272225))) (node (node (lf 86321931657349) (lf 1035911486507892760) (lf 86321931657349) (lf 86321931657349)) (node (lf 4228259887) (lf 123155772080156) (lf 4228259887) (lf 4228259887)) (node (lf 14027448523) (lf 8855392030659290234956) (lf 14027448523) (lf 14027448523)) (node (lf 13503521126143398363182) (lf 7969930271034297679894) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 119307817394325) (lf 12214255627) (lf 119307817394325) (lf 119307817394325)) (node (lf 4228309031) (lf 8486511174787770613804) (lf 4228309031) (lf 4228309031)) (node (lf 52232775721031) (lf 666609718919331852) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712122584) (lf 7969930297422576746566) (lf 16712122584) (lf 16712122584)))) (node (node (node (lf 11074183301) (lf 3309881) (lf 11074183301) (lf 11074183301)) (node (lf 123705863954585) (lf 819738699897421848) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115691323553) (lf 963870381587365942) (lf 106115691323553) (lf 106115691323553)) (node (lf 122610245066907) (lf 8191327221019652587528) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 1695903) (lf 3260783) (lf 1695903) (lf 1695903)) (node (lf 8486322024707295297670) (lf 6862999529118679597084) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333810761) (lf 116561118134336) (lf 57730333810761) (lf 57730333810761)) (node (lf 57731273252903) (lf 7969714097152671875092) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 30238650343447) (lf 10469212171) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040452263) (lf 98967589650476) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192777) (lf 126457528238156) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856716849) (lf 8191210140623480274976) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 85232590957989897410068490) (lf 123151745351691) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362526773) (lf 100067638165556) (lf 4362526773) (lf 4362526773)) (node (lf 135804250415303) (lf 972891876976427088) (lf 135804250415303) (lf 135804250415303)) (lf 3178761))) (node (node (node (lf 9740205143286557491204) (lf 3342663) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8265006124671624741008) (lf 8486367048604578218008) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 14161633475) (lf 8486466144289054965814) (lf 14161633475) (lf 14161633475)) (node (lf 53332690034719) (lf 7969660049559096819724) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 10805715081) (lf 3473785) (lf 10805715081) (lf 10805715081)) (node (lf 1400875) (lf 8855256896282189807644) (lf 1400875) (lf 1400875)) (node (lf 14698520779) (lf 9150666030031676768320) (lf 14698520779) (lf 14698520779)) (node (lf 1108013067185733798) (lf 7969930269934786052116) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 118209782210711) (lf 98965106786356) (lf 118209782210711) (lf 118209782210711)) (node (lf 106114751766673) (lf 9150422824656682041388) (lf 106114751766673) (lf 106114751766673)) (node (lf 1080987069898670224) (lf 9150621005030519259220) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1007735) (lf 7305793449980110340134) (lf 1007735) (lf 1007735))) (node (node (lf 18143888187405) (lf 14227767307) (lf 18143888187405) (lf 18143888187405)) (node (lf 94905178124558541550665770) (lf 963869282075738164) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1777753) (lf 5903633718300100444168) (lf 1777753) (lf 1777753)) (lf 3277079)))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 1138821) (lf 1138821)) (node (lf 4228112407) (lf 6346382606463792283672) (lf 4228112407) (lf 4228112407)) (node (lf 4094074909) (lf 8043744285419708792884) (lf 4094074909) (lf 4094074909)) (node (lf 66526426767385) (lf 7231871349203642138632) (lf 66526426767385) (lf 66526426767385))) (node (node (lf 6346382602072256233604) (lf 3539285) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1315079680977813508) (lf 9150539907251877609496) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 98531217821732469624815622) (lf 8855355991966666555450) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 53332690018337) (lf 7969741114352389636108) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 7748434236364146507923) (lf 864774695634010123) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 90673421238057828838834188) (lf 8486457122796149047324) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 936861435992506508) (lf 1035947767908483144) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16712081641) (lf 7453340372176197894166) (lf 16712081641) (lf 16712081641))) (node (node (lf 2214797321) (lf 918834388602028086) (lf 2214797321) (lf 2214797321)) (node (lf 6863008549520194945170) (lf 8265096202707324796972) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12544308436063486623764) (lf 8855473106447699329120) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16712130791) (lf 8560226103384309628990) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1409359877) (lf 3260721) (lf 1409359877) (lf 1409359877)) (node (lf 35736342732825) (lf 94568200896536) (lf 35736342732825) (lf 35736342732825)) (node (lf 864796144299327662) (lf 136351522422836) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1117012018962530456) (lf 8560172030501967134728) (lf 1117012018962530456) (lf 1117012018962530456))) (node (node (lf 1187979) (lf 3375457) (lf 1187979) (lf 1187979)) (node (lf 10847144907794593103878) (lf 6715389547731715719196) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933703852103) (lf 12885491776) (lf 48933703852103) (lf 48933703852103)) (node (lf 15637979301) (lf 7305586274501646270484) (lf 15637979301) (lf 15637979301))) (node (node (lf 117108257235077) (lf 810733703893778460) (lf 117108257235077) (lf 117108257235077)) (node (lf 7449468971) (lf 131951865233436) (lf 7449468971) (lf 7449468971)) (node (lf 13893198023) (lf 8855401037858544992332) (lf 13893198023) (lf 13893198023)) (node (lf 16175194343) (lf 6272613645666841002010) (lf 16175194343) (lf 16175194343))) (node (node (lf 7969714099905612644488) (lf 105557948629003) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015642841255) (lf 9150666019036560490540) (lf 105015642841255) (lf 105015642841255)) (node (lf 47834326425623) (lf 936825696159399948) (lf 47834326425623) (lf 47834326425623)) (node (lf 1007675) (lf 8560262136579375169606) (lf 1007675) (lf 1007675)))) (node (node (node (lf 188423) (lf 3244351) (lf 188423) (lf 188423)) (node (lf 123705863938201) (lf 8264961083723387158552) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115624206496) (lf 12214403126) (lf 106115624206496) (lf 106115624206496)) (node (lf 1794261) (lf 5534689831825006821388) (lf 1794261) (lf 1794261))) (node (node (lf 1140957193) (lf 3408241) (lf 1140957193) (lf 1140957193)) (node (lf 11879637129) (lf 7822230220953321111580) (lf 11879637129) (lf 11879637129)) (node (lf 99135754527527676485877828) (lf 8855401031261475225664) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 131407277777095) (lf 7305676346494193844244) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 84023517438318590189256710) (lf 918828887084204043) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11215908654132681342992) (lf 7822239236948668891180) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 101553901350691461298487312) (lf 8043744303011894837332) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 13577312605488510992432) (lf 7969930276531855818784) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 102815008776339) (lf 1105992) (lf 102815008776339) (lf 102815008776339)) (node (lf 8120705079) (lf 102266661453876) (lf 8120705079) (lf 8120705079)) (node (lf 122609976631447) (lf 5460866824533992112136) (lf 122609976631447) (lf 122609976631447)) (lf 3293449))) (node (node (node (lf 10268844169) (lf 3162443) (lf 10268844169) (lf 10268844169)) (node (lf 2885984291) (lf 918817891968155672) (lf 2885984291) (lf 2885984291)) (node (lf 46734412161093) (lf 8486511180285328752694) (lf 46734412161093) (lf 46734412161093)) (node (lf 12913153249393756454942) (lf 5903633720499123699724) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 14027071633) (lf 3375485) (lf 14027071633) (lf 14027071633)) (node (lf 11745468587) (lf 837755297430192156) (lf 11745468587) (lf 11745468587)) (node (lf 44535388921925) (lf 1008918473160097864) (lf 44535388921925) (lf 44535388921925)) (node (lf 66527500755017) (lf 8560262109091584475156) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7896026205551489900678) (lf 954862082686615563) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16174686353) (lf 8855301941074556616748) (lf 16174686353) (lf 16174686353)) (node (lf 6107603027) (lf 136353669906516) (lf 6107603027) (lf 6107603027)) (node (lf 679987) (lf 8191246172719034187814) (lf 679987) (lf 679987))) (node (node (lf 10478020865789331144716) (lf 1117010364392734806) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 105015911276699) (lf 1116991671688036404) (lf 105015911276699) (lf 105015911276699)) (node (lf 48934106603545) (lf 7305586267904576503816) (lf 48934106603545) (lf 48934106603545)) (lf 3162395))))) (node (node (node (node (node (lf 155653) (lf 3375389) (lf 155653) (lf 155653)) (node (lf 10805813389) (lf 1117015861950873696) (lf 10805813389) (lf 10805813389)) (node (lf 104466155389082) (lf 8265060178308352278580) (lf 104466155389082) (lf 104466155389082)) (node (lf 48934106505241) (lf 8781325793804024987656) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 352267) (lf 3457357) (lf 352267) (lf 352267)) (node (lf 11208532131) (lf 1080947480969412632) (lf 11208532131) (lf 11208532131)) (node (lf 13758931077) (lf 126456051843126) (lf 13758931077) (lf 13758931077)) (node (lf 123710025162911) (lf 7305604284502109274124) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 1812127763) (lf 3506557) (lf 1812127763) (lf 1812127763)) (node (lf 6862972516324592599178) (lf 8855301932278463594524) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388872717) (lf 963886874261880904) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282196226605860044872) (lf 7231844335302459260950) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1677910037) (lf 1080962874132037643) (lf 1677910037) (lf 1677910037)) (node (lf 3959857203) (lf 1008900880974020652) (lf 3959857203) (lf 3959857203)) (node (lf 14295916739) (lf 8855446079352376918102) (lf 14295916739) (lf 14295916739)) (node (lf 16510501042) (lf 8781650069469870669862) (lf 16510501042) (lf 16510501042)))) (node (node (node (lf 1335431) (lf 3326247) (lf 1335431) (lf 1335431)) (node (lf 12819112095) (lf 7895909108658213191704) (lf 12819112095) (lf 12819112095)) (node (lf 11732417495893935570974) (lf 8265123228703135580212) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 119311441764505) (lf 7305676339897124077576) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 139275) (lf 3342681) (lf 139275) (lf 139275)) (node (lf 11611185285) (lf 8486484142194890063896) (lf 11611185285) (lf 11611185285)) (node (lf 127008023044291) (lf 119859250413626) (lf 127008023044291) (lf 127008023044291)) (node (lf 1585320401054597152) (lf 7453376395475658784780) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 46732801187861) (lf 963853892201398296) (lf 46732801187861) (lf 46732801187861)) (node (lf 96768634470564) (lf 8265105201110486532124) (lf 96768634470564) (lf 96768634470564)) (node (lf 7449747535) (lf 1117019159478976584) (lf 7449747535) (lf 7449747535)) (node (lf 15973564586) (lf 7674728322658879438870) (lf 15973564586) (lf 15973564586))) (node (node (lf 88520954929301) (lf 1008906381149601846) (lf 88520954929301) (lf 88520954929301)) (node (lf 93091568025196665124454420) (lf 8855401020266358947884) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 117112149942421) (lf 131956831289446) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577650871) (lf 8191246189211708604484) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 9463472261) (lf 3424565) (lf 9463472261) (lf 9463472261)) (node (lf 87045020344130017658339344) (lf 7822230218754297856024) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1581121) (lf 8265006136212335362102) (lf 1581121) (lf 1581121)) (node (lf 12765696389844703002698) (lf 8560181037701221892104) (lf 12765696389844703002698) (lf 12765696389844703002698))) (node (node (lf 1302667) (lf 3457383) (lf 1302667) (lf 1302667)) (node (lf 12282290339) (lf 7822194192156302082076) (lf 12282290339) (lf 12282290339)) (node (lf 57729259986953) (lf 9150503900445091135552) (lf 57729259986953) (lf 57729259986953)) (node (lf 15570862244) (lf 7305604288900155785236) (lf 15570862244) (lf 15570862244))) (node (node (lf 6641530511650192507012) (lf 954848891969896476) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702695) (lf 810742495758942252) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 8855419052257054507084) (lf 16040845519) (lf 16040845519)) (node (lf 16040911055) (lf 7010510430214329516058) (lf 16040911055) (lf 16040911055))) (node (node (lf 1269787) (lf 12885426187) (lf 1269787) (lf 1269787)) (node (lf 135802505322647) (lf 7527091336166825705524) (lf 135802505322647) (lf 135802505322647)) (node (lf 103367511432038939215151126) (lf 936839990213214246) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3187075) (lf 8560262142076933308496) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1368199) (lf 3195205) (lf 1368199) (lf 1368199)) (node (lf 123705863905425) (lf 102264782405656) (lf 123705863905425) (lf 123705863905425)) (node (lf 5033746499) (lf 112162400469046) (lf 5033746499) (lf 5033746499)) (node (lf 1843357) (lf 6272559594774731063308) (lf 1843357) (lf 1843357))) (node (node (lf 3288604689) (lf 3359091) (lf 3288604689) (lf 3288604689)) (node (lf 15637717129) (lf 98966515908636) (lf 15637717129) (lf 15637717129)) (node (lf 1663051) (lf 8486511185782886891584) (lf 1663051) (lf 1663051)) (node (lf 135805726941383) (lf 8191237155624174780436) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 100615582834835) (lf 1008900880973791243) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879702701) (lf 9150404810258172526636) (lf 11879702701) (lf 11879702701)) (node (lf 132506252353741) (lf 8486484175180238897236) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507191877809) (lf 8191291207615796346916) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 8043618172539944263818) (lf 1080976068271767559) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8120705049) (lf 8265006135112823734324) (lf 8120705049) (lf 8120705049)) (node (lf 135804116066455) (lf 5903624711100845686792) (lf 135804116066455) (lf 135804116066455)) (lf 3244303)))) (node (node (node (node (lf 286731) (lf 3178785) (lf 286731) (lf 286731)) (node (lf 2214846491) (lf 15435874315) (lf 2214846491) (lf 2214846491)) (node (lf 4094124085) (lf 112162266251316) (lf 4094124085) (lf 4094124085)) (node (lf 53332287332377) (lf 7231844327605877866504) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 1400971) (lf 3244369) (lf 1400971) (lf 1400971)) (node (lf 12013854883) (lf 8855355973274968883224) (lf 12013854883) (lf 12013854883)) (node (lf 47834058006599) (lf 864793387868880954) (lf 47834058006599) (lf 47834058006599)) (node (lf 8265145767599913156766) (lf 6493974566855176880140) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 12013707411) (lf 702645113813434392) (lf 12013707411) (lf 12013707411)) (node (lf 26941055131661) (lf 954848888547246108) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082885) (lf 1117009263874179144) (lf 114912724082885) (lf 114912724082885)) (node (lf 1908967) (lf 8560009908611962896406) (lf 1908967) (lf 1908967))) (node (node (lf 1677910025) (lf 12080701492) (lf 1677910025) (lf 1677910025)) (node (lf 12148170915) (lf 11543314476) (lf 12148170915) (lf 12148170915)) (node (lf 14430134419) (lf 9150666042126304673878) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 7674737351848366751806) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1597579) (lf 3309867) (lf 1597579) (lf 1597579)) (node (lf 14966579355) (lf 85772107743256) (lf 14966579355) (lf 14966579355)) (node (lf 106115691405487) (lf 9150593965840568942644) (lf 106115691405487) (lf 106115691405487)) (node (lf 136904298930389) (lf 8191210127429340741640) (lf 136904298930389) (lf 136904298930389))) (node (node (lf 253963) (lf 3490139) (lf 253963) (lf 253963)) (node (lf 1351813) (lf 123155503644696) (lf 1351813) (lf 1351813)) (node (lf 1035945575395639430) (lf 131953878499386) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 123710025179297) (lf 8560199054298754662412) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 117108257235091) (lf 1008889888475185176) (lf 117108257235091) (lf 117108257235091)) (node (lf 1433647) (lf 8486484144393913319452) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 16643981384) (lf 6375989319) (lf 6375989319)) (node (lf 1957999) (lf 7969885235038023893014) (lf 1957999) (lf 1957999))) (node (node (lf 119307817394327) (lf 1116992772206690358) (lf 119307817394327) (lf 119307817394327)) (node (lf 99517749035156) (lf 8855419034664868462636) (lf 99517749035156) (lf 99517749035156)) (node (lf 14295802005) (lf 720650715424620552) (lf 14295802005) (lf 14295802005)) (node (lf 13872496543863466164312) (lf 8560226106682844512324) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 10000375941) (lf 3211577) (lf 10000375941) (lf 10000375941)) (node (lf 88521357631641) (lf 9150395792063801491480) (lf 88521357631641) (lf 88521357631641)) (node (lf 4362575921) (lf 105565330604086) (lf 4362575921) (lf 4362575921)) (node (lf 14967070875) (lf 7969930263337716285448) (lf 14967070875) (lf 14967070875))) (node (node (lf 1433735) (lf 3342697) (lf 1433735) (lf 1433735)) (node (lf 15503646887) (lf 9150359765465805717532) (lf 15503646887) (lf 15503646887)) (node (lf 57730333745221) (lf 8265096213702441074752) (lf 57730333745221) (lf 57730333745221)) (node (lf 61029942616135) (lf 7010483405318030360596) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7822230220957683957892) (lf 1008892084880637963) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226795) (lf 8264952087519248678956) (lf 12819226795) (lf 12819226795)) (node (lf 53331750395977) (lf 9150593979034708475980) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946257) (lf 7969786161343779700768) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 50031738740763) (lf 119855827861576) (lf 50031738740763) (lf 50031738740763)) (node (lf 1107989974220161174) (lf 8486322028001467220020) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 122610110881991) (lf 1044943973456347206) (lf 122610110881991) (lf 122610110881991)) (node (lf 3350935) (lf 8781695136252470034526) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9739988966106397196292) (lf 3227975) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8264866511433774596240) (lf 7896071238244798824472) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 14161584323) (lf 9150539923744552026166) (lf 14161584323) (lf 14161584323)) (node (lf 1008926177527169180) (lf 7305577262904345001996) (lf 1008926177527169180) (lf 1008926177527169180))) (node (node (lf 10805715085) (lf 3408249) (lf 10805715085) (lf 10805715085)) (node (lf 127554490237064) (lf 7822239228152575868956) (lf 127554490237064) (lf 127554490237064)) (node (lf 12175256455500754599946) (lf 8855473088855513284672) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1108016365787996358) (lf 8560181044298291658772) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 118209782161559) (lf 819754097556504628) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953460909) (lf 7527109346167288709164) (lf 12953460909) (lf 12953460909)) (node (lf 1080987069898670284) (lf 9150593983432754987092) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507124760752) (lf 8191210143922015158310) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 18143888236565) (lf 1080980467862077524) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638710399003) (lf 105565196386356) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076770979996205891734) (lf 7674512142180183867400) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162391)))) (node (node (node (node (lf 548899) (lf 3326241) (lf 548899) (lf 548899)) (node (lf 2080595991) (lf 16644104312) (lf 2080595991) (lf 2080595991)) (node (lf 4362575917) (lf 8855392017465150701620) (lf 4362575917) (lf 4362575917)) (node (lf 66526963769417) (lf 8560009900915381501960) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 95118293082253) (lf 3424597) (lf 95118293082253) (lf 95118293082253)) (node (lf 29140078338083) (lf 8265096191712208519192) (lf 29140078338083) (lf 29140078338083)) (node (lf 56630687948871) (lf 12482838586) (lf 56630687948871) (lf 56630687948871)) (node (lf 1004422578034032798) (lf 8191075021639542636556) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 14161207443) (lf 819738704125280280) (lf 14161207443) (lf 14161207443)) (node (lf 90671650296583557193433100) (lf 10469572636) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027432133) (lf 1035945568885194824) (lf 14027432133) (lf 14027432133)) (node (lf 16712081641) (lf 8191102048734865047574) (lf 16712081641) (lf 16712081641))) (node (node (lf 2214797333) (lf 864791188308672523) (lf 2214797333) (lf 2214797333)) (node (lf 12282388627) (lf 8265060173910305767468) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 126458467762266) (lf 1744981) (lf 1744981)) (node (lf 7986798679) (lf 8781541996272953114686) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 7158066364012550996100) (lf 3178801) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8191210140627843104918) (lf 7822194189957278826520) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015911309487) (lf 126455917625396) (lf 105015911309487) (lf 105015911309487)) (node (lf 1117015867454570708) (lf 7674728314962298044424) (lf 1117015867454570708) (lf 1117015867454570708))) (node (node (lf 647199) (lf 3277151) (lf 647199) (lf 647199)) (node (lf 1368103) (lf 131951596797976) (lf 1368103) (lf 1368103)) (node (lf 48933166964805) (lf 1008911876090298432) (lf 48933166964805) (lf 48933166964805)) (node (lf 15101206689) (lf 8560262104693537964044) (lf 15101206689) (lf 15101206689))) (node (node (lf 99516339658901) (lf 1080947482513244184) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449485359) (lf 9150620974244193681436) (lf 7449485359) (lf 7449485359)) (node (lf 14027448519) (lf 9150539935839179931724) (lf 14027448519) (lf 14027448519)) (node (lf 1648379043718479918) (lf 8191291199919214952470) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 119307280490633) (lf 864793392365174842) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228309015) (lf 8855446056262632734764) (lf 4228309015) (lf 4228309015)) (node (lf 52232775720983) (lf 675616918174089228) (lf 52232775720983) (lf 52232775720983)) (node (lf 136905708339416) (lf 8191291226307494019142) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 13221666949) (lf 3359035) (lf 13221666949) (lf 13221666949)) (node (lf 123708011454623) (lf 7527091320773662916632) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115624206496) (lf 1008906378532159542) (lf 106115624206496) (lf 106115624206496)) (node (lf 122610245001371) (lf 8560262102494514708488) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 1695919) (lf 3285391) (lf 1695919) (lf 1695919)) (node (lf 11879637157) (lf 7084360458003596869660) (lf 11879637157) (lf 11879637157)) (node (lf 48933703852041) (lf 8043744292016778559552) (lf 48933703852041) (lf 48933703852041)) (node (lf 61029808365639) (lf 7305649324896429572116) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 47830836387863) (lf 810742494416699403) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040583343) (lf 6863008545114027376684) (lf 16040583343) (lf 16040583343)) (node (lf 62127843385361) (lf 9150666036628746534988) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129722695761) (lf 7674737335355692335136) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 102815008792731) (lf 126452897726536) (lf 102815008792731) (lf 102815008792731)) (node (lf 3691421721) (lf 7084387492795500675124) (lf 3691421721) (lf 3691421721)) (node (lf 119311441649815) (lf 999913474740699216) (lf 119311441649815) (lf 119311441649815)) (lf 3211529))) (node (node (node (lf 9740205143287027277830) (lf 3408201) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8265006124671490523280) (lf 8855301930079440338968) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 945866985711370435) (lf 9150548930943806783542) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 53332690001999) (lf 8191020978444014092300) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 11879456905) (lf 3506553) (lf 11879456905) (lf 11879456905)) (node (lf 90067113590792198824411146) (lf 9150404801462079504412) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698504387) (lf 131954281152576) (lf 14698504387) (lf 14698504387)) (node (lf 1908841) (lf 8191291198819703324692) (lf 1908841) (lf 1908841))) (node (node (lf 6715326495144419672198) (lf 98960878764043) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132504104607917) (lf 102266124582956) (lf 132504104607917) (lf 132504104607917)) (node (lf 1080987069898653840) (lf 126458065109076) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 974931) (lf 7674728331454972461094) (lf 974931) (lf 974931))) (node (node (lf 33537319477269) (lf 1008923973335646294) (lf 33537319477269) (lf 33537319477269)) (node (lf 94905178124558541550665754) (lf 1008905279020531764) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332287348821) (lf 6124994647185017716744) (lf 53332287348821) (lf 53332287348821)) (lf 3293463)))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 1204357) (lf 1204357)) (node (lf 6375596055) (lf 6641530511643681980440) (lf 6375596055) (lf 6375596055)) (node (lf 4094009373) (lf 8265105214304626065460) (lf 4094009373) (lf 4094009373)) (node (lf 103971162662587912732344344) (lf 7305658325498614562824) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 7526974222789667537028) (lf 3359063) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11611185315) (lf 116558433779736) (lf 11611185315) (lf 11611185315)) (node (lf 98531217821735768226848774) (lf 8265096210403906191418) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 53332689952801) (lf 7305676342096147333132) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1220629) (lf 83571943997464) (lf 1220629) (lf 1220629)) (node (lf 90673421238059478307602444) (lf 8855392004271011168284) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1695823) (lf 1080983764853276744) (lf 1695823) (lf 1695823)) (node (lf 16040681643) (lf 7969849206241004863510) (lf 16040681643) (lf 16040681643))) (node (node (lf 48930482233353) (lf 954863185621057590) (lf 48930482233353) (lf 48930482233353)) (node (lf 1482805) (lf 8855392013067104190508) (lf 1482805) (lf 1482805)) (node (lf 12544308434414017740820) (lf 126458870415456) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16712130775) (lf 8560289153779092930622) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 2483101701) (lf 3309873) (lf 2483101701) (lf 2483101701)) (node (lf 53328528777241) (lf 6715425574329711493144) (lf 53328528777241) (lf 53328528777241)) (node (lf 864796144299327646) (lf 9150422830154240180278) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1117015867454570648) (lf 7453376393276635529224) (lf 1117015867454570648) (lf 1117015867454570648))) (node (node (lf 1187975) (lf 3408225) (lf 1187975) (lf 1187975)) (node (lf 10847144912192639614982) (lf 6862963500321660567580) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874311) (lf 7822338327135587500096) (lf 57729796874311) (lf 57729796874311)) (node (lf 1900740) (lf 7674521155976508391444) (lf 1900740) (lf 1900740))) (node (node (lf 117110136316053) (lf 810733698323546123) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243495) (lf 136349911810076) (lf 4228243495) (lf 4228243495)) (node (lf 14966972619) (lf 9150548943038434689100) (lf 14966972619) (lf 14966972619)) (node (lf 16175194319) (lf 6493974574551758274586) (lf 16175194319) (lf 16175194319))) (node (node (lf 972865490711134356) (lf 1008911876090232839) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 105015642841239) (lf 131952938975276) (lf 105015642841239) (lf 105015642841239)) (node (lf 65427317907527) (lf 936825696562053132) (lf 65427317907527) (lf 65427317907527)) (node (lf 1007725) (lf 8560289158177139441734) (lf 1007725) (lf 1007725)))) (node (node (node (lf 319495) (lf 3277119) (lf 319495) (lf 319495)) (node (lf 106113677893777) (lf 8855256894083166552088) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953452704) (lf 7896125297933001785398) (lf 12953452704) (lf 12953452704)) (node (lf 1794253) (lf 5682263784414951669772) (lf 1794253) (lf 1794253))) (node (node (lf 3288473613) (lf 3441009) (lf 3288473613) (lf 3288473613)) (node (lf 15637815463) (lf 8264952078723155656732) (lf 15637815463) (lf 15637815463)) (node (lf 99135164195684672269221896) (lf 9150548936441364922432) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 131407277777063) (lf 7305703368091958116372) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 84023517546404981246148614) (lf 954857688062918700) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11216124835161333678124) (lf 7896026213243641315372) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 101553901350691461298454544) (lf 8265105231896812109908) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13577312605488510795824) (lf 8191291205416773091360) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 120409073901723) (lf 589835) (lf 120409073901723) (lf 120409073901723)) (node (lf 8120623129) (lf 864790089333997620) (lf 8120623129) (lf 8120623129)) (node (lf 118211661586583) (lf 6272523563778688778248) (lf 118211661586583) (lf 118211661586583)) (lf 3326217))) (node (node (node (lf 684626317392527492) (lf 3195211) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3422855203) (lf 954846689523990552) (lf 3422855203) (lf 3422855203)) (node (lf 11953832472922519257092) (lf 8855446061760190873654) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 12913153249393488019486) (lf 7305586270103599759372) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 14027202705) (lf 3391869) (lf 14027202705) (lf 14027202705)) (node (lf 11611234467) (lf 7822257242551085383708) (lf 11611234467) (lf 11611234467)) (node (lf 59928820162635) (lf 1035940071326974024) (lf 59928820162635) (lf 59928820162635)) (node (lf 66528037642313) (lf 8781695095570539806740) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7896026205551422750854) (lf 963869285364187188) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132504104607889) (lf 9150449846254446313516) (lf 132504104607889) (lf 132504104607889)) (node (lf 5704933395) (lf 8855419057754612645974) (lf 5704933395) (lf 5704933395)) (node (lf 111830139851395718072385586) (lf 8560181054193896308774) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10478020867438799912972) (lf 14362402902) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 105015911211163) (lf 12080185396) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287348809) (lf 7674521149379438624776) (lf 53332287348809) (lf 53332287348809)) (lf 3195163))))) (node (node (node (node (node (lf 286725) (lf 3391773) (lf 286725) (lf 286725)) (node (lf 10537312397) (lf 15033491552) (lf 10537312397) (lf 10537312397)) (node (lf 102816283967642) (lf 8486421107193269551156) (lf 102816283967642) (lf 102816283967642)) (node (lf 66526426882073) (lf 7305604282303086018568) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 614411) (lf 3490125) (lf 614411) (lf 614411)) (node (lf 11476967587) (lf 1116976278525247512) (lf 11476967587) (lf 11476967587)) (node (lf 14295801989) (lf 9150666024534118629430) (lf 14295801989) (lf 14295801989)) (node (lf 122610245099727) (lf 7453178237092054122508) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 3422740499) (lf 3539325) (lf 3422740499) (lf 3422740499)) (node (lf 1417261) (lf 9150449837458353291292) (lf 1417261) (lf 1417261)) (node (lf 12249124497688531386436) (lf 1008922871206674504) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1621361844068098120) (lf 7305631311597431685142) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 18143619768329) (lf 1116991672695062580) (lf 18143619768329) (lf 18143619768329)) (node (lf 3959873587) (lf 1035922479140896812) (lf 3959873587) (lf 3959873587)) (node (lf 14295916691) (lf 9150593984532266614870) (lf 14295916691) (lf 14295916691)) (node (lf 991349) (lf 7969849220534656024624) (lf 991349) (lf 991349)))) (node (node (node (lf 1597575) (lf 3162411) (lf 1597575) (lf 1597575)) (node (lf 14966595743) (lf 8486204919017992585240) (lf 14966595743) (lf 14966595743)) (node (lf 11732417495893667069982) (lf 8855419039062914973748) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 136904298930391) (lf 7305766411889671651336) (lf 136904298930391) (lf 136904298930391))) (node (node (lf 253969) (lf 3359067) (lf 253969) (lf 253969)) (node (lf 1417381) (lf 119856968712216) (lf 1417381) (lf 1417381)) (node (lf 127008023109831) (lf 123157785346106) (lf 127008023109831) (lf 127008023109831)) (node (lf 15101321433) (lf 7674737324360576057356) (lf 15101321433) (lf 15101321433))) (node (node (lf 46732801122309) (lf 963853888912556043) (lf 46732801122309) (lf 46732801122309)) (node (lf 96768634470540) (lf 8855401011470265925660) (lf 96768634470540) (lf 96768634470540)) (node (lf 5302214727) (lf 15435874376) (lf 5302214727) (lf 5302214727)) (node (lf 7584194637) (lf 7969876227838769135638) (lf 7584194637) (lf 7584194637))) (node (node (lf 84122774184073) (lf 1035927978913873974) (lf 84122774184073) (lf 84122774184073)) (node (lf 99517816152213) (lf 9150548925446248644652) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564368581) (lf 136354877866086) (lf 14564368581) (lf 14564368581)) (node (lf 1117028512710705334) (lf 8560181070686570725444) (lf 1117028512710705334) (lf 1117028512710705334)))) (node (node (node (lf 10000343173) (lf 3506485) (lf 10000343173) (lf 10000343173)) (node (lf 87046200935750735069642768) (lf 8264952076524132401176) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4362592305) (lf 8486367065097252634678) (lf 4362592305) (lf 4362592305)) (node (lf 12765696389844703002650) (lf 8781541966586139164680) (lf 12765696389844703002650) (lf 12765696389844703002650))) (node (node (lf 1433739) (lf 3178857) (lf 1433739) (lf 1433739)) (node (lf 15503515811) (lf 7895981168451274506268) (lf 15503515811) (lf 15503515811)) (node (lf 48933703852101) (lf 112163071557696) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892455) (lf 7969687075554907602964) (lf 1892455) (lf 1892455))) (node (node (lf 7822122132367603810436) (lf 963856091224653852) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819243183) (lf 7527082324569524437036) (lf 12819243183) (lf 12819243183)) (node (lf 1712209) (lf 9150566957436944203852) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 8191246166121964421146) (lf 16040911023) (lf 16040911023))) (node (node (lf 32437673631771) (lf 112155286896647) (lf 32437673631771) (lf 32437673631771)) (node (lf 135801968320663) (lf 7822239241346715402292) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511405016791359471638) (lf 936853184352747582) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3195139) (lf 8560289163674697580624) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1630343) (lf 3227973) (lf 1630343) (lf 1630343)) (node (lf 123708011454617) (lf 864774696171208728) (lf 123708011454617) (lf 123708011454617)) (node (lf 5570617411) (lf 7896161326730020814902) (lf 5570617411) (lf 5570617411)) (node (lf 1745101) (lf 6493920523659648335884) (lf 1745101) (lf 1745101))) (node (node (lf 5436088337) (lf 3424627) (lf 5436088337) (lf 5436088337)) (node (lf 15637815433) (lf 6863008536317934354460) (lf 15637815433) (lf 15637815433)) (node (lf 99739700883462732043010058) (lf 8855446067257749012544) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805726941351) (lf 7674737328758622568468) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 118207768879251) (lf 11543830572) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953460911) (lf 100067101294636) (lf 12953460911) (lf 12953460911)) (node (lf 123709085556881) (lf 9150566961834990714964) (lf 123709085556881) (lf 123709085556881)) (node (lf 132506789224625) (lf 7305766428382346068006) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 8043618171440365453450) (lf 963886877550231636) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1405158271735988248) (lf 8486367063997741006900) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 9076798002144061571270) (lf 6272559592575707807752) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3260687)))) (node (node (node (node (lf 548875) (lf 3244321) (lf 548875) (lf 548875)) (node (lf 2214846487) (lf 1117024658043895920) (lf 2214846487) (lf 2214846487)) (node (lf 4094124077) (lf 7896161325630509187124) (lf 4094124077) (lf 4094124077)) (node (lf 66526426865737) (lf 7305631303900850290696) (lf 66526426865737) (lf 66526426865737))) (node (node (lf 1663115) (lf 3342673) (lf 1663115) (lf 1663115)) (node (lf 12013887651) (lf 9150503878454858579992) (lf 12013887651) (lf 12013887651)) (node (lf 56630151028807) (lf 9150449853951027707962) (lf 56630151028807) (lf 56630151028807)) (node (lf 1008928926708973726) (lf 7010483400919983849484) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 14161191059) (lf 702645106632753163) (lf 14161191059) (lf 14161191059)) (node (lf 59926672416811) (lf 1008892084880998428) (lf 59926672416811) (lf 59926672416811)) (node (lf 14027432139) (lf 14227767368) (lf 14027432139) (lf 14027432139)) (node (lf 136905372803303) (lf 7305658333195195957270) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 48929945346057) (lf 12080021515) (lf 48929945346057) (lf 48929945346057)) (node (lf 12148170899) (lf 7822338316140471222316) (lf 12148170899) (lf 12148170899)) (node (lf 14698569923) (lf 131955757547606) (lf 14698569923) (lf 14698569923)) (node (lf 8121147495) (lf 7969885257028256448574) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1335443) (lf 3391789) (lf 1335443) (lf 1335443)) (node (lf 12819095703) (lf 6641602569237720039448) (lf 12819095703) (lf 12819095703)) (node (lf 106115691405471) (lf 123157382692916) (lf 106115691405471) (lf 106115691405471)) (node (lf 123709622493337) (lf 8560145008904202862600) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 385035) (lf 3539291) (lf 385035) (lf 385035)) (node (lf 12148121765) (lf 9150620972045170425880) (lf 12148121765) (lf 12148121765)) (node (lf 1035945575865442438) (lf 136351925076026) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 123710025113761) (lf 7969930265536739541004) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 99516339626131) (lf 1008889885857349643) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719403) (lf 119857237147676) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 7896161338824648720460) (lf 7449731143) (lf 7449731143)) (node (lf 62129856897103) (lf 8191246163922941165590) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 119307280507017) (lf 1116992772475125814) (lf 119307280507017) (lf 119307280507017)) (node (lf 12148048020) (lf 9150566939844758159404) (lf 12148048020) (lf 12148048020)) (node (lf 972894631594852500) (lf 972852294557827080) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 136905775456473) (lf 8560262135479863541828) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 11074117765) (lf 3227961) (lf 11074117765) (lf 11074117765)) (node (lf 106113677910173) (lf 98966247473176) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362575905) (lf 918834384642572342) (lf 4362575905) (lf 4362575905)) (node (lf 14698504347) (lf 8191291192222633558024) (lf 14698504347) (lf 14698504347))) (node (node (lf 1695879) (lf 3162479) (lf 1695879) (lf 1695879)) (node (lf 127005875298467) (lf 94568469331996) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166948361) (lf 8855392024062220468288) (lf 48933166948361) (lf 48933166948361)) (node (lf 61029942616103) (lf 7305631310497920057364) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 7822230220957885309060) (lf 1116978478555529244) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040452267) (lf 8855247897879028072492) (lf 16040452267) (lf 16040452267)) (node (lf 62127843418185) (lf 123158993305676) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913489) (lf 8191147090228696973344) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 85231410240267290920763402) (lf 123151745351687) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1107986125593821334) (lf 8855256909476329340980) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 135804653084887) (lf 936859781422514250) (lf 135804653084887) (lf 135804653084887)) (lf 3482023))) (node (node (node (lf 79791760533807327459983364) (lf 3260743) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8265006124671624773784) (lf 8043645190834743672856) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 13624729795) (lf 116560447045686) (lf 13624729795) (lf 13624729795)) (node (lf 1826911) (lf 7453151215494289850380) (lf 1826911) (lf 1826911))) (node (node (lf 11879456909) (lf 3424633) (lf 11879456909) (lf 11879456909)) (node (lf 127555161342088) (lf 7896026204447548293148) (lf 127555161342088) (lf 127555161342088)) (node (lf 13893214411) (lf 9150620994035402981440) (lf 13893214411) (lf 13893214411)) (node (lf 1108016365787996326) (lf 7674755343157132083220) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 100615985488019) (lf 837768490630152203) (lf 100615985488019) (lf 100615985488019)) (node (lf 11879686289) (lf 7822257251347178405932) (lf 11879686289) (lf 11879686289)) (node (lf 1008921229322190992) (lf 123159530176596) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1085498367650955440) (lf 8560145025396877279270) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 18143888236557) (lf 1117009264881107028) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576115739) (lf 918833285130944564) (lf 34638576115739) (lf 34638576115739)) (node (lf 9076798002144061472918) (lf 7969660047360073564168) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3211543)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228112411) (lf 16643981323) (lf 4228112411) (lf 4228112411)) (node (lf 4362575901) (lf 9150539922645040398388) (lf 4362575901) (lf 4362575901)) (node (lf 53332287234073) (lf 7969732104954111623176) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 95118293049477) (lf 3473749) (lf 95118293049477) (lf 95118293049477)) (node (lf 29140078338053) (lf 8486457120597125791768) (lf 29140078338053) (lf 29140078338053)) (node (lf 98530627489893313900199942) (lf 7822338323837052616762) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1843297) (lf 7674584201973245181964) (lf 1843297) (lf 1843297))) (node (node (lf 12013756563) (lf 864774695634010119) (lf 12013756563) (lf 12013756563)) (node (lf 90673421238059478307651620) (lf 8265060165114212745244) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724033677) (lf 1117010363385823304) (lf 114912724033677) (lf 114912724033677)) (node (lf 1974505) (lf 8560036930209727168534) (lf 1974505) (lf 1974505))) (node (node (lf 1677893641) (lf 100064618414134) (lf 1677893641) (lf 1677893641)) (node (lf 12550824099) (lf 9150503889449974857772) (lf 12550824099) (lf 12550824099)) (node (lf 46734814781461) (lf 131956025983066) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798647) (lf 7969930293024530235454) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1089541) (lf 3211569) (lf 1089541) (lf 1089541)) (node (lf 1318945) (lf 8264916047727113371672) (lf 1318945) (lf 1318945)) (node (lf 105015911309471) (lf 9150666023434607001652) (lf 105015911309471) (lf 105015911309471)) (node (lf 1008925627905638552) (lf 7969876220142187741192) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 647215) (lf 3318163) (lf 647215) (lf 647215)) (node (lf 56628540203047) (lf 136349643374616) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259987013) (lf 1035933474257174592) (lf 57729259987013) (lf 57729259987013)) (node (lf 123709622460577) (lf 5903633724897170210836) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 117108525703317) (lf 1116976279532273688) (lf 117108525703317) (lf 117108525703317)) (node (lf 3154468903) (lf 126454307012636) (lf 3154468903) (lf 3154468903)) (node (lf 14966989007) (lf 116561923440716) (lf 14966989007) (lf 14966989007)) (node (lf 13503521126143398363182) (lf 8560226081394077073430) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 119307817394313) (lf 954865384644313146) (lf 119307817394313) (lf 119307817394313)) (node (lf 3691307031) (lf 9150593961442522431532) (lf 3691307031) (lf 3691307031)) (node (lf 48934106488855) (lf 747674512212148236) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712007896) (lf 8560226107782356140102) (lf 16712007896) (lf 16712007896)))) (node (node (node (lf 13221798021) (lf 3391803) (lf 13221798021) (lf 13221798021)) (node (lf 88521223381137) (lf 7822239225953552613400) (lf 88521223381137) (lf 88521223381137)) (node (lf 12953567408) (lf 1080963973643829302) (lf 12953567408) (lf 12953567408)) (node (lf 999919527894007962) (lf 8560289124092278980616) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 7600842271574581133446) (lf 3309935) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11208532105) (lf 810733699665920028) (lf 11208532105) (lf 11208532105)) (node (lf 57729796874249) (lf 8265105220901695832128) (lf 57729796874249) (lf 57729796874249)) (node (lf 61029808136231) (lf 7305658332095684329492) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 47832447000599) (lf 819749699241558060) (lf 47832447000599) (lf 47832447000599)) (node (lf 1450033) (lf 819749695013699628) (lf 1450033) (lf 1450033)) (node (lf 101553310987325458780586000) (lf 131955086458956) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129454063665) (lf 8191246169420499304480) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 102814874558611) (lf 136348502523976) (lf 102814874558611) (lf 102814874558611)) (node (lf 8120623157) (lf 837768491569725492) (lf 8120623157) (lf 8120623157)) (node (lf 135804250415255) (lf 1071971068778758224) (lf 135804250415255) (lf 135804250415255)) (lf 3227913))) (node (node (node (lf 9731907717) (lf 3457353) (lf 9731907717) (lf 9731907717)) (node (lf 1335331) (lf 9150449835259330035736) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 117659958689846) (lf 1613893) (lf 1613893)) (node (lf 53332690001951) (lf 8559955859918876213260) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 14026940553) (lf 3187075) (lf 14026940553) (lf 14026940553)) (node (lf 10994466657705893576714) (lf 100066027552796) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8043708269824413548682) (lf 136352327729216) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66528037642343) (lf 8560226080294565445652) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7895918115861830975622) (lf 918833285130780683) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953460881) (lf 864785691287486508) (lf 12953460881) (lf 12953460881)) (node (lf 1728595) (lf 9150666041026793046100) (lf 1728595) (lf 1728595)) (node (lf 1007699) (lf 7674737338654227218470) (lf 1007699) (lf 1007699))) (node (node (lf 33537050976269) (lf 1008923970718318603) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178115550791936065562) (lf 1035926877187407924) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 48934106603593) (lf 7010438362724686807048) (lf 48934106603593) (lf 48934106603593)) (lf 3326231)))) (node (node (node (node (lf 1335429) (lf 3227943) (lf 1335429) (lf 1335429)) (node (lf 6375858207) (lf 6715317487938654404632) (lf 6375858207) (lf 6375858207)) (node (lf 1564735) (lf 8486466143189543338036) (lf 1564735) (lf 1564735)) (node (lf 103972048137830297584074776) (lf 7674593206973476683784) (lf 103972048137830297584074776) (lf 103972048137830297584074776))) (node (node (lf 7527046280383705464964) (lf 3408215) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1351843) (lf 8265105198911463276568) (lf 1351843) (lf 1351843)) (node (lf 98531217821735768159698950) (lf 116560715481146) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 53332287299617) (lf 7674611223571009454092) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 29139004497941) (lf 918817891967762443) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318390292645) (lf 9150539909450900865052) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465227) (lf 14630469704) (lf 5436465227) (lf 5436465227)) (node (lf 1949898) (lf 8191210135125922136086) (lf 1949898) (lf 1949898))) (node (node (lf 5972959257) (lf 954863182198259723) (lf 5972959257) (lf 5972959257)) (node (lf 3557187605) (lf 9150539918246993887276) (lf 3557187605) (lf 3557187605)) (node (lf 12544308436063486509076) (lf 9150666047623862812768) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16712130743) (lf 8781695118660283990078) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 4630585349) (lf 3326257) (lf 4630585349) (lf 4630585349)) (node (lf 53328528777233) (lf 7084360455804573614104) (lf 53328528777233) (lf 53328528777233)) (node (lf 864796144299262110) (lf 864791188845625398) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1117015867454554264) (lf 7674737322161552801800) (lf 1117015867454554264) (lf 1117015867454554264))) (node (node (lf 1302673) (lf 3440993) (lf 1302673) (lf 1302673)) (node (lf 10847144912193109417990) (lf 7084324429206577840156) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535120453641) (lf 7896125303430559924288) (lf 44535120453641) (lf 44535120453641)) (node (lf 1900708) (lf 7969669061156398088212) (lf 1900708) (lf 1900708))) (node (node (lf 99516339626117) (lf 819740903148535836) (lf 99516339626117) (lf 99516339626117)) (node (lf 7449468967) (lf 6715425585324827770924) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 117661435084876) (lf 16040714443) (lf 16040714443)) (node (lf 16175194287) (lf 7010483408616565243930) (lf 16175194287) (lf 16175194287))) (node (node (lf 972861642219094152) (lf 1008911876090232843) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 100617327796375) (lf 136350985551916) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232641372183) (lf 972854493581082636) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007677) (lf 8781650087062056714310) (lf 1007677) (lf 1007677)))) (node (node (node (lf 581639) (lf 3309887) (lf 581639) (lf 581639)) (node (lf 123705863938193) (lf 9150404799263056248856) (lf 123705863938193) (lf 123705863938193)) (node (lf 1597507) (lf 8486421108292781178934) (lf 1597507) (lf 1597507)) (node (lf 1794205) (lf 5903624713299868942348) (lf 1794205) (lf 1794205))) (node (node (lf 2214731785) (lf 3457393) (lf 2214731785) (lf 2214731785)) (node (lf 15637733513) (lf 8486313007608072929308) (lf 15637733513) (lf 15637733513)) (node (lf 99135754527523827993837576) (lf 117660629778496) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 135805324288199) (lf 7969786154746709934100) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 84023517546408279848181766) (lf 954857684640038923) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11216124826914795126800) (lf 8264961094718503436332) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123709085573325) (lf 8855401042256591503444) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577312604388730732592) (lf 8560226086891635212320) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 120409073868947) (lf 1138760) (lf 120409073868947) (lf 120409073868947)) (node (lf 4362510361) (lf 7527136372163099492404) (lf 4362510361) (lf 4362510361)) (node (lf 135804653068487) (lf 7305541231908302716936) (lf 135804653068487) (lf 135804653068487)) (lf 3195149))) (node (node (node (lf 1138699) (lf 3244363) (lf 1138699) (lf 1138699)) (node (lf 2886000675) (lf 963853888912949272) (lf 2886000675) (lf 2886000675)) (node (lf 13758931139) (lf 9150593966940080570422) (lf 13758931139) (lf 13758931139)) (node (lf 12913148743045081579550) (lf 7969669056758351577100) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 7674638256168252833928) (lf 3416479) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12550774955) (lf 102265050841116) (lf 12550774955) (lf 12550774955)) (node (lf 44535388921869) (lf 1080976068271767624) (lf 44535388921869) (lf 44535388921869)) (node (lf 1621361844068098150) (lf 7010456384819777716246) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 1253401) (lf 963869282075574283) (lf 1253401) (lf 1253401)) (node (lf 8855301943827497320592) (lf 105564659515436) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6107619411) (lf 9150566962934502342742) (lf 6107619411) (lf 6107619411)) (node (lf 2023635) (lf 8191291208715307974694) (lf 2023635) (lf 2023635))) (node (node (lf 10805813403) (lf 14362001419) (lf 10805813403) (lf 10805813403)) (node (lf 102816351084699) (lf 7822338320538517733428) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526963769431) (lf 7969669054559328321544) (lf 66526963769431) (lf 66526963769431)) (lf 3244315))))) (node (node (node (node (node (lf 548869) (lf 3440925) (lf 548869) (lf 548869)) (node (lf 720662262378037388) (lf 15033171979) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 855786745484361882) (lf 8855355988668131672116) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332287332425) (lf 7674539163777948139528) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 1155211) (lf 3178833) (lf 1155211) (lf 1155211)) (node (lf 12013838499) (lf 10201137176) (lf 12013838499) (lf 12013838499)) (node (lf 954875284410613892) (lf 131953610063926) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 122610245099679) (lf 7969687071156861091852) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 10134659219) (lf 3383707) (lf 10134659219) (lf 10134659219)) (node (lf 26941055131685) (lf 105563585773596) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249124497688531386380) (lf 1035944469373550664) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16175145191) (lf 7674566193072293806102) (lf 16175145191) (lf 16175145191))) (node (node (lf 2214797335) (lf 1116991672963498036) (lf 2214797335) (lf 2214797335)) (node (lf 12282405043) (lf 1080958476085690412) (lf 12282405043) (lf 12282405043)) (node (lf 14698602707) (lf 123159664394326) (lf 14698602707) (lf 14698602707)) (node (lf 958549) (lf 8191210149419573297200) (lf 958549) (lf 958549)))) (node (node (node (lf 1204363) (lf 3195179) (lf 1204363) (lf 1204363)) (node (lf 10671579287) (lf 8855139800492854706200) (lf 10671579287) (lf 10671579287)) (node (lf 11732412989545260630046) (lf 119858847760436) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123709622509721) (lf 7674701293364533772296) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 385041) (lf 3391835) (lf 385041) (lf 385041)) (node (lf 12148056197) (lf 8855446045267516456984) (lf 12148056197) (lf 12148056197)) (node (lf 963883583311200390) (lf 126456320278586) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15101321377) (lf 8191246158425383026700) (lf 15101321377) (lf 15101321377))) (node (node (lf 86321931657363) (lf 981868287690473483) (lf 86321931657363) (lf 86321931657363)) (node (lf 95119165653132) (lf 9150548916650155622428) (lf 95119165653132) (lf 95119165653132)) (node (lf 6375989323) (lf 1117024657037197384) (lf 6375989323) (lf 6375989323)) (node (lf 7584194605) (lf 8560172038198548529174) (lf 7584194605) (lf 7584194605))) (node (node (lf 119307280507029) (lf 1080963975187660854) (lf 119307280507029) (lf 119307280507029)) (node (lf 12148162724) (lf 117659287601196) (lf 12148162724) (lf 12148162724)) (node (lf 14564368533) (lf 136355548954736) (lf 14564368533) (lf 14564368533)) (node (lf 2039929) (lf 7969930296323065118788) (lf 2039929) (lf 2039929)))) (node (node (node (lf 11074084997) (lf 3522869) (lf 11074084997) (lf 11074084997)) (node (lf 87046201075363972919820304) (lf 8486313005409049673752) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4362592289) (lf 8855301946572114755638) (lf 4362592289) (lf 4362592289)) (node (lf 12765696388194831515674) (lf 7674755336560062316552) (lf 12765696388194831515674) (lf 12765696388194831515674))) (node (node (lf 1695883) (lf 3228009) (lf 1695883) (lf 1695883)) (node (lf 12282355879) (lf 8264916049926136627228) (lf 12282355879) (lf 12282355879)) (node (lf 57729796874309) (lf 7896161332227578953792) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029942616163) (lf 6272613642368306118676) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 7822230220957885309074) (lf 963856087935844363) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16040468655) (lf 7822230229749414133804) (lf 16040468655) (lf 16040468655)) (node (lf 53331750412361) (lf 119860458373196) (lf 53331750412361) (lf 53331750412361)) (node (lf 1080995317645164718) (lf 8560181047596826542106) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 32437539397651) (lf 116557292929096) (lf 32437539397651) (lf 32437539397651)) (node (lf 855784546461073558) (lf 7896026217641687826484) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 119311441748167) (lf 936857582399258694) (lf 119311441748167) (lf 119311441748167)) (node (lf 3252619) (lf 8781650092559614853200) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122313) (lf 3162439) (lf 1122313) (lf 1122313)) (node (lf 123708011454609) (lf 7527136356769936703512) (lf 123708011454609) (lf 123708011454609)) (node (lf 13356277955) (lf 8265096208204882935862) (lf 13356277955) (lf 13356277955)) (node (lf 1745053) (lf 7010429357724455305228) (lf 1745053) (lf 1745053))) (node (node (lf 5436219409) (lf 3252619) (lf 5436219409) (lf 5436219409)) (node (lf 96768164659336) (lf 7084369465202851627036) (lf 96768164659336) (lf 96768164659336)) (node (lf 12175202411205714526218) (lf 9150593972437638709312) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 131407143297191) (lf 7969885233938512265236) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 100615985504407) (lf 819754097288069172) (lf 100615985504407) (lf 100615985504407)) (node (lf 16174686383) (lf 7084387488397454164012) (lf 16174686383) (lf 16174686383)) (node (lf 132505178579089) (lf 119860995244116) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507124957392) (lf 7453340380972290916390) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 8043618172539877081226) (lf 963886874261880843) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1405189058732671000) (lf 8855301945472603127860) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 8191327264458147414166) (lf 7231790284410349322248) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3293455)))) (node (node (node (node (lf 286739) (lf 3277089) (lf 286739) (lf 286739)) (node (lf 4228128799) (lf 16107233392) (lf 4228128799) (lf 4228128799)) (node (lf 4094124061) (lf 8265096207105371308084) (lf 4094124061) (lf 4094124061)) (node (lf 48933972287513) (lf 7674566185375712411656) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 42334217805837) (lf 3375445) (lf 42334217805837) (lf 42334217805837)) (node (lf 801734203301724323) (lf 112160387203096) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 56630687899719) (lf 1035930175722291258) (lf 56630687899719) (lf 56630687899719)) (node (lf 1008928926708908190) (lf 7305631306099873546252) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 10403111059) (lf 702645114081869848) (lf 10403111059) (lf 10403111059)) (node (lf 26941055082509) (lf 1035913683047874588) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980293) (lf 981902372551442504) (lf 13758980293) (lf 13758980293)) (node (lf 16175145191) (lf 7453232285785140805654) (lf 16175145191) (lf 16175145191))) (node (node (lf 5972893719) (lf 837769590141796363) (lf 5972893719) (lf 5972893719)) (node (lf 12550856883) (lf 7896125292435443646508) (lf 12550856883) (lf 12550856883)) (node (lf 14698569875) (lf 136353804124246) (lf 14698569875) (lf 14698569875)) (node (lf 8121147479) (lf 8191246185913173721150) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1597587) (lf 3440941) (lf 1597587) (lf 1597587)) (node (lf 14966579351) (lf 6715389545532692463640) (lf 14966579351) (lf 14966579351)) (node (lf 106115691372719) (lf 8855473082258443518004) (lf 106115691372719) (lf 106115691372719)) (node (lf 136903762026649) (lf 8781505937789120135176) (lf 136903762026649) (lf 136903762026649))) (node (node (lf 647179) (lf 3162463) (lf 647179) (lf 647179)) (node (lf 11611185285) (lf 126454038577176) (lf 11611185285) (lf 11611185285)) (node (lf 8486466157489704943750) (lf 954868679756546112) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15101272273) (lf 8191291194421656813580) (lf 15101272273) (lf 15101272273))) (node (node (lf 117110136283283) (lf 1035911486239457304) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288719399) (lf 8855446047466539712540) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 8265096220299510841420) (lf 7449862223) (lf 7449862223)) (node (lf 62129856897071) (lf 8560181045397803286550) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 88520954912905) (lf 12214919222) (lf 88520954912905) (lf 88520954912905)) (node (lf 1499191) (lf 119858310889516) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 666609718516678668) (lf 1761367) (lf 1761367)) (node (lf 16712122600) (lf 7969903275824812474438) (lf 16712122600) (lf 16712122600)))) (node (node (node (lf 13221601413) (lf 3277113) (lf 13221601413) (lf 13221601413)) (node (lf 106113677910169) (lf 7084369463003828371480) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362477601) (lf 954863182198407222) (lf 4362477601) (lf 4362477601)) (node (lf 122610245066955) (lf 8560226073697495678984) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 1433759) (lf 3244399) (lf 1433759) (lf 1433759)) (node (lf 127005875364007) (lf 6715425576528734748700) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259970569) (lf 9150539929242110165056) (lf 57729259970569) (lf 57729259970569)) (node (lf 65427989127239) (lf 7674566191972782178324) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 1237015) (lf 10470088732) (lf 1237015) (lf 1237015)) (node (lf 12819226791) (lf 9150395803058917769260) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192781) (lf 9150621000632472748108) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913457) (lf 7969849211738563002400) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 85232590831888008332066826) (lf 123154362794056) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1107989974220062870) (lf 9150404814656219037748) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122610110881943) (lf 972891876573773904) (lf 122610110881943) (lf 122610110881943)) (lf 3514795))) (node (node (node (lf 9740205138888510980100) (lf 3293511) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8265006124671624773776) (lf 8265006119719660945432) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14161600707) (lf 8265105215404137693238) (lf 14161600707) (lf 14161600707)) (node (lf 53332690034775) (lf 7674512144379207122956) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 14026940557) (lf 3449251) (lf 14026940557) (lf 14026940557)) (node (lf 127555161325704) (lf 8486322014807327686684) (lf 127555161325704) (lf 127555161325704)) (node (lf 13758980291) (lf 126456722931776) (lf 13758980291) (lf 13758980291)) (node (lf 1071984270166769830) (lf 7969903248337021779988) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 118209782145171) (lf 864790088797028363) (lf 118209782145171) (lf 118209782145171)) (node (lf 16174686381) (lf 8855274919476792344620) (lf 16174686381) (lf 16174686381)) (node (lf 1080978823360118928) (lf 8855473099850629562452) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 132506722107568) (lf 8781505954281794551846) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 15944730714125) (lf 14228185172) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576050203) (lf 954862082686779444) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076798001593970114710) (lf 8559955857719852957704) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227927)))) (node (node (node (node (lf 1106053) (lf 3227941) (lf 1106053) (lf 1106053)) (node (lf 6375596059) (lf 16644137080) (lf 6375596059) (lf 6375596059)) (node (lf 4094074925) (lf 116560312827956) (lf 4094074925) (lf 4094074925)) (node (lf 66526963769369) (lf 7010510420318724866056) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 112711552835717) (lf 3490133) (lf 112711552835717) (lf 112711552835717)) (node (lf 1315075282931302404) (lf 8855392002071987912728) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 98531217785703672605851654) (lf 8043699252721969889338) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 53332690018385) (lf 7453232280287582666764) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 14161240211) (lf 864774700399067160) (lf 14161240211) (lf 14161240211)) (node (lf 90673421238059478307651596) (lf 112160655638556) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758931085) (lf 14362001480) (lf 13758931085) (lf 13758931085)) (node (lf 2040041) (lf 7305766419586253045782) (lf 2040041) (lf 2040041))) (node (node (lf 5972893717) (lf 100060390408203) (lf 5972893717) (lf 5972893717)) (node (lf 12550824083) (lf 112161729380396) (lf 12550824083) (lf 12550824083)) (node (lf 12544308436063486623812) (lf 136354072559706) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7986667575) (lf 8191291221909447508030) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 872488965) (lf 3244337) (lf 872488965) (lf 872488965)) (node (lf 18143888220177) (lf 9150359763266782461976) (lf 18143888220177) (lf 18143888220177)) (node (lf 7084410014100092207262) (lf 131953475846196) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 9150593986187843240088) (lf 8191237149027105013768) (lf 9150593986187843240088) (lf 9150593986187843240088))) (node (node (lf 81605370723245044590002182) (lf 3342687) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 10846928735012479320070) (lf 6641602571436743295004) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 40136939708425) (lf 1116998268757803072) (lf 40136939708425) (lf 40136939708425)) (node (lf 1013431976446263456) (lf 6272568606372032331796) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 99516071190661) (lf 10201653272) (lf 99516071190661) (lf 99516071190661)) (node (lf 4228243499) (lf 9150666010240467468316) (lf 4228243499) (lf 4228243499)) (node (lf 16040730831) (lf 8043744298613848326220) (lf 16040730831) (lf 16040730831)) (node (lf 1648378493358686254) (lf 8191327228716233981974) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 720660063086346376) (lf 12483354682) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 34638307581975) (lf 123156845821996) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641470535) (lf 855760903269236748) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007707) (lf 8191327255104513048646) (lf 1007707) (lf 1007707)))) (node (node (node (lf 73735) (lf 3162431) (lf 73735) (lf 73735)) (node (lf 106113677893785) (lf 7896026202248525037592) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953567392) (lf 1116992771199664182) (lf 12953567392) (lf 12953567392)) (node (lf 1843419) (lf 8781695088973470040072) (lf 1843419) (lf 1843419))) (node (node (lf 1187857) (lf 3342703) (lf 1187857) (lf 1187857)) (node (lf 15637733541) (lf 7527082315773431414812) (lf 15637733541) (lf 15637733541)) (node (lf 57730333745161) (lf 8486466149786613104704) (lf 57730333745161) (lf 57730333745161)) (node (lf 108203214782563847118569510) (lf 8781397857995132813332) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 84022336846697872777953286) (lf 819749693805658123) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62126769446957) (lf 7527091331768779194412) (lf 62126769446957) (lf 62126769446957)) (node (lf 101553901283135817486237712) (lf 136353133035596) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312605488510992464) (lf 8560181050895361425440) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 120407060603027) (lf 136348770959432) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362526745) (lf 9150422829054728552500) (lf 4362526745) (lf 4362526745)) (node (lf 122609976631495) (lf 1044953869060997208) (lf 122609976631495) (lf 122609976631495)) (lf 3260681))) (node (node (node (lf 10268778629) (lf 3490121) (lf 10268778629) (lf 10268778629)) (node (lf 2617548835) (lf 105563317338136) (lf 2617548835) (lf 2617548835)) (node (lf 46734143692867) (lf 119858981978166) (lf 46734143692867) (lf 46734143692867)) (node (lf 105784551419033653416149022) (lf 8781316788803793485836) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 11879587985) (lf 3219847) (lf 11879587985) (lf 11879587985)) (node (lf 10994520702000933650442) (lf 7084387479601361141788) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1679437) (lf 981896874993221704) (lf 1679437) (lf 1679437)) (node (lf 62129454243913) (lf 8191327227616722354196) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7896026202252887867526) (lf 954862086109429812) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16174817457) (lf 7527136367765052981292) (lf 16174817457) (lf 16174817457)) (node (lf 5839167571) (lf 131955623329876) (lf 5839167571) (lf 5839167571)) (node (lf 1007667) (lf 7969885243834116915238) (lf 1007667) (lf 1007667))) (node (node (lf 10478020867438799962132) (lf 1080981567373705302) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 105015911276715) (lf 1080962874132201524) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526426882133) (lf 7231799291609604079624) (lf 66526426882133) (lf 66526426882133)) (lf 3490073)))) (node (node (node (node (lf 1597573) (lf 3260711) (lf 1597573) (lf 1597573)) (node (lf 10805829787) (lf 7084252369413516525592) (lf 10805829787) (lf 10805829787)) (node (lf 35738356244535) (lf 9150548929844295155764) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709622509781) (lf 8560036922513145774088) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 7527046286980976582794) (lf 3424599) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12148056227) (lf 9150548914451132366872) (lf 12148056227) (lf 12148056227)) (node (lf 118211393151171) (lf 117660227125306) (lf 118211393151171) (lf 118211393151171)) (node (lf 1585320401457315920) (lf 7674638245168773726220) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 46731190542357) (lf 954846692946640920) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318390243469) (lf 116558702215196) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 1117015860944044104) (lf 5436465223) (lf 5436465223)) (node (lf 1949866) (lf 8560145016600784257046) (lf 1949866) (lf 1949866))) (node (node (lf 5972893705) (lf 963870384875814966) (lf 5972893705) (lf 5972893705)) (node (lf 4094074917) (lf 116559775957036) (lf 4094074917) (lf 4094074917)) (node (lf 119311307530437) (lf 131956428636256) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577781975) (lf 7674737355146901635140) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 2483134469) (lf 3375413) (lf 2483134469) (lf 2483134469)) (node (lf 53330676293661) (lf 810731500642664472) (lf 53330676293661) (lf 53330676293661)) (node (lf 864796144030826654) (lf 7527136373262611120182) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1794139) (lf 7969885227341442498568) (lf 1794139) (lf 1794139))) (node (node (lf 1433745) (lf 3490145) (lf 1433745) (lf 1433745)) (node (lf 88859811120685952352403462) (lf 774704902646890524) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745223) (lf 8486421113790339317824) (lf 57730333745223) (lf 57730333745223)) (node (lf 15570862244) (lf 6272586620770541846548) (lf 15570862244) (lf 15570862244))) (node (node (lf 117110136348821) (lf 819740897712504843) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449600047) (lf 6862999537914772619308) (lf 7449600047) (lf 7449600047)) (node (lf 14966972615) (lf 8265123241897275113548) (lf 14966972615) (lf 14966972615)) (node (lf 132507192058063) (lf 7305631313796454940698) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 972865490711134344) (lf 1080969471201902599) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 105015642742935) (lf 7084369478396991160372) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426780905495) (lf 1044912087619141644) (lf 65426780905495) (lf 65426780905495)) (node (lf 892989) (lf 8560262138778398425162) (lf 892989) (lf 892989)))) (node (node (node (lf 1122439) (lf 3350935) (lf 1122439) (lf 1122439)) (node (lf 123708011454621) (lf 100065759117336) (lf 123708011454621) (lf 123708011454621)) (node (lf 4765294659) (lf 8855355989767643299894) (lf 4765294659) (lf 4765294659)) (node (lf 1843413) (lf 6051198665889813790732) (lf 1843413) (lf 1843413))) (node (node (lf 3288473609) (lf 3482023) (lf 3288473609) (lf 3288473609)) (node (lf 11879620745) (lf 8855247889082935050268) (lf 11879620745) (lf 11879620745)) (node (lf 99135754527527676485877768) (lf 8855419045659984740416) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 135805324288167) (lf 7305793440084505690132) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 84023517546408279781031942) (lf 963864887317676076) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11216124835161333678096) (lf 8486322023603420708908) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 132505178595533) (lf 9150548947436481200212) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192074449) (lf 7969885242734605287460) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 6862900449933387776138) (lf 963882476215304203) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120705077) (lf 7822284277342989189172) (lf 8120705077) (lf 8120705077)) (node (lf 122609976533143) (lf 8559919828922833928200) (lf 122609976533143) (lf 122609976533143)) (lf 3162383))) (node (node (node (lf 106507) (lf 3342667) (lf 106507) (lf 106507)) (node (lf 3422871587) (lf 1008889885857742872) (lf 3422871587) (lf 3422871587)) (node (lf 14295802051) (lf 123157516910646) (lf 14295802051) (lf 14295802051)) (node (lf 123710025195735) (lf 6272586616372495335436) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 1204243) (lf 3441021) (lf 1204243) (lf 1204243)) (node (lf 12550791339) (lf 864776895194464284) (lf 12550791339) (lf 12550791339)) (node (lf 42336231399437) (lf 1117004865827602504) (lf 42336231399437) (lf 42336231399437)) (node (lf 1621357445551800392) (lf 7305604289999667413014) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 18143619768341) (lf 981883680853491723) (lf 18143619768341) (lf 18143619768341)) (node (lf 1466419) (lf 918828887084433452) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 119861129461846) (lf 14430150867) (lf 14430150867)) (node (lf 2023603) (lf 8191327237512327004198) (lf 2023603) (lf 2023603))) (node (node (lf 10537361557) (lf 14630838362) (lf 10537361557) (lf 10537361557)) (node (lf 104466155454634) (lf 7896125296833490157620) (lf 104466155454634) (lf 104466155454634)) (node (lf 53332287348761) (lf 8191029983444245594120) (lf 53332287348761) (lf 53332287348761)) (lf 3277083))))))
set_option maxRecDepth 524288 in
private def p41007 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23d447387d110d601b4003849490cf40cc4335137816e1f7c3f188f511ce1f444359137092944fe1df8440a27b187c243513b80c60d0c06a407380e6435c1245131842a0204898513980ae44de003806ea26b1a542ad5133876e2082898c103225f0edc869512d8d2a19ea895c3bf05d9446606f8525223144a61af903520ed449628e805708c64492893c057224b12f424b5123910e155a890c74906bd1fa63f480b6a23f02dc3ef88f50fa201ba1f6c057030a05621f5c3ed07d63fb288ec4690d75446e34d9008a233130c3e3c0570f8d445e1838358a1e7061487951158fbe02da889c0b70fbe23d44199111889e0d7a83cd0790571443e0c58820a20f015c883510d87de1082885c7d5106d442602b8072a20f00ec0355105830a03741978820a207015c01e84cf00d94406224835ea153111c21250858d36156a410c0570fba22d441082b7001e001484247dd80ae1f643f987dca12b42a415e485b91a6216a844c0b7211209223e2d0af0ff9005600a80b7212a1f12415c8b5105543fe0698570a1fb018411785cf02e92196473886490e3217c43847e18fc202da804c0b70ab640243ef50fb868e1d9a87cd0d7048543de081815685e70fbc17946458afa19bc32250f581060bca42ac8fd10a943ce02b80dd041a090c0ab90f1a15e2032877c6e1095943b63e088eb11fa23ea3e7c7cf112d229e47e88a691db23bc47647e78fce02da448c8fd11212096412903306b143ae473881d20ed43a6114844091f323e43e050e78a6e0352872c5430d1d1f2e07487caa1c702dc84a8826a1c323d441250df8d5217aa86ec44306bd436e13e86d5057d4366473881ca1af20343eac8e70fa943560c28242a1a7016405b90ab02bd434607380b690a7241c42950cf81f21ad413850cd81a21102865c827216e0d72864d07306b93fb63bd87c11fda238a47fc8ff0f81431e47b8826a15342a440e50c584be116a85ec05b2179429638a876890330a9419147cb810e010c04c47c990e202dc3e587e88f87206441087c30f921f4443790a4a1871f8c05b47c7816e1f7c3f187c30f8e1f4443590a5a14a01ba860c8e710d542fe41088b510dd42f613e82b8a177118c2de849ca173062c83841af808a06ba3f7c05901be062c05b87df0fc61f0c3e387d10fde1f76035800302ad024604883590fba42de47b8834a16b0234859c53101a942c685580b6a14f429c05b50af91ce1fba856c0e3089e41d2855c7ef2153239c3f150a78fca40a40ab483b8f9220ea852c007092d1fae47a87eaa147016401d80dd030a41c603580b720e21f423ffc8d30ffd428623a86c0a103420440c509f8426055a84ec05f00f5426e2278358a13323d440c47fb91ee1fea84bc8f510cd425647b87e0a1271f0c4058244a123038c846507f816e41fc3f3508f80b6113c15b8243103223d4405508d8486422e05b9089a0e2202a0f1c08903c5421e08381728fe31fc4469881ea10b055c03590838fd6420647a87d0a0ff0adc83ec7c9104141ee1a783cca0f3208405b87c90fcd41de13e82b6a0eb0d64839c0b7106641c647a87dea0df0b8422d506d817a02fc220506b8e2e1eba46ec7590f9b1f3446e443b85520e9a0f3c08903cd10e621d80cf0871411e30985510df6411a834c6210f610a2e14587828f9f1f3c479506780f206fa832c16b0799418e3c686f90f5541860e481f6908323f4420505f81f209ba2e0c793091e170282ec79d0f61416e3cd86290f61416634f9057912223f445d505582760ea2472c8e50ef5414e403889391de224a828c1150f051fde3e787f68e1b1c34827c7990f5d413644788a5920e2292825c5c11137223c421c90711351e5e403837b91de210a1b4c37b06d203522e1c7970bfe05542e1504986960c0a823c7ab0d3e15ce47688ef117915ae2b580c10ae541163c385f50aee165a821c01b005e121a143c287050a1012820c5df0bae046281fc66104da09ac1118454a07b0e9408581428bdb11b42f6503b820e050a81cd0391c9612ec71f5039a05e393c25f8e3ca06f0d7481ac819206723d4419485791ea215a818c0c101a209aa817c4d10972390a816c06509521e7c25341af80be03c40d7807aa05721b4814c8d30fe1409e25490258dba1e0a811c389074d408606380cd0065407e1438782a03b019429c84a6a0371e6c344500d80be03e480650198a86035280bc2250d1540563cc87b28ab314742ac5013805e11ac0a583a50f0540460788221035209aa807c0f100be40360da807a915f06c431e427391ea22ba136c273017a09b2805c6ad0a6a15c2804c8f5110d401e1a387468bdb023429c84f48bcf17b43be85e6a00b17a42f3879f20053fde04684691fed400e299868d80ca119c25446898d1a034434450018a6615c27ffc2250d5a3ff629a868e9ff7017c29984a89ff3017c07a807a9fef142c29884f49feb14cc2534ff38b12162c3c08ff1874e3fbe158829f00653fb648388f89fd70a241814fe9862a3f9e3e0883111be24027f2c7810efa0b2c1e64fe38dce3f727f0c11703c116162c1858500653f7e39383570eb93f76144834905a13f6e3db866f0afa190a7ecc5fb0a963f327ebc7250a093f567ea85fd0c0232ca7eaccb10c2633527e9cfd118a2184c6374fd18bfa180462947ab8f0a1eaa7e7c54d0aa2352a7e6c48f09b1) (ReplayFast.packedGroup 6 0x453424351ff8a6612a28fec45123f7088c21e51f9888e421a8fbc277220e420415b51f58a8212a28dbd1b7057547ce1c383a6a3e314fc25751ef80c208b406a51ed8d5a09c28f5c7d12132477a8f4c7db111a156a8f3c22f02e547961da8156a3c70ed48a551e18e921cc28efc3b1229545c60309170a3bb036401b806aa3b71ab413751d98fa6205414b41cd87de08540e651d7885a03528eac3450462458a80cc2312031474e0a2814d02160e9a8e8c45f0929473e39d80d4a39b217c41151cb820e05ea8e4c055090d43e6116806121f1471e36284a8a38b05d401784a6a387006c84e51c18572004c24b51bf8a8646728dec467094d46ee1d782bca3730cbc366874f0e6140661a99018a35f14fc8d751b7a17e126a8dac3b5213e46ce3f882bca363435c88451af8bbe12b28d6c3b5213d3aae1c183f09d473a8c3688eaaa357177c25342458d3a09128d4c5330ad9469e23391a58b96129a8d1c467090d46862699108a06f0cbc366874f206e0ae28cfc5bd02bd448e4609122a33b0d4c3a3519b88ce12ba8ccc27d2132438415b82f7075e0fa421b51978faa01ba8cac5410d19464e1169191820e05ca8c7c353231b150406a50cb865a432c17a518b86a610fa8c4c3b5230f452c3f8909ea30b1fac84f518387d2110c21b51818faa44228b3c20b03d600e484351538cd20272412c083060e09e4412514f808e1f928a6c46b0f05036e0359083213d024648088bf0d3d00fe06d803f061e0242898c0f90ad922164428900a253011c84e5127a1b2452a88cc185213d44561829176879f0bdc41490d9056d0f1e1e3877f079d441615e9101a17e125a86dc7a907cd423e071908e80e7015c0394825865a2092048c07f012141e602d9078a12b016c84a502780ca409a809c053202542ee022909ca14703748a65085810a446281fc52522a540e619791288f8701743e1502f841a428a40ec05b10390bce04182f29faf1484842490786624402482c085229d240e297867c91fb0cec89848fb80ba436a47bc527217523d6379903891df19a481f48e780ca459a1f6c20d07d92396106910491bf147c89348d789a640ba037c05700dd01ae02b806a80e3015c038406d80ae01b2321c7b70c85073604081cc856f016c15b42f581060bd20e7c081039d074604081d08933017424c449780ba125a273c08509cd125602e8494893b017424e449b80ba126a15dc05b05750afe02d82be8573016c15c42bd80b60af20afc05902bd056602c815882b701640ad415d80b205720abc05902ad139604284e489d3021427448d58a9e3f5a1d1c789074516763c3859c8b371e1c2cd45998f0e166217bc08305ed13ae04284ea87e31ee41f846478f6e191a1fac7b907e90fce3dc83f28b2f1e1c2cb48d391de239244fc8ef113d233647e88fa910323f4440482d91fa20b2402c8fd1009231e47388c6909b239c426481791ce205a460c8f5222921e647a88cc90c323d443c484790c2211a404c861101122fe46088be9157230445548979182225a442c8c1110921de46088769187237c461488391be220a43ac8df10e91dee483877a90bf217c46b48cb90be232a45bc85f116d228e42f88a2911b217c44648b5916a2352464c8b51191214645a88509167234c45948a191a62282427c8d3109d203e469880e90c723dc431481591ee20523e0c9050f81240648187c091f723ec3e048e392021f023bdc8e30ef5421e06e8057210d45fe1f78215066e10828a5c05b2295427e0818059213d43be29990ee8c8b1edc32250698f3641a2824c08b209140f6028903c9feb01947fa500181ea4002805c0f9201513d604684f48143021c050409d810e02727f1c0631fc50b4603182d08607022c1814feb81163faa254c065095105ce030817282f301840bc417b80c205ea04dc087013502660438098813f021c04f417780c205da0bac06102e93f860448fe083c302240f041df8112077a0f2c08903c912ae03284aa895b019425644a780ca129a80ec46d203945f6024900e9fbb018c7ee517b808603a484e50f986a6439a412c82505e9421e87c806a8347088403081a3210d01ce34e84d300e520c646f8830a2f3018411081a902e545de19880e308920d6285bc3b12125209e85b8826a1ef085402d83b721ed45d6010802f0951443e35a8570a21b0894355826aa1d71aac13644af80ca12ba42ec8b510b9434606f910ea1270cec02d821521d6443283bc3b51041207619d821507de41dc213881d11ce2162787c3b107663c3a43fc85f10fd1fe647a87f88fbf038c04290d10d3a424c3ef5173811208ac8b15171844203528b7c543227545b60b18118a1c7438c17b516b80923fe28a1c05b22851f96078909c80f7017c03d40b78fca02da868c51d21a101ee313807aa2d3016c1db9094a2cf03ec8b2c53301a9458e07d91618a6a03528afc36701a943ae8758858a2bb015c838515b8ea2155a8acc6ab0bd5455e04190d2a2ab425c3e8515380ae02143e49124a253015c89451518b5e1a4a877c06321dd43c68788248a29f118c275514d80ae06640358005056d425684a80b6a2970cd483b514981f645128a3c86910f723dc43d514581160d0406a514387620afa8a0c057016e1f7c47a87d100de001483c50ab81ee09aa819c3770edd21ae05b90ab02b11f8e05b87df0fc6)) (q (ReplayFast.packedGroup 6 0x3f2a7e3cf33031639327bec6c5019a032c05d806500c615c43a38f7d1f661b547e3536b8e2e4daa9bbc7130ae14da6031806126d14dae49b86290c5e17c445c904f26ee4dac4d2537781920334314869126ee1ebc3cc89d91412123c4fd537780ca018c0308f2d076a3de245cc79d0f5d170e45c85c2a66b06140c88eba92174cd448553759136165a9b9c92f1236123c4915371855a1b029b7c06300c20e1c1e6536d80c2017c9b68dfb030e383a9b6c19903163c1a9b5c9951346267c4cd85770b821a7c45cc84311714da67be83b51e654d9e13b886910de205483e88c905320aec1ea8700a6cb1f5c43684bd092a001c03653638e361baa913c20f244d4d861979078a0ef062c83b47c38f860ae29afc5d3035a05d29aec45f096612529adc27726b30cf415c53578292199c0a15197a32e222a9aac01f004a00ac01885850b594d4e432887ca6a34084254534f9452287c1ef8a1a84e3034406081ab04e14d363a186eaa27f0d3c89f45118a224d2e23484f4a11b083c223908c8ca319440f35349888a0d7a8a9d15301314d1e32081d0884f087419f8426a68b084c081815ea687016410d87e6a68316243c1533f8ca617b299ec335057d4cee08985db02f54ce610c815ea66f121402886c09217242c48f812312214cd699a89390242250a99ac11f023a25da999c06102ea009c06a4a2f945e023c50e53318f1a1eaa997c57f265b1e8c3c1532b84464ad2993c41b264d4ca635e86bb00aa4a12993c729011e238c4418508a64b1e8c2f25323910a2352990c199033e1a8a98fc1fb20a6166a98ec04f01413a36043808b1d194c6e31787b0a63323343ba8598a40b4814037531784ca115a98ac11f25f53dae2a687569e3b3c741da8f6aa627031c061808d01121df43488654a6234adc350530f8c4a49f2986c26503754c2e1bb930984ca116a983c13b24d54c1639c8768a6071bcc980c2a90d793afe3e0880903f13a260458ebf1d1207b40f78ec69d133afc043808b1cc607ac74452ff8c164bf62bc8598a5f715dc2fc8598a5f3211c44c52f78e261eca97ac8e30f9a1d5a46ec8dd11c53ce61bb84549d7f021c04580891cfe3ce40f88ebea5cf0234390522f8a4a48ba79ec08701160dcc1924e8d85420c9a740ce8125ce3b2c0f78e8c9d033a0479e52f385be116a978c2a905d54bbe12b8456a5db0234975c08b0e414ba63e78598a4af495c47f4ec1a4fe165a740cec103e23a02973c1eb03da399a748c1ef1d214b968418156a5c7013c04e428d851a1e0a970c083065a1f9a96fc52508c612748a3d14709d54b763558690a5b714a423186d509394b6636a849aa5af040c43552d5810a149c46052d38676087486152d1826e0eb2967c6970cf54b3611483fb03bd4b2e07b92c984460352963c0f7044a0352962c54109594b0e1a0831d25830a1418152bd80c24af227ec4fd09f239a295fc7cd11e1487e90f8494831b39c40c68e58a57b01942f352bb81f203ac737521b8a3e12f490d849a9daf0cbc1998ed69e4b134c2648f24a5731b9c16852b7917e240295ac08b06960352080c1010206396a353c6a7040609ba435c05910d54ace02a8032a5631e843c152af865a0d6441390f485eb0cb413c830705e94ab629686cb092d4aae3a8835ea553089c087817aa54f172c29f84aca51714e494550b1841a42c40ae52a584520fec1a58436a5470fec82452a181da027294fc20108ad4a76214838f07fd4a6e1a2844096e72f6420b8b72a53318c43da529784ca4a4a788c3b31e214a562bb85f30b3141be83787b4a5270dac22d52918f3a492a0a6c10903bd051e0a6801b028d4a3e15683a6a51b0d2c21f528b88da12a2944c8e30f9a1d72943c04f0a224a162348486a5071c4c35e52818e261ed293fc897120149f63cd87b0a4f722442cb527987120eaa93bc2ad075949d60b592738f4617ba938c7a3079549be1bb8768a4db15fc2d6526b85520eb2934cfe70631499e35e86bb00aa11ac2435265870e0eaa931c4810d8149863d1816b0795497e12f8456a4bb22ec34f525b8f4605ac31185e8a4b30204042923b0af222a492bc8930b3149561bb845aa4a70d2c21e525190c62222283c54f0e4a141a927c12303f149361b9845aa4971c4c3d7524987ea214c401524785fa1c7a921d24311f1491647c83832487214c1fa50eda1da1eaa920c2fd07fd3d9e1c183f49e33021403f854f0a0d3c3e78c8f0f076a3d9a91fc4750d7548f629a856901a948ee2bc8646a1d30d2c1fd90e8a473016c43790c120fa430c91bc00b057148d60428529118148ce027809aa4630fbc21351db81f2476a74fc0e101b2037c74f522f88c6130c916c49724374554037425d8a7e087c2eb921b0ca20974345522b844a03e48b0522980b216f447b902b02bd489e19884490841489601e80df099e01ba911c33108921f9c42e8420a44300f425b8497243f455403640438086026a78ccf0f1e3148760879178a023195c808521b8ca23f8290cc3b302ad485e1be876105d5485608a838903bd484e10c83b702ad48460b9817b0b9e0702907c4d1241b1ea438150cb860e09e4865507f8102016c19d821520fd0f3e19a827d07de0edc1e7520b8b66057a371c6e30f0548262378782a40f21c424a50e381060cdc1f790e2a40b420415c5203876e43dc3f882b6a403) (q (ReplayFast.packedGroup 6 0x4cc2a26c6fb0f55512e1e59449844e043c0f054478ef21662a22c2912141510e07c8570a8830f645e4543f88321044582543d95c210545f4543b8e2e0a9436154398e121aeaa1bc551256d50d619d9076a867048c0908a2aa8630fdc22a542f8bfa184c681542d80660e5c47ac58b0f05235e47a88d6a09b15e491d904d0b2d50ae6cb8da51a56363c247866f1f6d50a63bf8400a84f039c891476b8a7a1daa9f0d3e1037d3d9e2058f66a84b1eac3c78c20a77317cc091823f27724a52573c3d515cd508e24182af855e1b02a10cb37024635d2a0fc7850f0e3052a0ec21f01a942c602c90b0a81b50345e9840f15a5506e1208a1a9d970dcc22a4ec99d9211147655419824608fc76854178212052aa0ac6070c1217cc68a541397ce2f341ec8c34a823087c137540f8246266e4f683d5133528ee5258a3d07b228ea922c40b0f72491257bc40b0832104457b5249870649240fc540d882a1024568540b87b22f429b2c6070c122fe2908c22f2421438e10a90e280e7038403951f9833247e29a4c0e126c94d1e1989348a557039c95552d380b64b4a967c521259d486e070921aa137038c84d5229843648a2918c3372461480e19d9202a1a30cbc868503f81c240fa81cc0df20713d063c78f40a0c3103c83052dd842e4d1a905c21b24154b6629692d88d4f089435352cb868a4b2a90cc22525b9459e10c92189e331c9478c41918322459a179c33705e53f5e0728fd6920f038c48354098a4a2412481c21d120523ee19c88fa91ef017447b44e58a3a13929e1c22b27854ebe11593aea757197c9d553138f364c4a89fc22d227d4ae61a892b8a31708c48c551db844a476a328c22b0ca1271e31089c69fd70d247f554078e1e12a2a02c1ab2061500e36a87c2a8030d3406a51a78a7e469a9ffc54f0d3d4ff63c487b90816238a9fdc38f07914fe609092faa7ef1c4482747e38fc60004006921ea7eb23040068494a7e70ed49ee4dff9bfe0aea9f8c18527094fbe06f87c2a7db0af4840806aa7d70ed44ca53e9a10601b29f3c78107994f961c48400a7c7117c24c53e182f2472c0e053df860e45da3e1cdff0f854f7613b82b6a7b7150c9ecc2310d1d4cf613e933ca7af01440a54f418bee15dc2e24e918832106c5a741eb83d63a447a053939d6a37f40c18deca7171e4c3c78da4832f065c6f04e53950a1bd454048f5a71623d2727ce4f17b60f845324e4f87be0f8c51f48d7a716393c46b8e52a7174e4c9c54651822e19429eac0b501660adc9e9c7f102b903a613b833b056d010e0748042a7a3119c7fa53cf94be29341ea8ab489cb118427c84e4a79b101422053cb8db247d29e4c33b076242529e3c19901ba01aa9e2c041098e11ea9e1c53b0ca61a3a8fcc20f23f14f06116843ea77f0a0c16853bd85fa0c8a3e2c7c503a1402619880e70eaa402214cc277056e0a6440a881a9d7b37b40c58ebc93e717e42ff86051ad527a6024909c93cb27cc4f485fd13c927ce30485f713e54d6636a9358a73b01849ce84b7097a3c8a9ddc5790b2d4ee644888bb0d454ede2ba85eea4f723ac2bc927aa76b09dc9b052b7a56e1a8a9d9c1e925994ec6354863f0d154ebe32981e0a75b0834071886a9d0f0ebc95245918b221e0a0f5c1f103d63a1a9d5c06100ca179c06680c90cb21a3a9d4c21b274f16f40ac53a58a163fdc32c8486a74708649c253a1804a005c32d85a5090d4e3e01280170cbe4e3a9cfc6650c794e76030805f1bee12c46fd462d8042005c0a5862d02854e6e1db88e48f9f1f3c3d55389a71213629ccc7810efe17ba9cbc23f0d454e5606f832f118221ac3e8800300d54e4e26084bd09863f0a9c8c27d20f142f619a90bca71f1984243538d802212729c5d38b09a613547dc538b9f62135c7da428191d622442ce427f850209fc3bd538990ee23ca9c3c87b10354e1619d9132a70739741068e589e7f003424e4e839d063cfc0f78e8e9d0707c40f58e82a6fb1fac0ab537b89e21c729bac3b7067642c296bc21325ad23be38b88ee93474df44d1522d8aee4dd42e04dff8026001491648ef93b223bc3d78dff26f54e062bb85c0a6ff01949bf84bd09923b7a9bfc06500be37a42588de69f97018402f8fcaa6fb15444d3537b80ca017c9bc8fbb09aa39029bcc4bd097639529bbc79b0f5d4da6090859ca44315dc2cb49cf8f3a4dba495c92b0f36273a7bec45f2441271e3cd8f7c925724ac4e78f7d138d24ae49589cf12363df4303891e9f070334064806500c21a449bb868e939f3e0c4e789f30c2a27224e7c5ff0c06273a7c1c92b123617ec4914f7d80ca01842bf85ea938f271c307860b139d271e4f48615138d37fe06680c90f361a424d2c06500c2017c7288dff0b6a3902477c8ef0f6223bc7c180cd01761e643ce87b50e3215c47be936913494dde2c385ea9f070334064927d0d2137c60c78df091df3e0c4774fcb9d6a3f2c0c9936b830e37827e5c0611d6a017c6f1cdf10306378a75ac199032a062c75a4fc7857e1fc40af417f9bf605fc6f54f83819a032434885cd20d523be477936b019a02ec7c186650ad93e0e030805f1f8d23be02f936b02fa018431a879b0f5e3e0c7e380bb019a15c42b6876511dd3e0e9b5817d0c6a1e6c3d780cd01764ddc9b64f819f7a3e047bc86cb1f053ef67e58fbb0d9a3ef27e5c6d10daa) (ReplayFast.packedGroup 6 0x332ea568c6a996732cc65b8ccf0c0e339a659cccb0c1a182465955959a5635e43038da0ab27543c3d5527b99ea33bc65c8cd119c249ec83155918a9a3f327a5c445088e3d2a7c3caa51ea319bc5504f4d9e9a11142278f509e9b3e1c2238f4c8fc701743f1558f80a6121c0a483872299563632092deab1705c4939410b821604343c1424b84aa092a98cc7872631401e390853d200e1aec23486690cba13d2803c7210a7a0a941918761200d562613e90e2aafb152cabe558780c2032421e83c6ab0b1a0c0b885eeab071c9487655818f1a3622803c6bd06461c2c803557b8cba19a4abd557f8aa2346c67b557d88f2181c7d3557b85fa1c7c390853d09ea11a4a295555aaaa3342ab9d4f31315475e21591d6aae355ccab8860f0bf23452abcd5571971516ea2d8c269523183430c8a90aaef32bc3008cc6aaeb1e7c37655739abe2a643018d0aaae32a142fa8a9e9e433c8c6fb84bd1e41479e2f591e70bc92dd620b8b74a8f71eac1ef947a977f1e3c6c64a3b8f4e28ec1f18bbeaadf02fc05e843ea8b3516461c556d8efe1ec2ab5c467095555a6176912905d135ee2bc85771af5559e1a2843eaacb0f7c61b4cd38af215dc669556399a2305c1e88c6caac30f7460a555f81821a4aaaec6310f6115962bc857d1abd15762b2855d01a9556e1ee8aa8aab3306c3008bf2948b0f8c5224813911a204aa82c3db1491530e621950496f7530c5bd555787be2feaa7ed40b07aa0f7c62554e9a9d253f2aaac3df182d554e61c8cf507a23222a3cd479198555463d19064a8ff51fc6155479a8f23022aa7c0e70ea20ccc864554d908623a2aa5cd950c8a36328c6c0652319552690484aeaa8f17a42f5853f0d1d55162a68504aa87030434855418c2a342aa9fc0d10ad9170e2e1869e87130e2421d553d8f5e1ed43cd8634a0b341649dd553b84ae06eaa9cc8bf11c152a62a594a8aa6f0f44670553588f23b02946c405251a100298cc69f1176224498c47cf8f1e1f3c822553388f2411297fc12125fd54c612b9254aa5f181c23c854b0b2e14144418894aa5b10a49fd83c70f464bbc0ba552b803a00c424355298ee63b02a93c71505561b0aa92c47d0d81548e37d90eca9a7534c5f48413169d546ea8d9414aa431824306861114fd547e39390ecaa3b0a74360551b8c16183c68f55199ada184c68654ad98fa181c62b4ccbaa32332a9b2d36517f230ac3038c14a6cb546c9b294acaa372fcc3068c0eaa33184c657551398ce1834629551191ae50be7278bf9150a0f7465b541595522a143038a989477310c51d4d5b9ab65054a17951093e7356ca0a94cf153227cc6af4d5b9ab65464a894d5b9ab635ac3008d04aa3317dc3068d10aa2f129c377551580c2017c0de55139a3e17d46c255119abe17ec685550f8f221e34641550d80be018c176550b8a9e15445f655098bfa2fc292ec6450cde4972a83c7910f1e2f1aa82ca4b179e0f5c5f455039686104c5ed55018df61bdc61854ff984e19bc61054fd97d6104c5a854fb8df62fd2a7cd2a9036d53de200840301163122a7ac0890116100aa67c6170bfa184c53e4a9d953a181430c8d10953b29fc3008a9c98930e541cb80329887310c22194cf07a20f7452e4c43a99e31241e98a7494df29bc52c83dd188529be1e883d314dd53ce1ea89aea9e30e543c154ef8c5e1ed2a76c3e1147153ae1f093cea9d3104420b8b7c9a37153c2a58d1aa9531854a5454e78a96184c34f54e58f420b2c38586eca9c710a49fd54e18a6e15c2a6fd47f07aa0f7c62154dd8de21bb4a6dc541094d53661ea8b60a02b0f5463b47118e224052a5cc7b72971535e2148456a9ab31fc1e88ce89597105c56554d38822105c5bd547fa8fe339aa68c3e3148d502ea058beaa99f0f7c1ea83e1149d53362a5869ea1db1e1487654cb89a2132c25f8f9ea9930f4c63054c7853a1af2a62c7070d7535463c68d50a9870f445b154c18f3e1e0a5dfc3db177d52fe1c7879d0f05101e1c784069afb15dc6be548ba9162adc2098ad2957b104420c8417157952f65f583e3149952ee38a9328a97315e476054b7823e2932a5ac5bd1ce552ce464886ea9634ed473047958f3a0f223bdc3810f2a1deaa57c4291e7152b63098beea1f743ec3b754ab8e2a1dbaa54c241256d529e1c794a58f420f32a51c2910d795286314879b0f65527e3899376a5ef1e6c97b549d8b0e4c92760c7871d814fe63c393f91201526e0908a20a88f511c1d154998f4605ac2f453f9912e4fe2a4bc36908b5457e1bc915ea92b08fc11c8a44a927013405054918efe1ebaa47c7130ecd523638a8766a917106c20a8b40a9130e3c2148400a90f023c934548588d2520e38a86baa903121c3604ae7960a2b9c569547f87a231f2a3ec2cb0de151ee3c78cdca8f30f446305477a4e64c940b5863c997f0f7c65f54758e0e1af23b5c5310ed549fe93f859ca8e7152c95b5471871e4ac2a37c3f70f0551b60919258a8d718043d5546987c229baa33ca4d07b62f42a32c0d1087d15ce35085730f55518e114843ca4bb229c92e4c8d8822102c6465461805e007c0a4545f87be3342534c3df07c229a2a2ec3e107be29ca536c3e114d9516e1ef8ce0a8b333d41ee8ab4a8af0dac19454558b1200caa29c2a50d815106a208be28497092c06a54518c121834690544f8dea)))) (q (q (ReplayFast.packedGroup 6 0x4d4a71962f129e58844db8f49039227fab12c6592b355866030805f0042005c0a58149040206fa880c5ff03163cda7bbc8ef142527267bb8a13139227043ce898b07a226ba7bbc9c913820f7c4c54baf8a5a09dc88049c993925894b0c962713163ddc4fd89ff13b253cc2be87a114122ebc83149c9940a3ddcb0c85fd0c262722b17c0c900c2017c010962d0852077c12b8135036d5896b0c9624ac5b018c03083c6ac570724322562987aa0f8448943f38706102c1f95627ac32566cb12c98b1eee1e9c1f089372c4219643195623940a018402f863713de4a5408d8123036e095c4a7562180c2017c0108017037a06fc12b865902953dde7bb898aac2b0ecc7b253a181ba090c86b806c9eef3ddc509961911de58543d6959b27421aeab0ac79d135e0324030805f0042005c1e989372c2a4f827bbd61914262814032806300c21e743cc89af07a628244ec893713f6123c2fd862f1eee0ed47954f1387660ec478956178042005cb0b56198f365864509561f836e587632e814aac37048c2ce561993161e8ca795617837e58560de82570295584e3bf843aa6df1e8c9b7561185520b9a1c3c3870875583e38b88b8ac0715dc974d2e90f5550fe1b98768940716bc4f289ed0be6280aa1ed43f28794d2628f9348a5570ccc9555231842a48c2868c3b521a1522e3cd9602957b2af4a4546a781d61a9aaaec79d2ab94dd602d9374a14f01648535223841e488a90bc347242d466619a9198a11f0cbc847560d876203a2b05c3310fce20ec9a356098daa4b6c85f82bca2031b548809358ac0f132401e806cac0b207c3eb806b000a0ae290fc185269212f481483ed0022000c90f52d781024b5ab01c6250f6558060298486abff0e341d455fd81f2439aafdc7150d7957e63dc840f1199560e37a9582abcf0d1c96355e386ca114aabcd23f1d81074e38a93010cd2074aa93c16f0bd657042f454df8f420b2c0b783cc9ca33f247db84c31ca1530eace95a8a8831df43bf8118a857120ca9341d38e2a074c7c2c2a50d79074e33381d29e9f1e8416594dc9e9711fc35d41d38e2a074c99495ba99b7363c69585f51af1332e66d8cce98873d2c7c2844f1e9d074e33181d29477537ca2041d383a657dc38a88850d764ca401284870e3a1c84015873b0e7a579c6218a3b071e4534a2c824b1aca06fc1e282ec98871c54afb81d3110a1af435d8025090e4ca438e872108ce1cec39e95e71886356c16f87630cba235cabc942a988700ac66595e314773f741768d652986310c51d4d6580f2567a665c379228a0b7c3b188d7285e092c66541d38c6618f4afb8715110a1aec9948025090e1c74390802b0e761cf46b281d32bc63f720e9c24b05da502c03c92e303a603526b2c715110a18f4afb86bb090e00ac994871d0e7a009439d824b24aa1af431985f105a61974ac08d64abef1c54afac2ab0d7957ce2429526a9f353e410355f1878e0b4c35e428f85860a3aaf7d17d05d552e637287828b3715e42cd540b83660bb2012c017004a121a6b2cd6529720f7ca054885a6522212af6c71528ea0b2caf482ab234557ae118843cabd31e843784ccb82d206fa627cc4f1995579e1bb959f04b64952af2c0530291578e1c7938aab7b56f467a55ad817603342b65581871e55429c5c7a32681308e9c59580981f303c9dd8c2285630ac4ad64cdb996e17d466d55e188122cfaabbd5770bee183465855df98661be45fd552f891e363a651c7b70f72328aa40c7390e3d23d63cf88f4910b49eca4045058a9654bc2828775110951ce3949472ab970234ae555dd84621002aedd59d2659576629a8690aaeb1bbcaba901ca65b161c9965517aaea545aaebc341068e1c7aaccc341060552e66b29599297154fe05e953eabab089c0ba41d383a6081aae9c0550d754c163839304aba330f41ed8a64a9732ef46ab8d792972365a75ecebd032a060c6fe55cf844e043c0b955cd8452079aae5c46900655726234876b09e95206a40871cab8f10342058b50a903569c00e8031290157160ac80091181570ea4284f4ab3356646ab4eab88163aaa238c47109e9544e030822d022651540bd4c4faa26184c627555f817a557aa0fc789283d3e0e7c192bcab8314fc25455bf8b7a4b5aadeccad083e3222acbc5f10bce356a93dc71d0e420a14ad34d7d89e61c726b2d59724f515962b28d7d1ac950ae344942aab771ce438e4c4f989e314c3048c56a973104c39494b8ab3f1dbcacf8768ab5b3fbcad195acab731e84ace8782ab6f119c9a855b588ce568aa67d5a70e392a76a678a9cab670f34ad8c1130f0556be05f80bd087956b609683a8ab573eec9bc8fc4ab531e8c47a55a78e42569639e830297032e0c3048b80ab470e2c1c68032ab3b0e44ace55a180c6032cac3554d97122ed43038b9c975f55342e04ba7976e2ebc3378ba6a00f401c38f559f8a6e15b2acec3930065550629a856c9a0b550453d86171a095506308860914fd4e5602d9394aa370904a0ac54b0d4535aea8d94152a8235aaacdca0513fe19bc4fd559593de17cc4fd55198f46162c1c9878299674d941ef8cb2a8a35654a289518a85750ac6d055999a5611e46bc55979972331423c8cd0a97b05ac1e354ad82660eb2a2cd4bd295a5162a5eca7719ea0f845f554ad87be52f293ac63d24ea18ca922c7892489) (q (ReplayFast.packedGroup 6 0x52ab1cc4f92c7152de19e9140a867058408c4f139e263c7258cc40504520ffa56ec2510d6d28965128b1902422b7280dd433296e2b8a79dc78307ee1c82352c7af0d4a3cec80d55dd98da327420f8cd0a923327c63a841f19b94ddeaeb936b8e7a1da280dc79b0a6a406c348865b2a7d1a9635287b495f310542048af89d6b1ee464946a58d761a94a4893769bc73ad49b58de2a6ef16949bb8634a9231d9c39d876f2d9e18c431786290d225b3432d952b0d7a1c8418e94cf29225772b68c4c71f615b3e31886290d115b362789328ad2b143c324966cacfb39342618fb29e771aa43da4ec78afe5302762c2a92b0d3b0e37986bc9bcb153c35149ad8aee17dc2cc41eb83d63b120f7c3d31359021e0438089040e022c0f78de49d6f0dacb4a4e8b85960bb2744c0370e0a59f446587da921f023c28441ef81163a247638eb7030a243a0e3ce8b03de3cea0e2c1c5038e0052722c6d11c893a0e7418ec2ad971dfc37853138cae4c4ab64c6570d215b1e2bf861f0bd55b162c38654ad87061c70656c18256059431181bcad7f00bc17e8397248e1c84202853d03ba13d2157c485055d5af617e93bd2d770c9cb5cc0ed013523763c286f511b95ade20d88ccad6b0ed487856b38d36084412456b18a7a4672b57c54122e15ab61e88c56ad57194c80b56a984ee0aeab53c2e508b55a963e8806a9837455403845158a2a48ca4fccc1b07be33524f2c9e513f12c7658e812115c15a8e0b9802d05a15a8612b81c0ad3f0d9c16382ec9f0f3e1c555507381ce41cab4ec54d25115a6e2e5901cad33042c019569780960282b4ac2a506515a4e078826aa987530c01955e78a86579ab48c5430a761c72aeec22b2bb95a3e2c38470807f0cc401f510ba216441ab46c57f2d171e8c0b585eaa6a7195c33181e088f71184273935308f5496e2bf925aa09748842bb904aad1305ac0de440385fa100c1ff8115275e1c82b43c3b12d055a16045834d2bf95a0e19d82bcad031b44b27567f860a0fa418151058da20cec88254038a5a500ab3ec0d900dd59ee29984acacf30b2c1745677845e1a4a77dc6d10daa3bea761cec31cd5578e16c965e9d9b03d47fa802b01aa10bcaf14ec59ce23b140f68ed09d873b340f68ec2aceb00ec0365673901e20e2b38c187033206746fe448d80ba1234460566f851a0c0ab36c53b269559ae26084c31df159a631f81e0accf0a34824510ba2160d62b32c80f049131463c8878f18a1598e089817aa6d7064c11a8eb526d5598623f8032acbf0efc2295073866641cc95552af84f20c1c95748259cca397c4128e62879f399c72c8e5b1cc20f3c731565d806200bc1cc914ca1e30834878565b841a061c878d0f102ad41d6041832d060e41d2b2cc32d06bd58561da96149ffb08bc7fe424581ca0912aeac10f2ba940ee022903a83e30e840c981f11435595e0bc8177017a470ab2ac53908da12bab29c6cd26b6594641188cb0dfd4d9e3689367092d593e91c84972c9b0034009907894475934120823f14455936535823b1601592e29785230d3d59262978736ac8f45ec1735645820e05dab21c22d02f130feb218c3f07be2f0ab21c3d907aa2f72b20c16b037d58fe09d83acac7b0d449df563bac5e5674aa856398a3a155ab1bc73f0dd958d61549491074d58ce16480d4ac63568c0198129075158be25186f0ac4f1e043bf85e8ab4f1aecad3850b110958962bb9578ac471e6c835476b8ed61cec38e56218e761c7ab0ec24f2c3310c42295389a7121eaaacdc7170d7942961bb90a4ab0f1c2c35e54f7a7ee1c5c45c8fdd05d14fbe12b8452a6470154ae5531b80c253dc0878032a33f0cbc9f750b3843e022407c90b2a2b7039c8ad511f80ae447a8b0c6e10d19440627c93c49eff147c2da935c9eef03d402f823122c13d26045834901a93cde292846309293b5608793ae9413084c0ac49b78436467a4d2c0f50d5255024c8c89110e5245e48b83d307ba264248bc91307a2245a350c0df00dd07ee4fd81fb134a2724065806300c226dc4c583df07aa28241f0878f140a1e9c2f8806300c2017ca7983c7126e06dc11a845105da1bcc3d588eb11e6224445f96232c4a1a824dbc9fb03f626944e4898b0196018c03083df07aa26dc504c9911412561a4dbc3d502361e3c3d385f100c601844d794e3079a26dc1bf840b1daa169cb114ed580c6017c44c8897108e23cc1d187ab05221bcc17541fb83f627e44e4906a9d730f4c4cf41fb9d7207ec0be89a50c7623bcacd817d019202ec7e5865d04d53ae60fd817d0042005c9ab4de18aa24db24d5c3d3135507ee7bb8937134a07ec01080172b36284c317961c83f724dc0fd8a1294130e3c1e641fb80c2017c0db89a51392281403188ef0c5e27644f7898b03f627041e889af079a0e3cad041fb846a0194030805f04ae253c20c8123252a226440481f703f628246f085bd1bd12826032806101b200dc76a8eb9091e4fdc5044ed580ca018c2de8ed5076a036a4d2c9c9140a018402f89a5037a3cdc7a489370bfe3af27a4c7b113f13cde030805f037a3cdc49186171d793cde030805f037a17f475e893693ff1c9499149a5ac3227ec4e48a05134a17f42ff8a13263624da4d2d61913f6262c06680c90d222724502806300c2589447789a51efe3cdc5099101076a0f7c49b89af1382) (ReplayFast.packedGroup 6 0xcc47335367a01239c48be8e6908be5c6428f82df1cbe01049b3920d85b239828dbd0091ce245f4734845f236d40268048e6908be48328dbce770e9a5bd2804d2ed01e25c6402f851f00ba4834006801308c639b4b4a91b70a7a5c7436884911cc20d448b880d51cb2082411282231ce6399c34b90091cca5c843fa87a9031e228c30e571d81e25c6402f851f093616bc2da85b11cb239cc11081a92baa4cccaf390191cb60d447328e67042a39840739360ad2b48342318e6d2e32147c73b86cb2e3a126c2d896951ce55c763a686cb10de2324907520dae325c7473b86cb255a1d3443788c924195c7607897190a3e46dc24b84950da216bc2da85b11cc239647398351044206a42a19332a36f4bb4078971900be147c436886f218240a483e888b236e5c84732971d2e3d5c86078805f068e579c96580d522e239cc733821f1cb204041d989b6a36f4304445886f20fa21b445097190a3e034c2a18e730b621a5cb8f8e650f5218740c782df1cb2397c16c8e610da2583413b91b71cce0ebc22893c0ae3f039c3aa855aae3b1a5c739822501aa0cac1a683511cc6398413e86d105715c6e8be8e6908be5bbcaa78e74ae3312f425c84b11bb25b9e738917d1cd1553eb73954eae2f021473680831cc65bbc38d8e76919f0c1c1ae4675897a14b446f91250936448c7368675119e39cab7ac6cb1cd212d4b7a92acae2b40747355713830e427ab86c05b0fd241e443f801309d5518eb868dd90886113c73294631cb6020483c82772e1f0b7c72f5463868a4e4473183fb28c54e460419390ae1b016c0cc970d2e1e5a94041808108860ebc73192a51cb554861048211041a39cca908e58ae23173c348570f833258144079077048639640f496a50762399cb8680830102398c72d810f25995c3646090790fa200149e3570b810602147318e6d0a624ad2b52c2bd212a426400096a4ade30cf436a852d0e560acc244804705c603d473a86ef14165bc425a84bf213a39a4738917d035a397472c80e3041a0ed484a56f185c639d43a7833d0a5a1b54b7897098daa14b486090d9092e5c1e0099358ae0b5bbc73a97012e070b8c6ec570181ce0cf4b7fc4bd28054b9e118853500be03d495a92e720315946292851f1cda39bc0468f76a223142c73450dd8e9e1b34976832f237214b4291852f1cd639bc739806504625944002827d1cc60d2c9158f771cba3764888806f057a1f641d7883b21ba10fab28c74f0d9a0cbcb2882b8adfb0f8c8845111a1b220dc88856fb865e016cb7987e6a96f1b3490294b6add339bc362832f240a4bb403383552282147c29185211cd639dc73980652016397407e90191cce4e6c72c85df20394816000800b2409402e36282250a7e019437386d91cc239d419792ed201648ac06a8e6f01e2376426a96f92dd239b2b7cc0850a3a4502b74c53f044a0194976900b01aa03c46ec86e71cc240742ef90d1a1a23962805c6d91cea1b9c73086c506a60d343a08e671cc642f486c8837201639bc3aa9346a26739640c69132a39b08341058e591cb619a476a48cf8a3e5ba446788792182221c24b915b0026117c27b91cd1cd15ba619987510a3e1cc28e6c53b011a0ccc3a8851f2cda194c72d82150416084c7338e5d1cb25ba473086d50e62473415c56e980c20824b778e75069e0354078954fadd23762891c4631cda117c7348011000e0034b778e7506661d44073851f00ba1fa405b87e72246223442f87ff105613dc2ad86950e621b5473096f91ce659b49e1863f1cb61ae40e88e5f07d20bd47318feb060a553ab7cc0e70ea2156c19986971fae39c472e917d223e3762b7bc4972deb5bac43756f3916a1cd2b77c75106661b2c28f96ef2de3233c39a56ef8ea21b2c25d88c70dfd5bb6732875101ce12f4b748e752dda44e643787d922724ab2b76c6cb2dd7232437f56e98666039c25e94031cc21d4428f82d71cbe00ec03787d110f21ccab73c3330ea2039c16e82e31cc2397c36a8baf26b612c425c90d91cd239c441b917d2dcb0d7cb71c44f1cb91236116848d02f205cc2e7801b1ce212e42608e6f1ff23762246c081045a0184b708dd9035a06a47388e5d097212fc1058e6f1cea03d4171853505ca4ad472f82dd1cca398c1838e61065e038c84d90bd091a20cab70c22d098212f47388e6f2a43173ca03c53522b31aa4348512d867e148c25384a90b5e177c2e986c51ce639c410e8735259e22cc4684e35a5da1d343a78e6f1cca0d144734d6b8daa117c296849c9a0b16bc2ef94071ce615c4297821d2259330e29180e10ea247a48844bdda2b217ba5e9cbd31c6a12f47d34bd3896212dc7254a939ad63414a9086190c262a4a27fc4ff17a60f841ee8cc297a72f741f18c0888272904206841317a53c266778ca7083e320a708c5d10b8e1e0a2ebc5d70bba0a2a6f8cdf11c22062c7844df1833e37c286ac0dd21a95b7e9df82eeadbb406c54d4f038bc61e0a776d59d24e12d9e0b887a30bd128ce5198b671586048455b4b67823a047c5a34a33946628640918a2c94cf1b9c9624a418822105c2058b668a0706640c58f0289ff2a3452083df14cd13e627c8eed09fe39ba27cc50309f239b2b6dc331223d465e07091972c715b660c2815cadaf08342da815cadab147c34e84b90ab55b4e0b58632ad9f14bc46056cd80a6))) (q (ReplayFast.packedGroup 6 0x41f4851574b8a6e0d4c1d7808d01aa03ec732832f2d4a1b143688e750ebe1d1aba4c53722b14d560b581a92e9239bc9aa8e6707760f0cba58e6b0a5a5d36b2883531ced5d2e9048ff4ae9305acba4574382d65d0c0e080f51cde5d2628f851d2e8f39acba2d01d1cd95d0e05480b3257603dc28f851d0a42148c7328e6b1cda39cc73b900b2ca94d569aa80f503814d569aa81c0ae8302a405a851b098214942968e6d1cee023406a834d1cc609f415b973fa10244229aace5d02d6058c0b3806102fa0ebc059851b1ce2111c7668e6b0a4a14ac2968e6d1ce639dc04680d506a20d341a38e611cc6399413e908f212607a49d78e5a9d9b3b347fa93d12cf64d54abb871119955cf60d590fca567453495954b180c6441c0358e5f006a0a0c01e8033229a39a2906c17d033e43f47384869892e1b4490647c9a2fa39a40da86ab296239ac078910d2e7a39bc258851f08be017402f900f2252006400d8e5f21fa010472c8e75217e0b9416e8e771cca398480c886901ce5ce41da8e67078e12544cb82190f915cf633489a4a9634a9c2e593f70c75512602e851d010a0394a2484b92e6a39c473982e51cca5ce4aa790c31182430486c94b0ae771ae472f554f841208341058e591cb606b42e7810f02e95126072846300ba147404282e51cca5ce4aa7887d1116430c1078211041a082c7338e731cb2396c08794492daa5cde73881ad21f9512628e87511cee13ac31f94490cc64f6ab98c3bf1cc1553e28e84632182125c36280e500ba0214b9c954f1ce6084434d88c1110e3f5cb9887490ea202fc06087471ced553eb9c90c11e6e16bc86c954f041e08341058e671cb2396c95483af077e3984b4ad3dd2d29553eaa7969585c6397aaa7d73900ba021428e80e5118220cc23190d92a9d52c628e808505c6397ca588e6b2d2a5cdc72e5695ae325a52a58d2a70d8a1b84a58573785c6397c28e80851066118caa7d73905ba553c7308e77089e58349da835f1cce1b143a491beae6b021425d8e75096239a41728e652e725c6472e80e50a3e0174108869b0fce230483e880b2e6e5cd406089e8ae730cbc83f5737ae3239741088463010a12ec73a82e51cca039428f883305c60b74aa78e5f1cc239dc13b844f2c1a0cbc9b0835f1cce1b143a4919cae5309dc197851f00ba039c06085430a7a39cc73680852e523974108869b1182430c405888721825cc42588e6913d25cd60be9733889e0922b98c51f0aaa3cdc27e85bd0b6227a4b97ce592e5b06b47385729810a147c02e97192e5221bc860907d21860adc10d8217075e396490e8e5aae53118cb4a84970da239d2b6dd71900ba3994073803b00de1f4484b90992db6398419782772e020adc73b83af0a8614f47398e6d25aa3cdc10d82170b5e39649548e5aadb75c6473280e7007601bc3ed888d0fa2425c28d97290d8a5bb473b85430a7a39cc73680851e6e16bc2de85b11cb239c40d596a32baa0efc72d8e67042a5b6ab95c3071cc55ca628d80e7224a39b429e8e770ea219d633a855aae4f03c495d8dd92e3200ecb8b5723807648bab90c17b1cb152d680c94b4aca314acb288e72a71b4e34730818f2e465c8405380b1016a0cb4199815d1cc639dc81487d7220e37649d28e6f09723cdcb92c71b1cd95c8e031886d10e240a43ed93452dae056c0ae8e5b1cba000c0528219043602240358e671ce637641a780f105ba3ddc80c8e75236e39bab90d38d1cc2063cb908dd901be130488387d10fd6056c0ae801101661252b90c18f2e42147c25c80e7092a00348588e5d05ba402473a5721831e39bc9d280b30a5a14ac0ae8e771ce61fcc1a8965110ba399c9eac44508494e969ae8e6900920b7473a84bf1e6e1254736845d27494e360c7832f076a4e3413b93dd1cee4f5440f8823213240a443887d1268a5b5c0ad815d1cb639740088003014a086410d8089092a01ac7338e732e3237641a98f771cdd4cce00782b6a17f1cac99990bf1cb20b94732972102fa41fc9c6c3330a5a1b541da82bd103e208c8148871271a056ab90c0f113d239a422f97211ff2553c737572181e227a47349333008e397c8ad907eae370bd4731515b9ad61b54437907d26b542fe73b933301e206a44f48e6922b639bc1718ff91cbe006c17282dd22f239947308ed7075e35ac85f93dca2b75c7473b852d266603c40d489e91cd2117cb8c84952182222c2a282212e361d44073915b1ce2156c27c86950d2e39cc29d86490d1d4cce07885af266639640d4972113d2117c7345721844206a40ba801b1ff239bcaa7971d85ca3992b4ac4630a4a3cdc24b88691cee1b5483fc2dd1cc121a62d7886926663964110907ea66716bc07885b50b7a39c473981b50d564434928c6670c6941fe07881a902ea57540bc93330036396c1d7834706a60d341a88ff91cca399c7318e611cde039c13e907e90d316bc06885431ce616c42de8e711cb206d40ba801b201d010622f97190a3e4bb48db93671cca039c3aa96f70da239841a88041092a218c29e8e6d2c724944880486381e2017c8b880d51cb20894a5a40418082117c4348863220239b443887db10de2324b8c97171bb246dc9b3853d1cca1d54b4a86feae2f038403756958d9639dc3688e6106a2018c43887db21824bb428f805d01ce4894b8b8dd901e2035410482232186) (q (ReplayFast.packedGroup 6 0x4204037513581e6376401d80f71cba03ec73780d7017e08340c297691cc244d428e851f2ed639b473582d12caa0ebc2d7806b21065b6289ac0d701e6376407b8e5d2ed239840c2820d0076020c06080bf226a39acbb682d1075e01ac81787d1066e1fac733815d07720f042d79548a26b03dc72e80f31bb20614106808300ae03ec73780d7018202f425e921f0b7a59d42d78e730fa21f6c3ea88c1111a5d0419c8e671cee46fc3a491350d215db601880c109515dae28e851f0a4239b47358e730bae5952bb4c20d066a41dabb3c17d030a460e0b98e58a1eb0cb4183910b230643d2b90c5af0b7a5c82bb2c21b042e084472c8e5b1cba4874b6d8dd8aec70d3c01681150f0656a43cf82d0aec3425c3f5975d075e0efc72c975f83160572baecfe31fba39ac36286db09365d6e2618e74aeb34d1472c57578bbe39ca88dc52122355d5611896c90d2519461fd865104620d2c22083b920a30f043c147df87f60194118853f256a035c3ef8e6501e6376482893f3a0ee3982828c36d1fd51f7e1fd865104621f7c736901d0ca6177482881e68fbf4fcc1fd86510a7e08c495a80d700b2021428e87e910fe1f7c73891a72e2739a427e95c588c2139a3efc0d700b2147404280b7101e022c0c4869d0fbe09240f48443259a4a9400d802f2b714fce02c928b2b824a9c736802f1ce24b340c481e90fbd4e8673780e72e394c7e2d7833d26924c7c3668e7505c64fcc72f5349903e40a41da815ca63f0cf41da82bca363004400981590fe20ae286bc86d10de40a483e81592147003c15c4ed79116221c85795c49dab12f46ff8cd58d8a1b443a387611ce932c602f80f301a916ee1d783bf2e263962232c6631da909fe25e84c11cde1aa4738425582fa035c73982550b6239c40d58e5d042209fc25b84bd098611947348e6f1cea1a5407d8e650d72113c72f824921ae441a13fce7304aa16c473881ab1cba08442db85bb213245641d7817d00ae035c6588e67077e398488487d70fb6203c446827f1182002c15b427f8422035c06080bd017636bc6d8832f22920cf4737869b1fae09242aa844d0e4a233447c88d904fe1d6436882ba9963084442b915902c60ebc0be805701ae02f42238b232e9e399407d8e6f0d3646c41244b23810202b40008e5b08424e84450c3e90c3707a40ef44659ce609542d88e710356397484c915900ae035c25b84bd0986123c7348e6f1cea03ec73290a31cda3b5c2858e670ad65d3c3878a0a84ab39cc8ac805701ae186c12a84bd1cde4aec07d8e5d08ca39941088e6d010a4b54ba7832f2e62399a30dce7304e6425c060869504c6397410886770c7e186c24a8f3708ba117c736850f89ea143c734461b84c63974108805701ae030425b84bd1cd239bc07d8ff70ad23994736808525aa428cba783330d8a399c8ce8e7688cb21e4139915904aa12dc25e84c31cd239bc73a80fb1fee142c2b5875f1cca18fc3a48e7712060ccc7338731077e1b54730425582d6456484b82551cba08440be80d7018202f405d87e308ca39bc07d91491cca3984227965f1961119634d8d1084ab05f411a92bb04aa03dc1308263035612f47328e710d2e16c4591934919aa4d7424a88a10896119498f861aae775cec73a575381ae4422ba8c06701ee06dc8ac816b02fa03ec73780d701825b848de8e6b08c6449425e915510e239d43ed96752e755b8607d8e6f01ee397406b80c1017a39a427e960709921f443ed8861111a13942aa863f0d2a1a6c3458e72a14708d403381c102fa035c06080bd1cca03f48518e6b0ba659ec253802f08de05ec95893ed077a0cbc73050a3846a019c07e8e65089e070402b808502fa035c29284631efa45547348e752e961f443eb909721322184407849d092e16bcba78e671dae4aa472d96e1041639cc124866f09d53b5e1d783bf2146398476b82bcae9f083c19888c0ae9705f406b91072e754556261849722aa4422b9fc3bf1cce0d441de83c522b2058c0b3806102fa0ebc046853d01aa035cb9f8e710356397484697438e36398a846c447041e020c19b80b7211a216c0f4917f0842396c1f481deae83020c19b90c2ae7f035c046806702fa17c40e080f71cca1114a5887d7109e436c73a871b2e2b0b5c412515982ce01840be83af0a364d546ec91591ce25d0cb8a8e6b0a4a14b4ba08e6d1cee3984046835101a95c560b5851b095a01840b5935522b20704ba38e6f1ce23764054816702fa0ebcb9f8e770a5214bc7368e73011a5c5491582cf1cc15cfe36296850dce1b647318e611cea4cf426b973eae8f02a4059851f0a3a14842918e6b1cda39cc73b808d2caa579c8058e64a2b34d546ec80a9016a146c0b5817d075e4564737851f0a3a148c7358e6d1cee46f4b2a8e690d8a1b9cb038e610fa2426415e5159a6aa376405480b50a3605ac0b3817d27da39ac29591591ce54fb61d791bd2cf6129c73486c50f42482401e83bd27da39829aac1ad26a95c560b597471ce65c54033851b0a8a05ac0b1816702fa0ebcba5915903815d2e030973d25765d0473857478a565c52851c3bf1cc20f0c1dd816b02ce01840be81ab035a5d2472e8dd91ce6428c29585272e8d428e739821101ba14dc8a483af2d4a428c3628e6d2a925d2c7355149865e0cd473291491cc5428e042821101ba016c96a87e70fa2) (ReplayFast.packedGroup 6 0x39d43f287a91cc206a472c83b50be21ed437e8e6b0da212fc2da8d2318ae3454b6595508dfb19c429b87e5035239640be8e6125da482c80193d11cc61b142d78559217a4d2473282092eea239a338c0411cea19c48be8e710dfa134425f8e6f1cd6400c29984672a2d1bf60208e750ce245f473887a91cc239dc36686fd1cbe4d6c41188cb0e011f9602487e48dfb19c48be8e71008239d47308e770d9a0b7c732874f118919c60208e751cc239dc3668e6910d21bf473884cb0ce20b7c73288c58f521c0c462909910f25a1cb7990dd1ccd1bf673b88691cd2010473a8e610d9a03c40da8fd11cbe19c49ad84b5098e208c7358e6f119614cc35a86fd0ada1e9c9cf4fd1836a453a434ce69008239d473086cd0e921d343a78e6f1cca0b7c72f935b104621c446588c71ce21f2435a8e73200214bc73584b508be21a2463c4cb10c71ea43804671aca6397a2acc27d065e010473a92ed01e2017c0be81a91cb20ed4b4282b701aa207c1a9884f1cce111486d40418ab239ac02086711ccd156683f80f105c6397c15985591cce0cec1728e6507625834222881f21b240a44278837118e39dc90593cb1cc6007c183909d201e0d640d48e712742218c72c48c785c6397c2ac8e672c1a436441b881f109e40a41728e65088a0ec415992ab1cde231c72c829910c639c2463c0f105c6397c2ac8e672c1a436441b82e51cca11149558e6f0a66207c45982210352471484e801f1a09218e733814f031e08641e383e702ba16cc7e886ad1ce519c616e88631cc1010685f8e770032398417182e51cbe399433885372e5239ba00cc019069e088c078805f05aa0b6416e8e5f1cca39d497688c701aa39ac80685371cde010480496e6a01b4bb402f8e77236e1b2c3a78e6f245640342988e731ce239b43d484bf0b623cdca59870280330d3c111805f0032011c0248e5f1cd20b6416e8e651cea231c735845f008239bcafe8e770e9e5bd2463c05f01e2088c976834f01aa14cc73785411cee1d3429c8e6d0a7e39cc28d86f305b239943b680e7118e39c48be8e690a3213f42638cfc918f1ea426886970ab61c1644588c70e0946ce8d9815c8ab31564338520f868a088c079805f05be0b9472f8e7504ee4bb48c782bb2596239c41185411cde232c73b874d241d5d668be82df05ca1afa880d28b1cd9205e26784618952119c734429984320cc422282991bb2037c0c587dd10ba109214cc21901e206d48be9129213a39a472f801f053221649ea4299a15e4364432829901d216bc730901d1fea0b747368e6f1cea1184880429980ca086402c934502ba4ce472d817d030e062c0048003001e39746ec821f01e244a472f829910b2217440b90d901d2398416c8e6506620a5c1838e631e92146c29987e701ce39ba14cc18b1bb2061c72e80f102fa44a472f821927aa399416c8e6106760a641ee8424a7ab0cc49ea5685865a08241128223043e08847398e671cb6396422283ef076604042108859215e26dc8e18e6aa4171504078805f01164cac1a68e6701aa45c419d8209044a087c72c8e731cb60edc08091c30fe6217441d907d27ba397c14282df1cca111415e84210d8a0fa43a383030e920c141ad51c3a68a482c2d78e71201e007ca6d486385c6397cb06881f2052206c86382e51cca0ec485f8e772386398c045834d2d0a034410f822110c65d6472d5685869a022c078805f2d0a39bcb9480d4a3870b8c17a8e5ea2f34bb406a467180be03c49958e6305c6397c1728e65066a09dc1599179056e206c86382f48ab341fc29c85330a7e146c02f80f10446470c73b971d067a0b8c72f82770566016c73680851ce639bc07387512f0239a427e9179056e206c41190d910f6223486184e50ce21562bc0ce5f04ee0acc07889e9035245e472c82b720fa4d0a8e1c3532796150401580d4a31f4bb436886cd1cd6463c73b5179875e03c473083b51cb245e40d491c2ade7038c72e80e71cde029c06b805f217a0af415c8e6304ee022c72f83b1076a399c72c932b21f214cc73b96f11cd544b673b87510a46039c362832b01a616bc8968e5900b20864bbf8e610692398cb7992e0aeff086402c83b71f8e430c86990d9001e0afa7e3c00900163f1abbec75101ce0cac1a7834b1cc2398cb828e5f217a40d4467512d894644b2bbdc08304fa4d82bbcc32b06860d147308e6704fa0edcbbbc2bf0fe24d12a13c751284d5dd617887450e3d5dce3a487512ee315c4737576d841a083cbb5ce59077e399a1aec0830dce39ac02e86db1cea035c06080bd017e02e4bb58dd901ea03c46588e6f1cba399428f8755065a0c1c864835d042220f4739888d2a9e5b54738576b84f21b9c73586db1cea035c01d84c300de1f443e9976b102a39941838296aed703ec737976b0a3e148c73586e71ced5dae07b8e5d01f639bc06b80c1017a1fac84b803b0d8a020cbb58e6b097a486c46f97170b5e00443eb880f2eda02c419b83391cce39dc372976f1cb206142de81571ce60ebc8c5869108861a54124576f877e05ecad8c1112b615db602b902f11823964105820f1cb6399c1df92a8aed703ec737803b0dc239d426a97170d8a1f443ec909911925da473086e70dc239dc73a84d50e9a1bfabb4c279066a0ae2b3ac0fb1cde147428f85210a4639b47358e731cee11b42ef94daa103))))) (q (q (q (ReplayFast.packedGroup 6 0x16bc01e8feda37a39a27e8c06525da035495a832b069e0d147318e611cca09f48c782b91046217c8dc4c1b867a146c39a47f98d96130c60d849a86bb0a2473182831cbe00a401187f90dce0d74a5a8e6a8ff30a2473182831cbe16bc018802900461f4c73585bd0b6a39cc7388543203208c489a92192e9203f23e9c541095d1d4e19c8e77065a39941ae913489f7130c05a80a70656018c976846309f61b147ee82d1277e398c0168e5f065a00ec732806f0fa2425c24a85af0d9239642de91350d9f406473946c9845a05ea27dc0a70d9213ec73246c98986118c05a849710e21f6c05392ed065a48bc8848e63006a0a247ee86e50316396489f951328dd16de97680a7065603ec89d88e70a6e14c47358e771cda1b2c16c8dd909f70b4cb918e5e889b130c3688dfe87d703dc8b8427b80761354b8b87d9119209ec73b874d0d961bfa13dc0d10a3e00ec26a97170fb622343e887f9212e03841a1853d0a8639b473991251e6e16c42de85b70d8a1b3c36485af1ce2396413d85571fae13ec72e81ab07d509ee36280d1018200ec26a97170fae203c3e988150fa21fe41a18daf1b621d243a983eb0356397474f8443089a0df47f6830504f60a5a1f5cdaf1b6205d4b5195d501fe0efc72d92dd07d6399a74fc0e103325aca4f1c3510a8a0b7416d82d70db637647328e9f1cbe00ec4f18e6b097a5c5c3eb880f1a460344b6d85431cba39cc0cc8211089e1a6c1244d2386a21d1a4f1c03b0db615142a0868d1cd21324b8b87d121c2218417a8e630e3639b427c851d2b89234e3a68751118b39d4424c2db1cc9209e734845f2de91f2616c82dd1cca5bbc73a467189765c7a082c0191cba061c02f86710daa1b4473b8e75289239b43e480f31cca0cbc22793dd020a207a3e4c53d011a0d4c06a82291cb6461cba1467184ee006472e80e5030e083402f82bb103e40a4082815d02ae518c22785bd02020cf47328e73011239dc07990188b7f09dc9ac93dd057639dc195832f0a6e335473245b98ce239bc179c05d0032397410681870a3e03943888e610766111c08285b90fe642bc42e8851101a5d041f28243073e108c04080b706620bca211c1f91006214c7b384228b73006472e820d00ba05740ab85bd0012040473980b7011208ac198833f1cca39dc079916e820b006472e80e50a3e061c1068daf1b6240a4407884f02ba055c84f824307ca16f42df85b901fe0044082810103d2106473993af03f239b440388092892234c3e08e750d921d4c25d96f68e230ecc13b833b056e207c86c902921861bf600481568ce30ecc00c8e5d030e08343388e6104ee0cec15b9203103e396c814815d0b5e16f4739822b280d19c616e94a28997038c19883b3088e0a440c3820d060a0c848bb82f1106e20cc41c90af109a215c407909f07ca1084121839f2491010623a82910d7d006602080e705aa006436142998766396200cc0e705b2399416a8e5f053239ac00c8e6722fa1f9473881a91cb20ecc1adc5b527190a66073829905e70b64732429981e2010473a92ed01ce0a642658e7703521f9400c8e670e9e0d6c22282f286b739d473b874f06620d54734851b0a7e14cc29c8e731cde1db4736851909f20874263808513c6509a179c0e705aa397c00c8e670662088497680f100be03547a482c71cc6487418382791cb60d6c41382f289970d44b57429981ce006473380411cea4bb40788e59053239cc11287c90a7e39c489d8e650ce20ecc22284ca8ce3039c02f80f1044a4bb406a83511cee44ec73287c91ce20064733884d106e21243f5822504320ecc222818f2556057473785af079f1ab4348429981ce00647338e5904320f3c73b833f05b20a647328849076611142acc85708490f3e1e787f310a20a6607380191cce010473a82d91cca0ecc22282991ce2132e0c790da879f039c00c8e6725da03c402f83510a82035410f8e5b02020ecc8e140e781e2398433883cf1ce206d40738e6b2416403c8948e63003e00d472f827d23ea1b1485e881b102a0a5c18397591cc9039e1e78e710f9239cc8be8e690ce239840208e7525da03c402f86d1096a117c295849710de430483e888b217a398c1a684cb1cb208848b895fd0a7a39bc73693671cca039c3aa9638899739840208e750da20f3c738917d1cd212d422f87c91ce614ac24b886f20fa21b481483b50576003c4db43cf8ce239840208e7525da03c402f86fd1cd2132c4628e6f0a6e1c44735845f079e398c995834d1cce48ac8b88e731cb214ac1db9104879f39840208e750e2239ac3688671118a39bc29b86fd1cd2132c97680f100be0f3c0678353068e399c73285591a4642f472c882310e24f8c2d785b102f2575473983af1cb647b422190929a470edc8a5882310e216d49f143cf85e214dc1e795fc918b19c473080411cea4bb4078805f201239ac2a0920b1cc6231406a83cfa2e2088c10f83ce918b19c473080411cea0d4c1a38e671cca039c3aa83b1268e40d48a547118ce2150402092ed01e21c4472c81a922e244a41a382e88e23010437e80f10e2221a689486be8e233984338920b1cc61504976817d0ab239948c483471cb6087c65846fd8be219c473080411cea1f940d48e59076a1ea437e8e6f2012134473585412416119c73191f529b615643888e6518ae483ca5e46fd8082) (ReplayFast.packedGroup 6 0x487402b84911cce39cc3eb87d5101e21e472e80dd088e092486e8e9f0d2a396473782271cb6020488b87631cee231429790c2a22f034405e857090f3088414c8a6a8e6b1cd41aec0e301be071672e80191bb1028e85f87eb038a0824116822926ce39640808e6b0146056473b835d25711cd639a844f088a39741118e668e6b42fc3f58209222e20dc41c87d5101e12446ec801905aa397472f824910f21cd473548798d2a006472e83550412034405e93671cce114c48c8e730d3621e47378feb8e9215c248cc22f04563964080916690f3017400c8e5d0a561a64b058e71123216e40d68e588e6b1a5416e8e75217e21e40e2938d0d8a1b9c7f58e77014639641178e730a5e0ccc39a538d81a2033c16880310951445e1aa81c5271a4e7c73593a11cbe0bbc3708fdd1cc60cb488b53a185060b5c95c8e75104a39da9cfd38d1bb212443ea8057217e1fac0e28209019e4d9c733833106b24e7c16b93bf1cea1b1490e8e730a56430c0069154a73f0cc46ec8355217e21e442b81c50412397c1778493060e0ecc7318e591fba08bc36286db1ce6592473b538da17e1fac0e2801905ba0b5472e8e751cbe209473b93431cc63f8c735805d26ce399c38d8e6d010a1494ba75367841208b411482311cb204049d38e72a17f071410487d1101620cc2488dd900320b6416a8e5d1cca397c22780e304921a5485f8fdd1cc64d0e1968307213542fe16e8e7505b2399400c8e5d089e038c4128e770d8a1b9c3728e6b1fd6241cb2c8e671cc608b4114823126c6396472d8e731cda16f4ac64feb81a202f43a487552ee1231e4638e68904b0ccc85f4491892239d416d82d71cca397c06f91068923124473282d31cbe00ec93293c700e2397426182211cd6396437380a31ced12460e280d1019e037c9129109220e39a426b84c31cbe39c473593bf0dce46f473b85d3014639620e2c2cb038a376424882d305ae399473a80df104a1f4491291091cd213542618feb1cdd20960e284911bb20b4c73283af0412215c3f584cb27aa399a248c1c51bb20b2c1d78e5f0076209473282db1cea49943e887eb09961242932c06b00e2038426784c31cde45c67348feba00639aa248ce67038a397c4128e6505b639d46ec803b075e08243f58a6b1cba037422390dd278e39643eb817102ce203c427824921b60f9c34a849094d7088410f8e59213e396a412c1c51bb200ec1d7820901be01ac3e888570fd6132c2498e668997088c11682291cba45c472c449381be1114198910b08420c141838a6a838b0b2c1d7820900320b7416c82d5038a397472f8e59014639dcb0c84930376132c3f9909f02ba396c2d78229258a399c2dc8e6a8997028c73b8e65089e038c72f82cb05860ebc42e883b104a399c265922727be29ae73183e91fd5209673280d1086a46743a48361104a0c14824449380323974732844f1cea082424985af02ba1fcc42883e714e21be4532449380323974732844f01a2124c72d82290456114c7398a6b0b7a24562568e6a8927006472e844f01c6040c84f90f10fe61a5442883e721b612463d3863b1ce1071616a926505960ebc00c8e5d05b2399422780e31cbe0824068822d044e597c1de83c502e2059c7338e5b040e245451e8a6b143e552448c8a71066239ac2498491215a488c149829503894cae0c58dd8a493061c72e5231ae3a39d290ec22f0462089472c90dd1cb9483e110819d1cb9482e459886ca3db39c40c6819b044239728e1c1991cba08848dcc18b1cb146de72c8221230f066472e500d8a5a14bc2948e6b200339ccb4d8e6c8ab316f424d40a38146088c11482311cba396c7399001010206148048dd881470824733833f0146006416e82d91cba39d473284490e9e038c1d9835f0ab220ca051ce671bb2403404080010012028c72d821f1cba061403591778fa21fac8b3500d9bb2062c6ec8e67067e45dc72e821f044a396c739852f230e00ec72f82d3201a037c7325187844a39cc297821f0202396c19f80590412034405e907101be03847328e6f05b639d41d991670fe640a442e87d72462109c0388e6307d2135c14495991ce20dbc88751779bb2399c19f820901ba437473a82db05ae399472f8449220e0ecc2ac87d0a00308a41188e5b1ce6020480090098a5e0b7416c8e751cca0ccc3a780e3089e4d0c41d835ea00308c4739852f0452396c040820901a2376406e88c52b7e400473548c586664024462513f8766399a882c6b91cd1437673383b3227e39dc6ec80dd0412437472f803b01b601ac72d87d104561fac73996d90b5e16f45338e6aa1bb44fc73b8dd901ba399c8828e6b098643748848e730fa208ac3f59171a232396a8b7cdd91cce112419880dd149e397c01d910b060e398c7f18fdd1cd61b1438d922f1cd944fe6ec90091cce0ecc73380dd04121f7442e90a8a20b293c1d78dd901ba08d40a78e6704121b9c1698e6508a606dc3ee844914e220ec42883e70dea4d1a86ec0dd0412130c2de852b0fc60cc41698e64a17f1d3c1af5035ab52129a527c235029e399c1698e6508a606dc22483b3149d4036081808104120ecc853500981a202f406486f31bb2029c19c833f0666398c7338e65265608b411482311cba39640808e73030a0b4c72f803b00d61f443f583ed275216bc73591bd0d7d400604092d722ba)) (q (ReplayFast.packedGroup 6 0x10473080e7043e08941118dd91cb639cc73380e10b7a23f2122c0a31cde147c0208e610b6a091472e80e7043e088c6ec8e5b1cce038447e42458b6a028c73784b90a3e0104730805b041236c4072869d03120a5c3fa90af10e22234451880d092a126c96c85552daa18741228249001a1c9420a90c3065e237214bc18900823984b6b936710f1028e14b87351cca028c6ec80411cc2124472c822d1cce5834b8744918b7e028c6ec8019052e1cd473284911cea010473080bd029e0ed40dd82df1cbe09dc15d8839102b007c84e45bf852e1cd473284911cea028c6ec80411cc2034405e82df1cbe583413b8e67045a39641da82b7057616fc19e86c5107239ac73b801f095a1d8c03d8570852f028c6ec80191cba01047308209103e40a442d82971cb2061c8d683b51cb608a4733833b21510a5e2488e75014637640208e6101a202f41168e67052e39c443486c50da220e4735801f095a05a484e4297808239841168e670676089c72d80a31bb21cd473282df1cbe09dc40f885b1036205400c8e5d041202f406781ad213a0ec422390b7003a00d42108e632cfe0a5a434c81f109e208c2488e750146376400c8e5d00823984434916b02fa0ec422390da90d3232c24888c71ce91cd60518dd90032397407184911cea0104730820901a202f448c85710d2a21a40be87351ff6437473384490492203442683b12d0e1bd41f350dd82fa1a5400c8e5d01c60104730822d04523964080844f2d693fee0be80191cba038c104881f101e5cca434c0bd0922028c6ec916b10d120e636286d1107124663a4873490733fec73547358082028c6ec84910e6a0d5417447358032397407180411cc20cbc10480bd225205f4227835f106e20e485790d9101e092439a8e730d3239c40d68e59076a4ccc0ab47358462246473344918146376400c8e5d008239841728e65065e038c0518dd905c6397c00c8e5d0082398424881871cb208b4113822f21ba399c72d8e7321b202048db92d28923010473090f71ce646dc39a80810012396c11382291cb2399c24883b723d943de87b822f1cb143de1158e5b0462399c0208e61076e43dc8f6c7f123d946de29591b71cd547b60208e6101465a546ec4735814637641718e5f0082398402d8209016e1f9c814907d21ba1cd472c50dd808239841168e6707624f7239ac0a31bb20b8c72f80411cc2016c1048491020208a43888e6689230104730820923c9028e0208e610146399c11682291412396472d8491205246b2248c4911cea028c73382311ce6282411482231cba037486e8e6b236e396c04080411cc2016c10487d7220e397c39a80b6a36f14bc29391039cee440c7364735808239841978734a1bb028c73382291cb602041118e5d01ba08c4739822d1cb2040450484911cea010473082090a5616f49d49395205239943eb910714d70b8472f40a3892239d40208e610412034405e833b14d63964113822f0442396c7398e5d0102037486e80a31cca1d9422391b71016092434a8570a36f0104730805b04124b544608e6d0a5e14ac73b8e6b220711b49e540a3a1ba29ac72c82211cba03741138e5b010208bc73984911cea082406880bd0892028c12486950ae20104730833b00b608243a4875f120e39dcb678832814743745358e590442397406e82271cb602041178e730082398419d805b0412202c40788c12c0a14ac36280a31cd543768db8a6ba386010473083b70676082486e8a6b1cba037483b50dd8fe641f40208e61076e124473a8209270a03a406f8e5f0e6b0b8473244918082398424880dd1cba088410f82231cb2396c73383b7238629ac90187f32052001483e87d724ca1b14b4144918922010473082090e6a39ac36884c32c9e0cec7338a0926ce42fe84191088e6b470c39a4a09844608b472e81851cb11cd685f8e6d010a010473087351ce6124410480d10192030c5048e7121ba440c883806b1cd2397c01a8005237a119c801879f0b8e1b143c1907926c2312419a8e652586398a86ec085008239843e887d50fd64b4c733822d045239648d68e5a9413010473087351ce6135c88487d10faa1fac9698e67045a08a472c8e5b0b66040450450bf88da010473086f301a24a2c81686c5217e39a401e84cf00de1f4484c90bd1cc61c6c37650bf8a1654fc462c65f2651124606880bd0152231473b87351ce614ac2938e6b1cda1244267928b1cd2142c39c856e8923231473b80a90e6a39cc2958e6b09221f442938e6d08da442403791ed006a00f4734901d0a1644f4a9f473580823984104822f0462089472c87351ccd231605480b500823984104852f201a39cc11782312266399a43cc3b71ccd124684c87eb016a010473084910d8a42f415c82bd1cc6003c43c8e59076e399c11182311cba39cc1f685270b5e5d1243cc22f1ce6149cb9244918fd602a40208e610412124473380a31ce608bc1128e590e6b4fc472e4491844608b411482311cba39640808e7307da149c2d796551cd9028e29391008083028c0208e5d003208848dc8dd88083028c10482350922376416e82d9030e39d47328e59089e038c1168227045e399c2298e5b1ce602040208e6f0a421d54b05876f137d01062488dd905aa0b74051817d22d639a40208e5e89230664051c209217e1fac39a8e6505b60b6473a8dd90146) (q (ReplayFast.packedGroup 6 0x28c73580191cba038cb9c82dd1cc2113c0828e7725ce1d7c7338571041e583434a9665103d041600c8e5d089e09dc071805f00824d6440f90d9101e20dc9a1835f1cc65dcc95a86951cce083c12440a38032397402f80410a7e028c017801f043e39d41728e6504563fe408281bb1ce2113c2ef8ecd02f508ae1728e652e72006472e80e308da39b404284671cd211bc01780411cde146427c851d045639c434e84c50aaa2714444888710f62304ba784e5041a082c733863f1cb2396c8d785df02f651c4ae6422bae72006472e80e3254e553c36c86e11cee39843a8805b2225087e051846d1cda02142338e6908ba00ac29f80191cba017c020821f1cde146427c80e10a3a131c53c822b254e553c362822f01e644ec65891451cc20cac9c88e62845f271473780e10de6017c73287552c1633f4733876d00f24062115ce6f098e038437980191cba39c434e8555111621949e28e5f05be39943aa876f19f9087e051846f005e14fc00c8e5d00be01040828e71043e39648d785df02f63b3495884470776399a10fc0a30082041407a801f213a00640a781ba820b14fc2e586a9134a196c34540a38a7e006472e805f0082570425385af0b96177c7388e590146398437386e11cee39d4976821f020a39bc07a9632820b148c082421f80820cac199822a820b083402c80e10d3a1d342688ed70ab5028e08280a31cde14fc00c8e5d00824bb410f832b065e08ae6588e64843f5704362853f094e16bc2ef8e59041a039c73380e127224b5c73187df1cb5041600c8e5d0a7e129c2ef8e59041a16bcae086c5016a0ed48d940e7876e4f4cb4140a38032397429f84a70bbe396410685af2b821b1402f804101ea028c73b92e71cce4bb41db80d502ba0d343f98e63015b41f499e40a38032397472c820d263d010610480411cc2028c73780e101ce0a5c6ec80191cba02b4739822f046208ac72c8e671cb6040419d83b7010204148538547043d04160568e73045e396414b8dd9003239740828e6b01a202f40be8189213a39c400f91a4815b0a5c6ec80e7014639bc07081051cd60104730820901a202f4290841502fa44a484e8e5f003e01242548e690d8a131c05693b5246110560518e6f052e376400c8e5d0d36148407080411cc2016c10484151cb208b41138e671cb60cec04080b7101e111c1244415814639bc29082971bb2006472e80e1020a39ac0208e6101a212441148e6706760edc20a86c5095a4a2c2d78e6d010a42c2248c0411cc20a5c6ec8491065e399416f8e5f04ee396c0518e6f0032397434d8521020a39ac10480d1076a46b43f987f520fa22dc15d86c5095a4a2c2d78e6d0c8219da248ce5b010204040518e6f0a4203840208e6104120ed4853429781ce028c73780e1020a39ac0208e6101a2134c26484d51ce239a473a868d237a469c36286d90b5e174c7398e771cb246dc8e1833d2efe4b5c73382291cb5039e0518e6f01ce147473685211ce6041473582972d3639c214bc0411cc2028c73780e70a4239cc1188e67045e39641db82251cba08ac08080e10d3a062410fc44721e1039e0518e6f01c2087c0738e5d052e37642488e67045a39640c382311ce61a6c11481011cb6010473083b5235a43c43f9844f20fa399416f96a91cbd12460518e6f01c2087c14b8dd9015a039c72e81051cd60104730805b0412034405e833b016e203c20a8e59045e39cc34d8447049205f424885d3102a129a248d20f1ce110560208e61014639bc07080ad04120cec8b440ad814639bc07081051cd6010473080d1010a02040568e6d1cb611b411382291cb2399cbbf82b58b5e129a14bc0e71cba028c73780e10082398414b80810002002472d822704523964733818527d2484a14bc0a31cde038410f80411cc208248a0833b1cce08b41148a091cb2396c88487d10fd646b20e2d1051cbd039e0518e6f01c20104730820901ce08841118dd91cb250d473340e181c203940e2421f8d8a087c6ec80191cba041473580a31cde010473080d1017a12a4256928b003e119c23785af1cda146484e808509fa05f40b48e5926ea399c11482311cb61954739864119ed087e36281051cd60824068821f09524a2c2338e6d1cd2021401e911e843f0104730833b056a399c50490bf099504160208e61020a39641168e670676028c73782211cba039410f8dd9097a147c3e186d51cee028c73781051cb2088472e80e5044e396c04082090082398402d822d1cce0cec1178e73043e376425e911b0e92034406782458d8a1d1a10fc0411cc2016c0518e6f020a39641108e5d01ca147c1138e5b010208241168e670676430c86c90c1017a087c0d68245213a0ebc02496571cd216bc25891d0843f028c73781051cb2088472e822f1ce61a6c73886b7043e12e42d88a7f02d2344210fce71020a483c72c4105814639bc28f80411cc2016c104821f1cba039408285bd1ce608c41158e671cb6040419d83b70102430c85390d902fa06146ec82458082398405e912901d2397a082c0a31cde087c72e80e50a3e091473382291cb604140c392d6820b0104730832f1cca091473380a31cde087c72e851f01ca487c6ec80411cc20b7c72f83b5020909160518e6f043e397428f80e5243e37641228e710082398419d977f0da239d417185b91cbd087e0518e6f0a3e) (ReplayFast.packedGroup 6 0x37640c284c3221116de1c983af067239dc4d28e6b06e202c405380ff0b6e39941988e67077e0f043c18e59022e396c76b8dd905ba3bee16a86bc9daf062c0ab80db205200ec3eb8d119cbe442416b975a8b6f010416982d905b6397c6ec8e75002216dc7374339934a39ac1b880b5014e0cac016872b067e0ccc7338e65067239b42318cf9077e396416c82db1bb239d40c586cb22a933e673582d105a61b1419082db1cbe3764b918e7486730ccc73283391cc60cfc733872b134a39ac1b8832b004e00b40208cf905a20b4c19082db1cbe376473a93630b6e10fc87494411cde0dd413d91ee99f30ccc732833f1cce0dc405383af07260efc1e087831cb2045c72d82d305b2397c6ec803b0316036a4d2c371183639dc19f89a51ccd306e017802d25721b9c1c98c1a934b009c195802100822694736853901aa0ccc7328cf906ea55ba67cc9a51cda14e401783932069306ead487d294130fec72d49c58042009c07a9164934b0dc4271802f123239dc37391f492331cac38e48b782be40ac79b4801897a5cd46ec43719cc20cd4731833b1cce0dc41fd802f004e008400d8c49123200b44008e732eaa162ca1685e10231200673083351cc60cf473b871b1cda0cec733837107f6396c1f4832f1cca009c48c80212596397446e8e6f016a02c407f802f0d36190496e880110fe22dc275867708c616bca6d8e6a86e339841978e650082009c19589190676399c01080d5066a398c016904906e2494a48cc0211cc22374737832f1cca0cec733833d1cee029c19580ff0082150c7398919088247f421e83af07263974221869b2b660f0cb2d8e5892330cf473b853d1cda150473584630a8639cc19a8e630676399c05a80ff07d20fec72d864125ba200443f84ea91bb0cf473b80410a6e4522463c17d02e9228e1448031095214e439140298d9a0cf415c882310be306a011c6c50e5600c4016804101c2008c72c817b02e64cec252879f02fa0a3480f828b2a2e398c72f8e6105ca376446e976880471b1401182c51cc1008e45180e104ea00a40118041067a231c04180851cc639b41a082850a72397c65880d51bb203dc72e82b9030a237684c87d1220d231e19e80590a46038413a90c321b20ed415f48a38052008c10d820d043239cc72e8e670a7e4b2a43cc33d0b7a1b54bbb461b80b2016cb988e588847148c29685291cde39ac736808d11cd01ce0c2820d01fe000c080861b210d00461a8803b01c2010416d8e7525da1354211806f22761f443eb80f706f20dd484b87eb101e39740cc80731cb2222400888790e8d01ce72e819901c201044518e67041e111c74f8073049239cc73886952e21228e1df956e91133974106916702ae399c1d7956e820708643ea805901c25d04731808b0fa2425c02080090022000c08188c106760cc47308e6505b2376443c82d31fba0b6c72f8e7508460ebc89d839f01ee3972211c54104f639aa1cfc7d7109e1f4442b8219030a111c8fc83e5073e108a43cc6c50dce237c7354869807621961698e5e9073148c19f90c28fbf398c8f58e668e6b03842a28e6d09f214742aa46fd80323974738869d0a8a1874732866d04221adc29080e10dfa11b494593cb0d8a1b9c73a8e6109a227449da46fd8a8a150473686fd1cc21b9c25484671cd2146427e84c519f11bf6042852101c2016c19793b525aa1b1444384a908ce39a427e84c50aa918762a08041068e4bb465844bf9cc209dc7359359103e208c86c907d205221c425f861d1ce616c42de972e8c3b3984735827726b2207c81490d90a5a0cf40be805b003239740828e6f01c216fc73881ad2a9e396486183b50df916fe0708e611cd609dc9ac8823111a006472e96d50ea21d3491844bf8a5a0cf436a817d00b6006472e849d0936003400884bf1ce6041473780e109721f9caa78e70897f05f400c8e5d04224ea48618e5901c606b47328e7105ca12fc73a4547868e439a272d7411cc5132e06e819b00d9124639584890dde398436280191bb21304296819f08de4d6c535446f9046426443887d1092e001c03844158356433a190c2e505b21bba14bce7504f6397a117c44301c2114472e821121163a7a10fc21f04570b6c730421f85ca3764362851f01c2017402086d51cee150c1a391bf1cce087c8a280d51cc6022413e90e31cb5087e19d80611cb2086483b4105814639ac00c8e5d0a6a03d410f8e712a9e1aa42b8822b003239743b28e6501c61d7c73b83330a5a0b8c72f874901ea017402f8041020a39847a48e6301060c1c86441058eca39943af8e7706660b8c72f80f5020908ae29a80f5043e39c4354857100be010497680d504560d9c732422b9cea08ac29a80f5043e39c4354857106aa1da2115c05f0a6a03d402092ed01aa087c73886a900323974aa780a31cd60d441a68e611cc61a4436890bd0b5e173c9a48e58843f03d429a80a31cd6006472e805f0082087c73a92ed097e03541158e6501c608bc9738351069a399c7308e63041e112436890bd103e436440788370492596434a8fea845f39d47358e770d96399402f80f500824bb406a822f1e920b541648e630642397c1838b84845f39ac73b8e651cc25bc4174422b80be14d407a804125da035473580191cba44ec8ea83471cc2399c77d86ef06ca111c65a421fae3a0b8c72f80f50a6a)))) (q (q (ReplayFast.packedGroup 6 0x8dc73594032e02130413f8e6f1ce255042e7865b2ced08de0208fd10bbe39d481284ae839f043c72d802f046e124473581cf042e46ac73941cf804e0084020823701aa073c72e92bb078639dc1f58e650ea2148c06b83711cc2043c72d80810dba5bea0e7c3c31cee1f1c0e746e38bbe3fd236ec4911cd608dc01791c6839f043c72d820b046e1244735802f238e0dc4730805b021e396c0408339004e0084020823701aa035c3f388b5092239ac1e18e77039e399c0898111005e1cc43c18e350bc639d436e84ae89230f0c73b80270042010411b80d501ae0dc4730805b021e396c04083390daa14b42488e5d04161cda248c0d700324aec246d719280637621e1c11302221e0c11b848d0e8e1d24020810f0222044c0e78e67092239b4013802101aa035c72d833901fe0f0c220843f07d2110c1b48e6506be20d43fd92dd1ce61784baa448d8082043c0888113039e399c2488e6d0d8a1b8c2468e6a89231c6c2488782891b009c0108041046e035406b81cf1cce0dc4730810f1cb60ce407f85250ffe39cc246820b1cba006495d97190f863762246c05b010242543f3964f075e41f424647ff80b6020410b9095016e0ebc3ff844107d24b72248c3c3279908de46881cf1cce0dc4730810f1cb6044c02080e10cf239bc73b85330a6a14c47358e730caa39b436a8641046e376406f80dd1cca397422884151ce213042488d18846f396c0708e6f0a6239b429a8e730c8214cc73b80191cba081c0718e65046e0b943774237803239740718e651cc2038473785331cd61b54595823705be2a8c25f8e5e91a3146c1b88e61021e396c19c88d1042e082c7398e5d0a8614fc29a80191cee39ac7378dd90daa5c643e148d18a360dc4730805b021e396c040833900361f9c86187e920fa430443f87d31cee234429c85311cd639bc36a97070a36030424b88df09723764b96909c91a3043c72d80810672146c1b88e6100b61fa443f871d0fa7146c2a085430a7a39ac73988d11cd9073e1b88e6100b6043c72d8081067208540e786790fa6146c2a085430a7a1fa47358e731cda21fc468c64112091f4e0e78679021e396c10a83711cc202040898111067201043e986c50dc639ac8588e6311a21c6c7398e6d0a561904b8650b1867209f41f790bd2083206c781d0c705ed23463c1879f2d9242c23e9c0270042010406a81cf0cf2043c72d83711cc2044c088802f1e061f4c8208e6c8fa700bc0e787d311a239ac33c810f1cb6020419c821506e2398402d81110226009c010804101aa3c0c3f4887f08c60104275863f0f0642c62f086928fa7073c33c810f1cb6020419c821506e2398402d802f0222044c01380210082035478187e910fe39cc8588e6d0c821e0c27584631cd6178c3e950b19cb6410602d871b2b12398a781d0411ce614ac7358f030fa5410602088d11cd6147c73787470ad21e0c2f0869091a3177c3e946798042009c02080d701c2035429b8e6e839f043c72d821506e2398419c80ff0042009c0208e772082035c07080d51cde14cc29a85311cd639cc73686d50c8242c42d88e71039e2344b2441cf81c239bc29a8e730a6239b432080a90ffe22cc0e7867903d21a5411e94051cb942c696d920b1205410673b810f1cb608541b88e6100b6020419c90b120821f9c05b90c320fa22cc86090c90b5e437473586d5093a004c8a150dd8b5e043c72d8215005e177c2e98e731ce24b3c8ff8e6ea193043c72d8081067208541b88e6100b641043f388b5005e432473990dd0daa12ac73550dd86725922864c3711cc2043c72d8081042a410401791f1217f39ac36a93c8a0830444087852f0a5a14a47398e6b1cda4104b2a50b19cee0dc4730805b021e00bcad8879f2162148c2968e6f1fea39aa858c6c51cee396c10a908b81020ce439bc7e7116a1cda67cc1110f051f1e088810f005e14bc291852d1ce639bc73590411fe91ba629687c91bb25bb425e82db0f8e1b2c73a437186e2044408983c50f050dc60898111005a0b441b88e6b0b6f1ba43c143718226044401682d1297239dc362810f1cb60ce424485b7064237648458371042e39cc29d85351cda39bc67c96eca11714b407080df1cde3994298853505b639b47398e7508c619042619147092d0dc6a5c83211bb239dc296805d0d8a02041b8908a864339dc296805d0912020400c832105ba39747328e750416113c07187e7107620922dbc113022200b416894b91cee0084013804101aa16dc6ec87c901ea39ba2dbc0270042010406a80d70226044401682d1297239dc296805d0d8a043c72d808106720dc42db908b8f8e41c4261803b1df739d44d2c2d71cbd16de01380210082035410b820b1ce6397495d92c72dd90dc6020817d298205e219cc02d06560dc419c8e770b6e0b444d28e590222044ca5c49a5804e0cac0108041067239dc01683710b6e0b443a180d50db639d439c89a51cd602c407f8efb205637640c5903580824ea40ac8e730b5e16d43488e710d561aa407e8375111140ae00c82d901ea01e472e8e651cde061c3aa84bb15053fee02089b702ae057c73985af0b6a1a4473886ab24913bee013832b0042010419c8e77005a0dc42db82d10e86035436d8e750d8a269473580b5014e1fd481488710fae3b5c25d8497000e01bc77d8dd89daf39bc95d80f51cba) (q (ReplayFast.packedGroup 6 0x564735810f0042009c01680410a3614b42958e771ce60d4416880d5072604642c7858b2abd056e0e18423069e38d40878e59042602040ac8e6b00b20ce468c8e7702b60c8429682d71bb2230472f87d10316441a68ccd191cde070c211834f1c6a043c72c821302b239ac07f8021004e010436d85372bfa39d406a8e5d1dae03d43e88dd90fd6061481a4d198596346473281c308460d3c71a86c5021e3964109808102b239ac02c83390a3e1ba43f387e91cee20ec43886db1cea12ec3aa855906be39cc221918a9a33070c211834f1c6a043c72c82130102056473583391a3239bc16986e905b2397c73b80111bb134660e18159021e0084013804101f6151c68c4e3582b2043c1ae86791cca346616d815a8847108c73a8d1906ba212268cc10f1cb21b142118e750db639dc02c81591cd614b4109908a839b0564735810f1cb2020410980ff0672434c2da8e710b7a39cc853817d00b21f9c42e87e10ff607341f7917f03d2488c22190eb1cb9108e73381c302b239ac0878e590042009c02086f302b60d4433c84230a36147c06a8e6f25763b5c07d80f51cba1f447328dd90fd644640c283af22dd108e087815903861bcc0ad83510cf2396410980811cd6016419c80ff016e40a414c82b5936e39cc2a18ffa82b75104375415982b6056414c8e6682b3043c72c805902b2108c15a8e611a32396c109833901023f443f388b50dc239d43738e770d8a010471a87309fa3108c15a8e6105920084013804101ae038406a8f038a6639ba68cc115022e16da60dc10f076a3962595c34506963994731835d272112468748e5a856b043c72c83b502b505660ad810f1cb20ad489f81591bb2146c01080270082124406a92b506a61c7a248c0f5014639bc2908e72856b05646ec80191cba043c0c38e5882b3043c72c818b056a02a4059851b08461b140878e59067203fc0179109094e16bc0ac90292c0a398437386e11cee39d48068490856b00bc28d80ff0166043c72c87d10fd60ad40ac4aa39cce4ad473149c5821e3964010802700822712211c02f084612a24e2d1d501f6399c89d83b71cc123463a48751237e39da2abc03d01c2465c2ab8e6d09ee4cfa3ffc3fb1cc5108e0ad83af021e396401680d305a20afe1da8e6082b7056c29f8e73021e396428d821b0a6639bc07080ff067214e47368085214e05f4060801b213a4caa0adc10f1cb20ce4017801b0082129c25485af0d8a0afc737815b1bb200644e280f51cba427410682c902fa46cc730415b8846399401784a70b1616bc254810f1cb203fc0ad85cb1ce6086c0af902903160d74362810f1cb20ce4b028e610b6e1b9c08a8e771cb614bc96b415b884639941ae802f09521b14253858b205a043c19c8e710bd206340ad90290fae581473086e11cea135c8844423857e39bc0108027008203ec2a391450e3d0afe01784a90d8a129c0878e59067203843ff8e730b9639c44828dd911a2056c0c684d31cca1fcc814842320fa1f5c730806d000a0afa482c0190146062472e48d1805e129c3ff8e730b9639c4087815b2052063426987d70dc51ffe070802f09521b14253858b0b5e043c72c833901fe086c29090d301023f1c72d8e61022a16da371c35d22111b768b08e7488470104371834308461b723f8c7f100dd1ff635087f1800a0ada0adc10f1cb203fc2d785cb031a056a3e3d20521291b8e0878e5901fe00bc3718343068a0d047308e671cc6129c25485af0d8a4ce439bc7f126791b8e0878e59067203fc0178021004e010406a88e71962035c07b8e6f1bb239740c2820d02ae429c814808100021f5c72d806d022a045c26a90271ce91b7660d8e768533043c14c43718b6e12a211bc53f0a7239cc3208e6c842b0b4425783af0b5e4d120e7c7fd21b209f4089c3b7056d043e0e781131cee0d4473083531cce0d3473191df039e044c73b83511cc2043c72d83531cce0d3473183ef04fa0ce48204113839e044c732834506820d0c7338e631cc2085440d82370d8a0ec499e4237842a206c0e781131cca0d0c73083451cce0d0473182371cd60ec447d4237839e034c8ba4215821e396c0e781131cca0d1473383411cc60fbc1a18e6104fa0ce47814113842a39ac0898e61039e034c01782c9095108560898e61046e376402b810f1cb6073c1a78e670692398c1f7835d042a020419c852d0fce20ec222835d255e209477d4237821e396c0e781131cc20d3c73383491cc60fbc73380191cba11241ae92af05aa397a089c35d042a073c069810f1cb6020419c802f046e39cc29781131bb20dc473591c706ba4e44731834b2792399a1b8c35d0daa4ed472f97052de239ba089c21500b6043c72d80810672430c86087e720fa01040898e6b0daa4d6484a8013000a0ebc24e90710b5e05f40bc4113842a043c72d80810672073c0698113022200bc020837108c2409c8e28e750ba6124626b8e7088c3450488f86c5078700f42304371805e05942534237805e08dc291852d1cde1b8c735423780b60d7410a81cf021e396c040811302220ce401787e720fa08dc7338215021e396c04081cf01a600bc8d590be846f034c05f834b1cc609f49ac82371cd508560e780d3017e043c72d811302220ce40178021004e02940598217041608547398e5d1cce406400c92cb069e39dc6ec8e651cc2) (ReplayFast.packedGroup 6 0x194ca048e6c822f04541a48e6301060ce41a18e6506ba043c72c8059069e399c10c87e910fe034c0e78e7302b6396c0ac8e6b022e16bc2da8e710d561cdc80b81d79cda18fca0441178032376408a83431cca0d740878e59069e399c10c83491cc6020c1a88e77017e073c739815b1cb60564735833901fe21ac0be818d221a5bb40eb8fff1cdd04560e78e7302b6396c08b8115021e396419c80ff0042009c016804104d210dc14b8e7729721f4c2a182d101aa0ebc869820d0432397473397632abe1a440ee826708790a5e21b8299039e39cc13481591cd6043c72c86791bb2487c14b8e5c8dd3062c88442978cf237640ac8e6b0042009cb7682d305b60a5c96344378532073c739826902b6396c0ac8e6b021e396419c85af0b6a39c421b81530f9239dc33c8dd9030a397435587371cda021437447c9821e396421b815302aa073c739826902b239ac02c833901fe1f4c2a180b720523fea21bc299039e39cc134815b1cb6045c08a810f1cb20ce407f802d086e376400c8e5d041a19e473b94b90fa60b441d790a68cf305643e48e6a886f0564735810f1cb216d473885af0532073c739826902b6396c19c80ff005a19e421b820d1cba1aac32586888feb150c90c47378a765aaa33cc1591cd612f40e78e7302b6396c0178041010a0004736806d0a76194c27a87db0d1613dc44686950aa910de02c90a70fd245741d78871000e0b4436288de8533073c739826902b6396c0ac8e6b021e396402c83390042009c0208e6f245614d472e80d5041a03d46ec8185053216bc2da8e710d521a2c3298e6d010a23048ae87d1007a00ec76b973b1cd10ad635c8e748533073c739815b1cb60564735810f1cb20ce407f886b0fc6021425b8e6d1cd2194c7fb42698042009c02080d701c2035429a8e6e839f056c72d8117022a0564735810f1cb200b42de81cf1cc209a41a78299075e0b44a5c8e77056a0d7473282d305b60b6472f8e751bb200ec0c587f8856b056c72d826905320ebc01681cf1cc20d3c1688117022a52e48748e63010639dc362810f1cb2086c0ac8e6b0b7a016419c80ff004221ac3f486e910e239bc47b8e6d030e42cc72e4299839e3984134834f021e396410d81591cd616f40ad8e5b022e045419c80ff005a26dc3fa88710532434c006849d0d8a4144168429982b239ac1ae8679056a399421b8e7684d3073c73081591cd6008401380411cce0a6413480d701c20d747378e650a8e0d0c73b82b5086f1b2c211c2db1ce909a673381591cd603fc0878e59053226dc3fa8871215e073c730821b0b7a056c72d811500b20ce401690d32e820034731849d06921b14168927113f907563628f3e839f306c0e78e6502b239ac0ea8e770daa09a40878e59043616f419c80ff056a3f1c869426982b239ac0878e5901fe0d041a28e631cce0edc39b89b683ab073c732810f1cb2086c0ac8e6b0b7a056c72d833901fe01041a386790fa621ac869842302fa0ebc1db8e5d1cce114407b843703aa09a2211c1cf1cca0d1c33c810f1cb2086c0ac8e6b0b7a0ce407f8878839f043c72c821b02b239ac2de833901fe0d740e78dd9003239742118e770fa621e60c3886a8fa7020c04297251cc5108e1ae810f1cb2086c0ac8e6b0b7a0ce4190c6d50399073e1ae810f1cb20ce410d9076839b48e4b26849c82b707341908e7702b639840878e5904260ce40138041068e19e40e78cb120ee37620e7c3211cee043c72c82130102056473580590672146c29e85430a6e1fa47368e731cde21c423185bd100212520e6c10f1cb2056c73083b51cca073c0ad8e6102b239ac0878e590042009c02081cd1cce108c28d851f2ca2035495d8dd911ca3972211ce65039a399c1ae83211cee043c72c821301020564735833901fe434c2d785bd1ce6150cbaa41cd839e0d741908e7702b639840878e59042602040ac8e6b00b20ce401080270082108c3f088fd039a21ec2d785bd1cc639cc3e980d50e3639b423184eb0c7e557a211c1591cd6043c72c8021004e010428d851f01aa39bc07a92bb1bb24e6c72e41cf86ba0c8473b815b1cc2043c0e194411cb2084c0ac8e6b067203fc02080d306a60d347338e63076e0fbc0e781cd03a214ac28f863f1ce639bc34990e50b16437a190c15b1cc2043c72c821302b239ac19c86d50a5a108c43c8e6506ba0c841db8b2b1ccd21e621180d302b239ac0ad8e610daa043c72c821301fe01041a083451cc6399c13e977907de0edc43c85af0b6a23ec1908e731ce2206c07087fb1cde4ec40e8442382b239ac0ad8e610daa043c72c8423076a0ad2211c10f1cb2056c73083b506430564735852d021e396410983390102056c73086d521290ad60ac8e6b021e396407f8021004e010406b80e101aa39bc29a85311ce648a4736415b82b239ac0878e5901fe0084013802d0082056c15a80d701c20d747378e65068644ec2a3916305a214c473b8e73075e0b6c7368e750d9648a215ac1c302b60c840878e59056a0d241a783431cc6399c73283b303990ad615a8e770102043c72c8213067201640e1815b064202dc81481591cd603fc016804105a20ebc1c986e921a626dc08c8e6f0b5e16d4739858f1ce214d4354868a856b02040878e5904260ce402c81c302b60c8405b902902b239ac07f802d06a20b441d782b48643))) (q (ReplayFast.packedGroup 6 0xce68dc8e5925da0d7473280e11cde0104033829911ce39ac26180a9014a029c19c8e7322c6018c73086d12362435c24b4339a3723964976835d1cca0384737804100ce0a644738e6b098602a419c82970ab2018c3688e608673130c436887120521f6c9d4800300e109a6976835d1cca0384737804100ce0a644738e6b01ba397405484511cce0ce41348e608673130c368846f2d0d0a666ec80dd1cba0d7473280e11cde02a406b80ad0082034c1a38343068239dc7308e630d9a42f44118871053239ac261815925b211bc231845f0b5e05f47368e6902ea142c0c686b50ad90a666ec835d1cca0d0c73083471cee1b341a08e63217a208c465881f1166216c1a28e6701ba397419c842703560a62213c0ad008205d40b985af0bbe0ebc7398427120620741f4863f02b50ce672c835d1cca0d0c73083471cee1b341a08e63217a42643e8881f20520d1473380e11cde02940c580e722ce16bc0018071099e4f4473443379bb2037472e82691cc24bb41ae8e6501c239bc06b804100c2151c73b86cd2d0e208c43888cb052e0d9420a82999ce21ea426b8700852f010406b80e11cde4bb41ae8e650a8e39dc47380d51cd614c40ac84631cd909a6976835d1cca038473780a701ae0104031834305b244ec2a3916311ce37642988e771ce639ac73686cb08c6056443788b52c91073e02b8fdd277e398c72f8083066e00ec8384189add61f620afd0e10312057c73141898a522124144808b010a0d541ae818905ae3f741df861b1cb223041098e5b03730ca49514189869e018c84b808500821b1437086df1cd60174231849d1182125c2d7976f1cb223dc1068e731cba5c649158e6e82bf212417a89a482b7079c72d415989864ab208bc0fb0a8d04566ec80a9016602d408b92ed008204541a39162822f018c9f941159cba3764732810f030a02a4059851b0082045c73081151cce11240ad83af02b21a54354923d21e2092473887470006203437386db0faa39acb3584ca82b30ebc72e84491bb2043c0a780b30a360104348868f02b216bc3d1863f0b0e040472d96d90fda1fcc3fd885d107607448bf83e91cc64454b37415b9cce11246ec8185015202d48b78a4f1cea397c36d910b1fba5caa0acc51b00821a4434793c31cda149473586e70b96175c168815b0e8d045672e8dd9022e398428d8041021e053c0ac869127b604549e18e6d0a4a39ac37385cb0bae0b448ce815b9ce206e432c929115250456020851b0d2216bc0878185015202b40808e5b022a0fa41f6844120520ee41e087d72961056672e8dd9030a053c28d80410d52157491e8e71037246fc37386e50db639acb3585250b6a29f4736968f0bd5045e05480b3016a41da08ac0b30a361a449ed85af0c7e1f141f6410f86a20d4c730939b1ccd02b60208027004200bc0878e5902b239ac0ad8e5b015a146c296852b0a4a147c73b8e731cda39bc32984f51ffe4f0c72e86a90aba39c41a8834706a606247308e651cce04149cd8dd8815b056c72d810f1cb20ce407f8021004e01040e78e73022e02b40af8e770fa6150c06a81151cde4aec8b980f51cba39946ec81852759045605681cf1ce6057c73b87d304d2045c0878e59067203fc08a8e5d041a21e208ac0ad02be39dc3e981cf1ce609a408b81151cc20564735810f1cb2016419c8021004e0064af397191bb2399489b829710de21c483e87db0ffa0544884429782b239acb8c815f1cee073c73981170a86056c72d802f1e6e1254736845f0ca6143a0afc0ad039e39cc010815b1cb6057c73291731cde056473581151cc21b541348117021e396419c81cd041a397400c848c82bf056473581151cc21b540e78e73015a09a408b810f1cb20ce40108027039a083472e801924563764b808e6e815b045c08a8e6102b239ac0878e5906720a5c05682991cee1b54bbf8e67068a0d2c7328e632efa42f4737882310e24b6c6b58e6d1fee39a2056c0d3022e045473081cf1ce60564735810f1cb203fc05280e106ba39bc73289c5068e0d040af8e771cc61fcc36a80ac8533045c08a8e61021e396419c80ff06a60d347338e6304320edc8ab4297822e045473081cf1ce6056c72d810f1cb20ce407f86531cda021414b82991cee0d4c7338219225d0a660ad8e5b039e39cc3298e6d0c7e045c08a8e6102b239ac36a92de852f034c08b81cf1ce6043c72c80ff014a03841ae8e6f1cca27140af87ed10f60a5a08bc1151cc2073c73981591cd6043c72c80410b5e16d4738811701c20d741348e6f1cca034c35489c5068e0d043458e771cc61b5499e9387052d045e0ac8e6b021e39642da8e710b5e045473081cf1ce60ce40108027022e083472e80190fea376473b8299245639bcb8c94028533034c90c4117821e396408a8e61076a0564735810f1cb216d473885af039e39cc19c80ff022e39dc3e987f52492429a08bc117022a39840ac8e6b06721b5484a81cf1ce6056c72d8021004e01040428e6d0a76194caaf80d4822f073c739815b1cb601040698117010a39b43298692822f0454730810f1cb2016419c90c321b2045c73b834d2296398a08bc1591cd60ce436a82bc822b073c73981150692398c0418339068639941ae810f1cb201641a78e6704321fa443f829701a603fc02081171cba454443c429782b6396c0ac8e6b0c7e) (q (ReplayFast.packedGroup 6 0x39b42a18e73010a0174070851b05060a2472f8e63065a175c3f3882b05e9175e0698041095e5d922e3ce650eaa1514379835d0a821db42e382830512397c2e8d0cb1cc5171e29c8e6d010a14fc73985411cee1d5428d835d015a0b44257846f1bb2006472e9009089e396483995e3137d11be26a846e895f086c10e976a88df015c04283330a36509c88f84fd006a119c8104407842a39cc29080e105a6397c01d84070a8214e473b8e6d05b639d426a874d00de465c3e887db1cd21fac44684670ab61a5c73884ab0b5e174c2e385d11cb20a2c10d82d1075e5d7a10ac53f042a101e97683ee842b4a9c73884d30a7e018c02b80411cca101c25785af0bbe175c72c818d0dc61f443ed87d50fd6223423782d1042a0ebc72d815d011202cc10c80d51cce1c044688e750aae4584734446f81c20d3c1a483511cce398c73b8219010620e2203c4671cd200f42368e6d254e39c4269853f01c211bc03743ef8082004489d439f87d2489a043ce63046a39940438e670892101c40e8e65010e399c22481992eda08d41d7835d00ae019c056804108a64234165839f14c229c41f78e5b03be07a4121880d1022213441d87f907cd101e7338e630112396c20383ef08a626ca043c32d01060664bb68235075e0d7403380ad077e0f041dc80871cb206dc3f7844f10b252c4165893090b3146c1d780410fa21f5c3f5880f02ba09242d786950ce621263488e7280e70b2c732844f03325db411a83af06ba019c05680410116212442c8e67077e0f041dc8e59036e52c453887d108521fac039815690b30b2c73288491416022c16182c7089e0664bb6823500ae019c20e8331103a114c1818a71060a06dc8ac90ac9093022c16182c7089e06641d7835d010e399c198881d06060c1484d910b106e397c3ea884d05ae44241f386f91ce920760cc976d075e0d7405683e9071e489c42c885d0faa1f74a5883c51cb1021e22781992eda08d41d7835d00ce02b41df83c1077239640db87dd107621441f387f91cc6021ca5887d10fae1fac407909f21aa4ecc72d47f9889e0d74b2c93430dea3bea3f6c2d71ce90e7e8ac81b6802303dc72e819905a6397c01d80f71cba03ec737806701ae02b41cf8fdd05b60044731806b1cea39dc89a87db09aa234c72c888d1fae1f4e9088e72873f108c07d8e6f01ee3974bb683af05a6397c02b80d7015a010426a91090fa21f5442b839f1cb20efc7338447164620e40088e76873f035c07d8e6f09aa0b4c72f91090fa21fac07b8e5d075e00ec89a909f1cc6396c1cf82891cce0db495147c984ea43d473147019cca1c043eb884f0de6019c2f880bf033e1ea4b6f83af21b6111473383bf078206f43d98a848e03035c0cf91088b6b130473a82d71cbe1c043e89097098239d416b8e5f0e021f6441d806701ae030405c87c90dbe16d47338e650662348c22291208f93130473a82d71cbe1c043e890e11e6e39b416d87c59cca397c38d971a8e0300ec06b806e8b6b0d442f88063015a01042d785b50b62396473981750a864b1c0e046df815a01042d785b51cb20efc0bd4693865e0d7405680410faa436488487fd02fa063433cc3af02e51576233835d2e3e156c73a8751279639da2acc545065e0d7436296f92dd239b22a3ce750db239da287ce69007a134c46891972201132e72c8219226511be3e888610a3a1a34b894437898213348b843e5a00639a2184ce63259a396a122c4371cca39d43af85370a8a010423780b9017602fc95d80f51cba37642878e610996151c72c83091cc6156412282111ce6173cba44245875e0cbc0cc844f06ba1cac6d78db1048a39a401e93c7210e1f5c3ec884f10760f941ac835f08321c9c97a4245865e06641ae83af23ee397c14280ad00aa572c0198e6d08ce39ac29282452d4915667328e5d1bb239842a38e59065e06641ae80ad008248440bd8e730b5e174c8db82111cd61f8c25b8e69061b1ae41734309886e39942a28e7508de4aec72e80f51bb214dc3af850f1cc2151c72c832f00ae0664227835d015a020c18483af242239cc8db821120ea41c472f803d22090c2621b8e65065e113c1ae872b0a8a36bc6d8914b2072436441b8359061a0c2497a4547876a2392265c5370ebe11bc2a292bb01ea143c7308e651cba113c05680411ce207042a38e630996452c8f183af2305151e23780f51ce214dc3af8dd90a1e398473280bf0e8e1b1436c8e6b0982467c29297248a1f02fc36d874688df399429b804108de39c428791791ce2017c03080651bb206f40c68e6b0982246a265c32f06ba132a287c35d06560d4c1a683511cce398c73083b1088a452c265d0d9213220dc3e88359060e397c1718dd9033e442426684c11cd239ac23393ca88df1d7c29b85711cca0d7402086a90d6a39cc72e91b70422113c2378e6100b6132c8bc8353069a399c73183b1224e5d02265c05f00c212368688dd888df39941ae804100c63d24b8a44379cea1d7c29b80fb082b15bc330857084d30184033835d1cca038473780d700824bb414c854711ce0a5c73b8e6b10de1b2c26188c904d2218c738426981ba39740708e6f008209a420a4339815a01042d785b102ea06ac73840a9a5da0d7473280e11cde0104033829911ce39ac26180a9014e39648dc83390b7a39cc8b180631cc21b441da846f0579) (ReplayFast.packedGroup 6 0x1a5402e817d048245ac73484b508be067473b882510ce4ab20cec0191cba090434a80e701ea0d74976805f008214dc06a832b06a20d347308e63217a436441b8feb06bd039e07a80591cea4bb402f80410da21b2c7308e7706a2439a02ece6b01ce39640578e6f01ea0164976805f0082067402e8083010a282c7318e6d0a6203547a4834d0ddd067629581051ce5017600c8e5d033a399c224833100ba03d41ae80591cea5d3c4198273104a1d24a708e76833b017407a835d00b239d497680191cba017c020970b21f239dc3a783330a5a09cc41a883310f62304108820b1ce6396c7fe93c303ad039e1ae835500323974227819d1cce114c1d980e705aa397c2dc835b1ce1039e73383b300323974106814f00b239d473083c70da2264c9e480e7091630f20cec0191cba08340578e6f01ea0d741aa80591cea017c020970b033a398417488dd0da20ed4b78974d21290676020805f01ea5c2c97680191cba0d3c7bb80d51ce614dc8048e76815f0d7402c8e7525da006472e805f015e398416a8e5f089e067472c820d030e092473596ef05e60fe42328e771cce1a6c03c86ce8493016473a875506ba006472e84d10492203440890af107659644838361104a398c73383051cee0a247f192a30b76396a268c0191cba1a6c0518e7288cb02bc73080191cba067472c8187041a113c16a8e5f06ba016473a92ed00be12ecb7782f31cee399c1fc869b1ce64064815925514c90fe625d851f0492204cb8f419d803239740578e61089e016473a8755015a010434e819d02e65db41df8e670662241c2e4883d1cd6223428f8670833b1a7400c8e5d015e398422782d51cbe016473a875506ba05f40d68e7109a21ea40ce8e6b0e0a5b520cec0591cea39c42688545003239740518e730d6e148410886fd13a227348398e76815f016473a8755003239740568041065e02bc72c869d033a39ac139883d111a4d7c73884d12e3e3f5c73985df02f64d540ba428d8ba605d2139c35d00325b920cec32f0a3e12ec368971f1116430486c91c0815f0cbc1ae80591cea006472e820d015e39ac28f84bb2d0102be00c8e5d041a0cbc02d80591cea1d541ae80af033a39c4889851d0a4240020cec0af00323974106832f00b6016473a875506ba134488d89051ce502be0428e6d0102396c0418e63015e006472e820d065e0d7480e928b0b5e1b147e3977f075e43a47334059803239740ce8e5900b208341398e6f01c20b9416e82e31cca398472f81872e72113c1da93dd103e436483e9029101e20dc0ab87f106be00242a487e684e75c7437982451cee067472c80191cba03d40c381051ce614bc1718e5f041a016402f804106ba5ce416e8e61076a4f7438890d91cce5c2c861419d8de611942d7828d1cde0b8c1228e5f1cee067473881ad0ba645ac73582dd1cd2456c730419d8de60a3473782451cee11941fc8e730a5e1a2c2d780191cba067434c82e51cca1fc440582730cf51fc61ae973287f3006472e81050b9e0fe2345c0191cba0844739954f0ca704141fcc19d1ce10a3623280191cba02b4020828d0422083c1058e731cce396c2ef85e11cd65124736853b239a194c27a81e707f24d0230dc53d068e32c2232c0ad008205d43f88e6f0032186c7358e5d289239b41468e5d008208441058e731cb614ec23286530d151fc630d8e6b015a01040bd9355035a39c40be86f30032397417182451cbe39dc0828e7304221a642d882e51cca0d742278249097e203486093a48c3702b4020817b035a39c40be80191cba017c0518e7304220a3473785331d9a113cb8e428dae3a1a74b9c8355003239740708545015a01041468e6b089e17240be81ad0146092473986b7101614843f8901d02f639b496a861b08a626ea3f8c0191cba113c0be824910165ce41aa816b0fe2230402d907e8fe3020c04089bd1cc6396c87484528b9339740708545015a01040ba85d30bbe39c473986b7033a1484496892921110a3600c8e5d289239b405687f11cd2017c02495cb0a3e01740708041089e1fe425c8e71035a0b8c0ba8e5f0baa172483a828d1cc51fe600c8e5d089e512473687f11cd211a4024808d0a3e017434e973900be038405680410ff2003489188c11cee202c443853d049215540be84f702ea05ccaed84f48d3b006472e80ad0d361a74b9b8e728ff3006472e844f289239b405687f11cd2017c02495cb04ea11a428f805d2e7201043fc90c121b212542d7817b075e0b7415b8e608ff303840568041101a222c86182490aaa27440be819d09ee05d489e8e708fe3147c02e97390032397407080ad008212c422f87f1035a0b8c0ba81731cbe16bc1d7849510de430483e90c3089e4f744dc95e31cc11fc625880191cba5124736851f00ba5ce40708e710d3a067422782dd04923984406880b2e12230473b80832e851db67358e610fe2397c13b876d1cee5c049ac8dd921b2006441b8e5d089e4aaa3f8c32f00ba038428d80ad00825c1473b853d0a8639b4739808508c620043fc964f0fce230486186d120fa1f448608e75092a5c841d787f12e051fe605680410422086c72e8e5900320ce46ec8f3710de21c483e87db22121fc40be86788edb0cbc1aa853d1cda150c7398801010a038428d80d300825ca46ec803b2db6447c371c2111cb9175e1aa8e770a7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4364b0641df804600a47308365015e39bc1bb84430032376473a82e11cbe00ec25e821f2e2e39cc3e887d72132203cb068e9f014b02947334117803237640118e7505c2397c0148e610492034c0578e6f04e60df418281df1cd612f408b41df9cde038400c8dd9007614fc2a08e731cee0cf41468e7103be09ec83b8e58851b134c08b427b8a7239b4042853f1ce6146c00c8dd900ae02b402081df0ba6231c838427381c2146c00c8dd905c2397c01d86c500ae02b402087490ec239dc19e86d51cd64a2c29f8e6d1ce602140ce8e7103be41c483b827182fa09a61468e58849300a473086c5004639d402082490ec20d9c73b80a90daa39aa124c2491cde00646ec80231cea0b8472f803b00523984362804104d239ac032868d228a39a419384c906fa5c5c1a287de84d3092473780191bb2008c73a82e11cbe00ec0148e6100821b5425e821f1cee5c5c73992170fa20c9c84b91450e3601847368e590b7a3cda124c0231cea1d9420a4241aece39720efc2110436397472c86b104e10676269869723d25c5a0c4c4c909f211ea08bc27700764764b8b40a980ca02a406a40af8d8a01041228e770daa39ac29988e7015300ac25440298846008e00c8dd900824bb401186c50052398403183ef05a6397c0548e6b0d9639dc08b81de81530d0c00c8dd9080e3c0a014c02325da010436686d11cee39ac1a3918c8047008c00c8dd900ca39ac26189d30046019403180610de65b2ca52802880e35aa401d90808053008c03280630032376473584c31cc201849f58e58804702bc73b92ed0de600646ec8041033a008c73086ef067a00a48a280d51cc60a641a28083217a399c40f90d92132216c45987d100e244240be84271cb2063410c83b7201a1f1a038c0191bb2133c26b8e691ce2469c80692d31ce5008e0ce80af1cee4bb400c8dd9015a010489d80231cd6130c0c48e6f0a6239b4231815910e21f6c16582d31cbe00ec12080710152091e0be817283130384120886480470d0c97680ad0082239c2508e6f031200d481082cd0045062600c8dd906864bb402088e71cde13543a681892e2d067697680191bb201040ce8e6107de0d0c1698e5f048e090473588e7080e39ba123c0191bb20104054826902fa5a8c1df83371ccd090600c8dd9007648bc736853103bf09ec737419d815e39dc97680191bb2010419e8029228a03547318299217a42643e8819d1cd614b40eb419d8032376440b80191bb20f0c0374029867a4bb400c8dd90082034c28d819d03ae39ac473853f0a7239bc7398e6d0e9a1354b7c8029042e087413e8e5b1cce398c1fd92c304ee397a0ebc4c30f85067600c8dd9015a0104054829704d221bc0be907d237605ca057d2ed003237640208117068e39bc06a80e109aa146c2a0853d0a8639ac7368e73224a021443790c110e241f43ed922f0076397c1698e6100323764056804125a611348848e67075e5d9c21f80a588a23972051d76f1ccd0176bab8e5880b30ccc861401980b239d497680191cba017c020805d1cca0b7c16c8e5f1cc2028c05380a501c239bc08b8e770d9a4d6c40f885b015e239c1a28e67076242a2057c05d1cca0b7c72f82d91cc2010402c8e7525da017c05180e11cde045c73b86cd26b6207c42d80a5014e03cc00c8e5d015a02bc8a28cb11cc60d1473383b1088e424c2108e5b07d2077c082c65d03cd02be735805d1cca0b7c72f82d91cc2010402c8e7525da017c05180e11cde045c73b86cd26b6208c43880ad0a6214d47368e7325b623dc2d78e59097e05d2051c05d1cca0b7c72f82d91cc209dc07980591cea4bb400c8e5d00be02b402080a31962146c05780b111ba0cf419d83351cde39dc7338e630c3a186c2a1918f1cd639b473984bb08c61a6c24b886d10de22cc83e82bb075e5c8433b8641092102be02c8e7525da010402e8e65014632c428d82d91cc2006472e805f015e39dc08b861d0a8639bc7358e7309761b44108964e815f016473a92ed0082017473280a31962146c16c8e6100b60b7c72f80191cba1b349ad90d9015e430c1088e730a6a553c29f8e6f0b7e39c2057ce751cc21b343958085141639b429c86ee8147017473282d91cc2016473a80191cba0cac1a38345068239dc7338e630d9a083c9c885230a5e403473786531ce5017602c8e7525da006472e805f00820d740578e6f01ea017429980d50656041473b819d05aa44a4730817d00b61b34227868b014620947398837107614bc86c92370fcd067602c8e75020a39dc3a792ed00be02bc73780f50082017429980d506ba397c0ce8e611e9217420cec0591cea1d3c195835d003239743668277057240dc86c8307106e398c483834b1ccd041602c92ed00be02bc73780f50082017429980d506aa0d4417480191cba4bb402f80af1cde03d4020805d0a6603541a98e67041e11241a88e61069a398c13e832b015a44a40be83b1216e0adc8478e5b103e07a442d80e7873e077a02ec0af1cde03d41ae92ed0032397402f80ad008239ac073805d020a39dc29b80d506a20d341a98e611cc6399c041827d217a11241079361103e1494295880f1cda39cc12381e9275e42dc72d410580ba39ac0578e6f00b239d400c8e5d0e9e0ccc413916b02fa0414739821104e659cc3f8405d815e39bc73580e706ba016473a80191cba) (ReplayFast.packedGroup 6 0x87c011832f003237641ae80ad00821f0c2608e710456054c1d781c51cb205ec0b985cf03561b8c73941c582a600a415f4151875e02b4020817d02a2460a0a9c22b02be39bc00c8dd900460d740148e61065e087c0eb82451cee1f0c25b8e69057a208c42f824902a65824736853123c2077a0a9c17d015a01042d78153038909260148e6102be39bc10f80191bb2008c19782bd21321f44411887104560d743e184c11ce202b4020806b000e548424e8e5d0b5e08bc72c821b1ce614d490c422f835605d2115c0291cc2057c737821f00460cbc00c8dd906ba02b402081fd042e16bc0bd8175075e05f4b52421f8daa087a10bc1fd00c208ac292852b1cda085c739422b82be39bc01180291cc20cbc1ae81cd0642087e36882451ced085e0af8e6f0a6a00646ec8041216a085c25b827f222215b210bc15f1cde008c0148e61065e00646ec835d280639dc122834d0da2398c85e8823213221c43e88499000e1a820fec0230052398400c848c82bf122401180291cc20cbc00c8dd906ba0104b80876d097a147c73b815f1cc6022c1a680d500c239640fe890900ae2304861911f226e1f4486c80052212055415b415f8052398400c8dd900460cbc28f84bd2e0239dc244876d015a09f40af8e6706a6087c0fe8e5923de02240468e5b1cda085c10584631ce63974b9e8693105221f417b81cb09d507f605680410426086c1068e5b1ce639740fe864b03c1087e0148e6104fa020c28f80191bb212f4011832f06ba015c05680411182430c89b87d121b216bc88482b702fa05540e2415f8052398413e80830a3e00646ec84bd00460cbc1ae8057015a01040af88c1218644dc3e890d90b5e442415b817d076e07160ba8e5882bf147c00c8dd9097a008c0148e61065e0d740568041043239640af82b7104642643e886a12212001c0be81750b5e481a0afc029076239820acc0191bb206243ec844510764aaa08bc2151ce500a6014834901c30d4438f4071a902077a014c063008200a473790b51cda03840388e6a81c300a47378063008214cc8bc4071805239bc031804100e239cc29a917880e300a4737802300323764056804100e2130c2608e75048a39c473b80e1095e084410d8e5d1cb206ac0b940e188c61494199835d010a00646ec80570fd221fc91a88330fa2010416b8e5f220e05f48c380a586661ad4867844306be1d242b584f709cd01c62928085005239bc031802306ba00646ec80711cea091473b8333014a447c01d89a4814b00646ec80ad008212bc10e821b1cce39640af81730fa205f4884407188c6008c1ae80191bb2010497680d50a6e39dc365874f2272056441d88c910e2209438187db2df900a6031802306ba0d5400c8dd900ae01040388e7525da1d5426a80d50a3600a42e38e6b2dde39dc2eb85430a7a0b447398e6d075e12bc04280a51cb20efcb058e66814b16f445b8f37000621c43ed8188805300646ec8e7500460d740568041014a39ac373853f0a72129473b8e731cda0b2c162817b005211ba052c0232dde1d0c73b4071804601c473580a50d8a1b6c73b80e1003237640e2818881c31d4428f80191bb212f41ae87d10fb6425c4468674814b01c4735802306aa0b5c72f80191bb200ec0c487d910765bb473b835d13c61d240708e63014a3f72070c32d119d0296031802306aa00646ec80411e9201ccb6d8e5c80e3008c1ae80191bb2015c05680410dc20b5c10a8e5f1ce600ec29080711cee228c199875105a206741d784af1ce24a2c73680850fde09c483840718dc201042a080a88053086c72c4023814a39bc732807100ca00a40118e7500820b8416d8e5f1cc203843e890992ed24d6c7318e770a824512070c0191bb200ec07080ad00825c5c88384d302fa062c1348e70814b399403880231cea1d94299841480e3008c73a822b004639d40388765022e39ac00c8dd9014a39b40ef8e69096e39ac0118e75022e01c43b280a51cda077c734845f048a087c73b41df8a1615ba052ce6b004601c41228e771cea1d9408b80191bb2118c05280dd1cba077c10fcbaf14d5077e00c8dd9098215c435a8e70814b02140118071048a39dc19e8e6b0a5a39d43b28117005200646ec80ad00821f0c26085711ce209fc35a8e731cba084484a81cd075e5c82038c1171cd600a40118e75003237640208e6f01c212f40ef8e6d045e398c045914522763984052821f00e102960308e590032376489288710fb612f407080a5207e0cec73384511f964422052c20d04320292117c1df1cda39ac73780231cea08ac01480191bb24494437907d2179077e0ef8e6e80e300a400c8dd900820d048a2837d00c20c7472c8e5f076a01c20efc1170082023489d8e611cd600a40ef8e772e86147c00c8dd9097a038419a87c2843f1d840ef8e76822f39ac0148023022d077e19e80191bb20384b7f41c5807a00ec0e2411781a603340638e750032376402082e105b6397c730803b022e39dc9ad8823213221c43e893c71cba062473791630a6239cc73688f725b60ce472c4189897a5c5a08bc0191bb200ec0568041048a150c7378e7301c2486c25e9721075e01c2057c545031100a60118e7505c2397c0148e610d8a010408b8365015e39bc0ef8e6b0152038400c8dd900ae146c29f85390a8239cc7368e77010a0cf41178e6725a6)) (q (ReplayFast.packedGroup 6 0x35c06080bb0032376407d93ed1cca59ec8a483310f42028c7304029815a01040ba8023003200a402ed2bb038100a6056804102ea008c00c802900e23992014c05d1cee00646ec8e7109a61514056804102f605d48ac817d0046035c060835501fa098c88487db111a00a4b8f855d1cea39a436c96550e69017673880af00ba3992057c019015a01040ba802300e303dc0e0405d803237642698545015a01040ba817d004603041aa80fd04c6330c014c6971091008e00c8dd9015a010401181531cd601c47378151005214fc2a08e731cee084410d8e5d1cb20174057822f1ce2134c34b8cc2815f05440a98e6b005214fc739821b1cb212940ad405d82a2054c73580290a7e39cc10d8e5900323764056804102fa067c0ba85d31ce100a60a98e6b005239840a8805d1cb20864733804100ca4ad473181c50fa242648f1405d80ba01c4737810f02a639ac01180291cc20cbc00c8dd9015a01040bd83af038a1f4484c82b7057a00143629655233639b40578e68838b01740388e6f02a639ac00c8dd9014a3fb202ec0711cde054c73580650032376401180291cc20d74020805d1cce4ad473181c50d8a42f484c87d103a2174c738819f2341074602081531cd6019402e8e67256a398c0e281511cb2084c72d80892eea03520e2c05d1cce05440388e6f02a639ac00c8dd90046056c72c821b1ce6172c738868d0a1d056e0388e6f021e054c73580291cc2008c1ae80191bb2174c2ef8e711ce6134c34b928b0d2639b444585550aba13f202ec15102a639ac10c821d00b905460388e6f021e054c7358065004600a4730832f003237641ae804102a2398c0ad8e69007a1324052911f0fa2021400590991cda0adc29c92b50762399a0adc1511cc6022c0388e6f021e054c7358065004600a4730832f003237641ae80570082119c0ad90c3010a39b429c92b501aa399c1a681c5225a40720e2c1531cd6021473685390d19056e0a88e63011601c473781531cd60194011804102b612a495a80d5094e399c1a6912c82b7436400c8dd900ae008c1ae810f0052398419781531cd614e473680850fc21fec29f8e7325aa20cc0388e6f0a8239dc3a8835f0886034c0a88e630082056c733843f24a60ebc1f483fb056e396c007823703a1056e01180291cc20cbc1ae80191bb2015c0a98e6b0a7239b429f8e7325aa20cc0388e6f0a8239dc3a8934682a301c4737810f02a639ac01180291cc20cbc00c8dd906ba015c041939125c2430c36288b50faa0294734846723ea39dc3a88732814b00f4264971680e3043c0a98e6b00ca008c0148e61065e00646ec835d00ae01042998071048a4bb406a834d1cc6020c05290c327221f54362922507c9029603881531cd60194299804125da03541a981c480e3054c735853300ca00646ec8023005239841ae8041014a071495a8e6302b61b148018e69007a01c443e87d521b201ac0a8914a80e3054c735853302b61b14254845d2cf601c473680a5021e139c27b91a903be39cc10886b31cb9077e2ef86ad2705072e1068e5c82b701c47368e7702a639ac299804100ca02940e292b51cc600a4730827d021e008c19780ad217a206c41190c710f6217c17b873107d21d242b784f709d218fc0e5815a814b01c4736808502a639ac299810f00ca008c0148e61065e0d7402080a52722077c55140a5804600a4730832f06ba01c473680850032376402b810f0fd221fc73b92351066054c735853308c201043629003095259ec21b8e6908ba39c401e85d320e239640be8185014a39720efc10f004600a4730832f003237641ae8057015a010483c9095000a0ebc1db9071048e39620e2ce670a66010410c821d041e39647398e5d0bbe0f3a038c1531cd64a2c362802902a639ac0118e7700e2399c0878e61065e00646ec835d203a16bcbbf8e590ba6177c7388e73043a071473a84d7296d07160388e6702a639ac80e810f00460d740148e61065e16bcbbf8e590ba639c42368533003237640af9605116634120afc019033e3762038c1531cd611b4299810f00ca00646ec8023005239841ae8041256a398c7fa928b0d8a01c485e977b1cd2426401e87d10d42133473885d32d36396410d8e72821f01040a98e6b00ca071428d802300523984197835d003237640af810f0996399c95a871e838b0714739802300523984197835d003237640af810f0996399c0a98e6b00ca4bb480c41c5804600a4730832f06ba00646ec815f021e132c73381531cd6019402085210a5e149c7378e771cda0d4c85a410f82be396428d81531cd6019401180191bb201048068e77038a39cc29085271cde39b485a928b021e1d048878e5c838b403473b815f1cb202cc0a98e6b00460d7400c91a70b9639a40e28e6f022a402c96241c58032376405981531cd6008c0148e610a3a132473685592ca9057e0a98e6b00ca00646ec802300523984056804102be05cc0ba83af0bb6174c2ef8e711ce6148429785271cde39dc736824525da11b485a84d7069a398c8a590990fa21a8491280351cd25674958900282bf054c73580650032376401180291cc20d74056804102fa45640bd85d30bbe39c473985210a5e149c7378e771cda091497690b509ae442487c834d0fbd054e056804102a602cc0fe82170b5e05d48ac817a82a700a4730815f1cde) (q (ReplayFast.packedGroup 6 0x3974264818525ca01b2038c0290102396c00483af000e396410c802300323764056804100e24aec72e81850892055c87987f303d221740734071875e001c72c80191bb201c43f5818b02ad01c600c8dd90fa2029202ec0071cb2086401180d70032376402b80ad008239bc95d80fb1cba399488c84492446396c45090d48053001c72c8219003237641d7800d0fde3992009ce6b09aa1b72008c2832565003600880228017001c15983c6800f008c00c8dd9000e03dc72e81990146003484c8023000e03ec737802901ae030405f80191bb2004c1d787a300ba39841ba8071071e002c19e8e770f063b542ed8e6a80170174730800d2132004c1d7914b1cc6008c003837500e200a43d180a301ee397406b80191bb2015c15b800b11824fec1058a088147008cb3a800680e30174730800d2132004c1d7914b1cc6008c00392c31cbe03a4ad78e6680bb004c0118007002300646ec82cb0021004e009805d1cc1004e02080ad02e6008c00380f700520064009800d212e008c00380f71cba03ec73780290b5e035c00c8dd9015a12f428f92d91e6e39dc736871b1cc60cd43f182110fa5017602080ad02e6001c00c8dd905a6397c01d80230032376400380110d8a03ec73780f7005216bc90d80138382174c735400d8fa2008c00380f71cba03ec737802901ae00646ec800d1ce2174c73584bd03324422006c4d303364422003c029000e39ac2e98e711cca0174730832f0032376401180d70026134c73792bb001a397421b880f03361b14b0240138052001c73585df1ce6174c73880191bb2399402e8e610046035c349880d1116003473785210d2e15542ad855d2e3e13f43a891031ce9003601480071cd6177c73985d31ce2399400c8dd9004603e472e819b04221a643f840079cca0174730832f005216bc00387d1212e4264038800d043e0ae40098498801b003473880290b5e001c3e8909700e23cdc7368e6500ba398419780191bb2008c06b94031cee426487080bf017602b40208e6f01fa147c9ae84951cd2004c15b87c5075e4c8c0b9828504c2398c1d891991ccd003603880070fa2426484b8e6500ba39841978019005216bc01180ad0082173c739852b001a125410f801301fa0adc0d5867880e3001c3e88e6500ba398419780290b5e00646ec84bd098239bc738821f0b9e003473940078032376401180d7015a0104003817302fa441c03591091cbe00f426180a2800f00646ec8e6500ba398401485af0046035c1d780071ce6173c73884c102be4422003c32f00323764011852b00e2084472e92bb2e3206243fe8007240e208a038c02301ae00646ec8057039a087c73784bd021d017673280290b5e008c06b80b90032376402b80ad008201740b987a3077e0ef4733833100e239ac05787d1296248340cc8e731cba14ac25792bb2e32043e89b8001031102be0388e6b003237647328041015a01740b983bf1cce0cc401485af0046035c02b9097015e39d4261810f0e0239c487e8e730a5612bc9fa410f808202b41658172815f01040568173077e399c19883bd00521e8c2d780af0d8a00343c185d91ce502be3798857008202b40b983bf1cce111419883af05ae397c0578e7121fa39cc2578424815f00646ec803b075e008c0cf85b5092639dcbb6815925763972038c041015a01740b983bd00521e8c01180c10bb648241b8405d9cca00a401180d7017e02ec05c80191bb202b40b580711cd6174c2ed85e30bbe39c41458e7305a24ae425186e11cee00cc73a852f006a1d3c0ce805c80e305f401180d70032376403887d1220e3442038d097005205ac0be8e650b5e00646ec80711ce614ac0578333065a39dcbae8e62815f00646ec8e6521c2008c06b80bf008202bc733800d0d8a5b7c16b8fdd05a21f2472f400d8a56425c01180d70032376402b849b093a12f400692bb0dc62302057c52b212e008c06b80bf0032376402b821d118207540e74071805216bc01180bf003202b42ec85e124220a2c95d971905a2147c362849a8053008c06b80bb017200646ec80ad008205ec0ba83af02fa45640148e6b00e239940578e61077e0f141de8e6706621114a5887d10fae1f6442b8255109e20ec1f3835f021e397c14192b31cd23df437a87ec821f05f41d78023018200646ec804109265db472e82630d2102be03880291cd602b4020817b02ea05f401180d7018200646ec80af043e39bc07e84bd04c644243e8869104a902be0388e65065e00646ec80291cd602b4020817b02ea45640be83af0046035c7be82bd03ae39a484c8e750fa25d2a038c0291cd602b4020817b02ea45640be83af0046035c00c8dd901f639bc25e80711cce0efc73091090fa242646ff8023018202fc36a8cd51ced01c601180f71cba03ec73780291cd602b4020817b02ea45640be83af01ae00646ec8057041e01c4730833b23ee397c05786d50da239dc73a86b91cd25b84b038e6d0faa1c6c27240af8046035c00c8dd9067603dc72e820f01f639bc25e87c681470ad47344071804603dc72e820f005239ac00c8dd901f639bc25e80ad008205ec0ba817d075e035c02b80110d8a111cba88e6d2ea65cfc3e887d51cee215c5918838805302b4020817b02ea45640be8023018200646ec8029045e46f403880fd2dc25d12038c0ad008205d40be817b0046) (ReplayFast.packedGroup 6 0x8c06b80c1017200646ec80ad0dce3f8c1dc83c12a92062c2d794b12ec21f42000c0071cb2008c06b80191bb20004059800300524aea001c001003200d401180fd000a39b472e80091cd6001c72c8dd90016398400187d10fd6426480e928b0b5e1b1485183ec800b001c72c80190a52149c00240039cba002c73080071cb200646ec8185006a008c07e800d0002002473580d700d6004c0018e6920064f4436285af2c0a40a41f6400b800e396400c8dd9030a00d4732800d00020024735802301ae003c72f828305ae4ae473a8e77201a002c738883709ae4602007c0071cb200646ec8185006a3994006802301ae02fc02091070fa21f64870883b00ae398c9ef800f1ccd015e3ec883b006a39940068001001239ac01180d71fba3f8c3708e771cea1d3c4128907088655bc7334035800202cc0038e590046035c00c8dd901f639bc014c02927e5003600080b3000e396401180d7003237641d7800d1cc200d407b8e5d030a208201ac001075e003473080350a4239cc2a280091cd602cc0038e590046035c05d80191bb203f4ba388210b96063201ac0071cb2008c00c8dd91cde4aec07d8e5d11ca3992006c3af001239ac05980071cb2008c06b80191bb2003472f80291cde4aec07d8e5d030a441c03887dd010e1f44080883b0fd605742d790ef1cea00d45338e76806b008c0148e6f01f6399495d8e5d0e9e14bc4838e730ca2399a014c0091cd600646ec85210a4639cc73b86e7042900360048e6b004600646ec82d30596003472e92bb0a42045a006c0191bb201cc043400b8046035c291882525765b8a004c0071cb2008c00c851f0a5a14ac73792bb000b39dc08a8e728003001c72c80191bb2062c0038e59001a072c006805d0fa2425c87080071cb2086c73982131cb600240008e61000a002c732802907720f0401a8e6b00ae397c17a8e63051206e202bc0232576001c72c80bb017200646ec80ad002239a4264845f1efe125473885af2dda1fd473b403580464aec0038e59043639cc1098e5b0032376410a825d0b6d00a601192bb001a01743ec88c90fa243840038e590426396c00480011cc200140058e6501ae02fc00c8dd9015a01040148e63001e397c9df82d70d8a39d43aa84d50dfd00a6966825b2549003e13c90f4801b00240008e61000a002c73280071cb2008c06b80191bb2015c8388035000600f401d90a71cd2397c1d7806c800b02b40208083010a02047318e6d1cb60fec32681e68003001c72c80011cbe09dc00287d121320ed415b40058002397c00c8dd90076001c72c802301ae062c0354001803237640038e59031600240038e590046035c00c8dd900ae36bc6d8800d1cca003c22180010fa21f5c3ec8029101e20ec72e835906be083486a87271182106c0408ebe8003008c06b80191bb201ac02e8001000900a684c87eb000e396401180ad04b6478c8d68308801f00347328009000e396401180bf00323764020800f000a084c10d820d1cb639cc72e92bb00ba1f443ed9099111a00a473597011cee462c1d7843d22961ffa014c023000e39641068e5d2576086c73982131cb6002406080bb017200646ec80ad04ba00a40348e690aae1d543a8854711a101a602a8467006609d480f82b90bba1b148cd40298046001c72c820d1cba4aec10d8e730032376426484d3005239a202ec023000e39641068e5d2576086c73980d700323764b0391091cd25c642698e6b0053469c7384005801a39940038e590046035c06080191bb2015c46090c320e24e543e890d9000a16bc88482b9091e1b1448a400f800e396401180d70032376404180810156398c72d8e87104100360038e590046035c00c8dd901ee397410690768017001c72c802301ee397410680fb1cde035c06080191bb2015c46090710fa2000c01e910910d639a425e85af237a39aa004c0071cb2008c06b80191bb2399c10c800b1cca03dc72e818500124e147304009800e396400c8dd90046002c73280f71cba061473380d705a6397c01d902f00d600248bb400b8046035c00c8dd900ae001c72c8e670432003486190d9215e230440587d1001603040098e69005239841db9385212a1ff4089805d0d8a01a40078189267239ac2d7919a8053002c0038e591cce086400c8dd900ae008c06b800d11821f440098e69005200d401d8e5f00db0a0c01180bf017602e400c8dd9015a0b4436280332b96119c73682d71cd6421473a4029800e396473382190032376402b802301ae003485c40138032376401e8012801b002c73380071cb2008c05d80191bb202b40418085000200247318e6d001a397c14293231cd2004c3e887eb0316459a009c02301ae00646ec80ad0082029403592bb0481003673380191bb2001c72c818b0032376400480071cb2086401180d7076601c2005c0071cb2399c10c802301ae02ec00c8dd9015a0ebc0058e610052020c04280091cc639b4144806d1cd24c8c72f800d257639740c28070801b02b40418e6305120214736802301764c8c72f80811cb6002400083af000e396410c80d7018200646ec8545001a03f4038818d00261f443f593390b5e46f473589b71ce61aac39b40138032376401180d7018201bcb93801280e3055c841910680db00a40048001075e001c72c82190046035c00c8dd900e2399407d80f71cde)))) (q (q (ReplayFast.packedGroup 6 0x10de9c594c2884f15f466444258b1e16340194423844609ba184c309035110869eb96cd0d81104e28b9232880f008c29e9246851b0a3453983e117cd0a361ef828c87ff2ac467883dd18690fe63dc8cac87df3f7417343ed891e3a0a192c2fd0649071e223841d088a071c76441dd83ba163c08c43e998a631e42478c6e857b0af457e400988aa116c130800887cb19bc68b43cf8c1a18245c143c3876a3c7a1e0c05f008a5a621d5c40b15750e7e2c385e8872734ac2fa8d8e86e701bc513812314910dc620d8b6c86c30d841b88a5d0bee295a1b8c5f90c2231ca1b0ca5518ca1814635435fa9da2d421aecb63169e0f4c51b4207840e1974ae6435b81f615c21acc5af153a347c2ff8a8486a7037406c8e8e86932a7454f8d150c2a36121a2c5b10b663c5a1a0c77f0dd90cfe3b0871e867b17d4822899109b10cee29e934a851f0bec1474339872645b219bd2f925f90cc62a7875c865f1e9c9b2432d9fee1c72195c53d09e90c9e6bc8123167503be152836f0d8652ac077832886431a0c5b3431da0365b7458f811d182d0c6e017801f02950c263a2871c85eb01741a78236818b0314ace82f4860f2f6457e812319390a8e14d82a300650af615e8b0685ef410cb6642f58f4641ec77642f3818a10f2174c2e9163a047c08e8c1485d32a64514812314950b16aad8c2a857f03749d142bd883e2bd215dc1eb05734d3c15c8ae107c62b4a15cd34f07c20f7458242b78ac61dba15ac7171f090ace61f947881c33f7407082d085330f7c6724297a5f20e8a146c3e314910a2e35190572c350a262f385e908da14e4816411182221b22141c79118e909fe6a3854b1b2109f637d938884f715442a68d3e827304ac09c8032843303e410c40a58f3e029213cc3050825001607d800484ef069481d42758c465a32139c79f2c5d09c63d38c2284d31c5cb1a40ef81de1452131d0432b1d09763c6958284ab1e1c2824249872656ca123c419249d037e06f922e848b1e8cac24241833e55c2075c71d0e421504a0040db81d648ca053c18b076a036c05391b4846f1df49f3405780ae2f4c26084b9096638ca02bc057046e13342628e3c846f3e7c2698e3080af015c7d041cba87e072c0574069844a01a2059c725016508be3c3925680e71e1c039422b8c62083210fc41b0e4e23fa10cc5370011085e31292f6842b226c2e24213abda5312107c6270bcd083638b87b480af015c7d8420b86d620620fec1891fba0ffa0f3c5511f99077e6ca81c91671075ea0981d7188e0f7c64241d787a20f5467841d5a9fa554a0e8c79f0bd5073e6688123160d073620d808f1fce0c6a0e5c5371e72495407c8008838b1ca4b5b41b98e2a3e120d4c7210e3a0d343a3419f833e1804548419f833e18143088d02833f29ec2fb8a7c833b1ad4898419b80a616a48218148832f0e0c20583a280830e3c2148040831b0b9c0c4c34f05a1057eab683a682bb18ac3da415b88520e3c9304159830a083484341578bf619bc048415380ca56d20a8c78724fd045e5128117023e048c5234117952a0474608411583520f1a089c41f1971043e05c80c304dd04360869454820b09848334103858e10bca5e410182120782025c04b0135011e3cf82cb20ca52f40b595810f0217a42f595af0a7e08c425180d52b720d1403b804705cd03de51d947e81d355fc68d8d4281cf1c84193853d0a21035e30490ec816b0bf419340b38a9e1d5a058c7132ba64a0a057c3730edd02b639e91ce8157568c1d540a589461baa023c051008e06f2051c3e11549021e392953480e7047c92b4071805e007c0a1406f80de047c0908ade80df2c6c08e8c1280db01b475d81951bf501b60c1818b1bd501ae3378d8c80d340c4348405d8efa1e041e54059891e1b5a02bcbd3099238fa020c8b90f2a0b6c22a401180c6004201ed6711be100d620d8729290d00a6395871e80470bf4390401989e21c82009c0ef0131003e1529586801b3af40c7819f032d002e0fd89c91f0500261a992c8800f038c02c4005868e1d8c1be40038e8e14f43904001800e3964006913f001239840038e59003237640028e5d030a000401180d7015a010400182d31cbe00ec3a9806b1cc61f443f5800b06ea04044444003801a0ebc0048e610032376400280010046399407e8333065a000c73b8e631cd609147ee84fb0de61b949b18e6c801b001c72c80191bb2001472e81850002008c06b80ad0082003473280fd06660cb419880031cee398c7338e6b048a130c884800b0fa2461472d400d8012398400080071cb2008c0068e630ea62192006c00d1cce002473080071cb200646ec80051cba061401180d7015a01040058e5b10d2036a006c02301f639bc0048e61000e396400c8dd9000a39740c28001016a02c406b833f10d239dc03587d102064df2004c001015a010419d83351cce398c0048e5b00170fec08292cc8013001c72c83b50002008c05d88dd1cde00646ec80051cba061406b91ad01b640a401e803b0fae39a472f91090d72135473a40058002008c07b8e650662399c1968e63066639dc1978e61016a02c40038e59003237640018e6b000a1f44bb085af0dbe16f473887f51ce5001601192bb0032376407b8e65000639ac25e80071cb2035c374400380020cc4733832d1cc60ccc73b832f1cc202d405880071cb2) (q (ReplayFast.packedGroup 6 0x8400b84a1028a12fc01e861f06b614a41ed852a897f06841868021002e0ecc25081450afe032405d806500c209acb098bdc894302ec030805f075200347e5910d09d50ece00b8021061a050c25084bf002e0084186814307c20c3411b80cb00c601842968fcb0766259a0d0c30d034207ec00b8021028612fc7e5806100be1ac400644f98c72003225fc30d126d12864c2830d126a08dc065806300c23f2c22883c7135506869358387034110560c581871c2506861868937082a12841868021002e0514065823706d60ddc1aa83db127a25544cf89a70c0a13e425f872708360f6c030805f034206644ca8da92a4512fe065805f07b6267c302823706ee269c1b589550e4e106c3c280650316061c7068dab0b7a4c4425f8a0489f3105418680bb019209ac25fc3db133e181411b80cb06ee269c1b589550e4e12841aa89950df6513447887cd0eba1534330899883431c9c08d8995289a12fc47987f7034112fe03280610df6513447887cd0eba151425e84e90b523caa20ac30d0042005c0a2865f097d0ece22883c6861b10542828a13061a1bcc11b80cb06ee0dac1708515076613e4287851a89f3105428285f109f212440fd450f8a1e23ac3c28525027607ea292c021002e27ac4ad894302961c9c81195f913690ece20a85050765145611b830d05c2032c1b58377082a141450986f30a2a0ece1d981fa8a2b2814304850f11d6224447685150236146e1d681fa8a2b18243c28523252a27dc4af821f12891056186823701960324170841523e6408c94d9316882b1054268450f8f561e3c4fd45058a1e14144f78a13061a1bcc50286090a2a146c3d588eb112208dc17083ad023642842ce451ba6de146a28ac505142608dc065806100be008400b8515029606dc228806100c60f1cab945158a0a27245028a130196018402f8257036e046c29287730a29149618686f3142618242918785046e0d540658599112a1f341bb836b141e2594393875d24ae154420b89708a471dc43ba92e88a0715dc117430d94260c342818524861b0c34281c06300be4bc2186c30d082b148c331862c861b105411b80cb00c2017c01080170c660c34b16850308a2587a28ac237019627bc1bb89d90a2a283a186c533061a53cc4e48a05046e032c4b8896706ee1e4428a8980861b032c030805f023606dc12b830d281e262a299c99b12ed149626880cb00c2017c20a9616846f08dca8644158a0a07ea11bc237019a02ec38a84148a3f1994ad64237846e197c28f44e980ca018402f939d1e4213a4794451f846e147c29285050a663f2c49b4533819202ec297c66704d5149628f926b03f5147e28f8a12897f032405d806100be07ec09f813b04d612fc49a451f846e1494282851f126e0f844c5452d87b60f54488451f8a0a032c06480bb027e147a295c91313464db2294c3db1329149611b80cb019202ec0fd813f0276147e135845a8a23032c0108017218a147a11bc23700c6017cb0885108a2b184c03280610df6411c974866d276d14460658021002e052c28e8148846f276411b80cb00be01840db825700c60bb417386b90a220aa428a451b8f2226ba28ac98b13de048c4a7430d927a0f5449c4237846e0194031806100be18f4006830d123508de28a806100be148c292891b1f960034355851b0c7208dcb1489708a4b0194031805f0a4a0c3602b830d11ad149629180cb218a146c485938f0a21148e065806100be09940db451b8196019403083a908b61e043bf826517ba18e228ac0cb00c6017c4ea89ed05da0b9c35c851b218a253428a80cb0042005c28fd3090289146e032805f13aa018c17382ed0d72015c065863d0a36253428ec25708b5146e4f6806500be275403182e705da1ae402b80cb0a2a22bc22d45158a22048c15489848a23019402f937f1dca3b8425b8dea8a1f189c26845058c464eaa281c0cd01921a3c11b44fd819603240fd91f3204613ee94d845689f3280c4f244eb80ca01849cc43b38196018402f8257076513a62648df889cb18c426844d7819602ec031928106ee1c64318956889a3032c030805f04ca06fa266c63f09e913067ce8f6f0da23e4a21fc7b711fd0ece09981b6846f01940318061046e49ca065c3b301960e24ad040cb8196270450983d9135d0f0e18682ec8767032c4e0898b07be284a065c06300c2032c11b94bf2b41032e38b80cb019210fc4e0806500c6018426684d107660f0c26084c309a7585478b44c180c6018402f8e17076a37d21d9c06500c6018402f84c107660ec46f984c31e1913461348967122e1ed4a50863103f513364ca83d104d225c2265c06100be140c6fb81871c151306031806107660ec478a43c380c601841e18f6c897f18ec01e44b5ac2a3c5c1d88f0c880b0c0420244af959210645a644a98f060ff4b3744a18f1e1e444cf449d86ea125a24dcf43076a3bf224cc1b70d92115a24bc26108b5124609d951525da04ec1d690550f0216b402a838d0922598224ac71d0e420d34b37449396a6106c572449187164152246c41908bd122e3928f6a88f753c4a1644718c4e2b72044c089283911bea7f8c2c88cb023c0004463896a5b42230cfad1f7212c47e1445fac36048c14b41c7838e3a0222ecfe10801113603f80851d091126327853b08e111163d185eb0f0210da141c78f0505) (ReplayFast.packedGroup 6 0x11ba2abc0bd2a85155639c87668a9316043c1454783f6124221ac167078d0f26219843501a905061c783c9079a10cc8f7412f828204ba0e8c6e703a205c41de932d21c914e62ed95e886830b2c3d092ed0de605acaa884cb297a14e4a53834100ee1d0417591fb00a206da29cc6f306ee3a2c16587a125da14e4b0e8079085e58dc06a453985961e8497686f3079251f41e383410a82059c3a080d509a201e4745453582120792299c38f0852512ca444299853230a2297d56519e514b633f949c825f04bc01942978aee048c14b85988a57041406a452986b210da0afc15f2a05149e9b283d5189d14962c494c084cf099c28fc37508b5146e587841917e914562a793268a231ce4937439f8cfe0e7a287c36b2c8e515a272c7430e8a0352089c4e5187a13940898c8a8a0b1d0c9a685390e391396649841f18b1032627280c917a903e607c834889fb0dd41b280d4802f005cae88cb686c70d8c1b680d4828b2be40a28c8a89d7062c0c18dee89d308840bc44e58816105c5b444d783ba526a076c41908362d0a044c0ed013d002e0058088888b002c22244258016109221bc00b086d0026005800888f7002c23d42a380160a8a09cc00b0271031600580c481d7002c0754219801608620e5c00b03951346005915e8157002c055410d80160432023c00b008d132e005963a815b002c05644bf80164aca250c00b2645124600595b88807002ca1643fd801658c2125c00b04950ede00595ca8767002caed42b180160ac21b4c00b23ad0d6e00595a286b3002cace43498016525a19bc00b18910c960059018846f002c1b4421d80163fba0fec00b1fe5035600580d48067002c01941fb801616120eec123023e28fa0afc41116e90516204840f15fd04fe3b08454819b048c19b8196819310342058b428127190468740658f6e347432d86591a1a01943db8d1d0cae19746908b130126161c2c6858f24ce345c06686f30e2617cc2918d2a81271edc68e865d162634040328eb50126192c32687212b76008c18082ff07fa0fec5c581430952023c6db813f250652fc3cd93bf18b24aa4064413f8f6e347432b8eb528a236f43198e1124ea175462c81fd019336cc1db8db481270194a5d87b71a3a197458986571a0234340328eb50e3a008c32a873b1716023c0a1809327ca10045fd83970246108400040939e765d543cd85cd28a236f2032c7b71a3a19643db8d1d0cb6024c69080651a523ad4680856b0a9e032409f840316262e2c0478dbb0287028498e804d0d8104fe3db865d1a39032603280930ad634846948d010a9e37146868dd3043a03246908d010a9e34343db8d1d1d6a1dd43b88d2b28a23744319863d0cba2c4c09f84f326521bcc974811b019a0e5c0b281dc827f16bc6e987b70e423734b6283fd0a4e384433e8dc71162430479b40cd8016277475a811b02462fec7f79278819711d405d40658f6e347432c80930f6e347432d8d211a52019468680c98192182c2f98a8720b6345a064cd0d1a02153c3db8d1d1d6a1dd43dd865d162602ec23a8597112a220c46a850909c6023c0118b8a81771c5c35d406581762fec0328d2a81770e2475a40938f6e195c68e40659d6a0f7c65c83d508523162031c00b1fe10186049832480bf0d641a4402587f6078a010d44d0df64afc2454017802e2a141eb8c56802f0f641f18a508017005c06480cb004a002c05d8021139e0eb40af902309ca18ac8e985112536497a010c0bb004a4c3c05d80250922005c01084e500c6198c0a1865f00c2017c006891f12161e643ce8065027e0ecc9b985f51dcd018e012800b00c6017c3d682ea81770094477866d0016032c06683a709d602ec27e845a81770094066800b074e23bc33684eb02be0eb406480bb036214bc31a40cd93921242005c14506b6002c066813f004a4c3c4e381498e2e54f209fc9231d7225ea066c0250f3a1242005c149001602ec1ad80c900c207ec02f80cd007a003409f865f04d5033600580250c562814477866f0a3e07ec1ad8667019202ec13580cd0cb2272a0fdc35b126d052600585af0cbe07ea005c1450b5e0d6c005802500ca018402f8021002e07ec0a483b30cc6242c248879909ae08dc358800d26e63b9a11bc0250f320d6c03282371f961eb4497937312661bdc7754491a0d600921d9c025123625c41e9960f13290d6e01284e520b605140fd430d896e3dca0a2c2690049002e01285f1028a2814477866d257a002c18684912b290c362f8892b004905162f880cb004a008400b84d10f621dfc11b825f061a0ea432f8144861b032c2f8823704be009493e84d100c2017c01080170286197c006891f124617d448d4237819641bc01241a19c02066478540258342199c01240cd80c2017c01e8fcb0b520eca012c1a1046e032c186806100be128431e8025007a0034228929e804b0c34250863d046e0334065837706b60684032805f1236015c33480248943198c0d043b38996019402f936d09d212c426496c2834308dc0658377061a0334030805f0042005c0d083b30a0a24d450684a1097e27540a2803d0c3e28141ad8de08a0b0c341d9850512360aa418680cb076606849b7850512261e4411b8377126601940308021002e0eb41d381450efe13acb63866d208e2812282c0cb076606849b7823706ee0c34066806100be))) (q (ReplayFast.packedGroup 6 0x1e041c691e68b6f0e9c1d6813d06b516d69dd92211afd09e652082792bc22d022c5ca2f14a5160600f80988adf106c2078b3e8abb107498b45578f1e1e446384529a5da1bcc1bb876f0d6615a42b0836908b1146e0328b132d6e2e2a0efc1df195513e615494ac825f11fc1c5812e897f12fc1ea9504897f2f341f08a5a83b30764a1944af828e000222fc3d5180d0fae0768abf082e2b521e6d3bb184905b6257816d08362b7a1a0c16f0b2d0a5e3ba859684a3106414b420f8836105c56841cd8de2119ca6e415f82d6083a064c58b0b01002e0af80c900161bcc1c381cd04a23d3c23f8340839b117c37a94fa82bf057c2b786fb0dea0324379834108ea120423f8f4f19f6199c39286fb00ca1bd43c286f3161e1af47c28291170a4c9c3aa81cc82bf15bc37d86f50192094437983e102be2a020b6c39b082e12ba0afc6231e9605b2064c0c902be157425f415f8de61af4154800b019215741f58c2e81930f84064856f0df61bd41e68d070de6155c35d40c98ade13e4208840b082e1bec37a839b0f4e0324729851b170a323c2948cb481931e84165800f0192538c0af44f98ade1bec1e6855d00ca1bcc7c286f30df61bd46898b850e4e13e22b7c55d001615bc37c8d288adf002c6d1455d8de61aec1e685578f42155616586f108ce3d3a294c42906d64fba27cc5770bee55e225fc6fb0dea0e1c5fa445f985e1be45fb43eb8df20e1c5fb43e386d643121e6c7a325da1bcc35e86bb2a323e14a6382bb094212fc235838f09290f26233844484a31bcc16582732a32094215dc2ab053a00ca128d2ed0de6561ca6382ab0065089e001871e839710bc1e3416788fa14a20a0c3bd0379004653483e28017004432f800a80231e9c0e986f301de002c22f87a703a64bb4379866126063b0c15580a100221dbca4690fb06f20b4c0a086bb0e76221405682f70792089c1e341419d861bcc00580110ede0b4c1bc948d0cc24bb43d1873b02822212008c7a703a6002c00886611d860aac05093030de6117ca6392ed0ad215841f5876903961aec44280ad20860bdc1c783c9079a1bcc1288167078a55a2128c7a7078e0b5412841cb8ac215a497686f3039605ac15d909d092f5a7c06a43eb8ac24c0c22f87a725da1bcc1b382df09a20aec35d82f7044e094612884f90add0aee0b881ca844f1e9c97683eb02ce089c12086390575117e97686f304270ddc8528f39092e1dba008c6f30f425314165821308fa0044a6e425184a206da122c5690ac247ba0e5c7a30ac6499c2ab86a924e6400c35d40118de6155437980110f46157497685630ad2499c0e580d5094609121f1ca4307c62f7a21ac73b26950d263dc8c9c82df15e42bb816f18310b3e218843482df1de42bc857708be2c82008c7a10e820b3c376400ba60605bc00583490022393a2abd2670bd61aec23381ca802305bc008800b06921be42d685568b031e8ca9345578df216ca1a4d2ed0de60ddc852876f2a7e14dc89883488a7306ec0de8079282105be981816e846f119c35d416f8022002c0b7823707be577a0e5c6bb23921af20b7c6f306ee1274acf416d8afe5264ae0968a822f54fc82f40c58b4a1aea005c01102de1bcca63942b039600bc25587a703a6031429c8665001609b454e81172baa05b40838ec30552155c8bd82ba8aaf4bb4379969f059a544208bc7a703a6031400885390cca002c136816f153a3b0c15481470ade378c89485570cb6045a2b7c56f0df2291c1ef8a708adf29941ef8a3e83974bb4379855e822f160408b86f91c9d002ea1586f3298e4bb41bb90a503961dbc29b8567213a5a7c16696192b4e002ca4443cda5da1bcc25f86ba82df14e400892ed0de6531ca1583cd02de157e019854788fa1aea1e6d42b0de6531c97684450d76119c1e64539818a1e9c379863d0847120435d40c59d861bcc06282df0ede0d04241847d25da1bcca63803302c63b0c06282d5078e01e4152850b0abe0f2493d40c58f4e074c1a084830cca1bcc976847d018a18cc29c94c70066058c0df85470ede108caf845478f4e031433286330682120c23e92ed0de6531c0198163037e0044ab581d3260214e46ad854523b6196c2a38d17046e34345fd8d2127722c4a2a3c6f31ca211bc1ef82368a731bcc1bb90a50ede15bc79c442386f2108a057d43f015e086476540c58cca00440b592ed0de6031435d847d0906531c1e68444818b004406287a30f4e4bb4379834108fa120c1ac94c72aa200cc16392610b160f3493a847b2bd50f3680191f50ecd0d0637986ba859b159c2af80d4846f33bc37c8cb8818b1bcc35d848308fa1bcc062855f2065004697686f30f425314a3a805500220b341098011046d074606080d104dd00463d394c528ea015497686f300220d040e842cd9e9653741668546846f5314379847d1e9d07460e88f4b0afe12420e8c7a1090e499c31e8273014a128c0e885e480234bb4a62947500aa11f41ac86f30f424ac4a8c80110a720f32062d2ed06b205ac93080c5086208da2d9ca7107c22f922d8c419024608ba2d6c3df29a1109621286548b530f7c60e458f87be30ca2c6d5d5078d161661983e1155d16062ac8ef68adf10bcb0e92ed0de614dc06a810501ea44aa24bc21908b508de9768237092e03522aec73f094a1baa2adc5870d0e562a2accf8707c2) (q (ReplayFast.packedGroup 6 0x2f41be412f881e0e9c1d6812f0d8107f618182268367115416983c6834b353c01a8b328313153c94441539b2619bc6c440459b42365c3378d8e807744a484e80450759000e001803b25da10ec154926b03fa1dfc0d78189036606942f581532d4e1afa0c4c1af008a147a001c3870312198c0c4803b00060ab49b88e8d03fa52b481183ad074e16dc233877f040208c2001c1890076000ca4f81d280070e24134800284b7154462f4003a5da06241588031007607f4333800304ae0a7c12d82a90319096e01d81890cce4bb412b863d049a1b3c12d8365087603543bf96270a7e16e2001c45b24d64bb40c482b10062566400f802f000600ea14fc02f0f3e18b2001c69b0e3e575c1d2829f000508c622b91930bde08c427d4189870e0aa40c4803b09ae0dac22044d7a5da0e9c3bf8781075a116c34881a309ae2f72220c18900760d9433b84510d3a189c0df816908811a760c4865f081d19de1b283ad20460e9c1c595990312099c976877f0f0200ec22b81a304a62f7406a84a52516127c8fa872289f713ec22d44d789ae01441d2829e89af0bbc37082e683130e1c0c443c198aa0f04626418984d20aa40c492ed074e054c36041899d8a06241b2869d0cee06241b5836525da00ec1709023075a0e9c0fe877f071a0e2cb3784d7026e1a6a2f2c5e50bdd19de762818906ca19dc34ec2a9074e0bac1c582d08cef4bb433b418983120aa43484189831249ac154803b0f3e0e9c17782e70f021b8422d88af034617aa2f2c1a70bc90626935930708760e2c1d282e70db2062434e82d08db310ec1d2870b05dd054e34381528d9f068caff81728d2f119c816468d8c823922292cf5d097a3d5a164c6cf1c010a7e14f88f50a4a00ca09ed28b23ea1c72099d34b035100ee099803b05920eb416f845b04ae453a099c03b059204cc09e81af0a3f147c84e4441a3e6408c220403b84d200ec16486630c664c1c31d403b84d200ea088cf311e4a37f201dc2a90d7a0b2433482c90db2198c02f86a90d0e1bcc088856b0cce1ae4821848723e60eb40bb846702361b6c01d8a8514f61a3453e403b83d2110c34b867d1c963cc401d815904023d6236dc6a90592199c36c91f3208605dc1d6820100791b6609996a08daf349c67f854f1a3d044616481110dae1c4c33386632a7908663b4845b0432115236bc1d30591044612b813302211b465418a790a9e29fa367cf3509923c9a164c2c90d520aa41d383ad25da04ba35bc6890cfa1ab67c38fc08d573a6473e83b514bd19f633e8aa70a9a2a22354c2a90d8102be057924c8d434074962871c8baf588427a43c18a9e314a0d0c1a10bae1a4a02fc3c100bd1a7613584528cfb152c2a88a8a87832a7433e42c985920aa41d39023075a4bb43c0877f07160f0434e849508d21b0234ec2a9075a0b240d7929285930b24154840e8d271a4c70d86cb1c41175e0d0819903163c143688f0085930aa48f992ed074e0e2c811869d05ce1a842eb8261049e038416480d50cf21152350d3f703191a7615382a9074e0e2c1c6902306d6566434dc6c1076e1c82207c40f0d811a6680e86d90e391a5e70a8f61097a3d7a088c11108ad02be79e80ae8d271b347224691874e0e2c0c64415882a0ed41d88f1a882b3c447b443a987ca3c4a0d0c41503410c3618683a88d1b3144b01468ba4422e8a1b8c37111fd07165108a31038a29e2135c0bf019e09aa2ebd30908a618cc2eb43a9875238721f2cd1d07ca34821d4ce190962386a088c3a9022206da186c30d099212f47b8430d861a3dd201cc039006e00020c7ce4b031e37ea0c6c18d08a91a1e0298055075919fe8be845a8cfb19f430a85fb153d19f655486031b0919de93582a90cee1b02035c06b1b3d19ee2a58d5280d701ac6ca467981a6433233bc6b9025e0e9a33ac6f70ce3153423c833c8ca70d6499746518f1a1e3c66b464f8e161aea325c7a7189d182630486a286b7153c39280b31bca4ffc3ae964b0666084484840ab9d1a0ab4055813726e211f41ad40ab855a54941568e8d284602aa0a6d215029917de2fb860d0c0230322fbcbf10bee2fba213ccd3084d0d6e1ad83a68c5b128c26bc63d23cd0e5e00782a5072d0dce04784d680df0dcc0378a9689af1534284436f86de0e5a0eec1dd09ae2b522fcc34305a111c6a4a85f8872f0c8c1948fdd2c8d07661cb81d881df1c54077420f881a083a012c22900491136341847087770204226411187760442073c0e70e3d055e3db815689971e8c265425588f2095230ec7890ef5186ea7a931a879f0f3caa646178e16108a2fcd41b15b5178e2a68fde879f2e041e786131731103e935805323a50dc62f1840f06e1178e57d840d158517862078ab88bbf1cac01045a38f0645342d196008bbb183430c8a9a8bb7176c68b85f71a19176e300860d1ac1109e2138cc680c70d6c03145d9854a0dac17743fd8cd2095ca7c849d0139018e1fe802d00c50c7e18f92a08baf4f8411681be854f0a9c968456f8ade2adc2068ad08b8f171c304861714a9175659785fd1649174e09189ac8ba309940e045cf84761a8a2e6cd7b0b2d172e0e08107037d109657b940c83b7076c21245c9adbe0bb22abc78d0aad171e52c861118cd0d3e1bb82ef05da4efc1a784548b7f08c422b414d829a0ea22ddd5c716e50ac615885b68b73) (ReplayFast.packedGroup 6 0x34434080c105ee0dbc4f481730bce1ac46f193ce84bb1b0435e870b06de57ec2a480171d861e9c3d2858b04ba1964a9582f72086356c319959311d623b4448827b06e21ba41728049240250c434d4371abf61e9c2c586bd0e161b0412e86590c66410c00b82f72a5605dc1b880490dda27a21b8c7a7002e00349e7427ba08654ac2b584750f0a59741cc84870f0601242ba86fd0b2e17941b8425dabf61e9c2c586bd0e161e94360836f08ea005c761813301a603441138fdd087654ac17b90431ab6107c319838702f6564c1fb88eb11e222443e68463037a105402483b70e3a1cac12e85cd18d1097612e8757078209ec2a8848b277634ba231c7a70c66356c82180c10ad61e1481889e908c61bf435b81c488771e9c38587a525da11fc242843b0e02155a21dc3370875155e3d3959311d6229c09980d3044e3f7406887a50aae328c33c966f0b3e598c20a849321da178434385b68b171af43d395fb0d82152400b858b0cae17c438581330cbe034417b9043048205ec986458b8cae1af438586c10cbe54ac0709043002e0bdc2a487a70f4a050cafd8133083e0e1c06980d1044e05ec1fb845708aa099435882e5001a10542c586aa8e033f4c1ea86ffaab2184ca8446d78dc21ca436e468b8bca1b5c910868a8dfb01946d68dc9097a3742348c7250d211bd617e80e68bef55dc1ef85f68ddf013c04d86ed80760eb2375d4910226123c78440b5ad7a013c05a46a98d5233da201c79f08051ba60e081bd044205ea345c68b1a7109762f2872727760972372c60d00c91b8e00b81d48dc333f43098d488dbf184c6c846dd9766184c5c346db969a586c56446d98b2e178a36bc7270b3a4884562812316911b466b78d5d091e342214bc29711991a2e2f287290d15152600b94fc88771e0c2a4843b02660c0406982268d9f235405986cb89c62462354cd411a6e09ec7e6469da9b22d32348c5b70e520f545a646878e4e1c9412e8ac1171e58ac5c943f59ece0fd41c28bcc8c2318446948d9f299a3552308c61127fe122c69046119a02411c6a645e399a235dc5cf8d350bc634322eec5dd1a1a1844543433fab320cfa33bcd33011e2e722f0c5e116d61c945b7462d8c4649b22fccac315822b14a998abe89db13b406a431f809a0c7a2f2c5e51a621ca45cd45e58e4e1c945c645e18e521c9c64c4493892610342f045d789c61c822dbcb610e52317a2a1cc6b0a8631ca2c8cba5011e34ea2c6c08f1a89150e2f98c7c88c311845ca8725177114d63948727151509763dd87bf17522eac12e8b9089f335246a18fdb1a71135e829931489a754bc69544c58c0e054220fc41f0d81120e24186c08973357c6b8848f1a1512ce2eb94ce870f07f40698132802f0e1c00b449b85860b1c0fe42559aa635d469382551b3911b62a8854d162905fe99a817e86470bec191446382ee27cc31b939288c31ca43938d52888319f4368441fa29a1642207c78521da1e346a88aaf19de3494a548d9a87e3163420043ef815a1c7a1f6c2d305ae1da21d6c71f011635f401943a78a8606a21c6c729087d0e2e3db8d968713184c5c9437f8be2179c120423994ea08e4582422dab9e4a34116840081271dd42cc809286df4a2c8ca871c868f034c1684345a58a59ec3b342bda98e04da158c031299d0ab6317928085530b7c22042a7a2520b7c2b4876e80970af4089949107da3c2200bc04b0cc6005a150c0d328c90a063378d46829b552c6cf40178712012c0a682b10116005c38f42699f3a3e4c2618e2e82a71b343658f64829b005c38e84690d51005e0258017029a054c97582b082a7005c23386a8829b023423682b0802f012c3348269002d04b66528ce9083e31fa01dc0bf01821d1a00bc04b09f200ec15080170e720dba00bd30100760a840a6804b055a1bcc0018667251e1e041c6877f23ce27cc93b811b26e211d421c856b002e103c00782808077012c0e9803b260101d61a3837c8077000c025814d0cce15ac00b815305c600ec1d683a700ea04b41c5415380ae410c34384872a5611ac15483a70efe135a0a6c04b0cce18f2031c05705c6018a025c389009505160a98d9a825f59f426a93791c8104a66bb8727173d024e3db8d6680c7024ca6580631f5612e47d240ab8f6e31da049c46108c63e9c25d8fa080c713142598fb4809704bc1538129251e0a8493b878106fe1dfcb1f811b1f0a06e40078e8d26e209a405586f30646018c23a846908ce0bc47ee871d035205343958537018203442a185350096179419491cb05ca000c1408439028a0fbc62c849b1e3a3c3c1a2809287df000c21c83ef068a134c3068d8e828b000c1408ca3087216dc0a28d011a1a16740a8888f0e4a214c1f88c908b6f0fbc269859d112a225c3e688f32b26369c2458d5689a731b424d84d31e1e19046b1848f1ab105360a6871c850356f4aee81130b6e543c14087aa8b7338b47cc84bd1f210fbe7158f8f097a3e5a191d6bb0645010e02183ee829b06a40688543029a19521c5c7810efe0e2c26b45b7ab7a1834aee413785de17e41754129855204bc1d683a707161dfc3c081370252135a28fcfcf0dad135e36083b7092911061718d64847308ec11c8ce688774bb40fd440f9f2a38a425e8f8c825f4bb409742ad807645ec0798328853f18d4a4f863c825f0aa40974231819e))))) (q (q (q (ReplayFast.packedGroup 6 0x4cc06980c1044e48cc17894570146040424d82e7022a10741b988f910a63aac64f85fd1949045608a8452820310a4a4483010c3605b408082dd037905363008d86816702cc01086c1001a11fc97684850b421242059c00d0cce008400686c108fe4bb42428359265e09c476195fb03ea1eac47988bf11e21f3447580b30266030423a80170f0a48cca2b814d194605d4271871d0e5616ec30888cd038a01aa0bacca304e21eac47588a70f0a16ec46681c508c613e20a6c2710f5623cc45f88f10f9a23ac4539489038605d4271871d0e56053430881c50eae09741f2417584e21eac478887511d6229c4768785029a09f421d81c506e243b43db86a882db10a4180861b078d02ce32c800c807f2fec6198c2118163f64616400d83ea1b0401087a72b0e0dbc00685f11526356c0b5968b2b2e161c02e844927b61c72006c6c1208654ac01095872bf61af4059865d02660344006836b05b654b41c3400dabf6008405995870d82197409980d3044e0bc406880c103ea1e9c1b7856b208611d400b8ec3007e515c9de8095250e121c38e846b21ca49d499282710f560e240b6841d27de51844f48175001a117a0b6c8eb10aa3aac0a0c3cd195500fe3609587004202ccafd865d026603040fa87a703d215aca9584750886005c761838725c610a49f7863d01da0e241f084411f123e54756803f1ec103b6998858481671b04ac3836f2a5657ec0fa84750d7a008400b8ec305ee050405982e505b60dacaeb856b0f4e07f41c7842929124cb41f881c30c6609c40e086fd046a09f43d581e10f7e05b4076841903e507863d588eb100a43b40fb85e5024606320a0d5872bf61b040a094572466030409941418d82410ca958133070e03440f040b38d82410ca9595872bf602cc377945681671b04821952b00421af405982dd00921a6c1d6834d060610a41e3901108a502ce3d381f500421b04afd958708da18cc00b82f706de15aca9584751d860b9c37e82c7028215ac37e827103fa5224aea800d016643b429a8a38828306f40a083c50f0609c42ba87ab11d622442cb85e501da43b2236c36f208654ac9968587071e51dc34281a90dde0edca2b804909360b9a0f0c1e12911117e22086ac849b0934b0c41f58cbe198c360802103ea0dac22f41f58d82410c0fa95872bf60cba231c7290e4a2eea13ecb3516722c4c5948b170a9a123c13e43c1878201bc2ce445f8652036c22d432faa56195c1c341f5a912535c12993528043008433381f508be192c19795872a1d0cbe76187a70042117c0e981f5190e1b0423a832f0f5507d601086671d86005c22f87a70042074c1ea81f50d8211d43c887ab0cba0e2222fc66300410cbe63f832f18c50fee1fd85b687d74d941c4c8eb1122303c1f5832f0711107e6778cc51972564466e43cd91d622441e6832f192e4eec64a43cd99424eec64d4389879a304a197c8f10f9a23ac44086ce831b06345a68729180d07d600b832e83e723cc45f88eb112222042ce81f303ea0e24601950b0d450e261c4850887f71c9c3928b5687eb106420b8ab887d72ff49dd8c0087131534a858bf286e70e2436b427b8e4a1c9c5c9418d8e4a1c9c5a240218a920084a2b820b001e0dac02140ed81da106420b8ac281db2d1c20d8ad8816702cc20c8417143102ce516841b1435028e1f5861301462b1c20b8ada8147106c20c8b4a8043005c3d3827b0146149cafd80170d82028c35e870b08ea3b0c3c2959311d62244010816d016623343ba85971aed02ce2f285b70db61ca422f4021802e1b0405195fb0d7a1c2c13d8ec32b2623c43e688eb11222204a87847507820dcc01080b301da2c22059cec3002e1b0423a827b01461af438585492a5657eca87959311d6220447887cd11220f041b9802110ea02cc270875d00ce0d540c640b388da154420d8b9280430fec271871d0e56008405983f487f7551446a83f581da2c321b9c89111021e14466877500ca165c5cf8b1f06e634d21e0c5e50e4a1c9c560961b1689028e32c80a286e32204aa2851a84bb15441fa40a38d82121423f95fb04f6097435e870b08ea4bb42a480171d8604cc0698227014603a41e083fb08aa0d5417296c100660c041b88d290c26367a1b8c78507120dc446688d908290fee2bf92ed0cf20fec180847b027200cc0b29440882b1e143ac875d0e561c7427183f50c2627fc68043f59a4215346a643898e4a1c9c1c48b7e8783005c0efc7a729d6519a074c7b70dbe0192051d5fb04ba1b0423f84850d7a1c2c09980d3044e09ec9768549002e3b0c05186232b2623ac42a8fdd05e2543c2bf83c102da03a42db81df06020cdc09c803302ca04641fd841483bf05b42f081df07e90f06311950f0afe0714074837106020cdc09c80332d820594172811907f61152074c56b21da1edc6e880e91b21071639283c0814757ec35e870b1d86543c00b81c502da1a7405185350d220f8460341c58d7a1c2cafd86c10266034c1138fdd018227a417383551d86005c13d959311e21f34475950f0f0a107c3ae80a30f7a07141ed83e12a162f220e2c67d038910ee3de821f08322d42051d0ed0f6e028c613441f8d220f063938b9686e315bc1ea849284f7195c00b854904ba1b0435e865f05ee09ec31385d105ca4c2213dd5fb002e09743d386c10d7a1c2c32f90430266) (q (ReplayFast.packedGroup 6 0xfbe54c9561199d0fae2278238859f005c33180a2820b0b2c16787a102d6189c0818104879b105c5de43c987922d3c2068bd68793105c2058b70878b15dc2d843c184a22cea1dfd4992d164a2c1c640758822112c6158331181100ee01d80748537147c6ce867b1a4d0a3e14d828e87730fbc05682ff09da1c721d6c4d31b490eae16594a4820b3f94082437187220dc2190c3df181509d63d180c92a8e16240194101a4b609d429f862302024f6411294bd05aa5902179ccbf1809011e165862702d652f4ac08fe506420bcc0234105820a17ac25280d4867f4c8427042458ad20cfc12243a7a8f6509202ec43d00b90d361ef8b0319b2174c666403f807e0d321cfc7b728b50e361d3871c87131ee420588cc86b723cc45f88f10f9a23ac4408f1906b50e1e7c886d51ed90dfe278802286e71c3c169d3052b761ce4169957486e30b0caa8434da8d22f8a1a5c63f0bd90cfe067834b07dd0cbe1978419082e2b32197cae308362d42184c70f0a210be618d84aa8147099431380a32c82032403b814a85bb0f6c1f08605178d0b6e97680ea819300bc064427f8ebe569a13cc69504fd076e06181da84bb034c1844205ad7a007c32c8023080e13d20fbc2fd248e2c642728226833f03d4acf41758c1a1f3a015c02b001e05020afc60d08f209f20a0c021001a039c01540f388c62e5a073d4750e1604d416594e505d603cc03a403f87be2912015c02b0cce00fa015c6c1001a005c073815f01ce00fc0068021002e17dc01581f681cf003400b80e7002211d401f95fb1d860b943c687ab11d622449dd82050cba1e9c1f583df14d9039e3d3800d004200fc0e982050d7a039c1b7957b08ea005c76190070cba0be4651813301a210f40ba82530f5623ac1f581411122102c19790ec80570964a95862702d659040dd80492c0200ac1e4415f84ba0042073c7a7001a067c00b803f03a6057c13c847500423b0c0fb833f01cd067e3d38021007e074c00b800d02be09e423a8ec3067e067c073c01101ce09f20afc20508ea1e9c00b803f03a600841c7800d1d8607dc3d3865d02be094c3d588eb11e20fac44887cd07be109c36c415f8f461e0c2ba82db29d209f4a2f815e85b71e143df85e5031a165c1ef889306c60d32102c663007d05d60b5805d297a51dc16d832905ba1a9c102817486c71c9c3928b76869b33045bc838d19bd067e2f8819f06de54ac2968386867f54ac821849b03fa034caeb81a905ce01dc1db432f865e1c9469a92211a790cbe6bb92211b190b962d685b2858f1e9ca2c40e78f4e13fc0c6872528b900fe00695fb05ca005c01080e703e63b0c360847504a60c5c3d588f110ea0b1c1ef803e862f3f541ef86fe85cb197c07341f3a5da07cc36042c7883e33ca14bc721086a1c7a13ec78501d223ac3d587712a51057e1c49331182103a6448829681cf005c00680e905ca109436084751d8657ec07382530bee1eac0af88f110ea09f41a490ec84fb17dc13e831707be2fbc6098bfd2b2230420afc2530f5623ac44887852442165c3ba88cd058e0f7c61040e7801a1e9cafd80e905ca008400b815f01ce516218bcd5d0e4a34b2172c0b50d810b1e66c8725197909f666687251975057ea8c86c125da19ac2c3932d07221bbc1b794770652156c342836281cf1b040b587a30c4e0e7c07382f906de057cb4595eb00b9073e0e78bea84bb183472742538f1e1e342d48650841f163c67741f78f4e32ca0e2c16b0c4e06f2074c01701d200340e286c108ea3b0cafd87a7157a2a4c07688eb11e222443e686d90eea103c1e085e481d3083c0e286c108ea1af40068021002e3b0c1b795fb03ee1e8c0b580e90f020e3c9399667237e1c7a074c16b0f46554499682db05ba04cc0e880e883ef1e9c0fb420f838a1b040068021002e3b0cafd84750f4e09f41c7926103ef356c0fb41c58d8211d400680171d861e9c129825d041e57ec172800d002e094c12e820f2bf60084219838f0d8254ac1b7847525da3b0c3d387a3265a10dc3c18133009215d4060868106fa0b1c0e2837e858f03b447588f111221f3436c425d8d8254ac35e904904ba1c84b58871e841f1b0400b82f708ea1af400680211d8657ec10795810c4e0b74b4442538d8257ec19780170042003412995fb0d823b0c23a87a7058e0b9612081f6858f0e3c3d1932d0f0604cc068845c84a71b04a95801708ea1af400680211d86094c12e827d893652f4107425d867e533c32b95c884a700841c786c1002e11d40068ec32bf64984107c5f703ef09c43d588f10f9a23ac4488abd0db21dd434590ec83eb052c0e041f3890a11fc32941e1a4b609d4ae0847f0d8107161df82e68387094cb0c414d829a17f43098d16829b0534690417583825b4c0db416d8ade083c20c83aa826b1c2cb3c41018afe188c3d1816b2a8d03a60db82e70772168a059c16b037a5a2c02495b681470994313816b03750036ac386bd0d820404172800d03ea008423f92ed090a0d6499780b3153a17c405181352d41028e0fa8021001a1b0423f848525da0d64059932f0202196407495d706aa11d400b8ec30f0a57ec113836b05e20dcc05188cd11c6236441884150dba1b8418b808f0ba90406ac3800d0cce07d4010800d0d8211fc24292ed06b202cc2f8932f153a587432c80e9002e1bfc35e87852bf6) (ReplayFast.packedGroup 6 0x19bc66e406b8e2a531c1bb94af214a52ac13f94af0cb21c547a590a5298e569433284b280c7018c3d082cb0e1604d2031c007008a002c309960f00d619643198da30d42196c0a0856b00c61ae47e18fb90a96123c69c406b800e01140058613177e1eac47988bf11d62244b07868900d6539c6aa86650c661a7c2a281a51f6e5954256956b0956146406086690b01069636884b10b99056e165827306b2537c15d40cd8f4652bcafd80cd290a162424a40cdaa320aea022c04502b502ce3d094c50e0e1552022d60f1872011405980cd03ee0692048ca930c7a02420fbc715298e57eca8c86bb05564cb41d984a1071e0ac20d2d60f019a001c5dc84170b0e1e8c32d932d08c20e3c1c88254819b001cb078da70e2a03343d0855529890336b0780071b4e2ef438a843103a618cc6ad87892bf6196c35d829126520bdc0fb872105e206940668b27006a34ea066c48f064e3b9a059c659008b583c0228c3881230fbc13682b905d2051ca0c82391da10116003960f019a534c0f180450be2181c2fd809103a61c54a6382371ab6055c06495fb0d76108415d8589016508de38a94c72be63d2c01981fb0272058c29c8338812335d46c58157012101161c587891b4e074c38a94c719ea2ef459d823f28e6355ca1585470cca0d64019816307563694a8c813d008a1a2431984d31f6d04be09795aa83c7583ca2c40cd800e583c11b80cd0be2181c2fd827b06ee52bcafd8715214a5874a558537067e074c0f182491ab50cfe0b581030a5509ee0798d750122362a066d60f000e08dc06695311b4d0336b078007046e369c6cb8b3b06ee52bcafd87152c3a32b414881e3049203346bc424985560a747a5813903f60ce415d4237ac1e001c11b81d31b4d08de6d38d97156a2ceca5795fb04760474656829120c21e5c0cb41cd8cca00aa003c007039a08dc67483df185908de616823707c203cc3a4833f155504060f08659020108de61680f306ae002cb0783e1046e09ec39383cf146a2e845d8944d091e23ac4748891108619943198b990aee4ba42e98f4102362b1c0a7953a846f03cc0058bb7082e08dc3198d5b04910d5e3c7878d1b0109261388d871b3643b4247844a846f03cc32c800b0f0a08dc46687b71b2108de4758271029a1eaa0e6c00702b7583c6d041578e16039c16582ab0995001e003815b02ae1c9c5be83df16a1055e309800b0aa2583c0ab87a10e16539407382cb2bd21cac14e82ab04921d5c01988db094623b41d341578016055ca74800b0c2615443a49459041e1e34831904721da23c4479866d073e1f3445f925b0cb61d7435185e30cba113c0e7852282af184c3c285510e9209c41d388f111e61f3445f87570eba1a8c395844f02ae10cc876820f19ba1a849bd848f0ad6371a0b8c551080e4a220adc00702b600a63d0870b01ce0b2c37882490051056eb0794d30876056c3c48c3882b736942a886f719ea2ef47ef835711c24a2445f838b071219746c78b3b0bf64e5a003c0f32c1e001c0ad872716a1056ea8085511872184c0ad87a31866418c21e88f111e616ec3e688bf071e10a4a71875d0d460f2c1aa82352cbd056e30987850aa2509447888f311da1f3445f87570eba1a8c3958355046a114c2178429079a16ec47f40f38f421c2ca7282cb2bd2150407984fd02e204d60e686ba81e70b2c3d0870b049257a409a8029846e0aea003c74901e6001c0148727067e0d7a014c3e1005216ec20b815b06bd00a600587890aa210f455783710206056c1818ca70f7200a497a443d8c26002c2a8878d20c643b447888f30f9a22fc3ab875d0d461cac1aa823508a610bc21483cc800f583c21d8006879f19941e74007ac1e03cc3a480070c2a2ad419fc3710206056c0fe409182020782003d60f01e60e243c484430aa20ebc50a8bbd1b4a284420b86f70122233495b833f25ea4a2445d821107ce592c426800687130fe41c5838f26590cfe2a888cd256e4bd49448873117608d43958355067e1c7c22984752a3a10a482440f38aa21d241c4800b0c2609c482387ab11d623c447987cd117e1a8c11a843d0e4e03cc32d8ba6887b002c3c487570eba1cac1aa8453085e10a41e685bb11990f36651871f26f64b040a04389871205f4221960f075e0f9c425887b079a10ee3938bbc879b0f342fd8d8e879b1e242a88bbd082e10f41e68da50dee363c2698673087635e419e86a10c6611dc23c84e71aae13c47d7443b8cb210f21e6c69f012222f43ba889f1b4a17046c74389ac1e0e24393835f17790e26b07805f0f1215441e6800b07c203b447588f111e60e243e688bf0eba1a8c1aa823508a610a453143cdac1e017c31d843b079a11246d284d308971a846e44449956a363c9fc8d78887b01141c5809088771d2433284358cb21032219c65d1579055e2a894e919ba055c6704431aad61aea213c38f084b1aec35e8055086d01be519872700dd107e056876686db3a4456541f78eee36846c78d79167617cc1284171886205c41e34061871e490421981f706da0182204c40908162fa220ece91079210a492f8acb15c10fce0e483f288231a242084415853615ac7784411808a3bda207c63520b90e462718494851f0e44147440d8d1201142b5829b00be18ec7e04407889e50da19fc551067d0fc65568ced07ba30c2162c2c519cd))) (q (ReplayFast.packedGroup 6 0x11e00680252aba013402c80471b1d0166aae8cda808f001c00680252aba013400780471b4a55740664047aaba4a5c02382a50d7a1bcca298475051e003c0be83af284611f4031803301fe36943c98d791a5630e450a83ad195a01841fc92211d82412c19e8895111e14843a5855310ea230c429884309ba01642e293a304363aac19a90a680c70dfc37a40618cb61592023d43d00c2011a026c65f0049011e2048c8d17ad009602680472c1e00946ad8007054a00ac005800f28a611d46b082710f5623ac32d8891277635fa026c0472c1e363a023c04d008e0094003806308ea514a031c00b1aee05d4694404d808e583c6d34047800e0094b078d5b008e002c3c787ab11d622444788875001e514c23a92211ada34340f38d72808f583c0128007001e0a94a2986bd08ea1bcc6bc8d2b1b420eb42a8833c804b583c00382a50cca00ac6c780072c1e0a94332802b1b4e001c15286650056583c0078da52c1e001c33282a500560a3ca2986bd055e11d423f86f300665afc6958da11872355c6568fd90e4a21d49fe400d801a198c0038025001a583ca2c803f9d6e099c9199452804b1984006401185ca0fc2006c0070022583c00682a50056197420640118cd200360088007054a00ac007800d04da15acb07863b09fe017ca1783ff287a0fc414d87250dee373c7ac8dd107d65a72008c00d000e003c012863b00be0ae4a178665005200fc129828d289a00442a888eb11e6224445f8609144608fc11d85d3147900a60a3826d058a0ba40488ed108e22fa2012c79d0e2e50ec3d984810c69003600380250052103c31b814713e60a9400682e9082900a6012800706d60a94105800d29ee10d2012c665081e27cc31b80250cb6051c2ac8689063a3bda012c9f3028e18dc174865b0821001e0038663000e018c014862706e2009402380348053001c02680250052002c3d387150166074c1298abd0cc20504148865f0bee1eac35d88eb08ea224432b83412aa901360038663004a00a40058007009a197c2fb83a711d623c444887cd00d606341ef8363069901ae55e8785119a178c032852302be0c840e7402580c6001c0128663020a197c0514025800e018c98580070cc6001c031802901e6197c13294d7009a050403585f1053a00940fe849b02c610bc1b2811527ae0702035c14105220994a6b816d01e609c432f800b0f5623ac420889100d606342f29447024617e439487271aa901ae3c288cd0f720d24183852280c700a416380070052018c1bb81c300d600ac38a94ab054e15a40ab406b800e018c1bb85632955018e0038663000e195c03187a30a6605b46518029000e197c026802b0522002c07985dd0f0a03b44758841112223342f2818d00de511a031c029009a00ac0358ca302da018c015829100161e9c079824104e21eac87688eb0bca063403788411122511a026c661000d011604c804d0d7900a6022802900e61c2c08180e6806b032401a4073800e00a403983710c4e032433180358cbe05ac3138421038a01dc019844508ce1b0417186ba805300a403180072c1e01143308c391b1e534c6bc8bbd03a61c54a0f95fb26520a4439082f1006a1ddc1c983c0806b00d40ad87291aad00d667f80351621056e2fa9624805301140148063000e583c6d3960f1b4a583c6c7960f0cc20336695848f0dee35e43388d5680e7078c022c007008a033403941578ac2125a039c663261e1074079865f059e0ba40a3866107122cec32b807302860002039c67700e615e42c68bac80e711840ab808f19fe01cc5464157946e2e24039c60f00e50116003804506ee070c85294ab0ad202b20a6c08f000202263e5808929260bba035d489085257540d94045800e0114aae865f01e619846d38d2b1b1e36946bc8d57075a19d2022c0072c1e03cc20e80630cc601143308460808b051c120863905d21a8477384b91b82198412080450a06054423c8d1480c7197c0034045981234cc54693f91a75001e02280071a4101160038bfb00c601ac022800707be32e2031c045000e555c03180071971018e0a680450016001c03280631a5234945fd8b8b0f1a0f8420b8727150e035c0808d0c829b0114003800b00ca03cc138814d1a522fec5c58727082e43b2031c0072c1e03cc0ab942e808b001cb078d2a804b126c0e581fc800f00940228063000e0a640ad80cd8e2a531c21380cc82b70114012806313f2583c18b800b074e23ac4488007053202cc38a84310d7611d40ad86331f72123c9108d6882b700940228063000e0a6438a86bb2c1e074c01f85a5046d018e0358025000e367a012c02500c61c54a638427004a033403141358e2a531ca15855e819b1c54a6395fb2a3249ec25086ba80c7018c02280070a5d018e01280cd00c5040e155815a80c70094022800701e6040c61b83e100c62aca081c7a3071e4a7418094e3084a10dc16b84830019018e1b8810303f9009603180450c26002cb0780b30e2a074c138843100d62af401286331bae3ee487681a50cb6050c9948eb31f7e14041798cc5091e04d20d2c6130d123f24a7f814507be123c66e40258cb2009209ac3df17fd0096022960f00c61c543328141298e57cc7a5803303a602cc035800b0c2609c43d588f3117e1aec14b9459027209240b18025078e0b540db82350ae61a8ca7f827907be) (q (ReplayFast.packedGroup 6 0x40c5e780070192040c331818118e631ac98a8899108e0d8408e817118ae18e477c8dc1294615dc20c8007032e30ec2948661190a021c63040c98182198c0818181000e0f841ed80c902aa051c0d9800f2b0e198459e8bc329261192064c15507b60f8433180070182040c0c082dd2a0e003cac38423167a2f0ca498bc108361ca404780c906e612fa064c6fb1b7e43b2060c0070182005c06483e10282197c5e24141802e030400380c907c22f1c5e5866305ba040c0c09315112e23cca2784bf02820a9c35e40c9802e030433181030302001c5e7811d0cbe051c003836118e6369462b8639091e03247734155800605c2060c10307b60f4c00b8bf907a60f6c0818017183e05546d28663000e180c247865f0c720ba40a380c11dcd06060c083d307b6005c5704181800e2bcc1f08017159d040e0b88663000e05748278003028e06040818ae915de2bb45758acf091e04840648eeb0dee2bc41bb834f290645aca5541038302001c63a8007209e0604641800702e2413c001866302ba051c0c0810303661ed40d2848f01923bac37b8c868193001cab580352cf612b425592c501a60344018817905a201b4064818b09d6131c6f341a5815e198c0018147000e0ddc1a782b722f600d40d28b5716b62d645af8479091e19fc76f41b3823e04745e241a586ee0adc000808f18b631742478eeb1db60c3c1858ed31db24294294829d2b49040e3318003028e001c0328103015e2d541bb834f056e45ec2328c4c8303198c0ae81710006051c827800707a60604032810315aa0ddc057834f056e2d0c8bd846517d906061e98171000630840ae817100060f4c60b83d302e2000c8278181091e30ca0c0c57702aa198c0b880030f6a17c43d7878b07a6171444e8891262a54cc3308ad682e3198c03087b502ba1ebc3cc85f10f16005c0b8800702ea0f745e84175800e312a0b8c3d307ae2b4c5ed8bdf17c22f942bb931502aa123c10a40478b72011c7c584c31c4d03360668a5a812f0a9404b416b800e075a0b3c3772955058e389815b8f5e1ed43cd8157884618d20a0c007069e5162099c2232d2504569df835107d9026604c876e822308740a5410d8e261a92082c54705761af2081c1dd14f62c2c08e8bee81df0a9407786bc81e717d49c040ef854a1b0407780f28203508461a40f38a2e0ca2077c00706d61c5c37140ed85e2175c32340e7800e13ea066ca4907a229ca064c2c9019237cc3668e02819313542678f22818300d4ab584ab2cf600bc0bb81108123024406084c30976383a060cf5309aa3832046d2ef06ea023497683250e39023612b808d0a7616fc27e40b58c7e1a22059c36d1d222b82021c00f04163adc1b582a50cce010a058c70b26510196058800700ca0f5462c40659a561c5c0588065150e001c1e98c58816302c40018bfa80cb02c40018bfb1f0a53bc6948d0d0f5e1e6c68b87b50be201945c58727082e5892058c01719722fec00383d118b1028e00380a307be5ab2051c007187a0f5465b409985be1af204bd57b05fa1b0437a8019016901d638e8713291e1aec285807481274a0438c9255036a0d3a045cddb1d3612f474e4073811a022c88e807309ea0304068841e81231494709404f809e171c635860b18f9022e35d80758a624d2c039c659265101ae00387a480c3005ca2c400b83a61c4c35d86630cd2002c16f82a922d61dba005c0170e26018c17f86690cce499ca5f93292b764efc35d80b10e3a1cec243846720861a94331865d0522022c178806b02360804af2925529424a04030940b0be20d540058c5917f60f4465c400b825e11bc3c4806f174e53540058729062a20bc44980931fd101be2378417174d01ae389953d2942092c176831f29f1018e142830325864daa030c7192a620bb4002871c80bb0dac1cb40598afe11fc242847a809f171c52e404d8bb6336a023c4d50976389201fcecf1c1e06047834035895a12ac060881480532a1c557848f1541009629b874680231e3ca354007a5da005c003400d828a123c1f2400b850234f2003c00d000e0044014800b006a003c3138259004900d6003801100520f8c01f800a8053002c0088007001e00a43138371006900a6014800b002200fe98794588053002c0088007009a00fa008c00700160044152802b051e00a2008c00b000e003c152801103c2416c02c804f02d6514c02e957b06de197409980d1008e51dcb36838c80bb0dbc0f0866b0b0e51dc324838c80b30dc4014d4532846059a008c0070016013c014800f054a1e8c2b5960f07fe0b14a17801109fe0a6c37b872503e6507c1f78a930c7a55f47b08dd104c63bc41d08be9149605c4a8d953900e900a6003800b009e0a94b079263152618f43348028809f003c3d18eb7009a01640b5837102025464a29836f009e121c1db8589071a17ba02cc04d06d60a9410594f71d6e003c2b5829b0a1e0b0c02c824d012a19740f9863d04ea0ef421b4059854a0dac10594f700b22a4c174863d028e3bc202cc2a503e5013675b809700b20dc402640599d6e025c152850f058601360b39452808f0bd402e402586e205acb2081bb00ee04341df400b80160036003929103a603ba005c00d000e0a94023802b0cca009494b85f7001e094c005945308ea1eac475865b112216d4aaa4047801a0094023955d1b4d) (ReplayFast.packedGroup 6 0x188449281710afa19bc32288a9113e17040c040c1841a17c492c80c1149a047c49d815b030f19a44ba415b841a17c40428081209a11e44b940c1810a020491d88a9112608342f8904d24b24bfc091890d0cd20302079c0b90072249a05cca01041a18bc82d817d0be20204042807f02b622b440480f3030e279c8268247017219a44a34187841a18bc4f8866f0afa416c106862f02b622a444f85f10102021482684752872282c2e089da81e7056c454889f12fa25cc4bc866f01e606069fb8a0a82b70204042923b1fb6279a043c08100fe28541068003010e056c616892d20b618bc4fa89d11ada197432d894b13c2091c829953282b7021c001815b0cba25420adc6590cb626344f8820d0be2020403f8123048e201c449859d252a02e605c905b0183060448e40b98182277a043c0030071018e042807f1d463a5a00cc06324f60064039406d80161c7a029c017186d00e602983d307b602e401c806d02fa021a036c05307a601b201cc05307a600e4036c3d717d500e6036869500a60f4c1ed80b902fa08349fb871720d61e6c0ad818f030e00e4032950b184230cc37b848f03331a847da418780a60f4c610819900da153c34a805307a6305c2bb818708de067445d8891262a066a0cec06d0a9e014c1e983db017208342f885cf03371974571419980a60f4c605418f80a60f4c0c7406d82fa01b402983d307b61c5c05c4053833205f4029419982fa1c5c0094195a5da0a8c191803282ff179c34b85e8807f05fc01f41938e3e0cac390413388aa04cc22d418b83162cc205fc0bf21fd063e0018c36806312ac2568031068d062e3378b2c831343b40038282830f17fc2e1418387a2004a0c0c47902e105d61ea80171499021e38c808682e3005c02a8a4c82c7000c526415d800e077a0aac00703a905360038a6e80231bec0084147800e1522074c78701d105063928330823b1ca448740f986aa1c940c440a38e920192049c2a501f1015602a800718b101561c083d100ca008c1cd87150126164c051924b250254f43cd85f10d7a345c1488cb92a620152051c06507aa028a049c06507aa024c051c9d70112028a049c0650e2a0f4c1e88093010e2992049c06527ee001c1568093195d04563868092815f1c54057410586d6082c15294f681ef001c07b41038f12105c393890081f303bc01540f1802e05aa06fc591164d036645c8114818b0d4c06e80d91d2616f473c407ba5f603049b4406b8872345ca48804680c3001c15940238cc257dc38a802280ab2c4c1288bfa804701ec976876f043201ec35d865f2086499c32b82972b921dbc357866326ee4c1402a87b500c20794011806b09510186003807b0d761dbc2b4866308261abc3da865f090e1acc97686bd260a01543d2901300c206ec1228017018a17dc66581c7167503160f58c4315cd01ee38a88c50e3a1d8400b8377000e008494c81d480ab4bb410b805500f61c7439d876309a20ddc226806080f7195cae185610e76523202ac76b00aa195cae14055a60a001c06292ed0e421c7417f80df015a197ca55875f0d7a1aec93380550b921a0c03d916b02d2401206fc56929550316a4195fb0cae1ae414b8f8500c502e600b8c3881131c54109406d8026008403683d31555021e8278021000e0ddc1a7876f0ed603d40b1856c80db008400b8c2c8027004c003802118fd017618883a280a7001c0ef8c888027021c0018012809f318c2a78c868027004c010953d018a1ed201cc021000e54fc35d81790cce066c8b58de320620672009c013010e008401c8049a14a0ddc3b7959f2a7e14dc05c80f8807301740098021000e15ac03286150072012435d806d01123bc402780532322066405e909d1c9502260ca81931c961f947ac406d8042169431e4049804215ac02e806d0d76012484e80f10112066c06f8f0703063b3a06fc18703263aea044cf31030e3d62036c0210ad60174036811b0d76066cb38804f800e3d6477881a3035e3cc40c5818e8073152c12d4013810e017401080070cd2004c332806502b6313c0c0823b08461af40a381b30c7a3be47689031229e510c6f684d51de1004e02e8021000e058c0578181214a0ddca15876f0ace004c84e9569069e1b9c3628423298a051c02781b3053e142c7738ded1df23b74777803901bd021e02e800702ea0f7400b8bd080bb001c52f40218042198c515802100ba1984547405d810e0224030800700b9022615a8087804228e43318017011e021c27b80890206198c27b8089002e023c0ae8147063a0002064c38104a21234060c4791a2d021e3d3806100061e9c00393cf00430304043948b000e008406481ef130d0326043948b00c2099c0a0909d00360414043948b01820084030865f0cc645ec0648181000e04740478eb706b9050601080872916018406082670cc61764330800706ba060404f811d011e040a08ec00729923022081c65f01930ba42574021810e522c03080c104ce198c0c0800707c20f6c4b58bc10c3200842ec8b3d0cc2027c5e1808f01921be437d8bcb061212fa064c0c1010e198c6ef8eb3032a187c2574021a13a44a400d810500410306043948b00060182043c171000603240608103010e0f4c08e800f169d047604380c902060f4c3318181060a197c17481470cc2053460440878cbe198c0a380070192)))) (q (q (ReplayFast.packedGroup 6 0x3641b392910e1a0b443da83770372008c00c948325da0274a47873b0182002c1258157052d0306976871301b20de40dc83770f6a531c1b392910e1a0b4400c9483013a107c110847505be0a441a2800d0be2005c011826d055a06c4064812f1e26015406040c98be20f9423784b501920e74636848d03162bb2064cee51bd21354775409d800a0cb203ecf931f1e03b40a24045822604b409780298cde01f200cc7130031003638994c701b20d9c948870d05a21ed4014800d003357bc361400d81b20ddc94887130f6a00a403687af06f206e4011800d003250a432e9410801b03641bb92910e261ed4014806d0f5e1df416f94c706ce1c34168837903721e9c0118749001a108c0228635013a06c4375866904de043c0ec813480db088cab3404584060112006c0d90e2606e4a41847505be0a443da8029046a531c1b392910e1a0b441bc8377002e008c036948f067605841368abd04de0ab40d58223001a0ea4090400d891217c4097816d001a11bc0b78d3d0b2e224445d80c907a250541f440c996020324620406d804600140368116805300a406c83772522559c11480c308720d9c9e08713298e0424af98f4b03f60cdc01985a7023104262f880d906ee4a44014836727821224386801703721c4c01186352506520c14882df08ea06dc08d80f50cd2196c55e8075000a056c0848cd119de167444c8055108e123c1d18381188104261e8810882b711bc0978bfa8213122409083e9025e0244006823f15d903d694181b90e264ca40b082f6813b12240844029805203d404e92ed026902760118713002e531c06c8377252212243da87af2bea520c94182df005203d431a83b70efa0d9c38682d106f206e43d38749013a05d40c081b702961974084c15b008e001413480ed028a04220c0d2a902f61954a9f804702b70f940ad417581b21c4c3d795f50372008c00b94c706ee4a443da948325060b7c01480f50c6a0edc38686eb02c20bdc0db92a928510586005872080531c4c3da870d002e18bc01c8028821338ac2618f9a81eb1c4ca4187b5004618d4821802701b20d9c389928305be03d41668379083d03d60b08233021206da06cc71300461dbc06c80f52b3e144ca41416d87ca05142478d6081b31c4c9fb82ed01b20bba0b1c18b1651056e7508e2b1d123e6a039c1b90e2601cc93d41538c4254f209fd3c10c35048602a8bc081db054c1c340e98aa235b2060cbc717822f2c9168bc481331af401182df033e026205cc1911e8d02de2c18472802b120c015401180220052052c011016d024e6f181b7156900f6136803c810f214c45281c901da3d9a042d05b02c5020e317820c810318ac106407f9a3a01f603e807f0102365c042871720b6020c94c8d7f1b2a36442a893f71b26123c35d86a11f6a144c2b540858102365c03f86f300fa020c6ca86f727ee364a041d4a11afe005c61382ad2522359c63b83812bf60a441288b2d2a6254da040c017184e001c80a407f802e00e4552407d8be201f41068d9680fb18343098d670cbe364203dce1f1c861b5472b4065802605d455a40638a9e1c9436086bd08ea1bcc4ff86cb25e901666048ae1011e2d3a008c00700b2004403d83df002e25a202cc07b07b20046003801100f6005c043812080230044031807b00b2001c03289a100fa3b0c0e687ab132e18344ce407d802e25a43db807b0f0a01fc0418291054a255c393841724d1019603d83d500c601643a4801700ca01eca26860d0c2625e432f8c2c80b301ec3c880b88023004400389b107aa01ea008c08100f6001c043808500c630dc4b486570f2230b40498a0b2b0e1c2c14e82ab00b225f4008806480b31aec03d87a700fa1e7c201805908fa02944ba897326ca177a049c07b186e513c3098064810301ec0038087010a1e140408083018230dc4b4896d0f720e14049865d12a605b439392428183001c043807b0102020c1ea89a9131e024c0608956810f021c03e8088810b000c0434063810e03a4001800702b623ac05788a7100a01ec3d381d300c6196c332808507aa0602031c07b0f4e074c040807f0106050c0319485027e064c3268e7e827f018c38d90a480c701ec3d381d3028600acadd871d0e420eec505963d21d204fc35d919500c50606040807f127e091c4ce415b80f604864c183d5135102160408085024103a603d809301d223ac4538081010a056c4b0923b12ba060433289588303021404088eb114e48ec4ae88811e32197c4b1415b91d6220432d89591e32195c4b140e981d2005c0ad40e991d620b4393808300fe105c18c829100f623ac0e686c108ea27c43c288cd0dca03a20adc72711d62204416808500fe020c0ad82910632106c49d8663185a141c0c3415b91d6229c03d8081010a00ac0e689792476196c4bf412192f248ec4bf4087810e01ec00383d5132501ee03d8007002e270c4d883d11319047e00b803881e700e47c340c18e4e491205cc0071361021e00b896e80f7021c3318087142a083400186310be202e403d8a4d1276047c32b925912fd01ee10686250c6217c433080c10cae01ec486946d124d01ee040807f0242496403d89491132202412340c1810201fc4a0891d13be135c12340b9810e285410686310c56000c01c8920810f021c5038a15000608342f88081017203cc06080391242) (q (ReplayFast.packedGroup 6 0xd541b480ed01d2035c0a081c30de61d6c39581c702a61b1c30e41c78e3a1414271879f0326190a0e2c0170181070e076854f01b1046600b8154816302c4047811883833ba4771818b1de506be331865f035e08ac00b831c835f198c00b81af0367030409180ac835f197c06441a5804201ea0d0ce550d1a38220cfc19d1ea63d740368e0e833b067403981891c250676706806f1ead03d699380f4833755bc15085708327036433780dc80ab136c02a419189b201520c7c4df00a906362708054831712c402a4189897601520c3c4b700a9061626380548307133c02a418188ee01520bac48f00a905c62fd805482df181c02a416d8c7e1a3a03fc4f300fd058e32b807e811700e40454161800a0322066c007019902de23f80b68223014408840cd807203320afc00729a905762a88054822f153c08b40598f1201646dc40c38d8211d42628054815702b4a28848c802b0054055405b87060e040614015802a016a0adc0150a85016600a8058812700540494157802a2ad206fc01501bd040600a810082a700546d24147802a0eb20a2c015079102ce00a80b2826b005414d412f802a1182096c01507f1048600a8a16823700545084119802a318208bc0151811044e00a8d52821f00546a5410d802a2cda084c015177103d600a8bb481e700545de40ed802a369a074c0151aad038e00a8cac81bb00546c740d9802a368206bc0151911032600a8d78818b005465440c3802a30ea060c015187102c600a8b62815b005459d40ab802a2d3a054c015164d029e00a8af2814b00546ba407b80f600560038014813b12ac80e95ba80430084106408988f2015202dc00716f5015e2fa8054809f1b4c30e40218c621c5c010404980ae0152023c6990d41011601187150091005600a814700574bb404440198152127c9a84015828e005c00c80470056197c00a866302ba099402780450c4e016c170930880b7099433186bb20860bdc24c404f85be4c22023c6610033006400b803900aa0274027879107b20f5461686130aa21eac47588f111e623b444887cd117e011c33290470d46084460b898900b62d44a29865b08ea4eec03f405b8d461e14393875d0eae0ccc071872b2c9602949bd880f00fe090c20d843e808f006400b804f0f2201541ea8c2d0c261eac47887cd013a15441ec8039005615ac152818d0eae1cac38e80a7265202c417182d70d7230cc945830d008e016c60b8b511816035c20d835a814f006400b804f0f2201541ea8c2d0c2600ac152818d014e199c19740a78f5623b43c2843f0145013e02a804f0c2631fa027c0170032015402780a700560a941fd8c6d18c62f445b2841702bd029e0a3804f013a006402a80a7001e0a94a29820b05f6196c1b580e12b2611d403f82e711d623c4033889110ea4eec07484e0814f013c04e8017003231b45e88b65082e1c9c13e84750cb6193c055950f2a3d013e3328017003215ac02740a38cb201fa027c1cd054a0fec5e88b6518fe318c0ae80a3009e199c0a18af5011e3ab46dd86230311028e33383f4813b005c04e4019802e015437d8019013b30dc1ea8c868123196c03f408d8cba01fa00cc7a7002e1bcc00c8ec300aa1be401182d3041e0d3c03582a88117060c526407d8dee015203dc11f156901ae38a806a80eb132402a4073897a0152037c4d500a901b6261805580aa028c0028d2880ab001c02a406b8d76144c0b3405580aa005c09083d517f5015602a801717f10056155801480cb0e5420240479b86375436a8dc6808b172c0fa4029853a0b041734027811a147200cc03900c900160868004801b1a4c03d400b81da1302002c71300461ed4002862902a50016002865b0e26036494187af2906001498982ab0f6a0de4a63800b0b4a4ca403a81db0159002e0399282800b4a443868713068a0034a6380d906ce0b441bc837703721e9c3a4800b2ace4f041148019250657d416f9153004e03247538e411e5a3de47a28005006e3ef4053401981b20ddc0dc8019000a01d2013c017004606e406c837700de11bc1f292910016559c10480c3045201b41b393c10e1a1c4c1a2800d298e0b443da85f106f20d543d3817d055a06dc09b80510522520c8a9847501ea19a409a816301fe02740488045004e0bc402380dd00520ed48f28c6d0fba40a4b0d88510fae22541f391dd106208fc1898b5c808f38140f68ddc804f009c7028e232312386a013c0dd004e00a2022ce7b03da3bfa014cf7b09aa3dd2013d1e520ee40a419a87d723ba022a005d2910e1a1c4c1a2800d298e03641b382d106f20ddc00b81b90046002c060817d055a57d4941948305be03140db8045005203d433494172d9a08cc01383b8808b39047c78f2d1eaa0afc7bc402987ca0114002807d292200a4096404580d6011402340c58e261ebc06c928305be1dfc948870d068a00341bb802325520314200806b008a3e3c02383e4819304bc7dd8e411d123a9a062c0d929060ddc0dc809c8183002c948870d0e260d1400694c701b20d9c16887b506f20ddc0dc80230c6a57cc84e8019000a01f406081790cca54fa060c0c11f0e2aac7208f2d1eaa3de48a98667144603149d140c1818206840a240c19c823cb40c28f5480330364386837900461c4c3da86352be642741a28017003203cc0974019807205c2005c713298e) (ReplayFast.packedGroup 6 0x7c06980d10052095c0218143044e3f74015817500ca3dd402483b507623ca47c586c92cc633e2015c01100020372014c01100020054255801908a619e406880d3002200043d2822721d20fdc18087830272018cb3180770125007e0228011002a4bb400f8453233a028c266871c803f004400080150956007c00c4023805203841e1401f84c2093c06a80a3099a097200cc0110002069431d805f0ad604d40a38fb0802b004400a80b700220004350401588d2514c00886670cbe006400084ef00fe02d40c99655003e054c0508167026a3ecc00a8eae803313bca42856a802b05d406f4011823202c400a80e30022025c0794011860a006401e801100560a4402680c90046036435e85f30c661c2c02381471b9101360158291007a0c14008805b0206225c0648019009e1b0423a8d5b2c364884054402b8192013c056803d060a004420b80190f12016c091802b0206087c44b837b000e511c1d1838102b500ae00c87770746211444b802b01b100f600a80e28033046402880190736005406480e3002201343db81628033013c0564015809e02b408c807b0032157400c840b0f1200543dc88f910a60fcc0b1401981b2013c00a840b0f720e0c1cd80c9003200f2015c04f073600aa027c04f2af6038c027957b025a1e24205811907c6016c3a480150cd20a940078eb702a602543608071250a2462027c66300ba0e0c3c4805b002a0e6c0a08145025a240445f887703d2046422180d902ba032401e816f023e0494027869f0d460a4410890870d7a1b0437984750319013e3c48015073605040a2812d0f82211c02e8197024a047c08c8007120222fc44b81e9088605bc351869f0422421c06b804f0d7611d49dd808c809f1e2400a890110ee23e402d86f30e164bd40c7818d02a61654027405d8282038a02dc11901da002608f8167214a055c29b800880a7000c08c404d802a0374060804d0789008e096801101b900560538023002a014c0dc80f080a7008c00a80a7015e03b200ac12f002a1ca400b804500c1005600b80450029008e01181b900a5008e003806b0022014c0e2805b0cd2008cafd948302c20a4423a80aa80a7029c02980a7021e029c334810d014a01ac3df8003018204040778011021203141c180910af207240438803107e01740fc406b814e03b40118d5b0c66005c38a948300d6151c0b08475013a03dc04880c3032602d482c81891f91030e0c980b51f6d029e39280e901de029a058c0030181029e39380f2811348844c8807982ea01f40c84071826a01f497a40658ad604d40ba8ea480c701940fd4051a52e0692015c0dd0192006494a401182820044015811880130ddc090800880230044076403d8f1223fc1bd83a30522030a008c00700a200f40e2800101e600443c4839b01661c9c47f837b0206225c06480d70b360e04031401180a207143c4839b016603cc39388ff06f600f40008163019202b408d80d701b20e041d18291052a0a4cac3815300fa51440ae92b702a208bc97a9319042208f40c0857b0e5e1cb40084063a88a0e8a028c03d0f6e058c07980d90eea1edc00080c9015a51440ae8599112a220c04880e90112047201ec1c500020e6c00cc1b30191000600086bd00a2006401e862d25da11fc311857f00f20aec0b281bb00c60344b4885e7051203aa031c019007a028c31686230cbe15fc0bf822502d9014600c803d0c5a4bb423f96c10575012605880a6806737ac77a806d1dc90006834801900021ae402440018066000436040338cca41a40744001818e1bcc028807120d2006400b80330cca197c0318c370002515c0844001826a15ac047800107423a52031c47520d2005c05187b70cbe199401981350e4a018c6168789083203d494483550651018e834801701461edc333865f0cca00cc09a856b00c603041948789083203e2031c7b70166016403140c7a0d2026633380ac80e31b043338665000e121498e80db24665ae422c820520d9014600b906902a900ce38a801920d200cc024c62d00f500ce83480330c4601ea019c0190cca41a403d8099037a3d2c24280a320d2199403d86bd03a6059402484cd25da00cc0ca927a80933d2c06382ba807b41a403d40198b561b042d586bb0032199c02880070346041c05185a70b56199432f803d054a5a5c038827726ae1c5417081690ad603f4024834b05b501c6001813b074a08b201ec03d0032014408385a70b56199432f87152a3a0b8c2b58071009100662d385ab0cca197c36086bb266e071c2b58019007a5474171804900e200bc09e40718cca028c1a59351093e06a201ec0070afe1e7c763810b203e0e941cc40198cce028c2d585a70d82070c32f8665038e15ac99b86bb0afe00f4001870b05c60b84024845508b610b42158019207a01c48189026803304ac24e8018807b41a42d381c70cca199c05185ab0d82197c2b586bb007a1c2c17181bf009207441a581a8807b055c171803c838f16aca4141c3805a0e541438285163259a20b5ce470c823932087c39b02d503d607a810e822f045c616414183a6046433186670281045e08b8c36806700cc180871f0e4214f4266417182e249720a0c0c901b219a4abd81c5002e507c0a0841701e5050604685792af604bc00387b725da240447c88e3112e22ac3e692ff02ae095c28e849d08ae))) (q (ReplayFast.packedGroup 6 0xf44610404f8072015c526815d009d01460bd805102e50176337800480b7003ca6340018002066a025c00100950166000813e80af000406640558002559a004c2b5001100ee000803a80a700041184051a0b60022027c001029901263188008808f18a400440458c4a0022020c79b001100fe3cc8008807b0004671403780023372019c00106f9009e0008a1e803f0004675401d80023112001c009003e00740418002803f00249fb8009002e004400f802707a230dc00e8c3320b61c5c6108057006d009e00493f700121c5c0198057004e001c6418037a47e0222019c00718ea00a6b118008804f001c0088c86803f002400880210e2e007a010c00119e5007e0048001003a00ac00a862919ba33bc03e8175033100760048001002e047c38b808b14ed004e3d78008800b005c000815f1859000e0008017000e558a000c009000200d40a48001000a00a46bb8009020a1c5c0098035000200146b680330832000c11a802920b600ac0ae8d61025235cc010807d02ea1a846e54005801200a4003801f002608342f88717007a11d40028b390082321a002c00920b600ac01e956b08ea1c5c1068003036200d400e80051b36361c03e81751dd500760048003046a416c009820d0be205741458026800700240658003000200740148d7680070024000801d20b63584004800302ba00740198001252600a482d802b00261e2410685f1025235cc5cf807d02ea01e443996b70d421c5c6e540338002007c58f401d8012000c014905b003e007459c8027803e057459480090056007c10685f101122cd200ec009003a4a4c014800700261e2410685f12c36123444987770702321c10f8b64803b0024148959a8007002482d8001006a007c009820d0be200146b68b310e2e41ac3c58003008a009c2ce888f108600740db814f006e002400380350056004c10685f10ef20e0463783e90b890076004820d0be2001400080351ada416c38b8003008a009c2ce888f1086001c83592ed0f16007c2218b3102fa00ac0098017063600742558137033a0a4408880e5091a03fc3bc838118de0fa487885c4804f00ac00f8017000211d40c2807500860be46f7400380121c5c00280070056007c0138003003a04dc148803f0012007c01a8b31000235b4002802920b6001c0158013041a17c42ce848d112a0e0443a8c6f18f201e463d4003801206dc82d802b000600cc77a8deb2ad6060c77040038012001c3d7877f25da416c9548029006a000c2b584010a1a127487c871c804f0024014905b00121c5c0048067006a00ac10685f10092225402388751b063664013817508ea0152024c009006a00046b68005041a17c42ce8475004d011e0048035005608342f8889510ea366c03e803f03190116b5392f30d7901061c08037a9461232013d2f30d7d00160d7801f002600046b681231661000e0048005041a1ad4001856b0a2600f2010c0090002004c3c4820d0be24adc6b6400380120004106829f036a000a002c009000a0024010911701cd007600b8001003a00b40a5401f8012007c12f800104ae052200fc0110cd2198c2b5800908b6013416f8669063e198c027804120b6005c01c8007041a0dac170802707fa049c0d381e9011a07fc35d8001088654ac25091a3033e0114024804700de007c754803702b1011e0238ea4809301cc0368eb1008f00dc0244045834201140c48046808b0114720404f80120004170953c809b566c0044049a10e05641088f328083002400d845720b604c40db820700821b22022ce3b0c823812014c0290011004e01580170002305c009803f88ea00f605d80088027005c0088035002630b201ac0210011004e0048013041a17c400b8c21186e30cc0ae808880534a4408a40138012005c01c80848003002410685a50001000e004929100124fdc38c834e8003002438b801308b6002400993f70cce0834001862f010200041ba8377007a45ec01a82df217619940518039016a15ac220802903823d6c75781f11ec500f60048377002622e4106862f0102000401e9643008a028c3328de3016a15ac220803e808b00242d3820c807b115c009c00927ee22e4333820d000618bc0408001206213a403484ad008a42ac2288377222e028c01e800100d2028c16c8039002600a47894045801208343178667010209ac9fb88b90266172201fc03f00520112021c04300de06140c48e308087010c71c818b1c85011e0b58e06808701d40398fa4807b00f402140459f523f140c18e4c8087010c71b8e4d03163902021c04300ea01cc7d140439f52061c7d9403d807200a2015d3f7001100a67a88aaa803f3cbc0398f3480331c240044015841a0022008c0050011003e38b80098232004432f8011000203740078011002a002406c80ed02ba05c40e48098801f003c071401581460042007c019001e005200cc01f001204d400c8009003e050400a81430ad603a4076870b0d7611d406c80f3015a023c6dd85148033007c0a0800900a6006200fc0110c2e005200cc789022e050c2b58058802b004433280110cbe001c0228153002a01f40764015808a04d42b5801100020054255815300a600641aa836b06ea04bc333809f01660164015817500ca007c6e39288803f0424089808f0219006600880010f4a011409a856b002a12ac976801902a6) (q (ReplayFast.packedGroup 4 0x405f82ed003a0082000c001002a00240158025002606ac0d38049000a005c001819f003e0bb4175800b054a014a005c02525520154152803b001a002c039806f088e02e477540138036006400d803f0025006e00a8001001201240028031001e006c0bd802d05a202fc1a180030046010a00dc0cf00b60b42004c0150012198c9284009801200640008177005e05e406884a70066006c01680cf00b2590c27496452552005c0258e810072293450e83d1004d00ce00a800102ee05e400d80bd013619943308634801300040bc8013007e033c00285c90012014a002c001002a06b400b8005008a00cc88b8ff90036014200ec2a50039009625584ad005e03440bd401d8056003c15e4005835a595a000c02b006e003c0088035003a000405f8005000500762d78430800300f400a804d0556403c16a82df006e16bc0078011006a0014001856b222e0004aec8025012201747898f811e9a0072002c0350022005c002403d802200d400b803d000a000a01ec04d054a003c0088035017e011a01bc00f007a010401b40478042172201ec01700ae003c00a8017007901060208012807b011c0454033809e000a010c0fb0065007e02f801f07a231e40ae8c80803f007c0ae803c800b00140ae8c37190e0f44010405f985a0574617405798ea) (ReplayFast.packedGroup 0 0xe0044014800f002600540048049000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41007 : (runProg 6 (evenMask 217) (s41007,get4 s41007 0) p41007).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6687 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h63 h64 h84 h94 h100 h114 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s41007 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3449,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u110 Z691 110),(R (R Z4647 u63 63) u127 127),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5365,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2250,Z6762,Z2250,Z2250⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3672,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u1 Z827 1),(R Z4844 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u114 Z1755 114),Z5500,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2432,Z6923,Z2432,Z2432⟩⟩,⟨⟨(R u1 Z389 1),Z3877,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u117 Z1067 117),Z4982,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1934,(R (R (R Z5662 u63 63) u100 100) u127 127),Z1934,Z1934⟩,⟨(R (R Z2690 u20 20) u50 50),Z7189,(R (R Z2690 u20 20) u50 50),(R (R Z2690 u20 20) u50 50)⟩⟩,⟨⟨Z548,Z4302,Z548,Z548⟩,⟨(R u57 Z1239 57),(R Z5248 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2115 121),Z5797,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2963 121),Z7630,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3505,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z736 71),(R Z4739 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1574,(R (R Z5389 u63 63) u127 127),Z1574,Z1574⟩,⟨Z2271,Z6817,Z2271,Z2271⟩⟩,⟨⟨Z298,Z3729,Z298,Z298⟩,⟨(R u84 Z901 84),(R (R Z4875 u63 63) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1803,Z5559,Z1803,Z1803⟩,⟨(R (R Z2477 u46 46) u64 64),Z7006,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨Z456,Z4011,Z456,Z456⟩,⟨(R Z1123 u94 94),Z5021,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1986 7),(R (R (R Z5692 u63 63) u100 100) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),Z7265,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨Z568,Z4339,Z568,Z568⟩,⟨(R u28 Z1302 28),Z5278,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u110 Z2167 110),(R (R Z5852 u63 63) u127 127),(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u121 Z3059 121),Z7799,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3564,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z777,Z4788,Z777,Z777⟩,⟨(R Z1605 u127 127),Z5434,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2310,Z6866,Z2310,Z2310⟩⟩,⟨⟨(R u71 Z322 71),Z3763,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z944 84),Z4926,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1827,Z5605,Z1827,Z1827⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),Z7059,(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨Z486,Z4079,Z486,Z486⟩,⟨(R u71 Z1158 71),Z5195,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2022 71),Z5727,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2858,Z7303,Z2858,Z2858⟩⟩,⟨⟨(R Z598 u92 92),(R (R Z4466 u63 63) u127 127),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1385,(R Z5315 u100 100),Z1385,Z1385⟩,⟨Z2210,Z6155,Z2210,Z2210⟩,⟨(R (R u62 (R Z3194 u46 46) 62) u64 64),Z7843,(R (R u62 (R Z3194 u46 46) 62) u64 64),(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3620,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z801,Z4813,Z801,Z801⟩,⟨(R u1 Z1666 1),Z5462,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 (R u110 Z2388 110) 126),Z6888,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩⟩,⟨⟨(R u7 Z341 7),Z3831,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1009 84),Z4950,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1844,(R (R Z5631 u63 63) u127 127),Z1844,Z1844⟩,⟨Z2649,Z7147,Z2649,Z2649⟩⟩,⟨⟨Z520,Z4223,Z520,Z520⟩,⟨(R Z1208 u20 20),Z5219,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2064,(R (R Z5760 u63 63) u127 127),Z2064,Z2064⟩,⟨Z2911,Z7557,Z2911,Z2911⟩⟩,⟨⟨Z647,Z4527,Z647,Z647⟩,⟨(R u28 Z1410 28),Z5343,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2234,Z6731,Z2234,Z2234⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3458,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z705,(R (R Z4706 u63 63) u127 127),Z705,Z705⟩,⟨(R u62 Z1504 62),Z5371,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2254,Z6777,Z2254,Z2254⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3690,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u65 Z849 65),Z4852,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,(R (R Z5508 u63 63) u127 127),Z1765,Z1765⟩,⟨(R Z2448 u127 127),Z6934,(R Z2448 u127 127),(R Z2448 u127 127)⟩⟩,⟨⟨(R u65 Z418 65),(R Z3927 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1078,(R Z4991 u100 100),Z1078,Z1078⟩,⟨(R Z1950 u46 46),(R Z5669 u100 100),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u114 Z2694 114),Z7198,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z553,(R (R Z4309 u63 63) u127 127),Z553,Z553⟩,⟨(R u121 Z1268 121),(R Z5256 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2123 121),(R (R Z5810 u63 63) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7723,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3521,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z745 71),Z4749,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1580,Z5400,Z1580,Z1580⟩,⟨Z2278,Z6852,Z2278,Z2278⟩⟩,⟨⟨(R u7 Z306 7),Z3737,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u114 (R u84 Z905 84) 114),Z4887,(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨(R Z1814 u100 100),Z5584,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2485,Z7020,Z2485,Z2485⟩⟩,⟨⟨Z469,Z4021,Z469,Z469⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5028 u63 63) u127 127),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u7 Z1993 7),(R (R (R Z5706 u63 63) u100 100) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2792 62),Z7273,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z577,Z4359,Z577,Z577⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5287,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2177,Z5963,Z2177,Z2177⟩,⟨(R u28 Z3091 28),Z7809,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3581,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z783,Z4796,Z783,Z783⟩,⟨Z1614,Z5441,Z1614,Z1614⟩,⟨(R u110 Z2323 110),Z6872,(R u110 Z2323 110),(R u110 Z2323 110)⟩⟩,⟨⟨(R u71 Z327 71),Z3799,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z950 84),Z4934,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1831,Z5609,Z1831,Z1831⟩,⟨Z2616,Z7071,Z2616,Z2616⟩⟩,⟨⟨Z490,Z4091,Z490,Z490⟩,⟨(R u71 Z1167 71),Z5199,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2038,Z5735,Z2038,Z2038⟩,⟨Z2878,Z7392,Z2878,Z2878⟩⟩,⟨⟨Z609,(R Z4478 u100 100),Z609,Z609⟩,⟨(R Z1389 u92 92),Z5320,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2219,Z6639,Z2219,Z2219⟩,⟨Z3326,Z7849,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z156,Z3644,Z156,Z156⟩,⟨Z805,Z4828,Z805,Z805⟩,⟨(R u65 Z1692 65),Z5470,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 (R u110 Z2394 110) 126),Z6893,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z3858,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z4954 u100 100),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R Z1895 u53 53),(R (R Z5637 u63 63) u127 127),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2659,Z7155,Z2659,Z2659⟩⟩,⟨⟨Z526,Z4255,Z526,Z526⟩,⟨Z1217,(R Z5223 u100 100),Z1217,Z1217⟩,⟨Z2076,Z5769,Z2076,Z2076⟩,⟨(R (R Z2926 u118 118) u128 128),Z7601,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨Z652,Z4562,Z652,Z652⟩,⟨Z1447,Z5350,Z1447,Z1447⟩,⟨Z2238,Z6741,Z2238,Z2238⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3473,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z714 7),(R (R Z4729 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u62 Z1513 62),Z5377,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2258,Z6789,Z2258,Z2258⟩⟩,⟨⟨Z268,Z3708,Z268,Z268⟩,⟨Z864,Z4859,Z864,Z864⟩,⟨Z1779,(R Z5529 u100 100),Z1779,Z1779⟩,⟨(R Z2452 u127 127),Z6942,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u65 Z427 65),Z3986,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1095,(R Z5000 u100 100),Z1095,Z1095⟩,⟨Z1957,(R Z5673 u100 100),Z1957,Z1957⟩,⟨(R u84 Z2701 84),Z7223,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z557,Z4318,Z557,Z557⟩,⟨(R u121 Z1276 121),Z5260,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2131,(R (R Z5822 u63 63) u127 127),Z2131,Z2131⟩,⟨(R u57 Z3022 57),Z7780,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3531,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z751 71),(R Z4772 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1585,Z5410,Z1585,Z1585⟩,⟨Z2287,Z6856,Z2287,Z2287⟩⟩,⟨⟨(R u7 Z314 7),Z3753,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u114 Z910 114),Z4901,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1819,(R Z5589 u100 100),Z1819,Z1819⟩,⟨(R u110 Z2493 110),Z7029,(R u110 Z2493 110),(R u110 Z2493 110)⟩⟩,⟨⟨Z477,Z4032,Z477,Z477⟩,⟨(R u7 Z1137 7),(R (R Z5041 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2007 71),Z5714,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2848 u53 53),Z7283,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z585,(R (R Z4367 u63 63) u127 127),Z585,Z585⟩,⟨(R u28 Z1346 28),Z5293,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2194,Z6031,Z2194,Z2194⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7823,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3586,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z791,(R Z4801 u100 100),Z791,Z791⟩,⟨Z1640,(R Z5445 u100 100),Z1640,Z1640⟩,⟨Z2334,Z6878,Z2334,Z2334⟩⟩,⟨⟨(R u71 Z331 71),Z3822,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z969,Z4938,Z969,Z969⟩,⟨Z1835,(R (R Z5616 u63 63) u127 127),Z1835,Z1835⟩,⟨Z2623,Z7078,Z2623,Z2623⟩⟩,⟨⟨Z499,(R (R Z4119 u63 63) u127 127),Z499,Z499⟩,⟨(R u71 Z1174 71),(R (R Z5207 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2047,(R (R Z5746 u63 63) u127 127),Z2047,Z2047⟩,⟨Z2888,Z7458,Z2888,Z2888⟩⟩,⟨⟨Z625,(R Z4487 u100 100),Z625,Z625⟩,⟨(R u28 Z1395 28),(R (R Z5326 u63 63) u127 127),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2223,Z6675,Z2223,Z2223⟩,Z3351⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3651,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z809,Z4833,Z809,Z809⟩,⟨(R u65 Z1703 65),Z5476,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2405,Z6897,Z2405,Z2405⟩⟩,⟨⟨(R u71 Z365 71),Z3862,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1023,Z4963,Z1023,Z1023⟩,⟨(R u117 Z1905 117),Z5650,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2663 u113 113),Z7163,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨Z538,(R Z4266 u100 100),Z538,Z538⟩,⟨Z1222,Z5233,Z1222,Z1222⟩,⟨(R Z2081 u100 100),Z5781,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z2938 57),Z7605,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z663,(R (R Z4587 u63 63) u127 127),Z663,Z663⟩,⟨Z1469,(R Z5354 u100 100),Z1469,Z1469⟩,⟨Z2242,Z6749,Z2242,Z2242⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z722 7),Z4734,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u62 Z1519 62),Z5382,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2262,Z6810,Z2262,Z2262⟩⟩,⟨⟨Z294,Z3715,Z294,Z294⟩,⟨(R (R Z888 u20 20) u50 50),Z4866,(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1789,Z5539,Z1789,Z1789⟩,⟨Z2461,Z6967,Z2461,Z2461⟩⟩,⟨⟨Z436,Z3999,Z436,Z436⟩,⟨Z1101,Z5016,Z1101,Z1101⟩,⟨(R Z1973 u118 118),(R Z5682 u100 100),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u84 Z2710 84),Z7259,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u28 Z563 28),Z4326,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1282,Z5270,Z1282,Z1282⟩,⟨(R Z2159 u46 46),Z5844,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z3046 121),Z7789,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3548,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z770,(R (R Z4783 u63 63) u127 127),Z770,Z770⟩,⟨(R Z1601 u127 127),(R (R Z5417 u63 63) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2292 u100 100),Z6861,(R Z2292 u100 100),(R Z2292 u100 100)⟩⟩,⟨⟨(R u71 Z318 71),Z3758,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z940 u20 20),Z4922,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1823,(R (R (R Z5597 u63 63) u100 100) u127 127),Z1823,Z1823⟩,⟨(R u114 Z2602 114),Z7046,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨Z481,Z4058,Z481,Z481⟩,⟨(R u7 Z1145 7),(R (R Z5055 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2016 71),Z5722,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u117 Z2852 117),Z7295,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z594,(R Z4423 u100 100),Z594,Z594⟩,⟨Z1378,Z5310,Z1378,Z1378⟩,⟨Z2204,Z6081,Z2204,Z2204⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7828,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3609,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z797,Z4806,Z797,Z797⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R (R Z5453 u63 63) u100 100) u127 127),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u126 (R u110 Z2380 110) 126),Z6884,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩⟩,⟨⟨(R u7 Z335 7),Z3827,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1002 84),Z4942,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1839,Z5622,Z1839,Z1839⟩,⟨Z2645,Z7111,Z2645,Z2645⟩⟩,⟨⟨Z515,Z4211,Z515,Z515⟩,⟨(R Z1203 u20 20),Z5212,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2054,Z5753,Z2054,Z2054⟩,⟨(R Z2900 u64 64),Z7479,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z637,(R (R (R Z4510 u63 63) u100 100) u127 127),Z637,Z637⟩,⟨(R u28 Z1401 28),(R (R Z5339 u63 63) u127 127),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2228,Z6713,Z2228,Z2228⟩,Z3357⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3661,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u1 Z817 1),(R Z4838 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1723,Z5489,Z1723,Z1723⟩,⟨(R Z2425 u63 63),Z6902,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u71 Z369 71),Z3873,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u117 Z1053 117),(R Z4967 u100 100),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1925,(R Z5656 u100 100),Z1925,Z1925⟩,⟨Z2674,Z7168,Z2674,Z2674⟩⟩,⟨⟨Z544,Z4275,Z544,Z544⟩,⟨(R u84 Z1227 84),Z5244,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u57 Z2089 57),(R (R Z5788 u63 63) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2947 57),Z7615,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z677 u46 46),Z4614,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1485,(R Z5361 u100 100),Z1485,Z1485⟩,⟨Z2246,Z6757,Z2246,Z2246⟩,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3451,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u110 Z693 110),Z4666,(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5366,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2251,Z6763,Z2251,Z2251⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3675,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z840 65),(R Z4846 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u114 Z1757 114),(R (R Z5502 u63 63) u127 127),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2434,Z6925,Z2434,Z2434⟩⟩,⟨⟨(R u1 Z398 1),Z3878,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1070,Z4988,Z1070,Z1070⟩,⟨Z1937,(R Z5663 u100 100),Z1937,Z1937⟩,⟨(R Z2691 u20 20),Z7194,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u28 Z549 28),Z4303,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u57 Z1242 57),(R Z5251 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2117 121),Z5799,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),Z7631,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3506,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z739 71),Z4742,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1576 u63 63),Z5390,(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨Z2272,Z6822,Z2272,Z2272⟩⟩,⟨⟨(R u7 Z302 7),Z3732,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z902 84),Z4878,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1805,(R (R Z5565 u63 63) u127 127),Z1805,Z1805⟩,⟨(R (R Z2480 u46 46) u64 64),Z7016,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨Z459,Z4014,Z459,Z459⟩,⟨(R (R Z1124 u94 94) u118 118),Z5022,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u7 Z1987 7),(R Z5700 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),Z7267,(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩⟩,⟨⟨Z573,Z4342,Z573,Z573⟩,⟨Z1313,Z5282,Z1313,Z1313⟩,⟨Z2171,(R (R Z5867 u63 63) u127 127),Z2171,Z2171⟩,⟨(R u121 Z3060 121),Z7800,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3566,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z779,Z4789,Z779,Z779⟩,⟨Z1606,Z5436,Z1606,Z1606⟩,⟨(R Z2316 u46 46),Z6867,(R Z2316 u46 46),(R Z2316 u46 46)⟩⟩,⟨⟨(R u71 Z324 71),Z3789,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z945 84),Z4927,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1828,Z5606,Z1828,Z1828⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),Z7061,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩⟩,⟨⟨Z487,Z4082,Z487,Z487⟩,⟨(R u71 Z1161 71),(R Z5196 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2023 71),Z5729,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u117 Z2863 117),Z7323,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z599,(R (R Z4467 u63 63) u127 127),Z599,Z599⟩,⟨Z1386,Z5316,Z1386,Z1386⟩,⟨Z2212,Z6431,Z2212,Z2212⟩,⟨Z3318,Z7844,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3633,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z802,(R (R Z4825 u63 63) u127 127),Z802,Z802⟩,⟨(R u1 Z1672 1),(R (R Z5463 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 (R u110 Z2390 110) 126),Z6889,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩⟩,⟨⟨(R u7 Z342 7),Z3833,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1012 84),(R (R Z4951 u63 63) u127 127),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1871,Z5633,Z1871,Z1871⟩,⟨Z2656,Z7149,Z2656,Z2656⟩⟩,⟨⟨Z522,Z4227,Z522,Z522⟩,⟨(R u84 Z1209 84),Z5220,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2070,Z5763,Z2070,Z2070⟩,⟨Z2914,Z7558,Z2914,Z2914⟩⟩,⟨⟨Z649,Z4541,Z649,Z649⟩,⟨(R u28 Z1413 28),Z5345,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2235,Z6733,Z2235,Z2235⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3469,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z707 7),(R (R Z4707 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u62 Z1507 62),(R (R Z5372 u63 63) u127 127),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2255,Z6785,Z2255,Z2255⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3691,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u65 Z851 65),Z4856,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1770,(R Z5509 u100 100),Z1770,Z1770⟩,⟨Z2449,Z6935,Z2449,Z2449⟩⟩,⟨⟨(R u65 Z421 65),Z3974,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1079,(R Z4992 u100 100),Z1079,Z1079⟩,⟨Z1951,(R Z5670 u100 100),Z1951,Z1951⟩,⟨(R u114 (R u84 Z2696 84) 114),Z7200,(R u114 (R u84 Z2696 84) 114),(R u114 (R u84 Z2696 84) 114)⟩⟩,⟨⟨(R u28 Z554 28),(R (R Z4310 u63 63) u127 127),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u121 Z1270 121),(R (R (R Z5257 u63 63) u100 100) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2125 121),Z5814,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3018,Z7777,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3524,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z746 71),(R (R Z4750 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1581,Z5401,Z1581,Z1581⟩,⟨Z2280,Z6853,Z2280,Z2280⟩⟩,⟨⟨(R u7 Z308 7),Z3739,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u114 (R u84 Z906 84) 114),(R (R Z4888 u63 63) u127 127),(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨(R Z1815 u100 100),(R (R Z5585 u63 63) u127 127),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2487,Z7025,Z2487,Z2487⟩⟩,⟨⟨Z470,Z4022,Z470,Z470⟩,⟨Z1129,Z5031,Z1129,Z1129⟩,⟨(R u7 Z1995 7),(R (R (R Z5707 u63 63) u100 100) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2825,Z7274,Z2825,Z2825⟩⟩,⟨⟨Z579,Z4362,Z579,Z579⟩,⟨(R (R Z1339 u94 94) u122 122),Z5289,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u110 Z2180 110),Z5971,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R Z3092 u64 64),Z7810,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3582,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z785,Z4797,Z785,Z785⟩,⟨(R u28 Z1617 28),(R (R Z5442 u63 63) u127 127),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨(R u110 Z2325 110),Z6874,(R u110 Z2325 110),(R u110 Z2325 110)⟩⟩,⟨⟨(R u71 Z328 71),Z3800,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z952 84),Z4935,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1832,Z5610,Z1832,Z1832⟩,⟨Z2619,Z7073,Z2619,Z2619⟩⟩,⟨⟨Z491,Z4095,Z491,Z491⟩,⟨(R u71 Z1169 71),Z5201,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2041,Z5736,Z2041,Z2041⟩,⟨Z2881,Z7440,Z2881,Z2881⟩⟩,⟨⟨Z615,(R Z4482 u100 100),Z615,Z615⟩,⟨(R Z1390 u92 92),Z5322,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2220,Z6647,Z2220,Z2220⟩,⟨Z3328,Z7852,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3645,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z806,Z4829,Z806,Z806⟩,⟨(R u65 Z1694 65),Z5471,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u110 Z2396 110),Z6894,(R u110 Z2396 110),(R u110 Z2396 110)⟩⟩,⟨⟨(R u71 Z362 71),Z3859,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R u84 Z1020 84) u92 92),Z4956,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R Z1897 u53 53),Z5644,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R Z2660 u113 113),Z7156,(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨Z529,Z4256,Z529,Z529⟩,⟨(R u84 Z1219 84),Z5224,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2077 u100 100),Z5772,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7602,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z653,Z4578,Z653,Z653⟩,⟨Z1450,(R (R Z5351 u63 63) u127 127),Z1450,Z1450⟩,⟨Z2239,Z6743,Z2239,Z2239⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3475,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z716 7),(R (R Z4730 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 Z1515 62),Z5379,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2259,Z6791,Z2259,Z2259⟩⟩,⟨⟨Z287,Z3710,Z287,Z287⟩,⟨Z869,Z4861,Z869,Z869⟩,⟨Z1782,(R (R (R Z5531 u63 63) u100 100) u127 127),Z1782,Z1782⟩,⟨(R Z2453 u127 127),Z6943,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u65 Z428 65),Z3990,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1097,(R (R (R Z5001 u63 63) u100 100) u127 127),Z1097,Z1097⟩,⟨(R u110 Z1961 110),(R Z5675 u100 100),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u114 Z2703 114),Z7224,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨(R u28 Z558 28),Z4319,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u121 Z1277 121),Z5261,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2136,(R (R Z5831 u63 63) u127 127),Z2136,Z2136⟩,⟨(R u57 Z3032 57),Z7781,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3545,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z754,Z4774,Z754,Z754⟩,⟨Z1590,(R (R Z5411 u63 63) u127 127),Z1590,Z1590⟩,⟨(R Z2289 u100 100),Z6858,(R Z2289 u100 100),(R Z2289 u100 100)⟩⟩,⟨⟨(R u7 Z315 7),Z3754,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z917,(R (R Z4902 u63 63) u127 127),Z917,Z917⟩,⟨Z1820,(R Z5591 u100 100),Z1820,Z1820⟩,⟨(R u110 Z2495 110),Z7032,(R u110 Z2495 110),(R u110 Z2495 110)⟩⟩,⟨⟨Z478,Z4038,Z478,Z478⟩,⟨(R u7 Z1139 7),Z5049,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2010 71),Z5715,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2849 u53 53) u63 63),Z7284,(R (R Z2849 u53 53) u63 63),(R (R Z2849 u53 53) u63 63)⟩⟩,⟨⟨Z587,Z4372,Z587,Z587⟩,⟨(R u28 Z1347 28),Z5295,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2196,Z6035,Z2196,Z2196⟩,⟨(R (R Z3121 u92 92) u122 122),Z7824,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3589,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z794,Z4802,Z794,Z794⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z5447 u100 100),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2336,Z6879,Z2336,Z2336⟩⟩,⟨⟨(R u71 Z332 71),Z3823,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z997 84),Z4939,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1836,Z5617,Z1836,Z1836⟩,⟨Z2625,Z7088,Z2625,Z2625⟩⟩,⟨⟨Z500,Z4191,Z500,Z500⟩,⟨(R u71 Z1175 71),Z5208,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2049,Z5750,Z2049,Z2049⟩,⟨Z2890,Z7469,Z2890,Z2890⟩⟩,⟨⟨Z628,(R Z4494 u100 100),Z628,Z628⟩,⟨(R u28 Z1397 28),Z5327,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2224,Z6679,Z2224,Z2224⟩,Z3352⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3653,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z810,Z4835,Z810,Z810⟩,⟨(R Z1706 u113 113),Z5479,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2406,Z6898,Z2406,Z2406⟩⟩,⟨⟨(R u71 Z366 71),Z3863,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1044,Z4964,Z1044,Z1044⟩,⟨(R u117 Z1914 117),(R (R Z5651 u63 63) u127 127),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2666,Z7164,Z2666,Z2666⟩⟩,⟨⟨Z540,(R Z4267 u100 100),Z540,Z540⟩,⟨Z1223,(R (R Z5234 u63 63) u127 127),Z1223,Z1223⟩,⟨(R Z2082 u100 100),(R (R Z5782 u63 63) u127 127),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z2940 57),Z7607,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z664,Z4594,Z664,Z664⟩,⟨Z1470,(R Z5356 u100 100),Z1470,Z1470⟩,⟨Z2243,Z6751,Z2243,Z2243⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z723 7),Z4735,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u62 Z1520 62),Z5383,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2264,Z6811,Z2264,Z2264⟩⟩,⟨⟨Z295,Z3716,Z295,Z295⟩,⟨(R u84 Z891 84),(R (R Z4867 u63 63) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1790,Z5544,Z1790,Z1790⟩,⟨Z2463,Z6975,Z2463,Z2463⟩⟩,⟨⟨Z440,(R Z4002 u100 100),Z440,Z440⟩,⟨Z1102,Z5018,Z1102,Z1102⟩,⟨Z1977,(R Z5684 u100 100),Z1977,Z1977⟩,⟨(R u117 Z2761 117),Z7261,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z564,Z4330,Z564,Z564⟩,⟨Z1288,Z5274,Z1288,Z1288⟩,⟨(R Z2161 u46 46),(R (R Z5846 u63 63) u127 127),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z3047 121),Z7794,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3550,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z771,Z4784,Z771,Z771⟩,⟨(R Z1602 u127 127),Z5429,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R Z2293 u100 100),Z6863,(R Z2293 u100 100),(R Z2293 u100 100)⟩⟩,⟨⟨(R u71 Z319 71),Z3759,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z941 u20 20),Z4923,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1824,Z5598,Z1824,Z1824⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),Z7048,(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨Z482,Z4059,Z482,Z482⟩,⟨(R u7 Z1146 7),(R (R Z5056 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2018 71),Z5723,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u117 Z2854 117),Z7296,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R Z595 u92 92),Z4441,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1379,(R (R Z5311 u63 63) u127 127),Z1379,Z1379⟩,⟨Z2206,Z6083,Z2206,Z2206⟩,⟨(R u62 Z3181 62),Z7830,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3610,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z798,Z4810,Z798,Z798⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5455,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u126 (R u110 Z2382 110) 126),Z6885,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩⟩,⟨⟨(R u7 Z337 7),Z3828,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1003 84),Z4945,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1840,Z5623,Z1840,Z1840⟩,⟨Z2646,Z7121,Z2646,Z2646⟩⟩,⟨⟨Z517,Z4214,Z517,Z517⟩,⟨(R Z1204 u20 20),Z5213,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2055,Z5754,Z2055,Z2055⟩,⟨(R Z2902 u64 64),Z7480,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z641,(R (R (R Z4511 u63 63) u100 100) u127 127),Z641,Z641⟩,⟨(R u28 Z1404 28),(R Z5340 u100 100),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2230,Z6719,Z2230,Z2230⟩,Z3359⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3663,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u1 Z819 1),(R Z4839 u100 100),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1735 u50 50),Z5491,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R Z2426 u63 63),Z6910,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u71 Z370 71),Z3874,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u117 Z1056 117),Z4969,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1927,(R Z5658 u100 100),Z1927,Z1927⟩,⟨Z2683,Z7172,Z2683,Z2683⟩⟩,⟨⟨Z545,Z4278,Z545,Z545⟩,⟨Z1228,Z5245,Z1228,Z1228⟩,⟨(R u57 Z2093 57),Z5793,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2948 57),Z7616,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4618 u63 63) u127 127),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1487,(R (R (R Z5362 u63 63) u100 100) u127 127),Z1487,Z1487⟩,⟨Z2247,Z6759,Z2247,Z2247⟩,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3452,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u110 Z696 110),(R (R Z4670 u63 63) u127 127),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5368,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2252,Z6772,Z2252,Z2252⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3677,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z843 65),(R Z4847 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u114 Z1758 114),Z5506,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2438,Z6926,Z2438,Z2438⟩⟩,⟨⟨(R u1 Z401 1),Z3879,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1076,Z4989,Z1076,Z1076⟩,⟨(R Z1945 u46 46),(R Z5665 u100 100),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R Z2692 u20 20) u50 50),Z7195,(R (R Z2692 u20 20) u50 50),(R (R Z2692 u20 20) u50 50)⟩⟩,⟨⟨Z551,Z4306,Z551,Z551⟩,⟨(R u57 Z1248 57),(R Z5253 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2119 121),Z5800,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7701,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3517,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z740 71),Z4746,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1578 u63 63),Z5394,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2274,Z6849,Z2274,Z2274⟩⟩,⟨⟨(R u7 Z304 7),Z3733,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u114 (R u84 Z903 84) 114),(R (R Z4882 u63 63) u127 127),(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨Z1808,(R (R Z5571 u63 63) u127 127),Z1808,Z1808⟩,⟨(R u110 Z2481 110),Z7017,(R u110 Z2481 110),(R u110 Z2481 110)⟩⟩,⟨⟨Z460,Z4015,Z460,Z460⟩,⟨(R (R Z1126 u94 94) u118 118),Z5026,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u7 Z1990 7),(R (R (R Z5701 u63 63) u100 100) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2786 62),Z7268,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z574,Z4350,Z574,Z574⟩,⟨Z1322,Z5283,Z1322,Z1322⟩,⟨(R u110 Z2173 110),(R (R Z5868 u63 63) u127 127),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R Z3069 u127 127),Z7801,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3569,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z780,Z4792,Z780,Z780⟩,⟨(R u28 Z1611 28),Z5438,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R Z2318 u46 46),Z6868,(R Z2318 u46 46),(R Z2318 u46 46)⟩⟩,⟨⟨(R u71 Z325 71),Z3793,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z947 84),Z4928,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1829,(R (R Z5607 u63 63) u127 127),Z1829,Z1829⟩,⟨Z2613,Z7064,Z2613,Z2613⟩⟩,⟨⟨Z488,Z4086,Z488,Z488⟩,⟨(R u71 Z1163 71),Z5197,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2030,Z5730,Z2030,Z2030⟩,⟨(R u117 Z2864 117),Z7380,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z602,(R Z4469 u100 100),Z602,Z602⟩,⟨Z1387,Z5317,Z1387,Z1387⟩,⟨Z2213,Z6583,Z2213,Z2213⟩,⟨Z3319,Z7846,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3635,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z803,(R Z4826 u100 100),Z803,Z803⟩,⟨(R u1 Z1674 1),Z5464,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 (R u110 Z2391 110) 126),Z6890,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩⟩,⟨⟨(R u7 Z343 7),Z3837,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1015 84),Z4952,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1893,Z5635,Z1893,Z1893⟩,⟨Z2657,Z7153,Z2657,Z2657⟩⟩,⟨⟨Z523,(R (R Z4250 u63 63) u127 127),Z523,Z523⟩,⟨(R u84 Z1213 84),(R (R Z5221 u63 63) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2071,Z5766,Z2071,Z2071⟩,⟨Z2923,Z7598,Z2923,Z2923⟩⟩,⟨⟨Z650,Z4554,Z650,Z650⟩,⟨(R u28 (R Z1415 u20 20) 28),Z5347,(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨Z2236,Z6736,Z2236,Z2236⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3471,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z710 7),Z4722,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u62 Z1509 62),Z5373,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2256,Z6786,Z2256,Z2256⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3696,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u65 Z854 65),Z4857,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1771,Z5519,Z1771,Z1771⟩,⟨(R Z2450 u127 127),Z6937,(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨(R u65 Z422 65),Z3975,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1080,(R Z4995 u100 100),Z1080,Z1080⟩,⟨(R u110 Z1952 110),(R (R (R Z5671 u63 63) u100 100) u127 127),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z2697,Z7220,Z2697,Z2697⟩⟩,⟨⟨Z555,(R (R Z4311 u63 63) u127 127),Z555,Z555⟩,⟨(R u121 Z1271 121),Z5258,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2126 121),(R (R Z5815 u63 63) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3020 57),Z7778,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3528,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z748 71),Z4768,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1582,(R (R Z5402 u63 63) u127 127),Z1582,Z1582⟩,⟨Z2281,Z6854,Z2281,Z2281⟩⟩,⟨⟨(R u7 Z309 7),Z3741,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u114 Z908 114),Z4896,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R Z1816 u100 100),(R (R Z5586 u63 63) u127 127),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2489,Z7027,Z2489,Z2489⟩⟩,⟨⟨Z472,Z4023,Z472,Z472⟩,⟨(R u7 Z1132 7),(R (R Z5035 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),Z5708,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2831,Z7275,Z2831,Z2831⟩⟩,⟨⟨Z581,Z4364,Z581,Z581⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5290,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R Z2186 u122 122),Z6015,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3105,Z7813,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3583,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z787,(R (R Z4798 u63 63) u127 127),Z787,Z787⟩,⟨(R u28 Z1618 28),(R Z5443 u100 100),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R u110 Z2330 110),Z6875,(R u110 Z2330 110),(R u110 Z2330 110)⟩⟩,⟨⟨(R u71 Z329 71),Z3818,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z958,(R (R Z4936 u63 63) u127 127),Z958,Z958⟩,⟨Z1833,Z5614,Z1833,Z1833⟩,⟨Z2620,Z7075,Z2620,Z2620⟩⟩,⟨⟨Z492,Z4114,Z492,Z492⟩,⟨(R u71 Z1171 71),Z5205,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2042,(R (R Z5737 u63 63) u127 127),Z2042,Z2042⟩,⟨Z2884,Z7441,Z2884,Z2884⟩⟩,⟨⟨Z620,(R Z4485 u100 100),Z620,Z620⟩,⟨(R Z1391 u92 92),Z5324,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2221,Z6655,Z2221,Z2221⟩,Z3335⟩⟩,⟨⟨⟨Z163,Z3647,Z163,Z163⟩,⟨Z807,Z4830,Z807,Z807⟩,⟨(R u65 Z1698 65),(R (R Z5472 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2401,Z6895,Z2401,Z2401⟩⟩,⟨⟨(R u71 Z363 71),Z3860,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R u84 Z1021 84) u92 92),Z4957,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u117 Z1900 117),Z5645,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2661 u113 113),Z7158,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨Z531,Z4259,Z531,Z531⟩,⟨(R u84 Z1220 84),Z5225,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2078 u100 100),(R (R Z5773 u63 63) u127 127),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R Z2929 u128 128),Z7603,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z654,Z4582,Z654,Z654⟩,⟨Z1459,(R Z5352 u100 100),Z1459,Z1459⟩,⟨Z2240,Z6744,Z2240,Z2240⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z719 7),(R (R Z4731 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u62 Z1516 62),Z5380,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2260,Z6802,Z2260,Z2260⟩⟩,⟨⟨Z290,Z3712,Z290,Z290⟩,⟨Z881,Z4863,Z881,Z881⟩,⟨Z1787,Z5532,Z1787,Z1787⟩,⟨Z2454,Z6954,Z2454,Z2454⟩⟩,⟨⟨(R u65 Z430 65),Z3997,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1098,Z5005,Z1098,Z1098⟩,⟨Z1963,(R Z5678 u100 100),Z1963,Z1963⟩,⟨(R u114 (R u84 Z2705 84) 114),Z7225,(R u114 (R u84 Z2705 84) 114),(R u114 (R u84 Z2705 84) 114)⟩⟩,⟨⟨(R u28 Z560 28),(R Z4322 u100 100),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u121 Z1279 121),Z5266,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2145,(R (R Z5836 u63 63) u127 127),Z2145,Z2145⟩,⟨(R u57 Z3033 57),Z7787,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨Z35,Z3546,Z35,Z35⟩,⟨Z758,Z4777,Z758,Z758⟩,⟨Z1591,Z5415,Z1591,Z1591⟩,⟨(R Z2290 u100 100),Z6859,(R Z2290 u100 100),(R Z2290 u100 100)⟩⟩,⟨⟨(R u7 Z316 7),Z3756,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z935,(R (R Z4903 u63 63) u127 127),Z935,Z935⟩,⟨Z1821,(R Z5593 u100 100),Z1821,Z1821⟩,⟨Z2498,Z7038,Z2498,Z2498⟩⟩,⟨⟨Z479,Z4042,Z479,Z479⟩,⟨(R u7 Z1141 7),(R (R Z5050 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2012 71),(R (R Z5716 u63 63) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2850 u63 63),Z7285,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z590,Z4382,Z590,Z590⟩,⟨(R u28 Z1349 28),Z5296,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2198,Z6051,Z2198,Z2198⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z7825,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3591,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z795,Z4803,Z795,Z795⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5451 u100 100),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R Z2347 u125 125),Z6881,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u71 Z333 71),Z3824,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z999 84),(R Z4940 u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1837,Z5618,Z1837,Z1837⟩,⟨Z2632,Z7100,Z2632,Z2632⟩⟩,⟨⟨Z503,Z4194,Z503,Z503⟩,⟨Z1182,(R Z5210 u100 100),Z1182,Z1182⟩,⟨Z2052,(R (R Z5751 u63 63) u127 127),Z2052,Z2052⟩,⟨Z2897,Z7471,Z2897,Z2897⟩⟩,⟨⟨Z631,(R Z4506 u100 100),Z631,Z631⟩,⟨(R u28 Z1398 28),(R Z5328 u100 100),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2225,Z6687,Z2225,Z2225⟩,Z3353⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3656,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z811,Z4836,Z811,Z811⟩,⟨Z1712,(R (R Z5480 u63 63) u127 127),Z1712,Z1712⟩,⟨Z2408,Z6899,Z2408,Z2408⟩⟩,⟨⟨(R u71 Z367 71),Z3866,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1046 u53 53),(R (R Z4965 u63 63) u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1919,(R (R Z5652 u63 63) u127 127),Z1919,Z1919⟩,⟨Z2671,Z7165,Z2671,Z2671⟩⟩,⟨⟨Z541,Z4271,Z541,Z541⟩,⟨(R u84 Z1225 84),(R Z5235 u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2083,Z5786,Z2083,Z2083⟩,⟨(R u57 Z2943 57),Z7613,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z669,Z4595,Z669,Z669⟩,⟨Z1472,(R Z5358 u100 100),Z1472,Z1472⟩,⟨Z2244,Z6755,Z2244,Z2244⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3501,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z725 7),Z4736,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1553,Z5385,Z1553,Z1553⟩,⟨Z2267,Z6813,Z2267,Z2267⟩⟩,⟨⟨Z296,Z3718,Z296,Z296⟩,⟨(R u114 (R u84 Z894 84) 114),Z4869,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨Z1791,(R (R Z5550 u63 63) u127 127),Z1791,Z1791⟩,⟨Z2472,Z6977,Z2472,Z2472⟩⟩,⟨⟨Z452,Z4007,Z452,Z452⟩,⟨Z1103,Z5019,Z1103,Z1103⟩,⟨(R u7 Z1981 7),(R (R (R Z5686 u63 63) u100 100) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),Z7262,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u28 Z565 28),Z4331,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 Z1291 28),Z5275,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2162 u46 46),Z5850,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z3048 121),Z7796,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3551,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z773,Z4786,Z773,Z773⟩,⟨(R Z1603 u127 127),(R Z5431 u100 100),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2294 u100 100),Z6864,(R Z2294 u100 100),(R Z2294 u100 100)⟩⟩,⟨⟨(R u71 Z320 71),Z3760,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z942 u20 20),Z4924,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1825,Z5599,Z1825,Z1825⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),Z7049,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨Z483,Z4062,Z483,Z483⟩,⟨(R u7 Z1148 7),Z5193,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),(R (R Z5724 u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u117 Z2855 117),Z7298,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R Z596 u92 92),Z4443,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1381,(R (R Z5312 u63 63) u127 127),Z1381,Z1381⟩,⟨Z2207,Z6087,Z2207,Z2207⟩,⟨(R u62 Z3183 62),Z7831,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3611,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z799,Z4811,Z799,Z799⟩,⟨Z1659,Z5459,Z1659,Z1659⟩,⟨(R u126 (R u110 Z2384 110) 126),Z6886,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩⟩,⟨⟨(R u7 Z339 7),Z3829,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1006 84),Z4947,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1842,(R (R Z5624 u63 63) u127 127),Z1842,Z1842⟩,⟨Z2647,Z7124,Z2647,Z2647⟩⟩,⟨⟨Z518,Z4215,Z518,Z518⟩,⟨(R Z1205 u20 20),Z5215,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2058,Z5758,Z2058,Z2058⟩,⟨(R Z2904 u64 64),Z7481,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z644,(R (R (R Z4512 u63 63) u100 100) u127 127),Z644,Z644⟩,⟨(R u28 Z1406 28),Z5341,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2232,Z6724,Z2232,Z2232⟩,Z3373⟩⟩,⟨⟨⟨Z194,Z3665,Z194,Z194⟩,⟨(R u1 Z823 1),(R Z4840 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u114 Z1744 114),Z5492,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R Z2427 u63 63),Z6913,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨Z386,Z3875,Z386,Z386⟩,⟨(R u117 Z1058 117),(R (R Z4978 u63 63) u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1928,(R Z5660 u100 100),Z1928,Z1928⟩,⟨(R (R Z2688 u20 20) u50 50),Z7179,(R (R Z2688 u20 20) u50 50),(R (R Z2688 u20 20) u50 50)⟩⟩,⟨⟨Z546,Z4279,Z546,Z546⟩,⟨Z1232,(R (R Z5246 u63 63) u127 127),Z1232,Z1232⟩,⟨(R u57 Z2095 57),Z5794,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2956 121),Z7624,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u110 Z682 110),(R (R Z4619 u63 63) u127 127),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨Z1490,Z5363,Z1490,Z1490⟩,⟨Z2248,Z6760,Z2248,Z2248⟩,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3454,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z699 u94 94),(R (R Z4671 u63 63) u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1499 u125 125),Z5370,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2253,Z6774,Z2253,Z2253⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3689,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u65 Z845 65),(R (R (R Z4848 u63 63) u100 100) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1760 u100 100),(R (R Z5507 u63 63) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2440,Z6928,Z2440,Z2440⟩⟩,⟨⟨(R u65 Z415 65),Z3881,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1077,(R (R Z4990 u63 63) u127 127),Z1077,Z1077⟩,⟨(R Z1948 u46 46),(R Z5667 u100 100),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u114 Z2693 114),Z7197,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u28 Z552 28),Z4308,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u121 Z1265 121),(R Z5255 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2121 121),(R (R Z5801 u63 63) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7702,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3519,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z742 71),Z4748,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1579 u63 63),(R (R Z5396 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2275,Z6851,Z2275,Z2275⟩⟩,⟨⟨(R u7 Z305 7),Z3735,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z904 84),Z4886,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1813 u100 100),(R (R Z5580 u63 63) u127 127),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u110 Z2484 110),Z7019,(R u110 Z2484 110),(R u110 Z2484 110)⟩⟩,⟨⟨Z467,Z4019,Z467,Z467⟩,⟨(R (R Z1127 u94 94) u118 118),Z5027,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u7 Z1992 7),(R Z5705 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2787 62),Z7270,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z576,Z4358,Z576,Z576⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z5284 u63 63) u127 127),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R u110 Z2175 110),(R (R Z5872 u63 63) u127 127),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z3071,Z7808,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3570,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z782,Z4794,Z782,Z782⟩,⟨(R u28 Z1612 28),Z5440,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R Z2320 u46 46),Z6869,(R Z2320 u46 46),(R Z2320 u46 46)⟩⟩,⟨⟨(R u71 Z326 71),Z3795,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z948 84),Z4930,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1830,Z5608,Z1830,Z1830⟩,⟨Z2614,Z7070,Z2614,Z2614⟩⟩,⟨⟨Z489,Z4087,Z489,Z489⟩,⟨(R u71 Z1165 71),Z5198,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2035,(R (R Z5731 u63 63) u127 127),Z2035,Z2035⟩,⟨(R Z2876 u127 127),Z7381,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z605,(R Z4474 u100 100),Z605,Z605⟩,⟨(R Z1388 u92 92),Z5318,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2217,Z6635,Z2217,Z2217⟩,⟨Z3322,Z7847,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z141,Z3642,Z141,Z141⟩,⟨Z804,Z4827,Z804,Z804⟩,⟨(R u65 Z1689 65),Z5466,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 (R u110 Z2393 110) 126),Z6892,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z3854,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R u84 Z1017 84) u92 92),Z4953,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R Z1894 u53 53),Z5636,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2658,Z7154,Z2658,Z2658⟩⟩,⟨⟨Z525,Z4254,Z525,Z525⟩,⟨(R u84 Z1215 84),Z5222,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2072,(R (R Z5767 u63 63) u127 127),Z2072,Z2072⟩,⟨(R (R Z2925 u118 118) u128 128),Z7599,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨Z651,Z4555,Z651,Z651⟩,⟨(R u28 (R Z1419 u20 20) 28),Z5349,(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨Z2237,Z6740,Z2237,Z2237⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3472,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z713 7),(R (R Z4726 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u62 Z1510 62),Z5375,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2257,Z6788,Z2257,Z2257⟩⟩,⟨⟨Z267,Z3707,Z267,Z267⟩,⟨(R Z859 u113 113),(R (R Z4858 u63 63) u127 127),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1773,(R Z5527 u100 100),Z1773,Z1773⟩,⟨(R Z2451 u127 127),Z6939,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u65 Z424 65),Z3976,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1088,(R Z4997 u100 100),Z1088,Z1088⟩,⟨(R u110 Z1955 110),(R Z5672 u100 100),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u84 Z2699 84),Z7221,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u28 Z556 28),Z4315,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u121 Z1274 121),Z5259,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2128 121),(R (R Z5816 u63 63) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3021 57),Z7779,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3530,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z749 71),Z4769,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1584,Z5409,Z1584,Z1584⟩,⟨Z2284,Z6855,Z2284,Z2284⟩⟩,⟨⟨(R u7 Z310 7),Z3750,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u114 Z909 114),(R (R Z4897 u63 63) u127 127),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1817,(R Z5588 u100 100),Z1817,Z1817⟩,⟨(R u110 Z2491 110),Z7028,(R u110 Z2491 110),(R u110 Z2491 110)⟩⟩,⟨⟨Z476,Z4030,Z476,Z476⟩,⟨(R u7 Z1135 7),Z5039,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),Z5710,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2832,Z7276,Z2832,Z2832⟩⟩,⟨⟨Z583,(R (R Z4366 u63 63) u127 127),Z583,Z583⟩,⟨Z1341,(R (R Z5291 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2189,Z6029,Z2189,Z2189⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z7819,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3585,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z790,Z4800,Z790,Z790⟩,⟨(R u28 Z1623 28),(R Z5444 u100 100),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2332,Z6876,Z2332,Z2332⟩⟩,⟨⟨(R u71 Z330 71),Z3821,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z961,Z4937,Z961,Z961⟩,⟨Z1834,Z5615,Z1834,Z1834⟩,⟨Z2621,Z7077,Z2621,Z2621⟩⟩,⟨⟨Z493,(R (R Z4118 u63 63) u127 127),Z493,Z493⟩,⟨(R u71 Z1172 71),Z5206,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2044,Z5745,Z2044,Z2044⟩,⟨Z2885,Z7457,Z2885,Z2885⟩⟩,⟨⟨Z621,(R Z4486 u100 100),Z621,Z621⟩,⟨(R Z1392 u92 92),Z5325,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2222,Z6673,Z2222,Z2222⟩,Z3337⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3649,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z808,Z4831,Z808,Z808⟩,⟨(R u65 Z1700 65),Z5474,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2402,Z6896,Z2402,Z2402⟩⟩,⟨⟨(R u71 Z364 71),Z3861,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R u84 Z1022 84) u92 92),Z4961,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u117 Z1903 117),(R (R Z5646 u63 63) u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2662 u113 113),Z7159,(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨Z535,Z4263,Z535,Z535⟩,⟨(R u84 Z1221 84),Z5232,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2079 u100 100),Z5780,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R Z2930 u118 118) u128 128),Z7604,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨Z657,(R (R Z4586 u63 63) u127 127),Z657,Z657⟩,⟨Z1461,(R Z5353 u100 100),Z1461,Z1461⟩,⟨Z2241,Z6746,Z2241,Z2241⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3491,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z720 7),(R (R Z4732 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u62 Z1518 62),(R (R Z5381 u63 63) u127 127),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2261,Z6809,Z2261,Z2261⟩⟩,⟨⟨Z292,Z3713,Z292,Z292⟩,⟨(R (R Z887 u20 20) u50 50),Z4865,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1788,Z5534,Z1788,Z1788⟩,⟨Z2459,Z6965,Z2459,Z2459⟩⟩,⟨⟨(R u65 Z431 65),Z3998,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1100,(R (R Z5011 u63 63) u127 127),Z1100,Z1100⟩,⟨(R u110 Z1968 110),(R (R (R Z5679 u63 63) u100 100) u127 127),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u114 (R u84 Z2707 84) 114),Z7258,(R u114 (R u84 Z2707 84) 114),(R u114 (R u84 Z2707 84) 114)⟩⟩,⟨⟨(R u28 Z562 28),(R Z4323 u100 100),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u121 Z1280 121),(R (R Z5267 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2157 u46 46),(R (R Z5837 u63 63) u127 127),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3034 57),Z7788,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3547,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z769,Z4782,Z769,Z769⟩,⟨Z1600,(R (R Z5416 u63 63) u127 127),Z1600,Z1600⟩,⟨Z2291,Z6860,Z2291,Z2291⟩⟩,⟨⟨(R u7 Z317 7),Z3757,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z938 u20 20),Z4921,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1822,(R Z5596 u100 100),Z1822,Z1822⟩,⟨(R Z2505 u128 128),Z7041,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z480,(R (R Z4046 u63 63) u127 127),Z480,Z480⟩,⟨(R u7 Z1143 7),Z5054,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2013 71),Z5717,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2851 u53 53) u63 63),Z7287,(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨(R Z593 u92 92),(R (R Z4418 u63 63) u127 127),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1358,(R (R Z5297 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2200,Z6067,Z2200,Z2200⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7827,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3606,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z796,Z4804,Z796,Z796⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5452 u100 100),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u126 (R u110 Z2377 110) 126),Z6883,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩⟩,⟨⟨Z334,Z3825,Z334,Z334⟩,⟨(R u84 Z1000 84),Z4941,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1838,Z5620,Z1838,Z1838⟩,⟨Z2638,Z7106,Z2638,Z2638⟩⟩,⟨⟨Z514,Z4195,Z514,Z514⟩,⟨Z1197,Z5211,Z1197,Z1197⟩,⟨Z2053,(R (R Z5752 u63 63) u127 127),Z2053,Z2053⟩,⟨(R Z2899 u64 64),Z7472,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z632,(R Z4508 u100 100),Z632,Z632⟩,⟨(R u28 Z1400 28),Z5338,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2226,Z6695,Z2226,Z2226⟩,Z3355⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3658,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u1 Z814 1),(R (R Z4837 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1714,(R (R Z5487 u63 63) u127 127),Z1714,Z1714⟩,⟨Z2423,Z6900,Z2423,Z2423⟩⟩,⟨⟨(R u71 Z368 71),Z3868,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1049 u53 53),Z4966,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1924,(R Z5655 u100 100),Z1924,Z1924⟩,⟨Z2672,Z7167,Z2672,Z2672⟩⟩,⟨⟨Z543,Z4274,Z543,Z543⟩,⟨(R u84 Z1226 84),Z5236,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u57 Z2086 57),(R (R Z5787 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2944 57),Z7614,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z675 u46 46),Z4610,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1484,(R Z5360 u100 100),Z1484,Z1484⟩,⟨Z2245,Z6756,Z2245,Z2245⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3503,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z733 71),Z4738,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1554,Z5388,Z1554,Z1554⟩,⟨Z2269,Z6816,Z2269,Z2269⟩⟩,⟨⟨Z297,Z3719,Z297,Z297⟩,⟨(R u114 Z899 114),Z4874,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1802,(R (R Z5558 u63 63) u127 127),Z1802,Z1802⟩,⟨(R (R Z2475 u46 46) u64 64),Z6987,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z453,Z4010,Z453,Z453⟩,⟨Z1114,(R (R Z5020 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u7 Z1984 7),(R Z5691 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),Z7263,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u28 Z566 28),Z4334,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u28 Z1299 28),(R (R Z5276 u63 63) u127 127),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2164,(R (R Z5851 u63 63) u127 127),Z2164,Z2164⟩,⟨(R u121 Z3058 121),Z7798,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3563,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z774,(R Z4787 u100 100),Z774,Z774⟩,⟨(R Z1604 u127 127),Z5432,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2295,Z6865,Z2295,Z2295⟩⟩,⟨⟨(R u71 Z321 71),Z3762,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z943,(R Z4925 u100 100),Z943,Z943⟩,⟨Z1826,Z5603,Z1826,Z1826⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z7056,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩⟩,⟨⟨Z485,Z4063,Z485,Z485⟩,⟨(R u7 Z1149 7),Z5194,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2021 71),Z5725,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2857,Z7300,Z2857,Z2857⟩⟩,⟨⟨(R Z597 u92 92),Z4457,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1384,Z5314,Z1384,Z1384⟩,⟨Z2209,Z6095,Z2209,Z2209⟩,⟨(R u62 Z3192 62),Z7838,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3613,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z800,(R (R Z4812 u63 63) u127 127),Z800,Z800⟩,⟨(R u1 Z1663 1),Z5461,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 (R u110 Z2386 110) 126),Z6887,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩⟩,⟨⟨(R u7 Z340 7),Z3830,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1008 84),Z4949,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1843,Z5629,Z1843,Z1843⟩,⟨Z2648,Z7145,Z2648,Z2648⟩⟩,⟨⟨Z519,Z4218,Z519,Z519⟩,⟨(R Z1207 u20 20),Z5217,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2059,Z5759,Z2059,Z2059⟩,⟨Z2910,Z7548,Z2910,Z2910⟩⟩,⟨⟨Z646,Z4519,Z646,Z646⟩,⟨(R u28 Z1407 28),Z5342,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2233,Z6729,Z2233,Z2233⟩,Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3670,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u1 Z825 1),(R Z4842 u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u114 Z1746 114),(R (R Z5493 u63 63) u127 127),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2428,Z6920,Z2428,Z2428⟩⟩,⟨⟨Z387,Z3876,Z387,Z387⟩,⟨(R u117 Z1064 117),(R Z4979 u100 100),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1931,(R Z5661 u100 100),Z1931,Z1931⟩,⟨(R (R Z2689 u20 20) u50 50),Z7181,(R (R Z2689 u20 20) u50 50),(R (R Z2689 u20 20) u50 50)⟩⟩,⟨⟨Z547,Z4283,Z547,Z547⟩,⟨Z1235,(R Z5247 u100 100),Z1235,Z1235⟩,⟨(R u121 Z2112 121),(R (R Z5795 u63 63) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2957 121),Z7627,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u110 Z685 110),(R (R Z4646 u63 63) u127 127),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5364,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2249,Z6761,Z2249,Z2249⟩,Z3446⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41007 ok41007)
