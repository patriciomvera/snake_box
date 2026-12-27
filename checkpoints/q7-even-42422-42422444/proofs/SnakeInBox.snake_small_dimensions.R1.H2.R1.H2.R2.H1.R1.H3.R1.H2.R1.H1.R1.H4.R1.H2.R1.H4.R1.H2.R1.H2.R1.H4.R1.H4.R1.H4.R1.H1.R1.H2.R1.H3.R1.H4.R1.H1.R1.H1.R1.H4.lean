import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s17487 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 131952670539816) (lf 90117) (lf 90117)) (node (lf 7449468967) (lf 8781397853597086302220) (lf 7449468967) (lf 7449468967)) (lf 14832787659) (lf 3490125)) (node (node (lf 11879456909) (lf 8265105214304626065460) (lf 11879456909) (lf 11879456909)) (node (lf 8120623157) (lf 7305793449980110340134) (lf 8120623157) (lf 8120623157)) (lf 15772475619) (lf 774711497837576203)) (node (node (lf 18143888187405) (lf 8486511196778003169364) (lf 18143888187405) (lf 18143888187405)) (lf 1712325) (lf 16175194289) (lf 7896017195049270280216)) (node (node (lf 1026919682631073957) (lf 1103496268653133856) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 15101206673) (lf 3187075) (lf 112160655638556))) (node (node (node (lf 79790579942186610048679940) (lf 7822338316140471222316) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7583703081) (lf 8191327227616722354196) (lf 7583703081) (lf 7583703081)) (lf 6241755165) (lf 3440993)) (node (node (lf 117108525703317) (lf 8634112153373526245428) (lf 117108525703317) (lf 117108525703317)) (node (lf 104466155454634) (lf 7969903260431649685546) (lf 104466155454634) (lf 104466155454634)) (lf 16175128745) (lf 12080021515)) (node (node (lf 2080595991) (lf 8634103164865969160278) (lf 2080595991) (lf 2080595991)) (lf 44535388872717) (lf 2023651) (lf 8486466127796380549144)) (node (node (lf 26940786663433) (lf 7010429355525432049672) (lf 26940786663433) (lf 26940786663433)) (lf 102762974708232082422267924) (lf 3260687) (lf 9150666010240467468316))) (node (node (node (lf 81000833945388945089052676) (lf 8855473077860397006892) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12282405043) (lf 6272631660065350516762) (lf 12282405043) (lf 12282405043)) (lf 15101321423) (lf 3285391)) (node (node (lf 963870386419859607) (lf 123157516910646) (lf 963870386419859607) (lf 963870386419859607)) (lf 105015911309487) (lf 13355992207350703931434) (lf 1053965465221333003)) (node (node (lf 6509830173) (lf 9150639028225121796196) (lf 6509830173) (lf 6509830173)) (lf 8707854107422429315212) (lf 8121147495) (lf 92369446043676)) (node (node (lf 15772000427) (lf 8191102041038283653128) (lf 15772000427) (lf 15772000427)) (lf 9076798002144061571222) (lf 3227943) (lf 98967321215016))) (node (node (node (lf 1695889) (lf 8855274923874838855732) (lf 1695889) (lf 1695889)) (node (lf 1499191) (lf 8781505950983259668512) (lf 1499191) (lf 1499191)) (lf 12986944727638820388896) (lf 3416479)) (node (node (lf 119307817394325) (lf 9150620990736868098106) (lf 119307817394325) (lf 119307817394325)) (lf 14295867589) (lf 15906480301) (lf 6346436649659320827928)) (node (node (lf 1466535) (lf 909804098797781004) (lf 1466535) (lf 1466535)) (lf 16040845519) (lf 1007675) (lf 9150395794262824747036)) (node (node (lf 130304007577771) (lf 7231799293808627335180) (lf 130304007577771) (lf 130304007577771)) (lf 119311441764505) (lf 3227961) (lf 116559507521576)))) (node (node (node (node (lf 9518817189505810874372) (lf 7527082324569524437036) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 12819243183) (lf 8191120057635816423436) (lf 12819243183) (lf 12819243183)) (lf 14966939803) (lf 3391829)) (node (node (lf 11879587985) (lf 9150548929844295155764) (lf 11879587985) (lf 11879587985)) (node (lf 434217) (lf 8781541983078813581350) (lf 434217) (lf 434217)) (lf 1603345245797105732) (lf 11274616843)) (node (node (lf 85837127663781805736230924) (lf 9150611997831264501844) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1777873) (lf 1007735) (lf 8633886957998994522136)) (node (node (lf 10847144907794660253702) (lf 792724802137096230) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 5839151171) (lf 3383707) (lf 9150539909450900865052))) (node (node (node (lf 9740061028098951421958) (lf 8265096202707324796972) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 97318390276241) (lf 7231871356900223533078) (lf 97318390276241) (lf 97318390276241)) (lf 1810589) (lf 3391845)) (node (node (lf 116558702772373) (lf 8855491096656953032756) (lf 116558702772373) (lf 116558702772373)) (node (lf 499771) (lf 8191237171017337569328) (lf 499771) (lf 499771)) (lf 1974501) (lf 1053944574500093963)) (node (node (lf 10805829787) (lf 136353804124246) (lf 10805829787) (lf 10805829787)) (lf 12249052440094493458444) (lf 1859763) (lf 9150638986443679940632)) (node (node (lf 2751766537) (lf 7305586267904576503816) (lf 2751766537) (lf 2751766537)) (lf 9003002018649834406084) (lf 3277079) (lf 7822194198753371848744))) (node (node (node (lf 112711552868493) (lf 128654404042796) (lf 112711552868493) (lf 112711552868493)) (node (lf 1499315) (lf 7969741122048971030554) (lf 1499315) (lf 1499315)) (lf 1008928926440472734) (lf 3482023)) (node (node (lf 2214797335) (lf 128655075131446) (lf 2214797335) (lf 2214797335)) (lf 105015844126878) (lf 1071986469458493610) (lf 1117018059967332363)) (node (node (lf 88521223381137) (lf 9150666053121420951658) (lf 88521223381137) (lf 88521223381137)) (lf 6376005711) (lf 16712130791) (lf 8412490002516081475612)) (node (node (lf 15772115115) (lf 7453277314084833198088) (lf 15772115115) (lf 15772115115)) (lf 1777753) (lf 3244331) (lf 8412535045109425029160))) (node (node (node (lf 113261375897744) (lf 8265060178308352278580) (lf 113261375897744) (lf 113261375897744)) (node (lf 7986405415) (lf 7453250307880231714852) (lf 7986405415) (lf 7986405415)) (lf 9445746397716005191888) (lf 3539325)) (node (node (lf 972865490711134356) (lf 8412670172889455689804) (lf 972865490711134356) (lf 972865490711134356)) (lf 12027664488512300269574) (lf 62129856897071) (lf 8264898033328603856920)) (node (node (lf 1017911383730471076) (lf 1103469879568367636) (lf 1017911383730471076) (lf 1017911383730471076)) (lf 62128917192721) (lf 2105589) (lf 7822239228152575868956)) (node (node (lf 97318390243469) (lf 6272586616372495335436) (lf 97318390243469) (lf 97318390243469)) (lf 16711885015) (lf 3350935) (lf 8412724196293774934056)))) (node (node (node (node (lf 4630585349) (lf 8412526040109193527340) (lf 4630585349) (lf 4630585349)) (node (lf 12819226791) (lf 8191237151226128269324) (lf 12819226791) (lf 12819226791)) (lf 122060556288154) (lf 3539285)) (node (node (lf 1812127763) (lf 8634085131775761973300) (lf 1812127763) (lf 1812127763)) (node (lf 335897) (lf 8191327237512327004198) (lf 335897) (lf 335897)) (lf 9003074083391570215076) (lf 1008900880973791243)) (node (node (lf 121506840682645) (lf 9150639019429028773972) (lf 121506840682645) (lf 121506840682645)) (lf 1663051) (lf 1007699) (lf 7896026202248525037592)) (node (node (lf 12282355879) (lf 972874284790382640) (lf 12282355879) (lf 12282355879)) (lf 1761491) (lf 3260681) (lf 9150593952646429409308))) (node (node (node (lf 92369178460297) (lf 8412679162496524402732) (lf 92369178460297) (lf 92369178460297)) (node (lf 1080961229026328744) (lf 7231889371298733047830) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 14832804045) (lf 3539301)) (node (node (lf 84023517438318590189256710) (lf 136351522422836) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 499765) (lf 7969876249829001691198) (lf 499765) (lf 499765)) (lf 2040049) (lf 1053954470104891403)) (node (node (lf 10671579287) (lf 125359358771296) (lf 10671579287) (lf 10671579287)) (lf 112713566560397) (lf 958565) (lf 6641584557038233780252)) (node (node (lf 11342749833) (lf 6051252706886319079432) (lf 11342749833) (lf 11342749833)) (lf 52232775721043) (lf 3440925) (lf 6715425583125804515368))) (node (node (node (lf 112161729937549) (lf 8412535051706494795828) (lf 112161729937549) (lf 112161729937549)) (node (lf 3557187605) (lf 7010510433512864399392) (lf 3557187605) (lf 3557187605)) (lf 53332690018337) (lf 3424633)) (node (node (lf 1677893641) (lf 8265096210403906191418) (lf 1677893641) (lf 1677893641)) (lf 4228259873) (lf 15906726117) (lf 1117021358502264843)) (node (node (lf 725166411895472272) (lf 792708309462679560) (lf 725166411895472272) (lf 725166411895472272)) (lf 7449731143) (lf 16577781943) (lf 6715425576528734748700)) (node (node (lf 26941055131661) (lf 7969885227341442498568) (lf 26941055131661) (lf 26941055131661)) (lf 66526426882073) (lf 3506477) (lf 7822338313941447966760))) (node (node (node (lf 3288473613) (lf 7896161325630509187124) (lf 3288473613) (lf 3288473613)) (node (lf 135802505322647) (lf 8191147092427720228900) (lf 135802505322647) (lf 135802505322647)) (lf 9445746397715736690848) (lf 1026904284635267083)) (node (node (lf 1269787) (lf 9150593979034708475980) (lf 1269787) (lf 1269787)) (lf 15503843527) (lf 1080995317913796782) (lf 9150341748868272947224)) (node (node (lf 55528894308389) (lf 1103503964429336596) (lf 55528894308389) (lf 55528894308389)) (lf 123709085573325) (lf 2007261) (lf 8264979100320919928860)) (node (node (lf 1062946280693907620) (lf 7969714092754625363980) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 123709622493337) (lf 3522881) (lf 9150611973642008690728)))) (node (node (node (node (lf 188423) (lf 98967589650476) (lf 188423) (lf 188423)) (node (lf 7583703087) (lf 7010483405318030360596) (lf 7583703087) (lf 7583703087)) (lf 6510321741) (lf 3277151)) (node (node (lf 46731190542357) (lf 8486529193584326639668) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 8781505956480817807402) (lf 1531963) (lf 1531963)) (lf 1892581) (lf 1116987273641295883)) (node (node (lf 990879889489035404) (lf 8634085150467459645526) (lf 990879889489035404) (lf 990879889489035404)) (lf 15772278987) (lf 111830139851395718072385586) (lf 9150503878454858579992)) (node (node (lf 26940786663461) (lf 7010393326728413020168) (lf 26940786663461) (lf 26940786663461)) (lf 51133264076821) (lf 3244301) (lf 9150620974244193681436))) (node (node (node (lf 614411) (lf 123156845821996) (lf 614411) (lf 614411)) (node (lf 1466419) (lf 8191147084731138834454) (lf 1466419) (lf 1466419)) (lf 53332690001999) (lf 3441003)) (node (node (lf 118209782210711) (lf 112162400469046) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074909) (lf 8191327250706466537534) (lf 4094074909) (lf 4094074909)) (lf 1117024664420122792) (lf 1080980466318344203)) (node (node (lf 14966579351) (lf 128657893703776) (lf 14966579351) (lf 14966579351)) (lf 8707854109071898132676) (lf 2007269) (lf 8264898035527627112476)) (node (node (lf 10994520702001000833034) (lf 7969732104954111623176) (lf 10994520702001000833034) (lf 10994520702001000833034)) (lf 52232641372183) (lf 3277089) (lf 8486313014205142695976))) (node (node (node (lf 647179) (lf 7822257255745224917044) (lf 647179) (lf 647179)) (node (lf 134152566751396) (lf 7969786161343779700768) (lf 134152566751396) (lf 134152566751396)) (lf 53332287299617) (lf 3187075)) (node (node (lf 88520954929301) (lf 116560715481146) (lf 88520954929301) (lf 88520954929301)) (lf 4765294659) (lf 16175177933) (lf 6641530511643681980440)) (node (node (lf 1400997) (lf 693631316683603980) (lf 1400997) (lf 1400997)) (lf 13893198023) (lf 17249018103) (lf 8264952078723155656732)) (node (node (lf 11068316684945203691532) (lf 8781650052977196253192) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 12691900407449987498008) (lf 3424565) (lf 7896161319033439420456))) (node (node (node (lf 5435957257) (lf 8634031088580233429044) (lf 5435957257) (lf 5435957257)) (node (lf 1107986125593821334) (lf 7969786164642314584102) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 7181475939) (lf 1026906483658555403)) (node (node (lf 102265185861787) (lf 128656551526476) (lf 102265185861787) (lf 102265185861787)) (lf 1630405) (lf 62129856716849) (lf 8412490000317058220056)) (node (node (lf 11611218085) (lf 765696607303057434) (lf 11611218085) (lf 11611218085)) (lf 14027432081) (lf 17249018081) (lf 102265050841116)) (node (node (lf 1433647) (lf 7010510422517748121612) (lf 1433647) (lf 1433647)) (lf 16711950553) (lf 3227975) (lf 126455112319016))))) (node (node (node (node (node (lf 155653) (lf 136350717116456) (lf 155653) (lf 155653)) (node (lf 7449600047) (lf 7305676342096147333132) (lf 7449600047) (lf 7449600047)) (lf 14832722075) (lf 3539277)) (node (node (lf 14026940557) (lf 8486466143189543338036) (lf 14026940557) (lf 14026940557)) (node (lf 450601) (lf 8191237165519779430438) (lf 450601) (lf 450601)) (lf 1892579) (lf 1026913080728420363)) (node (node (lf 85837127663781805736280084) (lf 9150593983432754987092) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1777861) (lf 16175177905) (lf 8264952076524132401176)) (node (node (lf 56628540153895) (lf 1103500666699710496) (lf 56628540153895) (lf 56628540153895)) (lf 8855446076609906966672) (lf 3318163) (lf 8412670146501176623132))) (node (node (node (lf 9739988966106397196292) (lf 8265060173910305767468) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 91882494582086001678942224) (lf 7010483406417541988374) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1843421) (lf 3490145)) (node (node (lf 117110136316053) (lf 8855473082258443518004) (lf 117110136316053) (lf 117110136316053)) (node (lf 104466155454618) (lf 8191264189316566958122) (lf 104466155454618) (lf 104466155454618)) (lf 2040039) (lf 12214255627)) (node (node (lf 4228112411) (lf 125358687682646) (lf 4228112411) (lf 4228112411)) (lf 51132727140365) (lf 2023635) (lf 9150611964845915668504)) (node (node (lf 2751782921) (lf 5903633718300100444168) (lf 2751782921) (lf 2751782921)) (lf 102762974726246480931749908) (lf 3293455) (lf 136349911810076))) (node (node (node (lf 81000834017446539126980612) (lf 9150620983040286703660) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550840499) (lf 7453223280784909303834) (lf 12550840499) (lf 12550840499)) (lf 15101321375) (lf 3408241)) (node (node (lf 117659959279767) (lf 9150611981338590085174) (lf 117659959279767) (lf 117659959279767)) (lf 105015911309471) (lf 130307900137643) (lf 1117015860944044043)) (node (node (lf 87046200935750735069642768) (lf 128658162139236) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 8707854109071898083468) (lf 8121147479) (lf 6641602571436743295004)) (node (node (lf 129205167038635) (lf 8781397851398063046664) (lf 129205167038635) (lf 129205167038635)) (lf 9076770979996205891734) (lf 3260711) (lf 7822239234749645635624))) (node (node (node (lf 1433759) (lf 102266661453876) (lf 1433759) (lf 1433759)) (node (lf 4228309031) (lf 7969885240535582031904) (lf 4228309031) (lf 4228309031)) (lf 123710025113761) (lf 3441021)) (node (node (lf 119307817394313) (lf 126456320278586) (lf 119307817394313) (lf 119307817394313)) (lf 15369609413) (lf 8855504637150434525356) (lf 6641584554839210524696)) (node (node (lf 1859751) (lf 1103496267310956556) (lf 1859751) (lf 1859751)) (lf 1712209) (lf 1007709) (lf 98966515908636)) (node (node (lf 95119232770189) (lf 7305586270103599759372) (lf 95119232770189) (lf 95119232770189)) (lf 15101272279) (lf 3277113) (lf 8265105207707556298792)))) (node (node (node (node (lf 872488965) (lf 7822230229749414133804) (lf 872488965) (lf 872488965)) (node (lf 16040468655) (lf 8781415867995595816972) (lf 16040468655) (lf 16040468655)) (lf 14161633435) (lf 3424597)) (node (node (lf 14027071633) (lf 117659824472116) (lf 14027071633) (lf 14027071633)) (node (lf 434201) (lf 8781559997477323096102) (lf 434201) (lf 434201)) (lf 1603345245797105700) (lf 837764092583575563)) (node (node (lf 88521223397525) (lf 125358553464916) (lf 88521223397525) (lf 88521223397525)) (lf 1712265) (lf 974947) (lf 8855247886883911794712)) (node (node (lf 10847144912192706764806) (lf 1103496269055787046) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 5839151123) (lf 3178761) (lf 116558702215196))) (node (node (node (lf 92919001391241) (lf 8855392013067104190508) (lf 92919001391241) (lf 92919001391241)) (node (lf 132503030833321) (lf 7305658333195195957270) (lf 132503030833321) (lf 132503030833321)) (lf 15101305045) (lf 3424613)) (node (node (lf 116560313385109) (lf 9150639001836842729524) (lf 116560313385109) (lf 116560313385109)) (node (lf 4094124085) (lf 8191246178216592326704) (lf 4094124085) (lf 4094124085)) (lf 16175112361) (lf 1080966172666970123)) (node (node (lf 10805829783) (lf 8486529217773582450784) (lf 10805829783) (lf 10805829783)) (lf 12249052438445024641036) (lf 1728691) (lf 9150666008041444212760)) (node (node (lf 3288670217) (lf 7969669054559328321544) (lf 3288670217) (lf 3288670217)) (lf 9003002018649834406036) (lf 3293463) (lf 8264916056523206393896))) (node (node (node (lf 112711552966797) (lf 9150666019036560490540) (lf 112711552966797) (lf 112711552966797)) (node (lf 1532083) (lf 7453250302382673575962) (lf 1532083) (lf 1532083)) (lf 1843297) (lf 3359091)) (node (node (lf 1677910025) (lf 131953610063926) (lf 1677910025) (lf 1677910025)) (lf 105015575691422) (lf 1062978719843958954) (lf 15301640203)) (node (node (lf 123705863938201) (lf 136355146301546) (lf 123705863938201) (lf 123705863938201)) (lf 7449747535) (lf 16712130775) (lf 8633850931400998748188)) (node (node (lf 1053944579064430763) (lf 7969786148149640167432) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 53332287348821) (lf 3375405) (lf 9150404808059149271080))) (node (node (node (lf 1187857) (lf 8633995059783214399540) (lf 1187857) (lf 1187857)) (node (lf 34638307581975) (lf 7453277329477995986980) (lf 34638307581975) (lf 34638307581975)) (lf 8302034753247350751392) (lf 3383707)) (node (node (lf 972861642219094152) (lf 8634031101774372962380) (lf 972861642219094152) (lf 972861642219094152)) (lf 12027736546106338197510) (lf 131407411994831) (lf 8412471985918548705304)) (node (node (lf 1351717) (lf 720657312494387220) (lf 1351717) (lf 1351717)) (lf 12396644407632502292496) (lf 2105581) (lf 9150404801462079504412)) (node (node (lf 130304007577765) (lf 7305604284502109274124) (lf 130304007577765) (lf 130304007577765)) (lf 14564384921) (lf 3375425) (lf 8855446054063609479208)))) (node (node (node (node (lf 1409392645) (lf 8486313016404165951532) (lf 1409392645) (lf 1409392645)) (node (lf 16040583343) (lf 7969903243938975268876) (lf 16040583343) (lf 16040583343)) (lf 120960373571738) (lf 3359063)) (node (node (lf 1220629) (lf 8855446060660679245876) (lf 1220629) (lf 1220629)) (node (lf 991273) (lf 8781623047872106397734) (lf 991273) (lf 991273)) (lf 61029808136231) (lf 1026915279751708683)) (node (node (lf 990879889489084564) (lf 128657088397396) (lf 990879889489084564) (lf 990879889489084564)) (lf 13893214411) (lf 1007667) (lf 9150404799263056248856)) (node (node (lf 15503646887) (lf 1103496270666399806) (lf 15503646887) (lf 15503646887)) (lf 1744981) (lf 3293449) (lf 123155772080156))) (node (node (node (lf 106507) (lf 117659287601196) (lf 106507) (lf 106507)) (node (lf 1080961229026328720) (lf 7305676347593705472022) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 14832803997) (lf 3424615)) (node (node (lf 84023517546408279848181766) (lf 102266795671606) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 499757) (lf 7969885257028256448574) (lf 499757) (lf 499757)) (lf 16712081577) (lf 1080976068271767563)) (node (node (lf 12819095707) (lf 9150621011627589025888) (lf 12819095707) (lf 12819095707)) (lf 130305886871693) (lf 958549) (lf 6715371533333206204444)) (node (node (lf 792726454291169416) (lf 6125039683181291503624) (lf 792726454291169416) (lf 792726454291169416)) (lf 52232775721031) (lf 3473693) (lf 7822230227550390878248))) (node (node (node (lf 112161730035853) (lf 8633895980591412068404) (lf 112161730035853) (lf 112161730035853)) (node (lf 4094074917) (lf 7453232291282698944544) (lf 4094074917) (lf 4094074917)) (lf 53332689952801) (lf 3449251)) (node (node (lf 2214797321) (lf 8412670162993851039802) (lf 2214797321) (lf 2214797321)) (lf 499761) (lf 15906726093) (lf 15704342539)) (node (node (lf 1008894837821505680) (lf 1103490769484300296) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 14027448523) (lf 16577650871) (lf 6862999529118679597084)) (node (node (lf 24741897609229) (lf 8191246156226359771144) (lf 24741897609229) (lf 24741897609229)) (lf 66526963769429) (lf 3522861) (lf 7896125290236420390952))) (node (node (node (lf 5435957261) (lf 8265096207105371308084) (lf 5435957261) (lf 5435957261)) (node (lf 855784546461073558) (lf 7969849213937586257956) (lf 855784546461073558) (lf 855784546461073558)) (lf 9445746396616225063072) (lf 1053925882802143243)) (node (node (lf 10671595675) (lf 9150611993433217990732) (lf 10671595675) (lf 10671595675)) (lf 15503909063) (lf 1080995317913600174) (lf 92369177608216)) (node (node (lf 55528894341157) (lf 999880489391865876) (lf 55528894341157) (lf 55528894341157)) (lf 15101206735) (lf 1941725) (lf 8412553052910864777244)) (node (node (lf 1062946280693907596) (lf 6272631652368769122316) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 16711885013) (lf 3547567) (lf 125355600674856)))) (node (node (node (node (lf 319495) (lf 8412535047308448284716) (lf 319495) (lf 319495)) (node (lf 3288703017) (lf 7969714097152671875092) (lf 3288703017) (lf 3288703017)) (lf 6510321693) (lf 3318163)) (node (node (lf 46732801155093) (lf 8634103146174271488052) (lf 46732801155093) (lf 46732801155093)) (node (lf 94905178124558541550665770) (lf 7305793452179133595690) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 15504023721) (lf 11543085067)) (node (node (lf 1302559) (lf 9150593984532266614870) (lf 1302559) (lf 1302559)) (lf 128656686547147) (lf 2023669) (lf 8412670144302153367576)) (node (node (lf 2751782949) (lf 7231754255613330292744) (lf 2751782949) (lf 2751782949)) (lf 48933972254741) (lf 3326221) (lf 126454307012636))) (node (node (node (lf 1155085) (lf 8486529189186280128556) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 7969849206241004863510) (lf 3691421747) (lf 3691421747)) (lf 53332690001951) (lf 3457387)) (node (node (lf 100066162573463) (lf 116560447045686) (lf 100066162573463) (lf 100066162573463)) (node (lf 4094009373) (lf 8781623061066245931070) (lf 4094009373) (lf 4094009373)) (lf 13355992209000575549514) (lf 1117009263874179083)) (node (node (lf 14966841503) (lf 131956428636256) (lf 14966841503) (lf 14966841503)) (lf 8117504253868195217548) (lf 2007253) (lf 8412471988117571960860)) (node (node (lf 11745468587) (lf 7231871349203642138632) (lf 11745468587) (lf 11745468587)) (lf 103367511432038939215151126) (lf 3195173) (lf 8633886966795087544360))) (node (node (node (lf 81605370723245044590002182) (lf 8264979113515059462196) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 134152566751380) (lf 7674701306558673305632) (lf 134152566751380) (lf 134152566751380)) (lf 12986944728738600517712) (lf 3219847)) (node (node (lf 84122774184073) (lf 9150548933142830039098) (lf 84122774184073) (lf 84122774184073)) (lf 1613893) (lf 16175177901) (lf 8412417942723020161048)) (node (node (lf 1466533) (lf 1103469879031496716) (lf 1466533) (lf 1466533)) (lf 14966972619) (lf 141303956299993) (lf 8412526031313100505116)) (node (node (lf 11068316686594672459788) (lf 5903624713299868942348) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 12691900407449987481624) (lf 3473717) (lf 8265096200508301541416))) (node (node (node (lf 5436088337) (lf 8855392017465150701620) (lf 5436088337) (lf 5436088337)) (node (lf 1107989974220062870) (lf 7453340380972290916390) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 7181492323) (lf 1053928081825431563)) (node (node (lf 1286173) (lf 9150666036628746534988) (lf 1286173) (lf 1286173)) (lf 14564335815) (lf 202317723713616) (lf 94568200896536)) (node (node (lf 12148088997) (lf 909811795379175450) (lf 12148088997) (lf 12148088997)) (lf 132506252353741) (lf 17248952545) (lf 7822338307344378200092)) (node (node (lf 3288719399) (lf 7231871351402665394188) (lf 3288719399) (lf 3288719399)) (lf 15101272217) (lf 3260743) (lf 9150638995239772962856))))) (node (node (node (node (node (lf 548869) (lf 6715425585324827770924) (lf 548869) (lf 548869)) (node (lf 11879702699) (lf 7453250294686092181516) (lf 11879702699) (lf 11879702699)) (lf 14967005387) (lf 3244369)) (node (node (lf 10805715081) (lf 8634040095779488186420) (lf 10805715081) (lf 10805715081)) (node (lf 450585) (lf 8781532975879558823974) (lf 450585) (lf 450585)) (lf 1925347) (lf 1080956277062172683)) (node (node (lf 85837127663781805736280076) (lf 123159530176596) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 14564237449) (lf 16174948529) (lf 8412526029114077249560)) (node (node (lf 56628540203047) (lf 1103503965234642976) (lf 56628540203047) (lf 56628540203047)) (lf 1728595) (lf 3449251) (lf 8486457122796149047324))) (node (node (node (lf 9740061023700435124228) (lf 9150503889449974857772) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 97318524526761) (lf 7969714098252183502870) (lf 97318524526761) (lf 97318524526761)) (lf 1810645) (lf 3514795)) (node (node (lf 117110136348821) (lf 9150620987438333214772) (lf 117110136348821) (lf 117110136348821)) (node (lf 104466155389082) (lf 7969849220534656024624) (lf 104466155389082) (lf 104466155389082)) (lf 1892521) (lf 954865381221548043)) (node (node (lf 4228112407) (lf 9150621006130030886998) (lf 4228112407) (lf 4228112407)) (lf 51132458639373) (lf 2023603) (lf 125354526933016)) (node (node (lf 3288670245) (lf 7010438362724686807048) (lf 3288670245) (lf 3288670245)) (lf 102762974726248130400518164) (lf 3162391) (lf 6641602578033813061672))) (node (node (node (lf 81000834017453136196747268) (lf 126455380754476) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1482931) (lf 7010510430214329516058) (lf 1482931) (lf 1482931)) (lf 14967038159) (lf 3441009)) (node (node (lf 1253401) (lf 125356540198966) (lf 1253401) (lf 1253401)) (lf 105015844192430) (lf 1071986469458690250) (lf 1053967664244621323)) (node (node (lf 88521357631641) (lf 136354743648356) (lf 88521357631641) (lf 88521357631641)) (lf 1695823) (lf 7986798679) (lf 7527046286976412385308)) (node (node (lf 12550791339) (lf 7231889363602151653384) (lf 12550791339) (lf 12550791339)) (lf 9076798002144061472918) (lf 3309863) (lf 7896026211044618059816))) (node (node (node (lf 1695903) (lf 7822338320538517733428) (lf 1695903) (lf 1695903)) (node (lf 4228309015) (lf 8781623044573571514400) (lf 4228309015) (lf 4228309015)) (lf 123709890896033) (lf 3473789)) (node (node (lf 720660063086346376) (lf 128655343566906) (lf 720660063086346376) (lf 720660063086346376)) (lf 15369674949) (lf 1957999) (lf 6715371531134182948888)) (node (node (lf 1466539) (lf 972854493581082636) (lf 1466539) (lf 1466539)) (lf 62128917192783) (lf 761917) (lf 6863008536317934354460)) (node (node (lf 130303739125925) (lf 8191029985643268849676) (lf 130303739125925) (lf 130303739125925)) (lf 136904298930391) (lf 3359035) (lf 8412679160297501147176)))) (node (node (node (node (lf 1409359877) (lf 7896017206044386557996) (lf 1409359877) (lf 1409359877)) (node (lf 12819226795) (lf 7453277316283856453644) (lf 12819226795) (lf 12819226795)) (lf 122060556353738) (lf 3473749)) (node (node (lf 14027202705) (lf 8412724202890844700724) (lf 14027202705) (lf 14027202705)) (node (lf 991285) (lf 7969930279830390702118) (lf 991285) (lf 991285)) (lf 13134604253569890156580) (lf 918828887084204043)) (node (node (lf 88521223397517) (lf 9150621005030519259220) (lf 88521223397517) (lf 88521223397517)) (lf 1777801) (lf 974931) (lf 9150395792063801491480)) (node (node (lf 12282306727) (lf 936845487368699952) (lf 12282306727) (lf 12282306727)) (lf 14430150867) (lf 3211529) (lf 8412724189696705167388))) (node (node (node (lf 10268844169) (lf 9150539918246993887276) (lf 10268844169) (lf 10268844169)) (node (lf 132503030833297) (lf 7969741119849947774998) (lf 132503030833297) (lf 132503030833297)) (lf 15101305037) (lf 3457381)) (node (node (lf 116560313417877) (lf 128654940913716) (lf 116560313417877) (lf 116560313417877)) (node (lf 4094124077) (lf 8191327243009885143088) (lf 4094124077) (lf 4094124077)) (lf 2040037) (lf 12482723851)) (node (node (lf 12819112095) (lf 8634103170363527299168) (lf 12819112095) (lf 12819112095)) (lf 114912724082829) (lf 1108019663920054450) (lf 136349643374616)) (node (node (lf 97318121808009) (lf 7010456377123196321800) (lf 97318121808009) (lf 97318121808009)) (lf 9003002017000365523092) (lf 3375389) (lf 9150359772062875484200))) (node (node (node (lf 94568470151309) (lf 136350985551916) (lf 94568470151309) (lf 94568470151309)) (node (lf 1482805) (lf 7969849208440028119066) (lf 1482805) (lf 1482805)) (lf 53332690051161) (lf 3252619)) (node (node (lf 5972893719) (lf 136351656640566) (lf 5972893719) (lf 5972893719)) (lf 516145) (lf 1071985919098699946) (lf 15435874315)) (node (node (lf 123705863938193) (lf 136355548954736) (lf 123705863938193) (lf 123705863938193)) (lf 7449731147) (lf 16712130743) (lf 9150359765465805717532)) (node (node (lf 1417261) (lf 7674701293364533772296) (lf 1417261) (lf 1417261)) (lf 66526426882133) (lf 3440941) (lf 100066832859176))) (node (node (node (lf 1140957193) (lf 9150503893848021368884) (lf 1140957193) (lf 1140957193)) (node (lf 105015642841239) (lf 7674638258362913259556) (lf 105015642841239) (lf 105015642841239)) (lf 9445746397716005191840) (lf 774702701744422923)) (node (node (lf 972865490711134344) (lf 9150539935839179931724) (lf 972865490711134344) (lf 972865490711134344)) (lf 98531217821735768159698950) (lf 131407411994799) (lf 8486258962213521129496)) (node (node (lf 29140078370853) (lf 1103496267847827476) (lf 29140078370853) (lf 29140078370853)) (lf 12396716473473078771728) (lf 2105565) (lf 100066027552796)) (node (node (lf 130304007577741) (lf 8781343810401557757964) (lf 130304007577741) (lf 130304007577741)) (lf 136903762043033) (lf 3408193) (lf 123156577386536)))) (node (node (node (node (lf 4630814725) (lf 8633886968994110799916) (lf 4630814725) (lf 4630814725)) (node (lf 8781505959783715651750) (lf 8191264172823892541452) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1810525) (lf 3277145)) (node (node (lf 46732801122323) (lf 9150593965840568942644) (lf 46732801122323) (lf 46732801122323)) (node (lf 991257) (lf 7453277332776530870314) (lf 991257) (lf 991257)) (lf 13208400242012121219110) (lf 1053936877918584843)) (node (node (lf 990879889489084556) (lf 136353669906516) (lf 990879889489084556) (lf 990879889489084556)) (lf 129206509478091) (lf 811091) (lf 100065759117336)) (node (node (lf 1035927981531660455) (lf 1103503968992739416) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 48933972369477) (lf 3178765) (lf 9150611967044938924060))) (node (node (node (lf 221195) (lf 8412724198492798189612) (lf 221195) (lf 221195)) (node (lf 1080961229026295952) (lf 7010555464011580047382) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 14832738461) (lf 3359083)) (node (node (lf 100615985504407) (lf 7822338321638029361206) (lf 100615985504407) (lf 100615985504407)) (node (lf 499741) (lf 7969930293024530235454) (lf 499741) (lf 499741)) (lf 1974441) (lf 1008922871206674443)) (node (node (lf 14966579355) (lf 126458870415456) (lf 14966579355) (lf 14966579355)) (lf 130306155323533) (lf 958517) (lf 7527028272577902870556)) (node (node (lf 1400875) (lf 7969714090555602108424) (lf 1400875) (lf 1400875)) (lf 52232775720983) (lf 3490077) (lf 7896017203845363302440))) (node (node (node (lf 139275) (lf 9150404814656219037748) (lf 139275) (lf 139275)) (node (lf 3557072917) (lf 7969741125347505913888) (lf 3557072917) (lf 3557072917)) (lf 53332555800657) (lf 3473785)) (node (node (lf 5972959257) (lf 8634031091878768312378) (lf 5972959257) (lf 5972959257)) (lf 401441) (lf 15906726061) (lf 1117024657037197323)) (node (node (lf 1008894837821472912) (lf 972852294557827080) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 14966989007) (lf 2039929) (lf 7527082315773431414812)) (node (node (lf 11068316686594672508964) (lf 7969930263337716285448) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 53332287332377) (lf 3244337) (lf 8855355982071061905448))) (node (node (node (lf 2214731785) (lf 8412670159695316156468) (lf 2214731785) (lf 2214731785)) (node (lf 1107989974220161190) (lf 8781623046772594769956) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1859683) (lf 1080947480969019403)) (node (node (lf 12550643867) (lf 125358016593996) (lf 12550643867) (lf 12550643867)) (lf 126458200178887) (lf 1080995317645164718) (lf 6641602569237720039448)) (node (node (lf 55528357404677) (lf 1103469879702585366) (lf 55528357404677) (lf 55528357404677)) (lf 15101206733) (lf 140753864851676) (lf 8633913981795782049820)) (node (node (lf 1062944631225090188) (lf 7453223273088327909388) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 14564368537) (lf 3178821) (lf 8634112146776456478760)))) (node (node (node (node (lf 581639) (lf 100067101294636) (lf 581639) (lf 581639)) (node (lf 62125695672361) (lf 7453250299084138692628) (lf 62125695672361) (lf 62125695672361)) (lf 6241820749) (lf 3375457)) (node (node (lf 46732801187861) (lf 9150611980239078457396) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178115550791936065562) (lf 8191237167718802685994) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 16712081639) (lf 1116991671687872519)) (node (node (lf 2214846491) (lf 123159664394326) (lf 2214846491) (lf 2214846491)) (lf 1679437) (lf 2007251) (lf 8634031073187070640152)) (node (node (lf 22542605918217) (lf 7453115184498247565320) (lf 22542605918217) (lf 22542605918217)) (lf 102762974726248130400632900) (lf 3162383) (lf 9150638988642703196188))) (node (node (node (lf 42334217805837) (lf 9150611975841031946284) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959857203) (lf 8191210135125922136086) (lf 3959857203) (lf 3959857203)) (lf 12913153249393488019486) (lf 3506539)) (node (node (lf 117658348617879) (lf 8634040096878999814198) (lf 117658348617879) (lf 117658348617879)) (lf 1564735) (lf 13355992209000575549482) (lf 14227767307)) (node (node (lf 1318945) (lf 136354475212896) (lf 1318945) (lf 1318945)) (lf 8707800064226900869260) (lf 2007221) (lf 8633832917002489233436)) (node (node (lf 102816082665643) (lf 7305658325498614562824) (lf 102816082665643) (lf 102816082665643)) (lf 9076798002144061571270) (lf 3309861) (lf 8855247895680004816936))) (node (node (node (lf 1302673) (lf 8412553066105004310580) (lf 1302673) (lf 1302673)) (node (lf 1098977826827436180) (lf 7969849211738563002400) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 12986944728738600517664) (lf 3375485)) (node (node (lf 119307280507029) (lf 123157785346106) (lf 119307280507029) (lf 119307280507029)) (lf 55531042086981) (lf 15906676941) (lf 8633778871607937433624)) (node (node (lf 1859749) (lf 738667312957390860) (lf 1859749) (lf 1859749)) (lf 16040714443) (lf 1153058410315284696) (lf 8486313007608072929308)) (node (node (lf 97318390292645) (lf 6124985642184786214924) (lf 97318390292645) (lf 97318390292645)) (lf 14564384981) (lf 3506485) (lf 8412670153098246389800))) (node (node (node (lf 9731940489) (lf 9150539922645040398388) (lf 9731940489) (lf 9731940489)) (node (lf 9076653868811560468630) (lf 7969849215037097885734) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15772459235) (lf 1080949679992307723)) (node (node (lf 18143888236557) (lf 136353133035596) (lf 18143888236557) (lf 18143888236557)) (lf 1712327) (lf 202317723713584) (lf 7527082313574408159256)) (node (node (lf 12148121765) (lf 1103473178908606496) (lf 12148121765) (lf 12148121765)) (lf 123709085556881) (lf 141303889133792) (lf 8633995046589074866204)) (node (node (lf 3154468903) (lf 7453232280287582666764) (lf 3154468903) (lf 3154468903)) (lf 136904298930329) (lf 3293511) (lf 128654135607336))))) (node (node (node (node (node (lf 548883) (lf 6862999537914772619308) (lf 548883) (lf 548883)) (node (lf 11879702695) (lf 7674611223571009454092) (lf 11879702695) (lf 11879702695)) (lf 14967005339) (lf 3342673)) (node (node (lf 11879456905) (lf 8855401024664405458996) (lf 11879456905) (lf 11879456905)) (node (lf 991287) (lf 7969885243834116915238) (lf 991287) (lf 991287)) (lf 1876069) (lf 11274616839)) (node (node (lf 85837127663780156267462668) (lf 8486529211176512684116) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 1613961) (lf 9445818464107209818288) (lf 8486313005409049673752)) (node (node (lf 10846928735012546469894) (lf 792723702625468452) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 5839167571) (lf 3482023) (lf 8634031075386093895708))) (node (node (node (lf 9740061028098481635332) (lf 112161729380396) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 132503030849709) (lf 7010510428015306260502) (lf 132503030849709) (lf 132503030849709)) (lf 1810637) (lf 3375461)) (node (node (lf 98966516727957) (lf 126455917625396) (lf 98966516727957) (lf 98966516727957)) (node (lf 102816283967642) (lf 8781505959779352690736) (lf 102816283967642) (lf 102816283967642)) (lf 16712081637) (lf 1026922976333217803)) (node (node (lf 6375596055) (lf 128657222615126) (lf 6375596055) (lf 6375596055)) (lf 12249052440094493458500) (lf 1859795) (lf 126454038577176)) (node (node (lf 26940786647049) (lf 7231799291609604079624) (lf 26940786647049) (lf 26940786647049)) (lf 117112149942421) (lf 3227927) (lf 6715389554328785485864))) (node (node (node (lf 112710479126669) (lf 9150638997438796218412) (lf 112710479126669) (lf 112710479126669)) (node (lf 12550856883) (lf 7453232287984164061210) (lf 12550856883) (lf 12550856883)) (lf 14967038111) (lf 3457393)) (node (node (lf 1677910037) (lf 126456051843126) (lf 1677910037) (lf 1677910037)) (lf 105015844192414) (lf 1071986469458690218) (lf 1080989262411497483)) (node (node (lf 123705863954589) (lf 136354877866086) (lf 123705863954589) (lf 123705863954589)) (lf 5436465223) (lf 7986798647) (lf 7822194192156302082076)) (node (node (lf 15772016811) (lf 7453250292487068925960) (lf 15772016811) (lf 15772016811)) (lf 9076798001593970114710) (lf 3162411) (lf 8264961092519480180776))) (node (node (node (lf 1695919) (lf 7896125296833490157620) (lf 1695919) (lf 1695919)) (node (lf 3691307031) (lf 7969741127546529169444) (lf 3691307031) (lf 3691307031)) (lf 141302345375905) (lf 3506557)) (node (node (lf 7969714099905612644488) (lf 136351925076026) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 125358554316997) (lf 62129856929895) (lf 7822176175558769311768)) (node (node (lf 1859755) (lf 1103503963892465676) (lf 1859755) (lf 1859755)) (lf 62128917192781) (lf 1711434936395464764) (lf 7527091322972686172188)) (node (node (lf 130303739125901) (lf 6125012663782550487052) (lf 130303739125901) (lf 130303739125901)) (lf 123709622509721) (lf 3522875) (lf 117659019165736)))) (node (node (node (node (lf 2483101701) (lf 8264952087519248678956) (lf 2483101701) (lf 2483101701)) (node (lf 16040452267) (lf 7969849200743446724620) (lf 16040452267) (lf 16040452267)) (lf 122060556353690) (lf 3490133)) (node (node (lf 7674638256168252833928) (lf 8486511179185817124916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120606745) (lf 8781587019075087368230) (lf 8120606745) (lf 8120606745)) (lf 1603345245796859940) (lf 954857684640038923)) (node (node (lf 86322065875085) (lf 126458065109076) (lf 86322065875085) (lf 86322065875085)) (lf 972891882010476680) (lf 1007715) (lf 98966247473176)) (node (node (lf 100617059377319) (lf 936845487771353136) (lf 100617059377319) (lf 100617059377319)) (lf 1745107) (lf 3227913) (lf 8486511165991677591580))) (node (node (node (lf 11342651529) (lf 116559775957036) (lf 11342651529) (lf 11342651529)) (node (lf 797232803100295312) (lf 8191102048734865047574) (lf 797232803100295312) (lf 797232803100295312)) (lf 15101304989) (lf 3506533)) (node (node (lf 84022336846697872777953286) (lf 131953475846196) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4094124061) (lf 8781623053369664536624) (lf 4094124061) (lf 4094124061)) (lf 1876137) (lf 1026932871938015243)) (node (node (lf 14966595743) (lf 9150612004428334268512) (lf 14966595743) (lf 14966595743)) (lf 130305886871749) (lf 991349) (lf 6346436651858344083484)) (node (node (lf 11879653541) (lf 7969687068957837836296) (lf 11879653541) (lf 11879653541)) (lf 9003002018649834291348) (lf 3391773) (lf 94569274638376))) (node (node (node (lf 112160656195725) (lf 8264961099116549947444) (lf 112160656195725) (lf 112160656195725)) (node (lf 3557187621) (lf 6493992592248802672672) (lf 3557187621) (lf 3557187621)) (lf 53332690018385) (lf 3408249)) (node (node (lf 2214797333) (lf 9150503897146556252218) (lf 2214797333) (lf 2214797333)) (lf 516129) (lf 16175177963) (lf 1080992560946429963)) (node (node (lf 123705863905425) (lf 1103464381204840456) (lf 123705863905425) (lf 123705863905425)) (lf 6375989319) (lf 16577781975) (lf 94568469331996)) (node (node (lf 26941055131685) (lf 7969849198544423469064) (lf 26941055131685) (lf 26941055131685)) (lf 66526963769431) (lf 3457325) (lf 102265856147496))) (node (node (node (lf 2214731789) (lf 112162266251316) (lf 2214731789) (lf 2214731789)) (node (lf 105015642742935) (lf 7969786163542802956324) (lf 105015642742935) (lf 105015642742935)) (lf 9445746397716005126304) (lf 1008889885857349643)) (node (node (lf 972865490711117960) (lf 116561923440716) (lf 972865490711117960) (lf 972865490711117960)) (lf 14430101703) (lf 1080995317913796814) (lf 8855193843688383250456)) (node (node (lf 55528357437477) (lf 936830094608564244) (lf 55528357437477) (lf 55528357437477)) (lf 14027448525) (lf 2007277) (lf 7822257242551085383708)) (node (node (lf 130303739076749) (lf 6272613637970259607564) (lf 130303739076749) (lf 130303739076749)) (lf 15101272277) (lf 3506497) (lf 8486529186987256873000)))) (node (node (node (node (lf 73735) (lf 9150395803058917769260) (lf 73735) (lf 73735)) (node (lf 1450033) (lf 7010438369321756573716) (lf 1450033) (lf 1450033)) (lf 6510321749) (lf 3293529)) (node (node (lf 29139004497941) (lf 123157382692916) (lf 29139004497941) (lf 29139004497941)) (node (lf 11511308763640348606488) (lf 7969849217236121141290) (lf 11511308763640348606488) (lf 11511308763640348606488)) (lf 9076870067985174806694) (lf 1080958476085461003)) (node (node (lf 990878240020267148) (lf 8412724221582542372950) (lf 990878240020267148) (lf 990878240020267148)) (lf 15772262603) (lf 811059) (lf 102264782405656)) (node (node (lf 1384489) (lf 6272523563778688778248) (lf 1384489) (lf 1384489)) (lf 46734814781461) (lf 3195149) (lf 125354795368476))) (node (node (node (lf 352267) (lf 8486511174787770613804) (lf 352267) (lf 352267)) (node (lf 1080961228892078224) (lf 7305703369191469744150) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 1826911) (lf 3391851)) (node (node (lf 118209782161559) (lf 8412634131997808754742) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094074925) (lf 8191291221909447508030) (lf 4094074925) (lf 4094074925)) (lf 2039977) (lf 1053958868151468043)) (node (node (lf 12819095703) (lf 9150639026026098540640) (lf 12819095703) (lf 12819095703)) (lf 130305886822541) (lf 2040053) (lf 7822176177757792567324)) (node (node (lf 58827831877675) (lf 7453223270889304653832) (lf 58827831877675) (lf 58827831877675)) (lf 48934106488855) (lf 3522845) (lf 8264952085320225423400))) (node (node (node (lf 385035) (lf 100067638165556) (lf 385035) (lf 385035)) (node (lf 93091568025196665124454420) (lf 7453250305681208459296) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 53332555800609) (lf 3506553)) (node (node (lf 5972893705) (lf 9150539925943575281722) (lf 5972893705) (lf 5972893705)) (lf 1441185969645944864) (lf 16175177957) (lf 6346382606463792283672)) (node (node (lf 1368229) (lf 1103503963624030216) (lf 1368229) (lf 1368229)) (lf 16040730831) (lf 1693419988264583256) (lf 7822230220953321111580)) (node (node (lf 11068316686594672508940) (lf 8781623031379431981064) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 66526426865689) (lf 3326257) (lf 112161460944936))) (node (node (node (lf 3288473609) (lf 8486457135990288580660) (lf 3288473609) (lf 3288473609)) (node (lf 1107989974220161174) (lf 7453277330577507614758) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 6913040483) (lf 774704900767711243)) (node (node (lf 12550660251) (lf 9150639015030982262860) (lf 12550660251) (lf 12550660251)) (lf 14564253893) (lf 1974385) (lf 7527046284777389129752)) (node (node (lf 10773132750418941878276) (lf 1103496267982045206) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 16174948557) (lf 17249018097) (lf 9150422815860589019164)) (node (node (lf 1062946280693858444) (lf 6272640659568023879692) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 136903762026649) (lf 3162439) (lf 8855473075661373751336)))) (node (node (node (node (lf 1122313) (lf 9150422824656682041388) (lf 1122313) (lf 1122313)) (node (lf 7583703085) (lf 7969930269934786052116) (lf 7583703085) (lf 7583703085)) (lf 6241820701) (lf 3408225)) (node (node (lf 99516339658901) (lf 125356405981236) (lf 99516339658901) (lf 99516339658901)) (node (lf 105015911211163) (lf 7674755355251759988778) (lf 105015911211163) (lf 105015911211163)) (lf 1974503) (lf 1116991671687872523)) (node (node (lf 2214846487) (lf 8486529212276024311894) (lf 2214846487) (lf 2214846487)) (lf 44535388921869) (lf 2007219) (lf 8412679151501408124952)) (node (node (lf 3288670247) (lf 7969624018563054534664) (lf 3288670247) (lf 3288670247)) (lf 102762974726248130400632852) (lf 3244303) (lf 128653330300956))) (node (node (node (lf 80999653353768227677749252) (lf 125355869110316) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3959873587) (lf 8191237156723686408214) (lf 3959873587) (lf 3959873587)) (lf 15101321431) (lf 3539307)) (node (node (lf 117659959230615) (lf 9150593966940080570422) (lf 117659959230615) (lf 117659959230615)) (lf 4228341815) (lf 13355992209000575352874) (lf 1026943867054456843)) (node (node (lf 2214830105) (lf 9150621013826612281444) (lf 2214830105) (lf 2214830105)) (lf 8707854109071898132620) (lf 2023543) (lf 9150341751067296202780)) (node (node (lf 12550774955) (lf 7969741112153366380552) (lf 12550774955) (lf 12550774955)) (lf 8191327264458147414166) (lf 3162407) (lf 9150395800859894513704))) (node (node (node (lf 1433745) (lf 8633913994989921583156) (lf 1433745) (lf 1433745)) (node (lf 134152566636692) (lf 8191210140623480274976) (lf 134152566636692) (lf 134152566636692)) (lf 12986944728738600452128) (lf 3391869)) (node (node (lf 88520954912905) (lf 125356808634426) (lf 88520954912905) (lf 88520954912905)) (lf 11953868503918561476612) (lf 15906676909) (lf 9150287705672744402968)) (node (node (lf 1400999) (lf 765688910721662988) (lf 1400999) (lf 1400999)) (lf 14966972615) (lf 1007723) (lf 8633886960198017777692)) (node (node (lf 97318390292621) (lf 6272559594774731063308) (lf 97318390292621) (lf 97318390292621)) (lf 136903762043093) (lf 3522869) (lf 8634031081983163662376))) (node (node (node (lf 10805715085) (lf 116560312827956) (lf 10805715085) (lf 10805715085)) (node (lf 450613) (lf 8191210143922015158310) (lf 450613) (lf 450613)) (lf 1876195) (lf 10469212171)) (node (node (lf 51129237069837) (lf 8412724220483030745172) (lf 51129237069837) (lf 51129237069837)) (lf 1630345) (lf 202317723467824) (lf 7822230218754297856024)) (node (node (lf 15369412773) (lf 1103486373048336416) (lf 15369412773) (lf 15369412773)) (lf 16175079633) (lf 3162371) (lf 9150503880653881835548)) (node (node (lf 4228243495) (lf 8191102043237306908684) (lf 4228243495) (lf 4228243495)) (lf 16711884953) (lf 3457357) (lf 9150666016837537234984))))))
set_option maxRecDepth 524288 in
private def p17487 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16725b9c09f04b52dc6292825a96df10ac1d44b6d8722103a5b5c38f15e12da610682ca96cf110418d4b65871e0ea25b1c6250c712d862bb857496bf19942c384fe96bb020c0284b5b8a9615725acc425071e0eaa5abc5e50c52122428a839c96ab090c12d44bf8cba181c25f4b538aa609da586c57b16192d46332862d09812d3e120825c969b181c2e54b4b8c9e155a5a4c3ef07512d1e0e182a6968b109c18b840c968710a459f4b418aa602dc1f583c087c3154c05b83e107812cfe07a840e967b16dc2b34b3b8c260e7a58dc41b16352ce6303865c966f0f4c1cf839d01260b6c08c8343027a0d8c2304b35871e1032599c5cf045b00cc01b8b2c844f089c1164b318a3615d238ec13d0e392cbe28e8574829b05340a38068965b087c0eb4b2b813a041a594c5d303b12c9e0e184c6964b14e42ba4b238cba08f42df829c8ca319442ab4b21847a0a7258ec03900662c7258fc039006e2c5a58ec36706512c6e01a8033056a2c660a08104962f11e426045b38bfe16ca58ac07f00d12c3e2138412811704bc0458b0e961712042624471826203e2235c4e1068109ae1fd812588e215b423540af824a09ac0574b058252042c07c4acb841208ca55ec24104b116ae04685aa95430d7c17a466b826e01a2334c1390175198626984ca8cbf0f741c68af085d30b64174465b861a2a82329c3610c8109b6138826d0a59193626784ca86430d542244041864201020f7c1ef0ae9192629b85748c83084c27a427b84f6172231dc137017516a61338b0b0b522bea19bc1ef066e01422e0c08501be00c213dc5c1161509ce139852504f50bae58282ea8b03163c01241898066160200dc01b0311001600e8004804700cc011463581122b2a2d1c0330b45009600b80248043005c0104027802e009a25fc55f097d13062af84c0897b157c25e44bb8abe12ea246c5310919061e00d8186808700cc021404580660112175c01d05d500fe019803e85d3007417442ed803a0bb20c5c01b031502c600c80b08167006405940af803202ba020c0330081095e29a8256874314cc1d043a58a660e921d1c53307450e7e299839e853b158414e439d8a660e72319c2b31579123e298848e891314c4244448b8a62122a315c6530c651896329862a8be7198432f45af8cc216ba2f0c64d0bc117c62f985f08bcf17cc2f345df8be6177a2e9c5f30ba516de2f985b68c471894311460f8c4a183a300c6250c0116d631285b48c5b192431d45ff8c9217fa30dc6490c59181e33586348bd317a430345bd8c3616f230cc6410c31185632086148bc719042f145b98c8216e22ddc65b0b75159e33485668ccf199c2b3465f8cbe159a332c6650acd2c2e00d8b0a95f7024400c8afa84bb14f412e43ab8a760eaa248c53909210ebe29d83ae875314ec1d443ad8a760eb212dc53d04b5097e29e825e84b314f412c4ad58a7a2b52589c12b01b202ea529c57d0ae9173e32485ce85a30b4452945a188920e4420941218242000e133800280b7168402d4b1187f611ca587c35500d116062c08042961b0dfc239450184161402585c1fd030d2c261028068845b08b40344af786f201a22d1c00b00850bee17d83c08053005c01441898b4606222d5c5050469000e00b8af7002e164c2d580028a03140411a45818b02016a011c01700da008a57cc05d045d008e01f8023158f163c2cc41b9806e06e238ec3c908d9166e30385e90b3507a604081e90099196632c809701361e1a32cc71d013a1b72328c5670c9e198432f464b80ba00c2304c6530ca1179633086088b1316242f245fd84260b222e3c07d0099171632c85c68b8319342e0458f8c9a163a2dfc66b0bc9165e32d85968a3314642b38ac70c95167624585958a322be43134583803606222c0c59d0cb21652002c5bf0b8a16042c1858b0bfa00122cfc59f00b52c1e0f181b2800b001401245f980b60bac2cf864d0bf12c162e2861b0bf9000e0108003015d2c0e09682c896032c0402d45a78c9a169a580c5a115ae02ba002c00505d5169632c85a495ff05c440c46478042016c323858a95fb08341644afb824202ba2fbc6590b7d0b1e02e82c68b8719642fb45a98b5219042e14af98cd6192a57bc18715eb160c2e24af3842209e231bc6610c6d168e2e2805b0b06168a323c6590b39161e2c38646858f017c16442c5858e018c1624af18a760b8421883a882c705840b1852c95df02dc13c4aeb813e188629e8aea8b0b18842c286510aad2bb6259822e95d7090412d4ae18ace117c570865e95d315342ae4ae78512204232ec65d0acd182e30585850cc7198c2b345eb844213f22c4c5890bd52b9604f8ae38a6e090c12d4ae18cc2187a56fc53b071a0f8421980a107552b7629d82430146096a2aec5370ab9184e329860a8beb19ac30945d984960a8a2bfc6530bb10b7e21a8047029a0452004c2df001217d432c857e95b7134c21383170671056e0ad8ad982b20a9a56bc6410b512b56121825895a714c42478ad18ace18ac3298662959f056c0ae852c959b10b419f4acb846a119e0318152878b082c27a43bf878a148c1df446588ce11942ba4ac9886a15d2563c66b0cb92b1632786298cc218a2561c5670b9e19243324ac1885a15d21b9c373070201a255fc21f09fd0a6e2b0823f057e0aa414d4abd843e07522abc52f0aad) (ReplayFast.packedGroup 6 0x94c2d986030abe0c7434b84e30937199401c8033006e173c31681d9098205b423d868509361b32301c55f09be136c3638b39163d16ce15c82b7045a13e433e84db0ced13e61298573007200cc27c869709ae1a4c58f863d0c020cac16d82dd0d1e0e3c1d680a1075219b41f9828f0d3113e61298573007200cc26f84db0d8e2c7c31e860106560b6c16e86b9071e0eb405083a90cea0fcc14786d4845b1b3c26d8694820b1a842d984f904a614d401a803900660ac4337867109aa180c2b386650b6e174c2ff822d06561b0433b82dd020a041c146868f027e024c35a8b588c07094c158866f0ce213542688573006a00e40198603080e2c6c19582db0d3617442da867f0d96041c16e8093075a1af2338c4f90da519be27c82b104a614d401c80330ce21354346868b0cca17fc58e832b0cde0b6c16e86c316de1ada345c4d5006a00cc01b85610d5203d44bc81e712b119c627c86d309f20ac41298535007200cc338822d0d821a2c33285ff163a0cac33782db05ba2fec347468b89a2158430180f50d4d19c615885350ba6173c2b38c090c0603d43564603806a00e401b897b098625e22d9c6a1056216cc60584f904a615cc2b580390066180c58e83290cde0d8c23486c309aa134433846038c0617fc2e9868a8ce313e412985730ad600e40198b1d06560ca4337836308d20fbc33886a50d1e2ccc60445b384a615cc2b58039006616cc2688c0d165a0cac194836308d20fbc35d4b2d8b66134426a84f9165a2c6a606c5b309a2135427c8b2d04a619bc58e8b1b8c06174c34d45b389f22cb4129867b181a19bc58e85b31635303612985730ad600d401c80330d8611a42368363027a0ca42d981048d8713e43614c0b89f215cc07a840f082214ac15384c30da51aee1fc86bb0ce30b7433846bb851a1aea345cc090d1613543544c098a6a158415586648d17302415582b70d15302629a86650ac21aa426886a68d3700cc01b869b0d921b2a353c033006e1a9c364868a965b0ae415b867b09aa19da368c2b9056e19da364c17303b11b0e1fc83fb0ce519c61fc83fb0d920a3c33846c18d1a1a4c26886948d6b19b41ff86988ce71b4414786728d1b137c26a86c48cdf094c2b98039006600dc36084d509a21a4435f82b702e607642e8860106560b6c16e86b5071e0ea434683f50d860a3c33744f9856213e2359c0f517bd13e612984f90d662c7c34d84df0d951ace2af86b18a6a2ce2346c3f90d7e0b741f986b489f3157c29a8039006e0adc25f8039006600dc56181d709f219942ff832884a714d4019803704a6134426f84d709ba1ac43598b2d0d19301e10f8ac303ad094e1298535006600dc35784e109b2134c34986c70d8a2cb615b8b2d0abe2b0a602cb1f02e60adc600cb290c7d17362e68033006e1acc34684cf02e60adc3588bff83b22d3458f45cd89b6138435942538a6a173460284d509c2094c35845cd8a6a00cc01b8173056e07642e98c01006e00cc0b982b703b22ffc2e64c058a6a1a34269869504a7157c58f84790c7218b43128252980705c424542538cca094c2454c018a1e159a5ffc62509152ff61ee83a897f70fbc5b7c38f16dd0efe1f583be97f305bc5bb4bf7840e06525fac52b04f12fce12182a297e30b745c34bef85720aec40b4bed851a1d8a5f5c42b07552fa62a28543128d06b60d68087046900fe005803e97cf123c5f2cbc109f9061e0ff818697c7036c0544be18e8a1d2416e874697bf0e3c207473b826a03e2398c7150e1e0a04396403f80da00fc010407581a601d401044f189e21cc43a181710e911cc60b6816f0eb513c6397873b02e61cc2277c4ef00ce13c2302c4930c092e165c2846093fb00cc01c89fc8163049c1dc80b08037066400d46df81ea1b7a5eec47709112f6e18b84c497b313840258342952305cc247445d882e11724d1c3870739187654883b7145d17d606689a283bb077411745838bea187200dc1fb0035000e0658002800b00142c1471b8a4e14ac0b446df848e0a8a302c2010b0516061b585810c091b6636f828d0db11c1606c80bc81330a4414587be812f026404b86db01361e0a04bc097013a1c6a04cc7050eb6026443a4bd78c9e18a42444bd58a82155a5e9c38d0aa614b2578c3f315e12f4623c8488979f10bc2374bcd825a2e0a1cbc515072e12325e5c57300a204521a0c31706812f26300862e978f154c1de4bc587e22d625e1c16b09152f06312864494ff17cc288839e947b11dc298851893ff28f41338a7e93cb279413389fe977f2e1422e4bbd8c162dd25ddc3e916b52ee61fc855c87cb0f945ad4bb78c1e0e725dac435067d2ece1fa83aa976300bc07645db8c36176a5d7c093022d2eb62b385b7020d2eae23c848a9753002c0104ba78cca161c27d4ba58cca186c2444ba3967212f25d0ca4d14ba03f45074b9f9676198a5cec60b07392e6e29785570c9e2e6631485f30a1e122a5cbc569172b05940b3852c972715a45c8c24b171f14b40b382a6971b06740bb4b8b82660a7c07c4b89811204bc0344085810a00c259fc391167d2e1e23c848c807f2b1c01f4b858c46199a5c1c20d00d12e0626984c6837307440dc4b7f809207ca11bc131018508c611b805f04612df621a804b02312dee15482b110c52de61328a2c96ef11dc2454b75870e0f2c1cf459d88ee)) (q (ReplayFast.packedGroup 6 0xcb64b8896d08a625a2073c96312ce114c4ad404981e2109c18981b500760cc4196804901ce06f444b85350b7e0ae42d6863c8b7f14d432d45ad85722cac2d685bf1642237232dc56f0ee118f629f88d08bd3157c26040e781e206d407381bf0baf21fc2e5c5cd0b95175614687888b9b0aac15c876e8b9714d429f88d887cb0f942278459130913e629a856f11a9078e43a875710b221e426f853108f20abc5a840e783c613e407345b39436287c2298a208b4712b42be44f982ce1242073c03b09f2039a140c77705021d922c0c53f0ef115be155853e89f314cc07881b5062202b40de80f902520ac427c853f0eea1dcc2acc55f08f22d4229fc561164513e604e84c112e625bc229896a837b06f407b806889870a343ca44c18a660ae404e8bac877f083c27940e78816039a129c4df0a6612840ddc65d0b7e181c45684c10a2e11e414e885c81cf02b4261856901ce2e542ac857c81cf0b442b48533036a0c442bb8b95037606fc29f806908e204a407384a10cba17cc303864f115a155c26084791139039e1e48253099e039c17f83be89bf15842af885e899f0f4c1e58888898715d428d851f0a6e2e2c0af81bf08e209f425fc49b1161128615a82a90ea5126e143885687cb260c229899486db04a40a943418abe12fa186c85f055e1d7a168c55f1159094e1e983d50e1908b603c85808243068c09040038346000a111c3911681026614a809883df109c1a041ed8a762f4a0f3c00f1719010603980408047002c01141e588562d220f0c42903d906c621286b2833310d45ec410f82561c12086c41716e904162148b3e80b301b42d1405784860a8202ac57907c9000600085650d4215cc2b58035006600dc26d84cf09b2135c0828421021a043c01c89e909360c6c1a9835d06b2280c02a84090cb627ca02ac033006e282c02a805900ae06c44cb8157000a27da087c573004a19d42b7410d806600dc33d867705a219e2082c4d709b213dc2e686ae8073136c26784d9004b067402840018d4214d401c8033006e041400084cf09aa134434b86c7056e05cc0ec85d3004a04344b08566821b009400084cf020a134436386a104a600cc01c803709aa1a5c15b817303b2172c2df84f90d560c7401a810d149603d4029410d8002133c08284d10d8e1a84019803709aa1a5c15b817303b2172c2df84f903921aaa012c001099e041426886c70d4200cc01b84d50d2e0adc0b981d90ba614d4261802512be159a012c0010986133c08284d10d8e1a84019803709aa1a5c15b817303b2172c2df84f90d5600d4012840902b62902012c03304a600dc34b82b703b2172c2df84f90d560c743368052800304143508253063a14d401c8033021e06642af810d03ce285411681ef006600dc01c8a0504a60154000805900ae073426f81e503c21b1c4fa8a0d163e05c4111863d0baa175c300858f0bd20ca4012836d133a113c1868a12845b04340f380330072135c26d86a1045a19fc4fa422d89ae136c25041e78d4204140cc855f04a60c7429a822d03de135c3508105021e08b40868253063a15cc2b58055000200cc01b81e70ade126c2d9835306ba0d645058a030cb627cc0d88997004a162c2fb860502ae27da32dc033006e281c01a89e9141209544ef810b13de11bc229869102e61afa2d9c6a104a60c7418d456f806a00cc0af831b00ce0d741ac81cb02ce03d420789e713da27ac291866e83cf1a84082822d0da2079a0d8c1b10301126e0198037032e16cc0c089f283cf1a8408281990abe00e401b849f0d9a1ac423d84c0800b124c002410d8d42041408781990abe094c18e85350ce2079c08681ef8d2e138c15b849a821b07bc04185730ad601fc23780810332079c01c8033006e135c0868aa3153e295c2298691180a1afa168cb1f02e63002086c05f0332057c0e58159056204320f7c19903ce0b420f6c0f50821079e12985730ade15ac02a800100b2015c01c8033006e073426f84db03de07b40f386c7154629a454a8b1f02e218f411186010baa175c194858f0bd200941b689c7089e196a338c6a1020a094c18e819d04a60c7411680508cdb15cc301c0f50ba3103c29582a6894312842d9c17102da1a4a116c1990a6a0ac4301419984a615cc01c8033006e1b3c11684d7056e066227cc035006e2c820cec0610635043e08286a104a615cc01c8033006e16cc08786cf045a135c0ccc6c502e607642e8860106560b6c16e86b7071e0ea41fa83f30ce5043e35081050b66094c18e8535007200cc01b855f0c0619f40cc8a05021e05ac0298567165213e2087c037007229a40198a050a6a094c301831d00a600e401b8035149600cc502810f04aa28720ccc67d0d42041433685350b66180c0af867100be072c0ac8503021b135c01c8033021a27f40cc89f4821b135c129831d006a00e403e8053021a291c521819d0941043614f810c8ce31a8429a81050b66180c0af867d0cda135c16885030ce219fe25a81808ce300cc01c89f513fa135c0ccca0d0332128625a867e85a3094c18e8050821b00e40198037021a0b440ce84a10d061a0433f8bfe8943157c29a8039006e128433886cc8cff1a0c0b98680833b06744db81a114d506760cc819d13910b4653d82d114ed19f63508253063a19d61ad831a8ce311ec5a8466f8926125c366466d8a6a) (ReplayFast.packedGroup 6 0x1a0644d834311310f962af83e48cff12c448840958962025233ec67d068624841e5892c8cfb24ac1e5891e8c17157c29a809d07c9053630583a4812b025418881b5029917a61c382dd1739025604c80948b330d6418d451b87a60f3448c8559122d130e14987c085f7227428d809b1155026621480f5037e1742009c4270026180c04c427d8f7e0a0c42a41018b3221fa04cc4a90026109c2e880f701e60c4c33a827d02020bec04b8535044e07c40b5867b013104060098313084e174407b867504fa03c4079822703e207cc0bc816b007604042f482b10a6a130c33dc55f0cf311e433bcad1091519d61bd857b0aea147c15082270cea084c283427d84fa004c18984270ba222b4079829d05a203dc33b888d08f2089c33281f10c362f0a33bc0130626109c07985d101ee0a74078822703e600ec33b8b190ec519de1688b3c8ceb089c5bf80688ce70c240cc467180ca0b2a337c6390c4a2f4232dc289100519665ea88a6855f0a344a584b3055d195e145872c8c930a243f9463d8a6e15e42ba45e781e6252a2ebc1490155173621a864f0cae17943118b3689430ac42504495833612522e5c3a30b7f183c31745b3856209f22d6c2b50eb9168e158851a8b330a3448a455b850e213a28dc2b50ec10f1e1e388ac87cb039c331851516750efe30783a286f311dc5d243498c6e190c27d434388f6039a182c2c304ed0bde144827f0f9902560da8311115a025444f853304fa1562135c28d1279053629a83c705620de2080c289051a1fea079c53716c1025617d8188811b15ec237401380260c4c213804b012a03cc0468159009607dc1028b09029a0df45be826b0155025608b81150b5a022458481450155023604a84270626102c079804b0b5a0efc0af804b161208a4046816706860bdc2be85750a3614e417c810085ef14dc2ba8b090112021c5cb8b7d0156156c2a6854b0457030c0764095862608ac0258427022e04540558145012908ae189804b01e602560ac822703ed004e2138013081e149c0df82f710fe17344898535036a0c4404a822a85ef004c0df8427081e149c28e8b6d06220bdc1828095036a15d415883e50af20d22182c533036a0c442508095060916060ac84908adf155c2a1888a89bf14cc182430d965e103a17bc013084e103c45684df05ee15e41e342f7884e004c5b681bf115a0c3417b89268a7f0be41a142f78a661e7c49c809d05ee14fa26fc51d09bd14fe47285610ccd13e61ba83f908d102560ac809489bf109c2ba43e58a6a0de21a4c5350ab20d241f284df013a1e5a26fc55f17790f962ac892286f315641bc43c7851a252a0ddc279059501161438850802706d40788013008a15e40df81bb0a6a0ac429f828d11cd06ee250829d05a20c440da81bb11590de61468944855f0a243fe427d856a1d8a022c045037e109c18881b501e211c40af8b8b04fa15d2140c27f117909f628f851b04fa14dc15782ab05720a02157c5390a6a0abc2ac85350a7e237a157c5350a7e2392022c0f1084e06d418881bf164a011214ec52f0a6621f20ddc56701ce179c28b829d10c5011625084df031214cc0dd401381e2004c0df8045055d094e1468902808b011412942af862206d442d875909be21cc44882af0a66159c07385e70a2e0a721a4c559126101261588048865b0a3449b42538a6a06d429f88dc812b0b8c248404980920a3449740498a6a1562022c2ab05721dc2009c0490026025402283770b45039e2af8b5081cb05045c2409581ca2e2c188809481330a344844097851a244204ac0ad01e206d404b815f01ce11c407881b504a60254158853301e206d42ac8099013a157c0788b3d0045025604a830d85560ae43ba40958a6603c404a809d01e202541b68141004616dc4b5856684a714cc12984a1060b156444f425389be14cc42f830d0ace179c14e823f04e6214a115c5591215078e28485f2837b2d8c24540e5808a0c4c1bc81bc808b109c1888343037e011417180f1036a025e0f185350b9a13e42ac853f11a501160df842706860b8c05680e708e2102c07881b506220db41298b97008a025c2be40998a7e1dca04bc2b10a66156c2a5854d01d2025c32c85b304fe0a2c1e58710808b0ac429982db036a15dc2d6822b060a156419680e5008a026436d430585620b6c19680e5008a026436e40978ab2025c2d983d507961c7a129c31101e206d412940e581d20c14072432d8a660f241e983d501d21c8c2ac872885f70ac415a8756831321d443c809b8a621562022c09d0089004e0df801301e206d42eb4013837e039c00980ad0135046e14387508137039c205842706da2cc43248b2508e20bec07881b50622094c158811b0612062404d42fb85f60f1a17bc60f0219062604e81411435046e29983d3079615bc46d4101892e12e2073c05d01f102be143885280270c4c0248427068606fc18e8012813714d42c040958a7e1dd2022c3a50c2216dc011c1410205004e07881b50aea04042e58b8b08e207342d6820502be01a4056812901ce0cb4009809b013a025401180450b32169c05783e505ee0c144a989570162253a057c98b132602bc4bb41018aea073408082050b5904065c5847102be01a4056811b02520cb40738013031204043b14189930226144bf897512fa01cc1a4801903fe06222d6c15903ed))) (q (q (ReplayFast.packedGroup 6 0xa3407988ec8133062420e841f0eaa062420f841d082a0a34079877e812b01240c480990f16026404a8879051a19fa04ac0990092004c201831b0abe21fc477882f007a0ae429a85670b6e094c2bd819d012a2412201c099002621fc29a8402894f0a3443f4403857220bc192890a813301240c480990f3e01240c480990ec6100c253828d0f45100e0098049031202643b18403056e157c188878103a61e5a201c5330e922f8415881bc88030acc0e9c2dd0a66199c33185590c02189419581d317e106262148602813312a4009818901320a3404e82b90622212447c803d068212c44a043418a6605cc16e85dd0656095c2ff85130cc9026618882d1102a0aec2548098831312a40c4419d8ada17420c4c1890092004c04e82b90abe14cc2b385df051a0d040ce840307ca0a9c0b2823904ae05b41a9c94509661fca0cec3410a66157c15c86670c1e18042b385b7013a0c441a983e5007a05942608329021203c41b1813d081e11bc1c2839f06361164030819d125d0f96299832511e90d4e29982b90ace16dc04e857b0aee174407884c1007a008c47843418572209c0b2883e864b05cc33d42fb8282208a0c4c4a90311094e03380610d0a12ac117423b850e20120dec4790abe2e920ddc2dd0911062644f886f056a059616e84790abe14cc5d2409581e22c62024c013062206d42548049082a02540b2823b012e06243c34097804a057c04b41898aca1d1c3bd878302e62c5c31c863f0c4a174c5c3832503b1059607d84210bd2208443288e908f22c5c0b981bc812b012420a84b1083a105c20f80950efe23c407a857b061902560098049004a105420e8417083e0a3404a4097863603d4082811500ce019420781170bb20594291810f037502563aa825310d1012600984a90092062411d80950f0e10a40798096812b0a3429a815f036a166418884b1105a0acc04a423b802612a401285990eae10a418d80f5022a0d4c08b82e70156037c070830e831301242548189122614d40da8311047506261888013036a12a4024818884770ae404d8343093e241a0c4c80b05760622080c849119205cc11d825681ef205415d80988093004c254802502be06d42cc83110962012407b853302020ac44a580958ab2039c1a0879508ea11ec272842901ea025449f4101820222aa129c0f5044f045c08a814b015503de0248013095200940af81b5051a14cc2cc831105a2040440a875f056610a407a81170cce103c07b80930c1e0e141cf41018a660404159881110121d0c16e8b17085203d408b8639081e024c3098385074504061a080e70ab2139423a875b0d0210a407a8095892e148c2074049802602542588bef01f602b425481b506220404024894a833b15dc0338aed0d09012615a8533036a0c442ac819d044e108c0248343093a24aa113c09d056a06d418880f30a66156449782270af61c741f2419d862206d415a85330ab2157c04e8141033a15c4200822704a60d0c2b385b7093a042401e883a84a70ad42ac827f116e039c123854d08ea14b2113c55f107a23cc2b3803d0b6e04220cec14108960c440da82b50a66156404e80fb004a06740af822706da03cc4ed883d007a23ca113c311056a14cc2ac8599081e2db429185270c1619f418d835d092d040607d853305a20bec04c8559093a1a0204ac0130952025207bc3c90a660c445b6851b063615ec0f94095862206d404a40998a66026204ac28d05a20ad429980950133205444d886b05ba00f433386010655025614682b509bd004e04a83130026105407981bf0ba203dc07a86750132089c20d8100844f094c4394099882a105c20f80f30cea089a04ac0990026105407980950baa1a0e3c4842111d917a647584210f0d17562ea828d0ead1756210828d10c9025620a80f3083a107c34687548027025400980f308060f1e12582a6820317543ab401380260402152c27f117d004e00983c683e70d4c23440138bd2004c04c8095062207cc2af8533044e1a2c29c87630562199c33286010c360a343ca877f05ba1a42113c6930f2107ce2af8013012a14cc15a82a50af6108c34585d10a3e14e407880f705420af4341809d0ace13042db803b020607cc09e82268d0715ec2af8533062221bc44f869505ba04f4341822788de0d4c11345e988960a9625480950026026418882a50bd224dc14688908bd314cc2af868f125e1e4447882b50bd11a3e3478693851a1d62347c2b5051a157c299888d0bd221a2152c2a5078d15a614688ac854b14cc04a801301320c442af8569054a1d843ca877f05ba0ac433386650c02186c34842a58abe14cc15a81410d1e159c04e85f10b6e008c08480f100760a940f982bd0d251a3e2af8533113a21b42f4c6670cca0b74300861b06561a3c5c34569812a004c04c85690bd22fb2041c083009d17a61468141056a0c442f484030aea147c15082bd0d2b157c299886f113e0b742b386830be21a4e10b82d68bd30a9c123849a8ad3025400980990ad215b42e8840b051a17a2348cbf106561a3e0b5803b03e917a634787630bd2126a347c31b02ba018402781f48bd3091c296855307a6157c15a853310de227c2f4888a812b12a404a468d851a1dfa345c57b084615d2342c35306ba141a341c6670c020cac01d81f702d62b4a2eec5dd0bbe183c2b385110745) (ReplayFast.packedGroup 6 0x24c4a688fd06ce045c1e589290722154c23f4117882e116c30f85e514fd023607a8429011a104203fc113022e01fc02845998a1a0a9226ec2b10566205a171c28705261ec207bc2e301ed1146125852c878f02ac22840f789ba03d407b83c686ab0d5418983388b030d6c22443dd82d2071403442e585ca0f722b8c2b31011159e386828510a90f76219838f036203d41d4841305020d6c1ee84488ab7090c28dc0a504b5141e159881889f30acc3d244c1852a1c0a228c4c1054604b4089444f889e2adc22c8a5e889f11442278a5a89bf297455a84531571135e146827f05161c4a260c113022e01fc0aa44bf84fe0a243e5447f8a72092c23f852c89670e342198bfc895710cc05083f5075d0eb61c683df07510a0609d85d8831314d433186650afe173c12b81d900762eba083c093027a044a080c4ab056210d449c8107075a244c07a810503120c4c207852b054608340ce8bcd00d2044c16180930502043430889430bbe0402255c429012e06221d6c28d095a252a046c4290312025c26e808c8657087c27e4253807a2572083c939095606c41298425071e103c078831106560eb408344ab85ca10941c7828d07520fcc4a5432b871e0a34195410791f2041c3cf43ad883610643be432b95e2252a129c2b9056e1d2a083c5351092250c01e8173020e024c1d682db0656094c2ff850f0cc9041e29a8107092316c42db857f0ace144c12b40238836008a205c38f15e1100e0b981710f55100628b825687cb05cc42643a58aa20dee241852c86a70b2c2ec4345810201320c9c5270a46064a1a1c2930f690d06159881280cf019c3384331958a155a0c9c193092d0ca62978650864f14a41504325848e0b04150430d861a1dfc20c8790861b108420d88f0845f08bc43484210eb108be20c841b0ea9074e146887882cb2edc317413f856a0acc3a1411b856e05cc56940f788fe1602057c2950e1d026616e8b56812b0adc192401b812a18341ce401380fe0132000c0011226004c26d84d9023600043c580af00360ae429a80130002135c48580f702e6026426c88ed09b20a2425987d081ef136c41740af851a006a04cc4210cf500e63128b76803721fc000c01309b2136c188811b00021e7c26c84d709b6250c00d8849007223e203dc6650cc6186c2bf82570a2e122a01cc2b9013a107c04c401b883e0b4407b40018622157c057813f056e059420e81d30026135c26d84d902361e5c0b280af027e004c26d84d9023600e40008573007a027420e82b70abe14cc18886650cce13042e785ff0b6a03c419481090ba2047403d81b502be0c6c1a181d703b202b41a2801b13b9059600984db09b2046c0b284d90f010596057813f0026136426b841f056e0f9209fc01309b6136408d874f045e04fc05782b902c90bee0b887ae827f08bc00984db09b2046c05785730ad61d1415c809d083e157c29983110ab2199c0da85b50ba203c4081813d05f60a3409f846d104a0ff437b422f8026136c26c811b015e08bc26b828d093a20f2117c4db045e0c343a784d90b32136c42282dd09b615cc2b582b9013a10742af853306220d0c3328667036a17fc2da860f04fe174419383a507462074078840b06c60f241c38023178e11a448e430d89b2136c413422f89ae136c41f40af80260c440578331045e0c32198c4d910dd0c3626b889e845f10742af840083a30b0c5c140af815e004a08dc573012e19b2057c4db1031004e009887f051a12c448a40138952004a046c427062603d40c4840f0a4e14ac56c82a309220cc408a819d179901262a88278808b102c2964013815e01242138013008a046c2bd82af0af60dec234831103a202343af879d07fa0a2c36e408d8af60dec234808d08f20c343d183fd068205cc5d586270c0e12ec272850709660224117806302a10d0614586d6861b15ec27c8760854b14cc5ce41d186f615ec234875b0f2a0ff414586da8237011402484270bce01140578049084e0c4c00983110236074407a818901e6103c0da852b054606745c182c311620ac404d8417054907463b1874f03a2088e20b879283a305cc158855f0a6619e208dc0f31289011614688ad015e0124213831300260c440e88045044615ec08d82af81ea0c32111c47904760acc11184170ab5088e29980e7036a062408d41d183a220641118bab02de12d43e042238c4e181c58b81b503121d8a0e8c247084e1d6c07a8189054608341618069033b011c08a85d7022d02be0248013015e0abc0098049015e06740e882b90a66107c19284b1109907461448352833b004c024828d015f0b440ce881503a202bc25888aa83a3226c20f85330576198c312860903a222ac25987bb17f2127445041d1893e22845ea83cd07ae22141118708833b0b440ce8341084e074425888b0868315dc25f419d85a2067444f8341056a107c29986630c4a127c40c88a711622fe425987c08683109c0e8c49f0a66107c15a86630c12074444b837b08d20f2432c41d18a66107c15a86630c120f4c32c419d85a20ad420f85330622227c2ac8567036a17c42db819d01e2091c0da82a1057a0ad42bd841f1032225c0a08b1903a20b5a0b2c41d02c9094e1958bc90919026601e8340812b186c5e840498092062404a809904a61d5c20a828d01e61e22129c095009202642108865082a)) (q (ReplayFast.packedGroup 6 0x2b641af826b05ca15ec12c807f800210bc07a807f05460a9c106815f053a025c0a58441011611cc18d80dd0826148c13c42e581ea0a9c0da891508b614c4000842f05ca0a740a58115007621344a688fd083a17fa1afc00100ca110c18d81e0815702ac1af894a86fb180c0ed42af89b200042bd82ae86bf00041af857b09b20abe21780f5055e0dee15182a705be11042218b8286bf2134159894d043e075e000842f01ea0a8c15381b5041a0bec221814703c20454188803b162e2d340eb43538af20ff42ae40ab800202ac2a683138af22ee2055c001085e02ac31e42fb800203d416f8069062611040f040ab800210bc07a85dd0bb209ac0a380aa8313000421785e70c7900961ba8b1080370df41b880688003062400d8001004a0bec1a6c28d113d0bee57582950e490626012800100360a1c462401b8002006c0128944812b02845d94001812a00041238243056d025604a818915be0004123801b09ae000404a818915be091c121801b0acd0626000852b0311000617d80008667153c1bd40018036000449e42fb851a00042e88896820f024c1af400185f6041c000838d0aa614ec1a942fb8b02041a000c2fb0b02000217dc0f5069a0412000c2fb003603d4214818905460a9c135851d050204b42088097022a00041998a52878f195c458436b89ae159a1afc2db075d0d4e07a8b8e869b111c13542fb8a36041a15bc28d0935041e04a80f515b2041c56a8568820f025415b83d3082e03d415381b5085214bc2af85d10a0e198c2ac86130622104c0f08385086e041a15bc0f515b22b542534095804a006c4a2801b012a24f20bac8b104fe233204ac01b109a006c04a894a8137154c57740958036026c20b847f0a620254458409b80362452020c2b3013611e4298865d0c0e12f41a685f30c86087c15b85ff037a13fc0ba807300820b742cd836a856f0adc319423b851a08ea0cec66f06a9045e146880a8203155c5628baa81ef1364564403982e60bea00dc01b004a24c401c801b1271016e02d86190879039e1108be5175500e601c8537072203d42a58b9080731604073824d085203d400d81890202149c29583c705460a9c56c81b502be08340ce811706a60f7418981e106c20d7c0c980f706aa20e449a863902e600e207bc0f71275045e07a81890a560a9c0da842901ce093408b801b056205141408115082200ec1888b170c7e174c36488388bcf12c42714581871e0622073c01b01ce2b9444b40e781ea039c0c442fb85f62062283c2b10a0d145e1b38b84895712dc3d7445181420fdc1d5444585121eba1e3c4d901e50d5623c84bc83b305cc0ec82b78c062eaa073c52b15b20e3c21480e6803710a407a801b020204141c884450636104a080c42901ea00940c485230a560e3c15382a30202057c10683ff00fe0b9c04b8281011609ac224835f04f2036c1874097885203d404b8410831310a407a8b4308260a042c04101885203d456c80e795aa0f1a00dc0f50a6e006c2a583911721006e1aa8025107e0d542f484ab004a006c20b890a8037006c15b85e907fe179c228835501ea14ac15182a7041a10a42558ae5033a0e14012890b01ce2e0c2db831306720b6c4a1855f054a0f2c49140e7856e03d42f3852b054e06d429a8ae508520094140841109460c4408080e70abe145c23d84b7031205b43f744518a4615ac2ae435581ea179c29582a3054e08342f483ff0a4610a42558ae5033a06d400d8451170616dc189855d03c215ac1aa833f05b600ec3068611082e20ba308c535056206f4424460d856e05cc54881d90c07174c318445181ea179c29582a7036a17a400d853509562b94214828108220c440808b170c7212dc3128bab02e605c415887a9082e156200dc5e915ca009444f80f5085217a425583ff15ca1144123854d054e0a8c258855d172606d410682c30ad606741c283910b6e01a4189833f067200ec16d860d0c0622a443d801b110d183640a880b101a006e20b801a8c070b44301860b882e21fa301c5310bfd006e1e5801a88a303d42288105088e1806125826a88a317a457284290a6e1144079853105a212ac07a85e70a560a9c13581b5028a0a0408a841100760c4443f841710320acc2ff809b115117fe1598c0688a31764295852508a1176621480f504d6051414085d88bd310a407a853708fe045c57885e7078e152c228c52908a1045e1c781168bcf03d45878b4306260a0422445dd885203d41218bf304d60a0409685d988220ccc08a45d7978213fa2eac98715a1174607a82e489570b8425545b786de2bda2d8c5310cf502ae055811281172d740458114804b009423fc0f508fd168614287c68b0701941c1445d8b06117229cc21d09f912a618882db067111fe12182e595b22b5214ec0ab00fd045e07a8429022d041e1cf8107177d09ae1538b690545045e29583c6804b12b401240f789ce24d2046c2890fd90096172826b004a205c44a829d0566045a012c47f05ca03d407b84a904d610a429c808d086e0a742be8575004a04f428382d110fe105c1e98bbe804b0a0408a8bcb00c200942d0447f912e09ae14682b104d614d408bc0f705ca12a4046845b05ca245420b8539085215f42ba80f5050210dc08b894d11fa0d9c570813d1796017c1a9445b8abe252a08bc2e5122a03d421b842900fe) (q (ReplayFast.packedGroup 6 0x83e26584c5041e13d22acc431075105560448154895707240b442ab847a0aac12b416382c609e204bc09704b10e6e2558619105e12dc1e583d5073615fc2ac84ad0df115fe25688308ab31ebc1cd8559095a2b9a2acc63f095a0a0c40d439b8f5e15fc1cd83d50ab20a0c40e4559957a156437d457f879620ca1cdc41709ee08c43d7839b103110062698ac887370ac4126848702e20e6c0c08986873705c429986650cc62b4c30d857f0736100460144ab89561866225861889570884255463f8c7e19860ab8abc88930f2c224464d890a19320a6c5330299068600b81a103f6191a32ec48709711626331850f09110afe10f821b10010a6e15f829b0b120b5a32dc4d317b519661e983288caf12142de437d86fa122a328c36709f5136626c857b15810c1605a8247060918fe120809a84ef148c29582768beb11dc27d8bc1091117462e885f48c7b14f42ba45d985c21762224c38705ba10741ce413b827611222ffc4d50386132a2dec3170cc114a62ff841f0836240a166c4e105990d76294852104e9081627784f506ba132a0eec20503b9164e2de85928007049c00141938492064c1d242038696080c2cf41a780ee069a054c0a90c4118e615982b50e9d1836306828b052a21b2316c3eb1761187e47182bf118d08ee11d87148beb17d44da80cb144917d606b85f48c33213441c83d3105d18461248b528c1b1c6414686fc8c0b057c0ab81f481cb0ad4072426584ca27fa099c2a702660a82301c41708361cda28bc4190a2d11861b384608c030e1c1e6839e828715ac0fa40e58836039207ec0fd02850cc61988bd08bff1e2420b87908b8f106c20b8782809f020402743c383be171a02ccac700b10bbe17783c28bd314dc29e807e88071edc446816f101d05b6201883502da1fa22cac595091111e610b847883db09d413c813703da02f21f2c73b08190ab615683e48bcf2d5c5a545dd848a09622ebc5d7091d078618b81e08033005c00c801d13510f861c683e0808b0114153429d8a460a72002c3510009176621883ae8ba714cc20f85f285d70b6417541a7801e069a279c21309e5174606480d301aa26aa0e3c4ed038e131a0d3c1a70041166e104866a89bf15e4239444f889e137a2c0c64b017513461ac82f488fb134423e454f862e2c3a060c137018107ce22081f308190bce2a782f3092d159e05b80ec8ab7106c5df4559848210a226bc5311736142c2848676814b029431044bb87f609f223cc4790c3618b426b848a86930d2425d40fb81f60a24141885685d304a407c41cb869e0ba20b3c1cb02ce131223ec47d098d14762128bde85d70d4417540958866025228dc3f516b1138e03c846084cb09941318a2e89af0d540b581b503e1130e26a8b2680470ad401141478096051a228c43308a104fe158813e83df134c0f744bf884a2d9225ec54d06a50cf600c8b0086770cf42b9833a830f098c0c342eb89260bac302449b8a6217ca23fc531173111ae1f88bea888f0acc10f82d680fb00bc05b83eb01d5014603e80508497092c55282d514b910f60c68168886f091c04d443597e604b4135442982ae026a1f2c1b703a90f761548806878f02845e243bd882e1f82105c2050416131a1bdc06315f10dc609880ba86d714ac12d435f84f209d409b80bc8687239c15f88cc866b0a4c14a86f28243032c09042fb85260a1c3e642f78f9a0afc3e741cf954a29cc0e78a9685c704e407642df851a0d0a0d8c1b1051a196a166c04b17690abe05b8272853b14ac13a4281878e02be14680ae84fb052c092424b859a0b3c52c423b857e1c5a113c28b0f8107660ec8283050a1bc20ecc71305221f2a0ebc295050e0a4c37241d1885e18f20e2c12f089106c626188b0828f10d423540fb85ee1f0207bc98d16bd01fe03f84bf04f901fe14682e2807700ec1e480f7048e000407a807f05be0a9c151837103a101fe07a82a700fe071417d40f7807600041e4837501ea180403fc0010502051c092403b8076000421780f701f614ac12381d70756028403f4113878619a41de4105861e12d42e040fb80760414089407f80fe155414a873081ef00ec29d800101f615ec07b811283130f9445840fb807603ec089c001071e03d40c440fb807603ec1238105800203d41bd81b081f700ec03f81d7020a03ec56f836a81f7000421781d901f608dc1b580a101d103ee07d811283b300040a5836a820b075c0008579012e00042bc81d715d2000401d8579085e18f4271853b01ea04120c4c42f031206c20ebc03b07de00020e9c05f00ba0b2a08bc84302e62292082c001085e09ac1408147020903ee050836a8157052c23940978a4a1572045c479097501fe2ad803a8083087c5f3403b849600ec2e880010af603d4157807f06be09aa01dc5d10116074c000808b0ba203d405582a7036a025c01d811701f6112c020841d0aca15a407a82a7038a0a8c0eb882705f60b0c11d41d781ea0a9c0da821f03b2075c43740418082074e14688ae808315a42af80410a0e20cc2a18328822f045c2b281d310fe07644174117844e14c408b828d10f5089e2af8912822f17fc08b4105853a0452045c08b020a089a172c2dd11f90a762178575066a2f3a113c247048605d20c4cb67082504160008525062502ae21f8104812f00042178226811702ac0c4800101ea) (ReplayFast.packedGroup 6 0xb8e24285a485970d3c16d8bdc83770b742e581ba854b0564099c2a102660b2a119c2b50f3905de0bb858c819f0c0423940c7818e033c0648a16818f28640638a22819b03540668a228417082c119422b85c608aa0dbca2304ce2942068c67101a1053e48881b711ad0536332814d054a186c1cb406180be018427a402b8056053c076450b85660ad43a643f794c20b5455343ab87ee0eac2b6855c8637147418d850b0d55035e23b83708197035c51d80cb139d035e06680d713490dc6298867685470dc431d82a287370e6c41b435986b213320bec17d0bb9085610a80688577108415d44c782b21ad20f3c59303cd081610284c68d6b121426343e787ce067c0d189ca87cf26fc0d58a7884c70f9c133826314750f9e5bc8a7c803b124c00e420183fa08040ff8a98836f06dc41643c18aa60f9c05b83c08c6f00bc1ba86b489531d8c20f887e811718a431b8bd10952022a35bc18d086d1ad618784e1094a134419c46b385b612fa358c64f0c1218a42c443a3891214541d145cd870e1732340c2db0d0109161228b728d5f202c20b880e8d271a4c43883cf10e51ab6268830e8d0305ac1a744db8846136a1a7c34f0d011aae15a82b30e8d196615a82a90ec911860df871a8003000409f40b387e202ca1e9c3d308c101d600780748b9b105c2e646478abe2e8a2c4c5310b1113e600b8646834301dc0d0435b882e196214dc2a905350c6e15982b50e89047608e831b00ca03e41ad43dd856213e2000c00107b91aa615888868d4f223c20b887683e315ac0f846a5845604dc076469b8f6e0f4c3d946998d32105c20f878e8d33240420d87848d2f1a5c3ab841d0ea91a5e20f842110c91a4e1e983cd110116b615885ac8d230ad4159872e82f705ec2ee43dd85620acc1ee44bf87ea12fa347c68f116a10843b4468f883e10743b345d38d22107c34745c78b8e174c47f46038d26180c3ed43338a760cca34ac51107391a4e20f84170e71088e20f822282330a34117405180a204622b3c5670eae106c43946918fa2108439b468f883a1cd206dc0db099519ee2af87fc87af19ec1eb45c3851a170a1f5c2b50e810bbe1f582ee858702d416182728c4f018403281528a3b0acc15a874886830ac41a044c9851a220a212c28d114d0a3e453828f0e4d0d6e28e835b0239059e0b384c8823b0e3c212811c8b4b14ec1c7852c87af1f641e787da85830b04161806887a30f5c37f83d110e10f5e1e683d70e01156e15a855a8acf107c2d240b3829602ca1f1c3e3005e052c2b346078abe250a2e9c5c7083e1e3224dc24102fa096221fc2b50ba50aee15d849a878310fc1e0450d81462f12276c42d0a1913ae27584ed00d10d56313860706a90cce1c683328d1b028c5a74229844a08a4034446780be119a1a7c34f033107d60f881f50c7b020411a437d807a0df2286c4e10c79130e24284c2882303e4208450b8aca0b74285868a88c3107416e84610a17142c286816509111a2e04c8b4a8c67173c30d8633091606d423a84c68d0b138402581f488f3161c23c84fc8c9b0aa4201429f8a9e0c5c14f864c864f070c19385fe83c3082c040823282a3054414f854e82a3134c18b85bd099212043294129968a07842938427062e16f45c58410821704a4085815084f709ec0dc400584020012341c38702e91a0602584e103ed136e2bd84db0c7913ee27384fa880714c41bc416d82da100a16cc21b0442212a00ec2d900390ede1db83b5155517e627387fc803b00741a885f88cff0b3c16a8a34850f0a1c46182930f910a1e14382830fe119f633e828305261daa33ec733050e1cfa33dc3cd07a61f8a33cc12d02a5192e3ff821f0f5902f606d864b017901d60d480748aef15dc5ad46118c22083a082cb0d06fe0412047c14f011d147e146851e8ceb158447344d5831a06ca0e0c4d5090a070426346718196031c4d040d1942e03444d2400580da001201cc0390f8205bc57f43c187220f02337c683083e10743bf457391160f3443f453590520e6c41540ab8ae615ac05544918a6a124408440238046106c59e437d8566086c0b7837c867f013419f443d8382121421e466d838212140b4466b87ea2daa0dec531037918b61b384fe8c330fac30c45bb816e18b20bbc5bb02ed19a604e87a281fb294452280fd13f1186605b80ad01d118462768b0a8bcf09242a98af30c21176e0368ba88b870a5437f45bf8f16106c48245a5882e1d622adc1410ab5160636c8581052a1d822c0c28b0db115fe2bf86ef05161ef22bfc28905221c2a28fc2950e151006292851f0a562e521f2c73b05d2049208ec3e5082503f608e80fc8557100415541b983f606e20f9c42303e500ee243803a838f120c0e344e981b616020e5c3b30395061e0cd8186874b109459a4039849a00e20ecc1d703b10096216802486e709241d240fd80de03f2098c13106e5132e2918bf484230c2c1838198832b08440ca446188320b741e985e68433086427484fc88931064230434f842e0bb61b184fe856f11dc22485bf03750aae00084e11591061619485570a1e2f5a04ac38f012905d62998b9e816702840774099883a0262058c5db055500ce15b81748043251c4a684e71295001e036800b0042162c2d285c30066005c093834f01620ee432380070166061417641db857600f42108ac303b5))))) (q (q (q (ReplayFast.packedGroup 6 0x164028813f030a2f14049816b097e0b6c24786310bbe028456985610a26095c43140b3811e0852050cbed08420e02028c42b0296028402880b2823316fc1b981f702d604620fbc095030904661fa8b5900b2024c050813f0232135c212847716ee0dc431885130bbe095c16f414982f6052206dc55901b60eba04dc4e10d0a0644200809a825b18640a284670c4e18d40c881f7055e04b458a428f85261f7a13bc293079907060ab82788293150c14987e680b3126c02c4145849210a202cc059084d02de2a8804904ea125c05a85fc815b03d45a3408b851a15ba032c2c3016a09cc58180ec80b30164032817b0aaa0a042dd8145029202dc2f385530d6e01a417782c904ed0166032808b094a12d40bd80590aaa13242e1851f051e0f44345855708ee122c306864f0caa05ac314858705950166032808b094a12d40bd8059082a0b4c270804b0382052c05641c18992029c2ab864f0caa18a42c3828d0d4e07045bb8bdd082e05ac16d834f11250b4e02c817b01160676146887f083a21ba02cc06500b210bc0a5819d00b20fec0178065029603bc049817b051a1294264808b0ae6155c32785e510fe1a2c300886680b305ec25a828d094a132401780c500ca022c0cb81cd0a62029c2ab864f0caa1824314858707a60c74270804b060607045ab82db00b2198c16986a90b9a224a169c19906c60b4c27f405992ca01644aa41c190f621dc5bb868117b90676270804b015b0dd45668115081212ea032c065011605ec2aa819c80cb05ec2aa828102f612d4252808b015a070421684c909c20fec31b82db05da155c198864f0c52122423a828d00ca22b2176c28d0ae507060bd8555050205ec252808b096a029c26485570c9e18a405681c1061200bc2cc818d02d605ec18481b3042e04a41764309851a159a176c4a1014e155c32a85870c9e18a430483290b12157c2b082db051a21841768ada83832ddc2d6869909ad02b6045817b0aaa02b40cec07d050102b60bd86950b660e04146852e80fb05ec056807c814f0a34349408b8116029c1818b6a814f022c05384a5096a02540bd85550a3e0a3c3068541074a0d9c0ce83c90aae19542c381c109f615a20cec43302f609240c681790cda15a427381690bea0c9c18441698a4614841d4816905b606d40ce4309849206341af408b894a12d40bd83ef0862138432f84c90cd62dac28f828f07920e5c18485570ad2193c273808a814f129425a817b014e110c28f828f08920b6c1838249031a05e40d9866d042e15a42738be517b9112622181e50a46149c295818d03d9110e01780b2814f029c1f7c1790309029e1f7842b02f6197c17085d90c6e029a023c4d3062e11042218acd008e01a4242861087c3164c26242f189720bc41874303860619ca1e7c1c917010c9e16d84b283eb07d451e4129862e17fc193852702510a1e15a82a90ef1061614385f3030a0d3214ac2950ced0a1e0c2817b0be6155455e82868783063404d418585722af42d986ad030a0e06146886e83eb093c1b841858782061408c8419084205ec1498738830b0ae455e83c1051a07d40c282df85be0f3c44542df851a225a0c2c3c103ea1a5c1c083e105be150c0c243e187c214240c2c6b303090f8619484a5099107d6149828d0d2e0f0415c81f507c2058c34d43e185720f0434b802f0b76119c31383e107820e0614683d283eb1a5c146855503ea06c41e082b9005e16ec233862707020f861f08b8909a90e062dd813d10e6112425a838087830ae41e08421083a12445f6868d0f1512462aa83350b010f0615c83c10a2e0a3434685550362129434688a70d1a12fc124818d05b606f40a888ad0922218a1e0c2b907822af421343c18a2e0ae414683c102f614be43f857303e9145e2aa833505010dce29d838f06e50ae628b82fa807b00f415c45178aaa05ec019449588ee1894315849516ed094e0b98252889314bc28b84490a121612255c4770ce2027425541f585ba07d21e9c89710fe0f4c43745958d6221fc16e886e89831b8c3838bf90de912ae28881ba8923121425542b98572124214fc5310b29008e15a802282a315843264129853e054409441c18ca213940e0438191260f4c43d41638a760e342a980b70492058a047c381005a023a1d2c28d09810e6e1cd88408633110418c83a48b3316cc2af41f58a5e07d432785570a1216620fac5e503e90f4614683d08d2f1ab4057455f8652157c2b444c98a8615042644695851a1a5a329c653080a13121ebc29307ad17ce25786ad084f15540d840cf8606033a208c7eb08321f520c1c183121d0d86185822a867f15843e74065862e196c21385ff041e0d84032841080b301642ed40eb81de03ac09580c280c30c5c32d820f00c20d5c19f41f58d2a17ca0c8c15f032207d235ac0b515f90f360bd87e1079a1f9a356cabd0d590cd60bd83348d5b05ec17d46ab850623322e9c2930ba5160e02e85828cef0a4c375464b8f56105c3d442d985b2192a2eec53d159d0d561aa8baa88f311e4332438b82ae1772004c38b001119c616e83788c8f139c323461b882e24f22e5c8fd122a251c15b893c8b4b249448683cb1265122e2d2848a8b7f028c31045a58c3619542ab85410a860a54390459386c2083a111c2230b7d11ce3568338872f0c241818ada84671e741198023126d) (ReplayFast.packedGroup 6 0x1400a84a507f612f40bd80010cea01940158915009e01f4216863705b6014203ec67511fa0b74028404f8cea0fec0bd8415083e107447e83750c6e0b6c494838717d2012c3b08799009e1dda025c14b00960b3413e8409022901961f1807c805700bc0bd89150cea019447e801305b624a405788b117d20e1c33a802b0732029c23b829f047a239a053c8e11086045c0588a9080cb107416e80ae80a314c41bc88a50a622b4c33182550c4a184c1d1402b8cea00ac421881f009f11dc11e829e805719d40b98a910c5e183c1d08251014e251a00ac4b5000200540bd84b700530ac44584015896e01440028029009e129416d817b000202cc03280ab002a2254499891b08ee0e1c2a2802b01fe010623b81f4805714a40258147033207bc1888363126e139c1a4401581660b6c0628001008203fc23b841705b605ec0cb80010a62098433283710b0e05ac1a780150d3e0a5c34e802b11121d842f0821901ca156c1b283690876167a00ac4170a62199c307847706e2000412a810d1251002623b854506e200541278a3d07120022032c001127a00040bd80050052013c16d84a5122a105c03280ff80c2116a032c5310cc618944a3818916ed013e25b800502f6000407f84a500ca2f74317860f00a2013c2b282b10056268c44440ff800224f40028001094a245407f80510002251c5ee84030c5e1444307839d079624a207fc0010c3503f60a6850f0a22059424640cf88ee14c424483790c5e14441df40b380022532055c001122901ae298866706e22d7c311824f05aa117c28c83b11709019615888a4809f0ac443e40418002251a01ec1d5029e0b7447b82ad119d00ae44a84cf10f900a600284a5000212dc02885cb1251008647e82dd1229001625a866b007a00141f88095005e00841248179031a04d40d98225009e0194114802902020792014c3a7023a07cc0df8142804311ac0bc813e800b00f4002805101550016000803d000a063401781b302ba05ac1e38053011e129425e817b09ba0fc429d838f097e0b6c24786310be2008415e826d109a03b409e802b08b600a2015c3f1005e0e3c29d826d01da04f415e84a5097a0f1c0bd84dd06320b0433a80298232111c0144021897a2f140c6802f036605ac25f82db02f60c040ac8249094a0f1c02984dd07e209cc05a80d9024a110415080b30cea139408c802900822132002c217007a000412484a5097a0f1c029817b09ba0fc429d838f097e0b6c0028acb005609c413681af05c611d40818107004212245f28028800b000401e818d0492129425e83c702f613741f8842b04ea001422d8021023200a410b81af09fa05a432188470f3a0aec47b4005849200140e482a0800b000401e84a506320f145e2805105ea063413980d906ba12fc01784bd078e014c0bd84dd07e210ac1c980c504c219d42388005023100a63d0842111f5001622581970602033c0d7856b041601ac00280ff0052162c2c885f70b72185407e83db03162aec2498ab281ff26644e689ad01fe0c8c3bf4005859e00141ed86170c2a2bd42c880291362061c4d94005936a299452a89f1000a298a083c17b020d00f625a8095007a19ac25b8001061a05ec2d185310292116c3328587096e00bc00084bf02f2063416d811a829305e4124843c827f0634080c461020104d60bc843c823705ec0d98217037a23dc456832d0c5a252201ec66b096e000404a817b027e0c3428d8093094a014c01e811982f612fc083c2db015d00f618681030f4624f4458884d11fa05ac0a0803c82071e8c458884d04a623f2057c531015e0de44214101831a1c6c14e86b5099502be298811b06f22292055c02f094a0b8400940a78a621672050c6ff082e1c0a03dc1730236041c298807a81170ef43f6400180020cd40578001800218fc213805100010206305889680a309241e040018002028413b805080b31394319405180b200040bd8aeb05261a440a48081000205242ab864f0c520a4c02880a101162bac0bd856306ea2af40b58101091e0b6c56d828f087e1cf2045c14915d605ec1eb8059052605ec348860301030ca426b856102d62b543e740018002109a009c37507f610b4239830f0ad602ac268802500260cea030c4d3062e2b6c1b7820f0a4e153c5a281350641000614684a5005e02840288001096a15cc02c837507f610b414684c90116193c3148061115a2f4416d8473015612a42cc406186ea0fec21684d308e60b6c2448475062e01841f084ba8003028414684a509920164253808100020b441ad889681030284252828d014e022c3278051094e040c16d808106ee2b6a040c051014200bc2528059051a029c045864f0c5204640b58081031e134c43f810305b60c5c56d816706de1484107416789a60c5c56d836f0b6e13d4182816682332ddc1a086a709ad020626980a70116193c1468059036612d443f810305b607bc04081e115960d72081c62917ba1a9c5ab40a18cd6014204cc4eb1701014602c805101322bac0bd85d304ee06140b584870636135a04cc05100b20284176808b0c9e0a3443f8595013215c2050c19d00a304642868119090e0164028818507e209240ac815d030200bc0b5813f0a762f14049838f097e07dc16d82a70542123c078826d0c5e00ac07685b5058204f418c80a10b62040c3cf41f78232)) (q (ReplayFast.packedGroup 6 0x12413a8159017a037456784230036014c173866f011e00f40ad8325058204c4178401b8092037405a810f02ba154413a801b016e0b1c026802506ea15ac29f401b82b2056c19284070036049201ec5310cca173c56985b1007a211a00ac49f0a7a154412084810a5a108c57582310c4219840ac80490b7a043c05a8053011e005427581c703261334202856b05fa11ba014c01300820084004853d000a011c05184870972136424382e708460dfc1fd857b00522a84234402987f60412010c0130936004c020863f0042127c004801300822bac0008005007216fc294816b0a1601145aa809302b2213440180290a1e116c3d1837d0cae23f2022c50b0a5219d41b88477128d01060048005000200be40182910e5900860098241001214f40028001005e18fc02080a5157a01140be816b02ae05742a98279017209d416c857d0cba0bcc272821317ce0b241558020808b1ffc148872a808300bc00982410012001432e8333015100be0098009000a121c0178aeb00a2154425c402f8026126c0048013048214f400280010a62142c16c803902d600bc2a88041008e024c051866102b2120c2948275009216c409b804f054e0114078805908b608ca02cc50b08fe190c26684e509fa2532027c5b10cea0b1c569894b01320082023c621002501062a88013048200ea01ccabd002500be00280090cb900a629883710cc6145423b8613121a16941cf4013801200140d840098a9a0c4c0178009000a004a004c009082e00a401c8009082e00143f04029800a0024023802900820024144866b045d00a620d8419005201061c78450805319ac39a40098052126c004402d87961f82015c2410381002600280090027023444b40098a9a00ac1ff855d0ada15ac25184b10052002402080130512229a009c04107260014027802d025a05140c8809b086e21bc5bd801310c500b6457822111160e1c1e58545056e21bc02c802d16f616cc108812909de22b427380e70352275a02cc56105a204a4431402d88ee001429884030cc60dc428c8b5f05b612540b5819b035208e41b184e7032226fc19c88ad04ea09e453c802d062a166a027c289008300143fc8393000a1f0415880410fce04b40a28191013610dc3eb87cf002715840094041870e151415b80410fae158433d81290f9d002625180090512229c014802b00120a242588005007222bc110804f012a16ca027c54d09620ffc457855d0946058c2b6856b0a620184431804f05a201644564061915e11dc298856102a20dc45af82db02d60d8c1b3819110de036c2394009800a1f0401580050012058c3f04009894600143fc800500561f9c01482b10a9a0ffc2ae856b0962001429886890d0e200400487cf009e1ff433d805989ce11e2004c2b10a8a11dc2b0800902a1013e2a683ff0aba15ac25184b103860c94242820480730a2443f402f893600a2015c0290936011a014c02b005e00a457585bf044500a601780050052022c1448080805300ac25883ff005e013c0028029090e0604118816300b2086c1448a6f0072225a02cc059043e29bc01c87ec80b3102c208403988ae113422a8a4f14e229b409783208053121c0b6802908360254278402f8a9a00ac1ff855d0ad6128c2588537000a0164030802f04822bac55e86610c4205ac13c8acf17c6057431c8005005e090413a82bd046211fc2f6803904360b5c032847706e226240d1895080cb24d40a0879a807311fc2d882bd0fda1ff4400865300c900be1188487030200e4283802f057e261a017c47f0c8616c4298866506e211dc0358289115a00bc451406b8fea00bc3fb406180b2153401583ff0962001411884a30a6e013c1208aeb0c7e2af4330862102d609e40498acf17c60e1431c85b10f5e0f9c1cd853508ee033c0dd82db104e0184424404f800a013a02cc54d00560ffc2ae856d0962001411884a3090e16fc0c080590072141c03582890436261c1b88477114d01ae0358987043e2002035c37100f611dc3dc4059800a16fc027c445103100be02c832a8053121c0b68417005e05bc014402f8c9605c4357402b8056013c2a684b1005e014455e806987221772032c21f056617b432182d7157e11642298aac80a3090455e803b82ae0d7a017c4a3000a00bc2bf848704620604298805100760a441448221056602842ea84c080a315fc243823103020f74032828b0f661ee402887a480cb1b9c37086ed00a3105c10f8477130e0dc2027c54d008e090455e815702ba07b2023c0470522012e144870e808f001411386f280770a4414486f4805f00bc14882890e0500be374828b0f6d00ae0b58005157a00e2014c1730f65005624084eb00d20d6424b4005896e0012009c531083a19c2004c06b06ce0022002c17b050200040bd8005002a12f40144005807605ec0028015005600bc2528065096a004c25e83fb048e0004023804b085a18dc16d81bd0252252a025c9470a6222c447e86710956116c05687a2808f0fec01784bd083e011c1ba841500961e8a023c415048e12f4337814b01ea1b7c0768115054e09bc0ef8b068077001400a84bd0155004e25e8001008e24541fd804f00260dd416d88b1128e00ec33480ce809f24544a382e5019e024c45880ef013a052c3d14047897a245420f841d11fa1e8c1ba83fb007700ec023827c8057) (ReplayFast.packedGroup 6 0x8200dc28300360a4c011401b8036000425888ca8037000425688c500760004035801d0e2a128c4638049117614cc0378035117200fc2f5881d0c86191400d849500b2078a01dc00109ee128c01a88b909ca00ec242865a806b0004020800100d612b418e8049094600d4039807501262b8c45d88c7118a014c4594075800222ec46388c505ba033a039c06b000201ba01ac001082a0164347814b006901be15482b511662b943b6406b8512000442b40498092028c5b8406580ca01ac350817b05061a22035c27f00cb0004351406189462a82029c2dd02a101461c6811280970d9c3e94041803a1c52009c01302f61bca01fcbf9178214e201ec3ad0ada2eea019c001006500de00080fa806b15e402a802987fa12f426f836108d900962fc8800802f0fcc1fa801680470004466401f80020a443e1401d80020a2c148885702f61f3200bc0510501004e14084b700961b8a007c0650046003c00b82f714fa00944e7801d162600d40658aa50026007a00ec065002e0bdc0118025139e003c52e80d3003e027c02086e504960074131402580ca005c17b8023001e17042748a5d04c600f4372809f003f008c0078065002e0bdc53e801f139e1704274802514ba098c51d873302821f1c01b80f90052136c1bd4037949a2e842d483c3152d007e011800f00ca005c17b8a7d003e2a9401a824a803f019400b82f70126008c0078217003e04f45898b0504c628ec52686590e661b9457d82d701462b5c2f687c30b2216bc20f85db0211007e00f8023001e019400b82f714fa093452e8037007e014c2aa81d70cfa03b42388ba0807f283c014823101f207345d0803e80a7005c03282f7004609340078a7d14ba00dc50785db0b22178c0298263052d014e17b8023141e11c45d0806b007e15dc0e6837b018500de0f4834514e607340f38074806b01dc0fd8b13160a28ec0908a4c804b008c0294013813e044402080250462004c0e8857903d6025a012c50301e5007605d80bf0aee00a200bc023001e01840328023001e005c2e084e9010e00c404f802514fa297451d819b023e29cc0ac81e905fe0c1c2808a97141e2acc5588abb040200dc037801c804b021c149800f06860b3c2518a550c3e0bfc2808a630926299200bc29100ca008c00785e900f60b3c11d807d1626027c167807d05d2005c01a89bf0352009453340358336068c4dc80258b561414233802508c9005e167807d0112005c0cd81a3137226bc0f4850100e6267a00bc2cf00fa02241418291151a26fc5248a2d00f2005c01a812315f6169c2808203152501ce091803505060a440ff81a313ae26ac4ea834b012201cc19e407d94aa068c4da407b94fa068c4e7406b804619f41a18ba080cb008c02b815915a901861f380538b82092a011c065058a03ec00781d315aa0084011824316e62b740b582fb0d56128c25883e7058a019c0298641090a130c1e78283103a232c45d876d11720874299899103b5014e03384f300c20a0c01dc8cb118e139c464402381f60b145aa806504862dcc56e809315aa05ac17d874107d61f844018533083e01ac4008023009e06d425187f900a607243fe4023883e14cc1628063041a084c13580f1007619ec34180230fce01543f6403b8a6611f42428b810fe600ec3eb406b85f612c4401406984ce09ea032c1d3058a03ec56a802116aa090c0078031005618ec2e883e70de500860ee802080c32a4c0cd8a7500c208240d640619526067c557400f80ca003c2518194801f0194034806102be055c07d824d00ae0bdc53981cf00f61e9c14286e1001e01ac4e7407b83e2025a007c00f154a073c0bb81a680d7058412e80df049501860308065871601fa030c06900c20192034cbf7040e152424e863d0aba08c42b5860480cb01942518157032a058412585c104ba03ea032c9cb034a055c4dc4061835606a4030815714dd01862518bf680bb1f840c188ba80b301740bd805904fe020202ec0590506022a02cc0011176105c460405388f6191a028c17b0081013e12181328043090c010404d8766072c2fd861507b10126051836b0755011e4e883b51351011654383b5145500f601e80c5008300040ec403d818a00c40648001018a01740438041007a19fa020c0c50002032406a80bb147500f61f480be80770b7407e403980020ae2017c3b714720ecc51b402980c600a2015c10b086900a602e8234804b07ac11840218266082402b401382aa018c009401b8af213b200ac5310a661f72009c089046900161ab84f4800300140008abd0aa601a2000c013093200140bd8001002a128c009c01b000a004c5758334803700140bd801315d62af4120803b0a9a00ba009c013000a05fc0104013800a05ec009801a80432af4002401b800200563f982931289004e25880050936004c25e80010b7e171c2a6824102f614741ff855d0ad6188455e8661012600ac0ac82750bba02f40ae8385002a131c1098204802b08c430380151262248c1e5890a802b05d41f387dc802705ec0008013052a1fc41488722802715340284005800a06c4257801300020d32009c4af000a00044a24009931e03da002c4ad096e0004324889e8003004c020863f0026126c01480410042004c0048005000200e424f8487002a116c0b58aeb0a161544120853d05b208c428686210cc2))) (q (q (ReplayFast.packedGroup 5 0xb1456a854b0722016a008c00102f6019401984ad006612c415e8ad500ae05ac0da81c90946006c0bd800b0fe60d543fe4003810e000c15e801102f600040328003806601041a9852500aa15e400184230052037c12d4003806601042568003003200cc1a9854900aa134429183fd009200040438579084600a4075807302b2015c582840f08c60c3c19782e6803300cc001804106a614945b9852307fa021c02a8579084600a4209840d08c60f94008c15900ad001e0058ba6800700cc02084b10002021c1a985490a4a2dcc29083fd009201542bc844b058a074c033864115c6108c039802902b2037c21a800308d210242668033095a05ec00d867b0016001c16d8061061d001e0ab816b00222a1417c8337000d00460bd83eb0fe601743a0841f15a5001e5448a8f14020d1c003400b82f600943fc40079516270c18f800b0459000e0198001058a01041a98525010e12b457185790846056409981f916e601540bd802901be0ff4029829900ce12c42a48641003a055c062816b08960d8c17e830106ea020c23180190036003c03f8011004e010c0018a81137628a454289fb009a0d4403681270069000e00d8003007228c454d80071389000e4cd89e100ee000a021c02f0bae1f9201cc01b037209ec2e480750b1e176a013c01b155228fc54e8a8300d22842008c03302f6112c02080c507fa000404383530a92055c00e806709621904162829900aa014c2568ae30af2108c0ac802901be149417e8b7306ea020c231801b00fe003c01c801113a6270417589d88023006c0bd824d0022009c2c685910b2e178c30a807d00f201ec4f2802f00e2087c02182dd0fe500e600d8039008e0044013858b0b22171430a807b005e0ed402289e3037228ca023c01b008e26a44de82670f890106019800100aa05ec02080c1058a074c5aa803107f20144015c24300550106000803300aa05ec0208089017e0212044c0bf011102160688085018d02261fc817b001e032c2e080cc810f00cc2bc83f9012d02060bd87ae80a72d540bd84e904860a8c589823700a501d64d38267137501ae25b803280a31744020403d806601ac1ef80010a96012402882f9007900ce00d807502f600ca007c17b001d00760bd801c802709fc009407d803601f203fc17b1001013630e83b9076628b201cc039009901f601c829680f700e41ec407980720f6a03ac0391005016e02d8ace80e7016c2ba406f80361684379406b896e00da00bc01716d5019600d82f68027006c142801280b714dc29e803280a71a945f9404180361bca01fc065034100ee03284f8806b019402d402380ce04ea00ec2c503a6) (ReplayFast.packedGroup 4 0x3401683ff000a001c09c812b089e1fb2003c0c3001900161858033005a0ffc0068007045608dc002809704b215b4295840e800f00cc01683ff001a03640754005806600b4024801b02f612b400a8363000612c41ff807f00720164006823717e60cfc06180ef00c6160c04f8005000e134c270800b0d222e9a003c0330092006c0bd80150006016419f817d0d22131c0034039894600ca016c0bf001900a618580ec801b0e2c019817b0036009c3798011005200b4006813d02f6006c01386f30006010a016c3ff14750036019817b0022009c00d86f30092000c02c8029144e00e40168b55142e288c00d86f30f9a1f3c3f387e104d20f2c1c38a3b01c62694006803b08ba0eea01dc2a9087610e401f82d7053617bc0fe862309c600ea016c033007200a40088a2302f6006c01386f300920384007802d0fcd00e60bd801b00061fb2014c02902f6006c01386f3000604f4020803900870f24074809f00861fb201cc0390065010e0bd81410e81010600d87cc805305ec00d87cd006600a401cc17b0036009c37983ff04c500a6019802902f6006c01386f3009200440018035036e00cc0bd80030036009c3798049006a189c0e28265076a1f9a01ac7c50f8e0f2c3e1402982f6006c01382450de5009e00d817b004b0a143e640198066)) (q (ReplayFast.packedGroup 3 0x128c258817b15aa000c00d80110042001c5f9805706da0724277800b07ed001e00c80058066006c001817b000a074c03382c516aa002402984b1001e001c1c18017006a004c572867900510026019801b02f60ffc01286f2800f00141628b5503a6006c0bd8053000e1bcc01580310ba1001e019801b02f60014258880100060b145aa800f00a62b5400e816b0046019c0e9804909462b94320800d02a603b417f8007095a1f943ee83cb0fd1001e0bd801b00b2005400384c3090a0f3c3488081043e00bc004804b0fc500560bd83eb0b61003600282c515aa090c03182a4800f006c3fe40058066006c008800302f6) (q (ReplayFast.packedGroup 2 0x542004c033000a006c25184ad000e000c01e805904be05ac004400b8066006c0bd8005004e1bcc1f68007000600f402c800f04be05ac25684a3001305ec19f87cf0fe61fe415480d6800f00cc002803d0036000c0bd8b5507d2003c0038ae50de601bc1ea8285003d001e56a800700be056402740078066) (ReplayFast.packedGroup 1 0xd600dc00080330016006c0bd8005004e1bcc003833f000600f402c84ad0946002404f87cd0f9e1f843f987f9050e151c11f8a3d072a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17487 : (runProg 6 (evenMask 217) (s17487,get4 s17487 0) p17487).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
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
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h63 h64 h81 h94 h96 h100 h109 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u69 := (R u81 (R u65 Z29 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s17487 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5191 u63 63) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z1148 7),Z6970,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u109 Z2326 109),Z3677⟩,⟨⟨(R u71 Z363 71),Z5383,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 Z1398 28),Z7605,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u121 Z2544 121),Z4123⟩,⟨⟨Z663,Z5769,Z663,Z663⟩,(R u116 (R u100 Z1856 100) 116),(R u116 Z2911 116),Z4790⟩,⟨⟨(R Z916 u66 66),Z6330,(R Z916 u66 66),(R Z916 u66 66)⟩,(R u100 Z2074 100),Z3318,(R (R Z5011 u63 63) u127 127)⟩⟩,⟨⟨⟨Z162,Z5258,Z162,Z162⟩,⟨(R u32 Z1200 32),Z7167,(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R u62 Z2368 62),Z3760⟩,⟨⟨Z479,Z5408,Z479,Z479⟩,⟨(R (R Z1495 u94 94) u125 125),Z7674,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u116 Z2699 116),(R (R Z4311 u63 63) u127 127)⟩,⟨⟨(R u7 Z716 7),Z5803,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1937,(R u121 Z2955 121),Z4871⟩,⟨⟨Z976,Z6739,Z976,Z976⟩,Z2160,Z3386,Z5054⟩⟩,⟨⟨⟨Z269,Z5304,Z269,Z269⟩,⟨(R u121 Z1265 121),Z7308,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u109 Z2429 109),Z3823⟩,⟨⟨(R Z544 u67 67),(R (R Z5493 u63 63) u127 127),(R Z544 u67 67),(R Z544 u67 67)⟩,Z1590,(R Z2744 u54 54),Z4659⟩,⟨⟨(R u32 Z774 32),Z5858,(R u32 Z774 32),(R u32 Z774 32)⟩,Z1975,(R u57 Z3020 57),(R (R Z4920 u63 63) u127 127)⟩,⟨⟨(R u81 Z1056 81),Z6815,(R u81 Z1056 81),(R u81 Z1056 81)⟩,Z2238,Z3501,(R (R Z5087 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5337,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1341,Z7460,Z1341,Z1341⟩,(R Z2480 u64 64),Z3875⟩,⟨⟨Z585,Z5579,Z585,Z585⟩,(R u100 Z1749 100),(R u126 Z2818 126),Z4751⟩,⟨⟨(R u81 (R u65 Z851 65) 81),Z6079,(R u81 (R u65 Z851 65) 81),(R u81 (R u65 Z851 65) 81)⟩,(R u71 Z2023 71),(R u62 (R u57 Z3131 57) 62),Z4950⟩,⟨⟨Z1106,Z6909,Z1106,Z1106⟩,Z2272,Z3583,(R (R Z5156 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z5197,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u71 Z1163 71),Z6979,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u109 Z2336 109),Z3708⟩,⟨⟨(R u71 Z368 71),Z5388,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z7617,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,(R (R Z2581 u52 52) u54 54),(R (R Z4187 u63 63) u127 127)⟩,⟨⟨Z678,Z5777,Z678,Z678⟩,(R u116 (R u100 Z1861 100) 116),(R u57 Z2938 57),Z4795⟩,⟨⟨(R Z940 u17 17),Z6407,(R Z940 u17 17),(R Z940 u17 17)⟩,(R u57 Z2097 57),Z3341,Z5019⟩⟩,⟨⟨⟨(R Z166 u36 36),Z5270,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1220,Z7219,Z1220,Z1220⟩,(R u126 (R u109 Z2384 109) 126),Z3776⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z5412,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z7709,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,(R u116 (R u100 Z2704 100) 116),Z4407⟩,⟨⟨(R u71 Z733 71),(R (R Z5816 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1948 u54 54),(R u121 Z2962 121),Z4899⟩,⟨⟨(R u28 Z984 28),Z6757,(R u28 Z984 28),(R u28 Z984 28)⟩,Z2183,Z3427,Z5063⟩⟩,⟨⟨⟨Z289,(R (R Z5309 u63 63) u127 127),Z289,Z289⟩,⟨(R u121 (R u81 Z1276 81) 121),Z7328,(R u121 (R u81 Z1276 81) 121),(R u121 (R u81 Z1276 81) 121)⟩,(R Z2452 u127 127),Z3830⟩,⟨⟨(R u28 Z552 28),(R (R Z5505 u63 63) u127 127),(R u28 Z552 28),(R u28 Z552 28)⟩,(R (R Z1603 u96 96) u127 127),(R Z2769 u125 125),Z4687⟩,⟨⟨Z795,Z5869,Z795,Z795⟩,(R u7 Z1986 7),(R u121 Z3046 121),Z4931⟩,⟨⟨(R u81 Z1067 81),Z6833,(R u81 Z1067 81),(R u81 Z1067 81)⟩,Z2242,Z3521,Z5096⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5366,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u28 Z1350 28),Z7506,(R u28 Z1350 28),(R u28 Z1350 28)⟩,Z2501,Z3879⟩,⟨⟨(R Z595 u92 92),Z5711,(R Z595 u92 92),(R Z595 u92 92)⟩,(R Z1787 u36 36),Z2832,Z4761⟩,⟨⟨(R u81 Z859 81),Z6110,(R u81 Z859 81),(R u81 Z859 81)⟩,Z2050,(R u126 Z3200 126),Z4956⟩,⟨⟨Z1114,Z6920,Z1114,Z1114⟩,(R u100 Z2276 100),Z3613,Z5172⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5202,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1172 71),Z7013,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R u109 Z2345 109) u125 125),Z3715⟩,⟨⟨(R u1 Z398 1),Z5399,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 (R u28 Z1411 28) 32),Z7627,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,Z2611,Z4227⟩,⟨⟨Z691,Z5784,Z691,Z691⟩,Z1871,(R u57 Z2943 57),Z4804⟩,⟨⟨(R u81 Z954 81),Z6519,(R u81 Z954 81),(R u81 Z954 81)⟩,(R u121 (R u109 Z2121 109) 121),Z3355,Z5040⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5279,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R Z1230 u96 96),Z7230,(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R u126 Z2391 126),Z3783⟩,⟨⟨Z515,(R (R Z5417 u63 63) u127 127),Z515,Z515⟩,⟨(R u62 (R u32 Z1513 32) 62),Z7772,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,(R u116 (R u100 Z2709 100) 116),Z4539⟩,⟨⟨(R u71 Z742 71),(R (R Z5842 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1957,(R u62 (R u57 Z2970 57) 62),Z4905⟩,⟨⟨(R u116 Z1012 116),Z6779,(R u116 Z1012 116),(R u116 Z1012 116)⟩,Z2190,Z3454,Z5073⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5321,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u28 Z1291 28),Z7414,(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2461,Z3860⟩,⟨⟨(R u28 Z560 28),Z5544,(R u28 Z560 28),(R u28 Z560 28)⟩,(R u32 Z1614 32),(R u126 Z2803 126),Z4715⟩,⟨⟨(R Z805 u96 96),Z5987,(R Z805 u96 96),(R Z805 u96 96)⟩,(R u7 Z1996 7),(R u121 Z3059 121),Z4937⟩,⟨⟨Z1079,Z6865,Z1079,Z1079⟩,Z2252,Z3533,Z5138⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5373,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1386,Z7519,Z1386,Z1386⟩,Z2505,Z4027⟩,⟨⟨Z599,Z5736,Z599,Z599⟩,(R u100 Z1797 100),(R Z2873 u127 127),Z4766⟩,⟨⟨Z879,Z6158,Z879,Z879⟩,Z2058,(R u126 Z3205 126),Z4972⟩,⟨⟨(R Z1124 u94 94),Z6942,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2281,Z3619,Z5181⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5207 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u32 Z1191 32),Z7073,(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R u62 Z2362 62),Z3754⟩,⟨⟨Z453,Z5403,Z453,Z453⟩,⟨Z1447,Z7659,Z1447,Z1447⟩,(R u116 (R u100 Z2695 100) 116),Z4247⟩,⟨⟨(R Z704 u94 94),Z5798,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u109 Z1911 109),(R u57 Z2948 57),Z4857⟩,⟨⟨Z971,Z6722,Z971,Z971⟩,Z2149,Z3375,Z5049⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5297 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1235,Z7245,Z1235,Z1235⟩,Z2406,Z3805⟩,⟨⟨Z538,(R (R Z5463 u63 63) u127 127),Z538,Z538⟩,⟨(R u62 Z1519 62),Z7791,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R u116 Z2714 116),Z4579⟩,⟨⟨(R u71 Z749 71),(R (R Z5849 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1971,(R u126 (R u121 Z2996 121) 126),Z4914⟩,⟨⟨(R Z1044 u17 17),Z6802,(R Z1044 u17 17),(R Z1044 u17 17)⟩,Z2207,Z3472,Z5083⟩⟩,⟨⟨⟨(R u7 Z310 7),Z5330,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1336 u92 92) u94 94),Z7440,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,Z2472,Z3866⟩,⟨⟨Z573,(R (R Z5550 u63 63) u127 127),Z573,Z573⟩,(R u1 Z1663 1),(R u126 Z2812 126),Z4735⟩,⟨⟨(R u81 (R u65 Z843 65) 81),Z6039,(R u81 (R u65 Z843 65) 81),(R u81 (R u65 Z843 65) 81)⟩,(R u71 Z2016 71),(R u116 Z3102 116),Z4945⟩,⟨⟨(R Z1101 u54 54),Z6882,(R Z1101 u54 54),(R Z1101 u54 54)⟩,(R Z2267 u36 36),Z3566,Z5148⟩⟩,⟨⟨⟨(R u7 Z341 7),Z5378,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1391 u92 92),Z7584,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u57 Z2512 57),Z4099⟩,⟨⟨(R (R Z646 u69 69) u73 73),(R (R Z5749 u63 63) u127 127),(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,(R u116 (R u100 Z1847 100) 116),Z2888,Z4778⟩,⟨⟨(R u81 Z891 81),Z6247,(R u81 Z891 81),(R u81 Z891 81)⟩,(R u100 Z2069 100),(R u126 Z3302 126),(R (R Z4978 u63 63) u127 127)⟩,⟨⟨Z1129,Z6962,Z1129,Z1129⟩,(R u100 Z2285 100),Z3645,(R (R Z5186 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5192 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1149 7),Z6975,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u109 Z2330 109),Z3679⟩,⟨⟨(R u71 Z364 71),Z5385,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z7609,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,(R u121 (R u81 Z2548 81) 121),Z4167⟩,⟨⟨Z675,Z5772,Z675,Z675⟩,(R u116 (R u100 Z1858 100) 116),(R u116 Z2917 116),Z4792⟩,⟨⟨Z926,Z6334,Z926,Z926⟩,Z2080,Z3326,Z5015⟩⟩,⟨⟨⟨(R Z163 u36 36),Z5261,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1205,Z7193,Z1205,Z1205⟩,(R u126 (R u109 Z2377 109) 126),Z3762⟩,⟨⟨Z482,Z5409,Z482,Z482⟩,⟨(R (R Z1496 u94 94) u125 125),Z7675,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u116 (R u100 Z2700 100) 116),(R (R Z4367 u63 63) u127 127)⟩,⟨⟨(R u7 Z719 7),(R (R Z5806 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1939,(R u121 Z2956 121),Z4892⟩,⟨⟨(R u28 Z978 28),Z6749,(R u28 Z978 28),(R u28 Z978 28)⟩,Z2161,Z3388,(R (R Z5056 u63 63) u127 127)⟩⟩,⟨⟨⟨Z270,Z5305,Z270,Z270⟩,⟨(R u121 Z1268 121),Z7314,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u109 Z2431 109),Z3827⟩,⟨⟨(R (R Z545 u67 67) u73 73),Z5497,(R (R Z545 u67 67) u73 73),(R (R Z545 u67 67) u73 73)⟩,Z1591,Z2755,Z4667⟩,⟨⟨Z780,(R (R Z5859 u63 63) u127 127),Z780,Z780⟩,Z1976,(R u57 Z3021 57),Z4921⟩,⟨⟨Z1058,Z6817,Z1058,Z1058⟩,Z2239,Z3503,Z5092⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5339 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u28 Z1346 28),Z7470,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2489,Z3876⟩,⟨⟨Z590,(R (R Z5580 u63 63) u127 127),Z590,Z590⟩,(R u100 Z1750 100),Z2821,Z4752⟩,⟨⟨(R u81 (R u65 Z853 65) 81),Z6082,(R u81 (R u65 Z853 65) 81),(R u81 (R u65 Z853 65) 81)⟩,Z2030,(R u62 Z3182 62),(R (R Z4951 u63 63) u127 127)⟩,⟨⟨Z1108,Z6910,Z1108,Z1108⟩,(R u100 Z2273 100),Z3585,Z5158⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5198,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1165 71),Z6981,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u109 Z2339 109),Z3710⟩,⟨⟨(R u71 Z369 71),(R (R Z5389 u63 63) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u32 (R u28 Z1406 28) 32),Z7622,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,(R (R Z2582 u52 52) u54 54),Z4199⟩,⟨⟨Z679,(R (R Z5778 u63 63) u127 127),Z679,Z679⟩,(R u116 (R u100 Z1863 100) 116),(R u57 Z2939 57),Z4796⟩,⟨⟨(R Z941 u17 17),Z6430,(R Z941 u17 17),(R Z941 u17 17)⟩,(R u57 Z2099 57),Z3351,(R (R Z5020 u63 63) u127 127)⟩⟩,⟨⟨⟨Z184,Z5274,Z184,Z184⟩,⟨Z1221,Z7220,Z1221,Z1221⟩,(R u126 Z2386 126),Z3778⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z5413,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,⟨(R u62 Z1507 62),Z7715,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R u116 Z2705 116),Z4411⟩,⟨⟨(R u71 Z736 71),Z5838,(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1949 u54 54),(R u121 Z2963 121),Z4901⟩,⟨⟨(R u28 Z987 28),Z6760,(R u28 Z987 28),(R u28 Z987 28)⟩,Z2185,Z3428,Z5066⟩⟩,⟨⟨⟨Z293,Z5310,Z293,Z293⟩,⟨(R u121 (R u81 Z1279 81) 121),Z7337,(R u121 (R u81 Z1279 81) 121),(R u121 (R u81 Z1279 81) 121)⟩,Z2454,Z3833⟩,⟨⟨(R u28 Z554 28),(R (R Z5507 u63 63) u127 127),(R u28 Z554 28),(R u28 Z554 28)⟩,(R (R Z1604 u96 96) u127 127),(R Z2770 u125 125),(R (R Z4691 u63 63) u127 127)⟩,⟨⟨Z797,(R (R Z5871 u63 63) u127 127),Z797,Z797⟩,(R u7 Z1987 7),(R u121 Z3047 121),Z4933⟩,⟨⟨(R Z1073 u69 69),Z6835,(R Z1073 u69 69),(R Z1073 u69 69)⟩,Z2243,Z3527,Z5100⟩⟩,⟨⟨⟨Z334,Z5369,Z334,Z334⟩,⟨Z1358,Z7516,Z1358,Z1358⟩,Z2502,Z3881⟩,⟨⟨(R Z596 u92 92),Z5713,(R Z596 u92 92),(R Z596 u92 92)⟩,(R Z1788 u36 36),Z2863,Z4762⟩,⟨⟨Z864,Z6111,Z864,Z864⟩,(R Z2052 u36 36),(R u126 Z3201 126),Z4964⟩,⟨⟨Z1115,Z6925,Z1115,Z1115⟩,(R u100 Z2277 100),Z3614,Z5175⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5203,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1175 71),Z7023,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R u109 Z2346 109) u125 125),Z3716⟩,⟨⟨Z440,Z5400,Z440,Z440⟩,⟨(R u32 (R u28 Z1412 28) 32),Z7629,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,Z2632,Z4231⟩,⟨⟨(R Z701 u94 94),(R (R Z5785 u63 63) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,(R u109 Z1899 109),(R u57 Z2944 57),Z4811⟩,⟨⟨(R u81 Z958 81),Z6582,(R u81 Z958 81),(R u81 Z958 81)⟩,Z2136,Z3357,(R (R Z5041 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5284 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1232 u96 96),Z7231,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R u126 Z2393 126),Z3787⟩,⟨⟨Z518,(R (R Z5430 u63 63) u127 127),Z518,Z518⟩,⟨(R u62 (R u32 Z1515 32) 62),Z7778,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,(R u116 Z2710 116),Z4543⟩,⟨⟨(R u71 Z745 71),Z5845,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1960,(R u62 (R u57 Z2971 57) 62),Z4906⟩,⟨⟨(R Z1017 u92 92),Z6780,(R Z1017 u92 92),(R Z1017 u92 92)⟩,Z2194,Z3455,Z5078⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5323,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u28 Z1299 28),Z7417,(R u28 Z1299 28),(R u28 Z1299 28)⟩,Z2463,Z3861⟩,⟨⟨(R u28 Z563 28),Z5545,(R u28 Z563 28),(R u28 Z563 28)⟩,(R u32 (R u28 Z1617 28) 32),(R u126 Z2806 126),(R (R Z4719 u63 63) u127 127)⟩,⟨⟨(R Z808 u96 96),Z6002,(R Z808 u96 96),(R Z808 u96 96)⟩,(R u71 Z2007 71),(R u121 Z3060 121),Z4938⟩,⟨⟨Z1082,Z6866,Z1082,Z1082⟩,Z2254,Z3534,Z5139⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5375,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1388 u92 92),Z7535,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2506,Z4035⟩,⟨⟨(R u109 Z629 109),Z5741,(R u109 Z629 109),(R u109 Z629 109)⟩,(R u100 Z1799 100),(R Z2875 u127 127),(R (R Z4767 u63 63) u127 127)⟩,⟨⟨Z882,Z6159,Z882,Z882⟩,(R u100 Z2061 100),(R u126 Z3207 126),Z4973⟩,⟨⟨(R Z1126 u94 94),Z6947,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u100 Z2282 100),Z3620,(R (R Z5182 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5216,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u32 Z1193 32),Z7078,(R u32 Z1193 32),(R u32 Z1193 32)⟩,(R u62 Z2364 62),Z3756⟩,⟨⟨Z456,Z5404,Z456,Z456⟩,⟨Z1469,Z7660,Z1469,Z1469⟩,(R u116 Z2696 116),(R (R Z4251 u63 63) u127 127)⟩,⟨⟨Z705,Z5800,Z705,Z705⟩,(R (R Z1920 u69 69) u97 97),(R u121 Z2949 121),Z4862⟩,⟨⟨(R u28 Z972 28),Z6723,(R u28 Z972 28),(R u28 Z972 28)⟩,Z2151,Z3380,(R (R Z5050 u63 63) u127 127)⟩⟩,⟨⟨⟨Z247,Z5298,Z247,Z247⟩,⟨(R u57 Z1239 57),Z7261,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2408,Z3806⟩,⟨⟨(R (R Z540 u67 67) u73 73),(R (R Z5472 u63 63) u127 127),(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,⟨(R u62 Z1520 62),Z7793,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R Z2740 u54 54),Z4583⟩,⟨⟨(R u71 Z751 71),(R (R Z5851 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1972,(R u126 (R u121 Z2997 121) 126),Z4915⟩,⟨⟨(R u81 Z1050 81),Z6810,(R u81 Z1050 81),(R u81 Z1050 81)⟩,Z2212,Z3489,Z5084⟩⟩,⟨⟨⟨(R u7 Z317 7),Z5333,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1337 u92 92) u94 94),Z7456,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,(R Z2475 u64 64),Z3868⟩,⟨⟨Z574,Z5557,Z574,Z574⟩,Z1712,(R u126 Z2813 126),Z4745⟩,⟨⟨(R u81 (R u65 Z845 65) 81),Z6042,(R u81 (R u65 Z845 65) 81),(R u81 (R u65 Z845 65) 81)⟩,(R u71 Z2018 71),Z3103,Z4946⟩,⟨⟨(R Z1102 u54 54),Z6886,(R Z1102 u54 54),(R Z1102 u54 54)⟩,(R Z2268 u36 36),Z3568,Z5150⟩⟩,⟨⟨⟨(R u7 Z343 7),Z5379,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1392 u92 92),Z7599,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u57 Z2518 57),Z4107⟩,⟨⟨Z652,Z5750,Z652,Z652⟩,(R u100 Z1849 100),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z4783 u63 63) u127 127)⟩,⟨⟨(R u81 Z892 81),Z6271,(R u81 Z892 81),(R u81 Z892 81)⟩,Z2070,(R u126 Z3304 126),Z5002⟩,⟨⟨(R u7 Z1135 7),Z6963,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u100 Z2286 100),Z3647,Z5188⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5193,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1158 71),Z6976,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u109 Z2332 109),Z3691⟩,⟨⟨(R u71 Z365 71),Z5386,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z7611,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,(R u121 (R u81 Z2551 81) 121),Z4179⟩,⟨⟨Z676,(R (R Z5773 u63 63) u127 127),Z676,Z676⟩,(R u100 Z1859 100),(R u116 Z2923 116),Z4793⟩,⟨⟨Z935,Z6338,Z935,Z935⟩,Z2083,Z3333,Z5016⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5266,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1209,Z7198,Z1209,Z1209⟩,(R u126 (R u109 Z2380 109) 126),Z3763⟩,⟨⟨Z485,Z5410,Z485,Z485⟩,⟨(R (R Z1497 u94 94) u125 125),Z7701,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u116 (R u100 Z2702 100) 116),Z4383⟩,⟨⟨(R u7 Z722 7),Z5809,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1942,(R u121 Z2957 121),(R (R Z4893 u63 63) u127 127)⟩,⟨⟨(R u28 Z981 28),Z6755,(R u28 Z981 28),(R u28 Z981 28)⟩,Z2162,Z3422,Z5057⟩⟩,⟨⟨⟨Z272,(R (R Z5306 u63 63) u127 127),Z272,Z272⟩,⟨(R u121 (R u81 Z1270 81) 121),Z7323,(R u121 (R u81 Z1270 81) 121),(R u121 (R u81 Z1270 81) 121)⟩,(R u109 Z2438 109),Z3828⟩,⟨⟨Z546,(R (R Z5498 u63 63) u127 127),Z546,Z546⟩,(R (R Z1601 u96 96) u127 127),(R Z2766 u125 125),Z4679⟩,⟨⟨Z785,(R (R Z5862 u63 63) u127 127),Z785,Z785⟩,Z1977,(R u57 Z3032 57),Z4926⟩,⟨⟨(R u81 Z1060 81),Z6821,(R u81 Z1060 81),(R u81 Z1060 81)⟩,Z2240,Z3505,Z5093⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5363,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u28 Z1347 28),Z7485,(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2495,Z3877⟩,⟨⟨(R Z593 u92 92),(R (R Z5583 u63 63) u127 127),(R Z593 u92 92),(R Z593 u92 92)⟩,(R u100 Z1752 100),Z2825,Z4753⟩,⟨⟨(R u81 (R u65 Z854 65) 81),Z6087,(R u81 (R u65 Z854 65) 81),(R u81 (R u65 Z854 65) 81)⟩,Z2038,(R u62 Z3193 62),Z4952⟩,⟨⟨Z1109,Z6914,Z1109,Z1109⟩,Z2274,Z3589,Z5159⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5199,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1169 71),Z6986,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R u109 Z2342 109) u125 125),Z3712⟩,⟨⟨(R u71 Z370 71),Z5397,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z7623,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,(R Z2585 u54 54),Z4211⟩,⟨⟨Z680,Z5781,Z680,Z680⟩,(R u116 (R u100 Z1864 100) 116),(R u57 Z2940 57),Z4797⟩,⟨⟨(R u81 Z945 81),Z6513,(R u81 Z945 81),(R u81 Z945 81)⟩,(R u121 Z2112 121),Z3352,Z5036⟩⟩,⟨⟨⟨(R u100 Z185 100),Z5275,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1224,Z7223,Z1224,Z1224⟩,(R u126 Z2388 126),Z3780⟩,⟨⟨(R (R Z491 u66 66) u73 73),(R (R Z5414 u63 63) u127 127),(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,⟨(R u62 Z1509 62),Z7727,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u116 (R u100 Z2706 100) 116),(R (R Z4419 u63 63) u127 127)⟩,⟨⟨(R u71 Z739 71),Z5839,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1954,(R (R u121 Z2964 121) u125 125),(R (R Z4903 u63 63) u127 127)⟩,⟨⟨Z1008,Z6770,Z1008,Z1008⟩,Z2187,Z3451,Z5071⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z5312 u63 63) u127 127),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1288,Z7366,Z1288,Z1288⟩,Z2455,Z3854⟩,⟨⟨(R u28 Z556 28),(R (R Z5508 u63 63) u127 127),(R u28 Z556 28),(R u28 Z556 28)⟩,(R u32 (R u28 Z1611 28) 32),(R Z2771 u125 125),(R (R Z4707 u63 63) u127 127)⟩,⟨⟨Z799,(R (R Z5872 u63 63) u127 127),Z799,Z799⟩,(R u7 Z1993 7),(R u121 Z3048 121),Z4935⟩,⟨⟨Z1076,Z6851,Z1076,Z1076⟩,Z2245,Z3530,(R (R Z5101 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5371,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1379,Z7517,Z1379,Z1379⟩,Z2503,Z3983⟩,⟨⟨(R Z597 u92 92),Z5715,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1791,Z2864,Z4763⟩,⟨⟨Z875,Z6150,Z875,Z875⟩,(R Z2055 u36 36),(R u126 Z3202 126),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨Z1118,Z6931,Z1118,Z1118⟩,Z2278,Z3615,(R (R Z5177 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5204,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1177,Z7024,Z1177,Z1177⟩,Z2348,Z3729⟩,⟨⟨Z450,Z5401,Z450,Z450⟩,⟨(R u32 (R u28 Z1413 28) 32),Z7637,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,(R Z2635 u52 52),Z4239⟩,⟨⟨(R Z702 u94 94),(R (R Z5788 u63 63) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,Z1900,(R u57 Z2945 57),(R (R Z4812 u63 63) u127 127)⟩,⟨⟨(R Z968 u67 67),Z6690,(R Z968 u67 67),(R Z968 u67 67)⟩,Z2138,Z3372,Z5045⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5292,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1233 u96 96),Z7239,(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R u126 Z2394 126),Z3801⟩,⟨⟨Z525,Z5454,Z525,Z525⟩,⟨(R u62 (R u32 Z1516 32) 62),Z7787,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,(R u116 (R u100 Z2711 100) 116),Z4563⟩,⟨⟨(R u71 Z746 71),(R (R Z5846 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1966,(R u62 (R u57 Z2972 57) 62),Z4910⟩,⟨⟨Z1023,Z6789,Z1023,Z1023⟩,Z2196,Z3456,Z5079⟩⟩,⟨⟨⟨(R u7 Z302 7),Z5325,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u28 Z1302 28),Z7419,(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2465,Z3862⟩,⟨⟨(R u28 Z565 28),Z5547,(R u28 Z565 28),(R u28 Z565 28)⟩,(R u32 (R u28 Z1623 28) 32),(R u126 Z2807 126),Z4723⟩,⟨⟨(R Z809 u96 96),Z6015,(R Z809 u96 96),(R Z809 u96 96)⟩,(R u71 Z2012 71),Z3071,Z4941⟩,⟨⟨(R Z1098 u54 54),Z6874,(R Z1098 u54 54),(R Z1098 u54 54)⟩,Z2255,Z3547,Z5145⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5376,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1389 u92 92),Z7563,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2507,Z4039⟩,⟨⟨(R u109 Z635 109),(R (R Z5742 u63 63) u127 127),(R u109 Z635 109),(R u109 Z635 109)⟩,(R (R Z1817 u67 67) u97 97),(R Z2876 u127 127),Z4768⟩,⟨⟨Z883,Z6174,Z883,Z883⟩,(R u100 Z2067 100),(R u126 (R (R Z3210 u94 94) u125 125) 126),Z4975⟩,⟨⟨(R Z1127 u94 94),Z6953,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u100 Z2283 100),Z3632,Z5183⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5221 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1195,Z7112,Z1195,Z1195⟩,(R u62 Z2365 62),Z3758⟩,⟨⟨Z459,Z5406,Z459,Z459⟩,⟨Z1472,Z7664,Z1472,Z1472⟩,(R u116 Z2697 116),Z4305⟩,⟨⟨(R u7 Z707 7),(R (R Z5801 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1924,(R u121 Z2952 121),Z4864⟩,⟨⟨Z973,Z6725,Z973,Z973⟩,Z2157,Z3382,Z5052⟩⟩,⟨⟨⟨Z267,Z5301,Z267,Z267⟩,⟨(R u57 Z1242 57),Z7262,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2423 u45 45),Z3808⟩,⟨⟨(R (R Z541 u67 67) u73 73),Z5477,(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,Z1553,(R Z2741 u54 54),(R (R Z4587 u63 63) u127 127)⟩,⟨⟨Z758,(R (R Z5852 u63 63) u127 127),Z758,Z758⟩,Z1973,(R u126 (R u121 Z2998 121) 126),Z4917⟩,⟨⟨Z1051,Z6811,Z1051,Z1051⟩,Z2236,Z3495,Z5085⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5334,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1339 u94 94),Z7457,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R Z2477 u64 64),Z3873⟩,⟨⟨Z576,(R (R Z5571 u63 63) u127 127),Z576,Z576⟩,Z1729,(R u126 Z2815 126),Z4747⟩,⟨⟨(R u81 (R u65 Z847 65) 81),Z6047,(R u81 (R u65 Z847 65) 81),(R u81 (R u65 Z847 65) 81)⟩,(R u71 Z2019 71),(R Z3120 u92 92),Z4947⟩,⟨⟨Z1103,Z6888,Z1103,Z1103⟩,(R u100 Z2270 100),Z3569,Z5151⟩⟩,⟨⟨⟨(R u71 Z361 71),Z5380,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1393,Z7601,Z1393,Z1393⟩,(R u121 Z2538 121),Z4111⟩,⟨⟨Z654,(R (R Z5752 u63 63) u127 127),Z654,Z654⟩,(R u116 (R u100 Z1850 100) 116),(R (R (R Z2900 u52 52) u54 54) u64 64),Z4788⟩,⟨⟨(R u81 Z895 81),Z6298,(R u81 Z895 81),(R u81 Z895 81)⟩,Z2071,(R (R Z3315 u96 96) u127 127),Z5008⟩,⟨⟨(R u7 Z1141 7),Z6965,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2287,Z3649,(R (R Z5189 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5194,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1161 71),Z6977,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u109 Z2334 109),Z3696⟩,⟨⟨(R u71 Z366 71),Z5387,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z7614,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,Z2560,(R (R Z4185 u63 63) u127 127)⟩,⟨⟨Z677,Z5774,Z677,Z677⟩,(R u116 (R u100 Z1860 100) 116),Z2928,Z4794⟩,⟨⟨(R Z938 u17 17),Z6359,(R Z938 u17 17),(R Z938 u17 17)⟩,(R u57 Z2086 57),Z3335,Z5017⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z5267 u63 63) u127 127),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1212,Z7218,Z1212,Z1212⟩,(R u126 (R u109 Z2382 109) 126),Z3775⟩,⟨⟨(R (R Z487 u66 66) u73 73),(R (R Z5411 u63 63) u127 127),(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,⟨(R (R Z1498 u94 94) u125 125),Z7704,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u116 Z2703 116),Z4399⟩,⟨⟨(R u7 Z723 7),(R (R Z5813 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1945 u54 54),(R u121 Z2961 121),(R (R Z4897 u63 63) u127 127)⟩,⟨⟨Z982,Z6756,Z982,Z982⟩,Z2171,Z3425,Z5058⟩⟩,⟨⟨⟨Z288,Z5308,Z288,Z288⟩,⟨(R u121 Z1274 121),Z7326,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u109 Z2440 109),Z3829⟩,⟨⟨(R u28 Z549 28),(R (R Z5502 u63 63) u127 127),(R u28 Z549 28),(R u28 Z549 28)⟩,(R (R Z1602 u96 96) u127 127),(R Z2767 u125 125),Z4683⟩,⟨⟨Z788,(R (R Z5868 u63 63) u127 127),Z788,Z788⟩,(R u7 Z1984 7),(R u57 Z3033 57),Z4927⟩,⟨⟨(R u81 Z1062 81),Z6823,(R u81 Z1062 81),(R u81 Z1062 81)⟩,Z2241,Z3517,Z5095⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5364,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u28 Z1349 28),Z7497,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2500,Z3878⟩,⟨⟨Z594,(R (R Z5586 u63 63) u127 127),Z594,Z594⟩,(R (R Z1763 u66 66) u97 97),Z2826,Z4758⟩,⟨⟨(R u81 (R u65 Z856 65) 81),Z6090,(R u81 (R u65 Z856 65) 81),(R u81 (R u65 Z856 65) 81)⟩,Z2044,(R (R u62 (R Z3194 u54 54) 62) u64 64),Z4955⟩,⟨⟨Z1112,Z6919,Z1112,Z1112⟩,Z2275,Z3596,(R (R Z5164 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5201,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1171 71),Z7005,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R u109 Z2344 109) u125 125),Z3713⟩,⟨⟨Z386,Z5398,Z386,Z386⟩,⟨(R u28 Z1410 28),Z7626,(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R (R Z2586 u52 52) u54 54),Z4215⟩,⟨⟨Z683,(R (R Z5782 u63 63) u127 127),Z683,Z683⟩,(R u100 Z1866 100),(R u57 Z2942 57),(R (R Z4798 u63 63) u127 127)⟩,⟨⟨Z948,Z6515,Z948,Z948⟩,(R u121 (R u109 Z2115 109) 121),Z3353,Z5037⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R Z5276 u63 63) u127 127),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z1229 u96 96),Z7224,(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R u126 Z2390 126),Z3782⟩,⟨⟨Z514,(R (R Z5416 u63 63) u127 127),Z514,Z514⟩,⟨(R u62 Z1510 62),Z7729,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u116 (R u100 Z2708 100) 116),Z4531⟩,⟨⟨(R u71 Z740 71),Z5841,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1956,(R u62 (R u57 Z2966 57) 62),Z4904⟩,⟨⟨(R u116 Z1009 116),Z6775,(R u116 Z1009 116),(R u116 Z1009 116)⟩,Z2188,Z3452,(R (R Z5072 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5320,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u28 Z1290 28),Z7400,(R u28 Z1290 28),(R u28 Z1290 28)⟩,Z2459,Z3859⟩,⟨⟨(R u28 Z558 28),Z5540,(R u28 Z558 28),(R u28 Z558 28)⟩,(R u32 (R u28 Z1612 28) 32),(R u126 Z2800 126),Z4711⟩,⟨⟨Z802,Z5962,Z802,Z802⟩,(R u7 Z1995 7),(R u121 Z3058 121),(R (R Z4936 u63 63) u127 127)⟩,⟨⟨Z1077,Z6852,Z1077,Z1077⟩,Z2248,Z3531,(R (R Z5114 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z5372 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1384,Z7518,Z1384,Z1384⟩,Z2504,Z4023⟩,⟨⟨(R Z598 u92 92),(R (R Z5716 u63 63) u127 127),(R Z598 u92 92),(R Z598 u92 92)⟩,(R u100 Z1796 100),(R Z2872 u127 127),Z4765⟩,⟨⟨Z877,Z6151,Z877,Z877⟩,(R u100 Z2057 100),(R u126 Z3204 126),Z4969⟩,⟨⟨Z1121,Z6934,Z1121,Z1121⟩,(R u100 Z2279 100),Z3618,Z5178⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5206,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1182,Z7044,Z1182,Z1182⟩,(R u62 Z2360 62),Z3730⟩,⟨⟨Z452,(R (R Z5402 u63 63) u127 127),Z452,Z452⟩,⟨(R u28 Z1418 28),Z7656,(R u28 Z1418 28),(R u28 Z1418 28)⟩,Z2665,Z4243⟩,⟨⟨(R Z703 u94 94),Z5796,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u109 Z1905 109),(R u57 Z2946 57),(R (R Z4825 u63 63) u127 127)⟩,⟨⟨Z970,Z6719,Z970,Z970⟩,Z2145,Z3373,(R (R Z5046 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5293,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1234 u96 96),Z7241,(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2401,Z3803⟩,⟨⟨Z529,Z5458,Z529,Z529⟩,⟨(R u62 Z1518 62),Z7788,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R u116 (R u100 Z2712 100) 116),Z4575⟩,⟨⟨(R u71 Z748 71),Z5848,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1969,(R u126 (R u121 Z2992 121) 126),Z4911⟩,⟨⟨Z1032,Z6800,Z1032,Z1032⟩,Z2198,Z3458,Z5081⟩⟩,⟨⟨⟨(R u7 Z309 7),(R (R Z5326 u63 63) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1313,Z7428,Z1313,Z1313⟩,Z2467,Z3863⟩,⟨⟨(R u28 Z566 28),Z5549,(R u28 Z566 28),(R u28 Z566 28)⟩,(R (R u32 Z1630 32) u64 64),(R u126 Z2809 126),Z4734⟩,⟨⟨(R u81 (R u65 Z840 65) 81),Z6018,(R u81 (R u65 Z840 65) 81),(R u81 (R u65 Z840 65) 81)⟩,(R u71 Z2013 71),(R (R Z3092 u52 52) u64 64),Z4942⟩,⟨⟨(R Z1100 u54 54),Z6880,(R Z1100 u54 54),(R Z1100 u54 54)⟩,Z2258,Z3551,(R (R Z5147 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5377,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1390 u92 92),Z7582,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u57 Z2509 57),Z4055⟩,⟨⟨(R u109 Z641 109),Z5748,(R u109 Z641 109),(R u109 Z641 109)⟩,(R u100 Z1846 100),Z2878,Z4773⟩,⟨⟨(R Z885 u17 17),Z6214,(R Z885 u17 17),(R Z885 u17 17)⟩,(R u100 Z2068 100),(R u126 Z3301 126),Z4977⟩,⟨⟨(R Z1128 u94 94),Z6959,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2284,Z3642,Z5184⟩⟩⟩,⟨⟨⟨⟨Z141,Z5233,Z141,Z141⟩,⟨(R u32 Z1197 32),Z7163,(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R u62 Z2367 62),Z3759⟩,⟨⟨Z478,(R (R Z5407 u63 63) u127 127),Z478,Z478⟩,⟨Z1487,Z7673,Z1487,Z1487⟩,(R u116 (R u100 Z2698 100) 116),Z4307⟩,⟨⟨(R u7 Z710 7),Z5802,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1928,(R u121 Z2953 121),Z4870⟩,⟨⟨(R u28 Z975 28),Z6727,(R u28 Z975 28),(R u28 Z975 28)⟩,Z2159,Z3385,(R (R Z5053 u63 63) u127 127)⟩⟩,⟨⟨⟨Z268,(R (R Z5302 u63 63) u127 127),Z268,Z268⟩,⟨(R u57 Z1248 57),Z7269,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u109 Z2428 109),Z3809⟩,⟨⟨(R (R Z543 u67 67) u73 73),Z5492,(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,(R u32 Z1554 32),(R Z2743 u54 54),Z4651⟩,⟨⟨(R u32 Z770 32),Z5855,(R u32 Z770 32),(R u32 Z770 32)⟩,Z1974,Z3018,Z4919⟩,⟨⟨(R u81 Z1054 81),Z6814,(R u81 Z1054 81),(R u81 Z1054 81)⟩,Z2237,Z3498,Z5086⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5336,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1340 u92 92) u94 94),Z7458,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R Z2478 u64 64),Z3874⟩,⟨⟨Z583,(R (R Z5576 u63 63) u127 127),Z583,Z583⟩,(R Z1734 u36 36),(R u126 Z2816 126),Z4749⟩,⟨⟨(R u81 (R u65 Z849 65) 81),Z6055,(R u81 (R u65 Z849 65) 81),(R u81 (R u65 Z849 65) 81)⟩,(R u71 Z2021 71),(R u62 (R u57 Z3129 57) 62),Z4948⟩,⟨⟨Z1105,Z6889,Z1105,Z1105⟩,Z2271,Z3570,Z5153⟩⟩,⟨⟨⟨(R u71 Z362 71),(R (R Z5381 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z7602,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,(R u121 (R u81 Z2542 81) 121),(R (R Z4119 u63 63) u127 127)⟩,⟨⟨Z661,Z5768,Z661,Z661⟩,(R u116 (R u100 Z1854 100) 116),(R (R (R Z2904 u52 52) u54 54) u64 64),Z4789⟩,⟨⟨(R u81 Z899 81),Z6314,(R u81 Z899 81),(R u81 Z899 81)⟩,(R u100 Z2073 100),Z3317,Z5010⟩,⟨⟨(R u7 Z1146 7),Z6968,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u100 Z2288 100),Z3675,Z5190⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17487 ok17487)
